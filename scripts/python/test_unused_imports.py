#!/usr/bin/env python3
"""Tests for ``unused_imports.py``.

Dependency-free: run directly with ``python3 scripts/python/test_unused_imports.py``
(prints ``OK`` and exits 0 on success) or under ``pytest`` if it is installed.
Each scenario is a small literate ``.lagda.md`` fragment exercising one feature
of the analyzer.
"""
from __future__ import annotations

import contextlib
import io
import os
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import unused_imports as ui  # noqa: E402


def flagged(text: str) -> dict[str, tuple[str, ...]]:
    """Run the analyzer on a fragment and return ``{module: unused names}``."""
    report = ui.analyze_file(Path("T.lagda.md"), text)
    return {f.module: f.unused for f in report.findings}


def flagged_with(text: str, notations: dict[str, frozenset[str]]) -> dict[str, tuple[str, ...]]:
    """As :func:`flagged`, with a harvested ``syntax``-notation registry."""
    report = ui.analyze_file(Path("T.lagda.md"), text, notations)
    return {f.module: f.unused for f in report.findings}


def block(*code: str) -> str:
    """Wrap Agda lines in a ```` ```agda ```` fenced block."""
    return "```agda\n" + "\n".join(code) + "\n```\n"


# --------------------------------------------------------------------------- #
# Closed `using` lists: per-name and whole-statement detection
# --------------------------------------------------------------------------- #

def test_partial_unused_name() -> None:
    text = block(
        "open import M using ( a ; b ; c )",
        "foo = a",
    )
    assert flagged(text) == {"M": ("b", "c")}


def test_all_unused_is_statement() -> None:
    text = block(
        "open import M using ( a ; b )",
        "foo = bar",
    )
    report = ui.analyze_file(Path("T.lagda.md"), text)
    assert [f.category for f in report.findings] == ["statement"]
    assert report.findings[0].unused == ("a", "b")


def test_all_used_is_clean() -> None:
    text = block(
        "open import M using ( a ; b )",
        "foo = a b",
    )
    assert flagged(text) == {}


# --------------------------------------------------------------------------- #
# Use sites that are easy to miss
# --------------------------------------------------------------------------- #

def test_used_in_module_telescope() -> None:
    # `Signature`, `𝓞`, `𝓥` are used only in the module header — still "used".
    text = block(
        "open import Overture using ( 𝓞 ; 𝓥 ; Signature )",
        "module T.Foo {𝑆 : Signature 𝓞 𝓥} where",
        "bar = 𝑆",
    )
    assert flagged(text) == {}


def test_used_only_in_later_import_args() -> None:
    # `𝑆` is referenced only inside a later module application's arguments.
    text = block(
        "open import Overture using ( Signature )",
        "module T.Foo {𝑆 : Signature} where",
        "open import Other using ( g ) renaming ( h to k )",
    )
    # `Signature` is used (header); g and k from Other are unused.
    assert flagged(text) == {"Other": ("g", "k")}


# --------------------------------------------------------------------------- #
# Mixfix / operator names
# --------------------------------------------------------------------------- #

def test_mixfix_used_infix() -> None:
    text = block(
        "open import Alg using ( _∙_ )",
        "foo a b = a ∙ b",
    )
    assert flagged(text) == {}


def test_mixfix_unused() -> None:
    text = block(
        "open import Alg using ( _∙_ ; _∘_ )",
        "foo a b = a ∙ b",
    )
    assert flagged(text) == {"Alg": ("_∘_",)}


def test_mixfix_used_as_section() -> None:
    # `_⊨ˢᵍ_` used as a right section `(_⊨ˢᵍ Th)` -> token `_⊨ˢᵍ`.
    text = block(
        "open import S using ( _⊨ˢᵍ_ ; Th )",
        "cls = FullSubcategory (_⊨ˢᵍ Th)",
    )
    assert flagged(text) == {}


def test_mixfix_outer_bars() -> None:
    text = block(
        "open import Q using ( ∣_∣ )",
        "card x = ∣ x ∣",
    )
    assert flagged(text) == {}


def test_syntax_backed_name_used_via_notation() -> None:
    # `Σ-syntax` is used as `Σ[ x ∈ A ] B`, never as the token `Σ-syntax`.
    text = block(
        "open import Data.Product using ( Σ-syntax )",
        "foo = Σ[ x ∈ A ] B x",
    )
    assert flagged(text) == {}


def test_syntax_backed_name_genuinely_unused() -> None:
    text = block(
        "open import Data.Product using ( Σ-syntax )",
        "foo = bar",
    )
    assert flagged(text) == {"Data.Product": ("Σ-syntax",)}


# --------------------------------------------------------------------------- #
# `syntax` declarations: the notation, not the name, appears at use sites
# --------------------------------------------------------------------------- #

def test_parse_syntax_decl_operator() -> None:
    assert ui.parse_syntax_decl("  syntax conj-syntax g x = x ^ g") == (
        "conj-syntax", frozenset({"^"}))


def test_parse_syntax_decl_bracket() -> None:
    assert ui.parse_syntax_decl("syntax Σ-syntax A (λ x → B) = Σ[ x ∈ A ] B") == (
        "Σ-syntax", frozenset({"Σ[", "∈", "]"}))


def test_parse_syntax_decl_not_a_declaration() -> None:
    assert ui.parse_syntax_decl("foo = bar") is None
    assert ui.parse_syntax_decl("-- syntax that reads better") is None


def test_harvest_syntax_notations() -> None:
    text = block(
        "conj-syntax : G → G → G",
        "conj-syntax = conj",
        "syntax conj-syntax g x = x ^ g",
    )
    assert ui.harvest_syntax_notations([(Path("C.lagda.md"), text)]) == {
        "conj-syntax": frozenset({"^"})}


def test_syntax_notation_used() -> None:
    text = block(
        "open import M using ( conj-syntax )",
        "foo : x ^ g ≈ y",
    )
    assert flagged_with(text, {"conj-syntax": frozenset({"^"})}) == {}


def test_syntax_notation_unused() -> None:
    text = block(
        "open import M using ( conj-syntax )",
        "foo = bar",
    )
    assert flagged_with(text, {"conj-syntax": frozenset({"^"})}) == {"M": ("conj-syntax",)}


def test_syntax_notation_partially_present_is_unused() -> None:
    """All the notation's literal tokens must appear, not just one of them."""
    text = block(
        "open import M using ( Rel-syntax )",
        "foo = x ^ y",
    )
    notations = {"Rel-syntax": frozenset({"Rel[", "^", "]"})}
    assert flagged_with(text, notations) == {"M": ("Rel-syntax",)}


# --------------------------------------------------------------------------- #
# renaming, empty using, aliases
# --------------------------------------------------------------------------- #

def test_renaming_target_used() -> None:
    text = block(
        "open import Agda.Primitive using () renaming ( Set to Type )",
        "foo : Type",
    )
    assert flagged(text) == {}


def test_renaming_target_unused() -> None:
    text = block(
        "open import Agda.Primitive using () renaming ( Set to Type )",
        "foo = bar",
    )
    assert flagged(text) == {"Agda.Primitive": ("Type",)}


def test_using_and_renaming_mixed() -> None:
    text = block(
        "open import F using ( _∘_ ) renaming ( Func to _⟶_ )",
        "foo = _∘_",
    )
    # `_⟶_` is unused; `_∘_` is used by its full form.
    assert flagged(text) == {"F": ("_⟶_",)}


def test_alias_used_qualified() -> None:
    text = block(
        "open import Relation.Binary.PropositionalEquality as ≡ using ( _≡_ )",
        "foo = ≡.refl",
        "bar : _≡_",
    )
    assert flagged(text) == {}


def test_alias_unused() -> None:
    text = block(
        "open import Relation.Binary.PropositionalEquality as ≡ using ( _≡_ )",
        "bar : _≡_",
    )
    assert flagged(text) == {"Relation.Binary.PropositionalEquality": ("≡",)}


# --------------------------------------------------------------------------- #
# public, whole-module opens, qualified imports
# --------------------------------------------------------------------------- #

def test_public_never_flagged() -> None:
    text = block(
        "open import M using ( a ; b ) public",
        "foo = bar",
    )
    assert flagged(text) == {}


def test_whole_module_open_not_flagged() -> None:
    text = block(
        "open import M",
        "foo = bar",
    )
    report = ui.analyze_file(Path("T.lagda.md"), text)
    assert report.findings == ()
    assert len(report.open_ended) == 1


def test_qualified_import_unused() -> None:
    text = block(
        "import Algebra.Definitions",
        "foo = bar",
    )
    assert flagged(text) == {"Algebra.Definitions": ("Algebra.Definitions",)}


def test_qualified_import_reused() -> None:
    text = block(
        "import Algebra.Definitions",
        "open Algebra.Definitions (_≈_)",
    )
    assert flagged(text) == {}


def test_qualified_import_as_used() -> None:
    text = block(
        "import Relation.Binary.Reasoning.PartialOrder as ≤-Reasoning",
        "foo = ≤-Reasoning.begin",
    )
    assert flagged(text) == {}


def test_qualified_alias_used_as_qualifier_in_open() -> None:
    # `Polymorphic` is used only as a qualifier in a later open's module path.
    text = block(
        "import Classical.Structures.CommutativeMonoid as Polymorphic",
        "open Polymorphic.CommutativeMonoid-Op x using ( _∙_ )",
        "foo a b = a ∙ b",
    )
    assert flagged(text) == {}


def test_module_item_used_as_qualifier_in_open() -> None:
    # `Environment` is used as the prefix of another open's module path.
    text = block(
        "open import S using ( module Environment ; t )",
        "open Environment.Inner x using ( ⟦_⟧ )",
        "foo = t ⟦_⟧",
    )
    assert flagged(text) == {}


def test_plain_item_opened_as_module() -> None:
    # `signature` is imported by plain name (no `module` keyword) but is a module
    # consumed by a later `open signature`.
    text = block(
        "open import B using ( signature ; structure )",
        "open signature",
        "foo = structure",
    )
    assert flagged(text) == {}


# --------------------------------------------------------------------------- #
# Multi-line, repeated clauses, multiple opens per line
# --------------------------------------------------------------------------- #

def test_multiline_using_list() -> None:
    text = block(
        "open  import M {𝑆 = 𝑆}",
        "      using ( a ; b ;",
        "              c ; d )",
        "foo = a c",
    )
    assert flagged(text) == {"M": ("b", "d")}


def test_repeated_using_clauses() -> None:
    text = block(
        "open  import M {𝑆 = 𝑆}",
        "      using ( a ; b )",
        "      using ( c ; d )",
        "foo = a d",
    )
    assert flagged(text) == {"M": ("b", "c")}


def test_multiple_opens_one_line() -> None:
    text = block(
        "open H using ( h ) ; open S using ( s )",
        "foo = h",
    )
    assert flagged(text) == {"S": ("s",)}


# --------------------------------------------------------------------------- #
# Comments and strings must not confuse the parser
# --------------------------------------------------------------------------- #

def test_trailing_comment_with_paren() -> None:
    # The trailing comment contains `)` and `;` that must not break parsing.
    text = block(
        "open import M using ( Term ) -- ; _⟦_⟧ )",
        "foo = bar",
    )
    assert flagged(text) == {"M": ("Term",)}


def test_use_only_in_comment_is_unused() -> None:
    text = block(
        "open import M using ( a )",
        "foo = bar  -- mentions a in a comment only",
    )
    assert flagged(text) == {"M": ("a",)}


def test_block_commented_import_ignored() -> None:
    text = block(
        "{- open import Fake using ( ghost ) -}",
        "open import M using ( a )",
        "foo = a",
    )
    assert flagged(text) == {}


def test_module_keyword_item() -> None:
    text = block(
        "open import S using ( module Environment ; comm-hom-term )",
        "foo = Environment.bar",
    )
    assert flagged(text) == {"S": ("comm-hom-term",)}


def test_module_item_used_by_reopen() -> None:
    # `module Environment` is used only by being re-opened, not by a token.
    text = block(
        "open import S using ( module Environment ; comm-hom-term )",
        "open Environment 𝑨 using () renaming ( ⟦_⟧ to ⟦_⟧₁ )",
        "foo = comm-hom-term ⟦_⟧₁",
    )
    assert flagged(text) == {}


def test_module_item_genuinely_unused() -> None:
    text = block(
        "open import S using ( module Environment ; comm-hom-term )",
        "foo = comm-hom-term",
    )
    assert flagged(text) == {"S": ("Environment",)}


# --------------------------------------------------------------------------- #
# Literate extraction: hidden (HTML-commented) blocks count as code
# --------------------------------------------------------------------------- #

def test_hidden_block_counts_as_code() -> None:
    text = (
        block("open import M using ( a )")
        + "\nsome prose\n\n<!--\n"
        + block("foo = a")
        + "-->\n"
    )
    assert flagged(text) == {}


def test_prose_is_ignored() -> None:
    # An import-looking line in prose (outside a code block) is not parsed.
    text = "Consider `open import M using ( a )` in prose.\n" + block(
        "open import N using ( b )", "foo = b"
    )
    assert flagged(text) == {}


# --------------------------------------------------------------------------- #
# --fix: surgical removal
# --------------------------------------------------------------------------- #

def fix(text: str) -> str:
    """Return the fixed source (or the original if nothing changed)."""
    result = ui.fix_file(Path("T.lagda.md"), text)
    return result.new_text if result.new_text is not None else text


def test_fix_remove_middle_name() -> None:
    text = block("open import M using ( a ; b ; c )", "foo = a c")
    assert fix(text) == block("open import M using ( a ; c )", "foo = a c")


def test_fix_remove_first_name() -> None:
    text = block("open import M using ( a ; b ; c )", "foo = b c")
    assert fix(text) == block("open import M using ( b ; c )", "foo = b c")


def test_fix_remove_last_name() -> None:
    text = block("open import M using ( a ; b ; c )", "foo = a b")
    assert fix(text) == block("open import M using ( a ; b )", "foo = a b")


def test_fix_remove_whole_statement() -> None:
    text = block("open import M using ( a ; b )", "open import N using ( c )", "foo = c")
    assert fix(text) == block("open import N using ( c )", "foo = c")


def test_fix_remove_qualified_import() -> None:
    text = block("import Algebra.Definitions", "foo = bar")
    assert fix(text) == block("foo = bar")


def test_fix_renaming_target() -> None:
    text = block("open import F using ( g ) renaming ( h to k ; p to q )", "foo = g q")
    assert fix(text) == block("open import F using ( g ) renaming ( p to q )", "foo = g q")


def test_fix_multiline_preserves_layout() -> None:
    text = block("open  import M", "      using ( a ; b ;", "              c ; d )", "foo = a c")
    assert fix(text) == block("open  import M", "      using ( a ;", "              c )", "foo = a c")


def test_fix_leaves_shared_line_for_manual() -> None:
    text = block("open H using ( h ) ; open S using ( s )", "foo = h")
    result = ui.fix_file(Path("T.lagda.md"), text)
    assert result.new_text is None          # nothing edited
    assert len(result.manual) == 1          # the shared-line finding is reported


def test_fix_remove_two_adjacent_names() -> None:
    # Removing adjacent items from one clause must not corrupt the separator.
    text = block("open import M using ( a ; b ; c )", "foo = c")
    assert fix(text) == block("open import M using ( c )", "foo = c")


def test_fix_remove_all_using_keep_renaming() -> None:
    # The sole using item is unused but a renaming target survives.
    text = block("open import F using ( x ) renaming ( Func to _⟶_ )", "foo : A ⟶ B")
    assert fix(text) == block("open import F using () renaming ( Func to _⟶_ )", "foo : A ⟶ B")


def test_fix_iteration_does_not_collapse() -> None:
    # Regression: a second --fix pass must stay stable, never swallowing code by
    # leaving an unbalanced parenthesis (the Discrete.lagda.md collapse bug).
    text = block(
        "open import A using ( p ; q )",                       # all unused -> delete
        "open import B using ( r ; s ) renaming ( T to U )",   # r,s unused, U used
        "open import C using ( w )",                           # used
        "thm : U",
        "thm = w",
    )
    once = fix(text)
    twice = fix(once)
    assert twice == once                                       # fixpoint reached
    assert ui.analyze_file(Path("T.lagda.md"), once).findings == ()
    assert "open import C using ( w )" in once                 # surviving code intact
    assert "thm = w" in once
    assert "open import A" not in once                         # fully-unused removed
    assert once.count("\n") >= text.count("\n") - 2           # no catastrophic collapse


def test_fix_is_idempotent() -> None:
    text = block("open import M using ( a ; b ; c )", "foo = a")
    once = fix(text)
    assert ui.analyze_file(Path("T.lagda.md"), once).findings == ()
    assert fix(once) == once


# --------------------------------------------------------------------------- #
# Summary tables
# --------------------------------------------------------------------------- #

def test_summary_tables_rank_by_frequency() -> None:
    reports = [
        ui.analyze_file(Path("A.lagda.md"), block("open import M using ( x )", "foo = bar")),
        ui.analyze_file(Path("B.lagda.md"), block("open import M using ( x )", "foo = bar")),
    ]
    lines = ui.summary_tables(reports, top=20)
    text = "\n".join(lines)
    assert "M → x" in text
    # x is unused in both files, so its row reports a file count of 2.
    assert any("2" in line and "M → x" in line for line in lines)


# --------------------------------------------------------------------------- #
# Runner
# --------------------------------------------------------------------------- #

# --------------------------------------------------------------------------- #
# The command line: an unread or unwritten file is never a clean run
# --------------------------------------------------------------------------- #

def _corpus(files: dict[str, bytes]) -> Path:
    """A temporary directory holding the given files, for the command-line tests."""
    d = Path(tempfile.mkdtemp(prefix="unused-imports-test-"))
    for name, data in files.items():
        (d / name).write_bytes(data)
    return d


def _main(*argv: str) -> tuple[int, str]:
    """Run the command line; its exit status and what it wrote to stderr."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        status = ui.main(list(argv))
    return status, err.getvalue()


_CLEAN = block("open import M using ( b )", "foo = b").encode()
_UNDECODABLE = b"```agda\nmodule B where\n-- \xff\xfe\n```\n"


def test_unreadable_file_fails_the_scan() -> None:
    d = _corpus({"G.lagda.md": _CLEAN, "B.lagda.md": _UNDECODABLE})
    try:
        status, err = _main("--no-tables", str(d))
        assert status == 2 and "B.lagda.md" in err, (status, err)
        status, _ = _main("--exit-zero", str(d))
        assert status == 2, status        # --exit-zero never hides an incomplete scan
        status, err = _main("--json", str(d))
        assert status == 2 and "B.lagda.md" in err, (status, err)
    finally:
        shutil.rmtree(d)


def test_clean_corpus_still_exits_zero() -> None:
    d = _corpus({"G.lagda.md": _CLEAN})
    try:
        assert _main(str(d))[0] == 0
        assert _main("--json", str(d))[0] == 0
    finally:
        shutil.rmtree(d)


def test_fix_writes_nothing_when_a_file_is_unreadable() -> None:
    # The unreadable file may declare a notation that G uses; G is left as it was.
    fixable = block("open import M using ( a ; b )", "foo = b").encode()
    d = _corpus({"G.lagda.md": fixable, "B.lagda.md": _UNDECODABLE})
    try:
        status, err = _main("--fix", str(d))
        assert status == 2 and "No file written" in err, (status, err)
        assert (d / "G.lagda.md").read_bytes() == fixable
    finally:
        shutil.rmtree(d)


def test_fix_fails_on_unwritable_file() -> None:
    if os.geteuid() == 0:  # root writes through a read-only mode: nothing to test
        return
    target = "G.lagda.md"
    d = _corpus({target: block("open import M using ( a ; b )", "foo = b").encode()})
    try:
        (d / target).chmod(0o444)
        status, err = _main("--fix", str(d))
        assert status == 2 and target in err, (status, err)
    finally:
        (d / target).chmod(0o644)
        shutil.rmtree(d)


def _run() -> int:
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    failures = []
    for t in tests:
        try:
            t()
        except AssertionError as e:  # noqa: PERF203
            failures.append((t.__name__, e))
    for name, err in failures:
        print(f"FAIL {name}: {err}")
    print(f"{len(tests) - len(failures)}/{len(tests)} passed")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(_run())
