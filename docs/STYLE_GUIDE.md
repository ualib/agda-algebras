<!-- File: docs/STYLE_GUIDE.md -->

# agda-algebras Style Guide

This document specifies the conventions that agda-algebras follows.  It is opinionated: in places where reasonable people disagree, it takes a position and justifies it.  In places where the library's conventions are genuinely idiosyncratic (much of the notation), this document codifies the idiom rather than fighting it.

The document has two audiences.  The primary audience is contributors: people writing or reviewing agda-algebras code.  The secondary audience is consumers of the library's training corpus — machine-learning systems and mathematicians who will read large stretches of agda-algebras as a single body of work.  For the second audience, consistency is as important as correctness.

This is a living document.  When the library adopts a new convention, this file changes.  When the document describes a convention the library doesn't actually follow, *the code is the ground truth*, not this document — and the discrepancy is itself a bug, tracked under M4-1.

A note on forward references.  This document describes the 3.0 target.  Several paths referenced below (`src/Classical/`, `src/Cubical/`, `src/Legacy/Base/`) do not yet exist in the tree as of the writing of this document; they are created in Milestones 2 (M2), 3 (M3), and 2 (M2) respectively.  Rules that apply to those trees are effective when they land.

---

## Table of contents

+  [Guiding principles](#guiding-principles)
+  [File format](#file-format)
+  [Module structure and organization](#module-structure-and-organization)
+  [Imports](#imports)
+  [Naming](#naming)
+  [Notation and symbol table](#notation-and-symbol-table)
+  [Universe levels](#universe-levels)
+  [Record vs Σ](#record-vs)
+  [Proof style](#proof-style)
+  [Comments and documentation](#comments-and-documentation)
+  [Deprecation policy](#deprecation-policy)
+  [Checklists](#checklists)

---

## Guiding principles

Five principles shape the specific rules below.  When a situation isn't covered by an explicit rule, fall back to these.

1.  **One canonical form per concept**.  The library has a history of parallel implementations of the same concept under slightly different names and shapes.  This doubles the maintenance cost, fragments the training corpus, and forces contributors to choose between equally-valid forms for reasons that have nothing to do with the mathematics.  New code introduces a new name only for a new concept.  Synonyms are tracked and deprecated.

2.  **Stdlib-compatible when possible, idiomatic when meaningful**.  The Agda standard library has its own naming and notation conventions.  Where our conventions can match stdlib's without sacrificing clarity, they do — this makes bridges and interop cheap.  Where our conventions meaningfully differ (extensive use of unicode, e.g., boldface variables for *algebras* and other *sets with structure*), the difference carries semantic weight and we keep it.

3.  **Proof terms are training data**.  Every definition, every lemma, every proof term is part of a corpus that downstream consumers will read.  Write with that in mind: small focused lemmas over large opaque ones; explicit type signatures over inferred ones; named helpers over `where`-clause one-offs; rich prose comments paired with formal statements.

4.  **Cubical portability by construction**.  `Setoid/` is canonical for the current version (v3.x); `Cubical/` is the canonical long-term target (v4.0).  The Setoid-to-Cubical port should be mechanical, which means definitions in the canonical development should be stated in terms of the `Algebra` record's `Domain` equivalence; avoid Setoid-specific gadgets that have no Cubical analog.

5.  **Document the mathematics, not just the code**.  A public definition's prose comment explains *what it means mathematically* and *when a mathematician would reach for it*, with citations to the literature where appropriate.  A comment that only restates the type signature in English fails the "why would I use this?" test.

---

## File format

### Literate format

Every module under `src/` is written in Markdown-literate Agda and placed in a file that is named after the module, with the `.lagda.md` extension.  Both prose and Agda code live in the same file: the type checker reads the Agda inside fenced code blocks; Markdown renderers (GitHub's web UI, mkdocs, `agda --html`, etc.) render the prose and the code together as a document.  This consolidation was ratified in [ADR-004](./docs/adr/004-lagda-md-canonical.md) and landed in [M1-8](https://github.com/ualib/agda-algebras/issues/280); the historical dual-tree `src/X/Y/Z.agda` skeleton + `docs/lagda/X/Y/Z.lagda` content split is gone from the corpus.

Agda code blocks are delimited by triple-backtick fences with the `agda` info string:

`````
```agda
example : ℕ → ℕ
example x = x + 1
```
`````

Any block fenced as `agda` is fed to the type checker.  Illustrative or pseudo-code that should *not* type-check uses an indented four-space code block, or a fence with a different info string (`text`, `bash`, or none).

Inline references to Agda terms in prose use kramdown attribute spans, which recover the highlighting that the LaTeX-literate `\AgdaFunction{...}` macros used to provide; e.g.,

    ... applying `S`{.AgdaFunction} to ...

The five attribute classes carried over from the legacy corpus are `{.AgdaBound}`, `{.AgdaFunction}`, `{.AgdaRecord}`, `{.AgdaSymbol}`, and `{.AgdaArgument}`.  The canonical mapping lives in `admin/agda-algebras-macros.json` and is the input to bulk operations on the corpus (corpus extraction, future format migrations).

Whatever class a name carries must match what Agda thinks the name is: `make span-classes` (issue [#553](https://github.com/ualib/agda-algebras/issues/553)) diffs every span in the prose against the `agda --html` render, whose anchors carry Agda's own per-occurrence classification, and CI fails on a disagreement.  Legitimate markup the checker cannot resolve (a name whose prose referent is not the one the module's code has in scope) is recorded in `scripts/python/span_classes.allowlist`, never silently skipped.

Files under `docs/papers/` retain LaTeX-literate (`.lagda`) shape — they are co-built with external paper PDFs and are out of scope for the Markdown-literate rule.  No other `.lagda` files exist in the repository.


### Jekyll/MkDocs YAML frontmatter 

Every source code file in the repository includes Jekyll/MkDocs YAML frontmatter, including a `file:` field giving the file's repo-relative path.  For example,

```markdown
---
layout: default
title : "Setoid.Varieties.EquationalLogic module (The Agda Universal Algebra Library)"
date : "2021-09-24"
author: "agda-algebras development team"
---
```

The "file" filed is redundant with the file's location on disk, but having it inline makes the file self-identifying when shared as a snippet — and YAML frontmatter is open-by-design, so unknown fields are silently ignored by both pipelines.

One further field is read: a module that is slow to check carries `check-cost: heavy`, which keeps it out of every barrel (see [Barrels and slow modules](#barrels-and-slow-modules)).  Unlike the others, a misspelling of this one is not silently ignored; `make barrels` reports it.


### Pragma

Every Agda source file begins with the following pragma:

```agda
{-# OPTIONS --without-K --exact-split --safe #-}
```

The flags, in order, mean the following:

+  `--without-K` disables the reasoning principles incompatible with univalent type theory, most importantly Streicher's axiom K, so nothing in the library depends on uniqueness of identity proofs.  The library used `--cubical-compatible` for a time and returned to `--without-K`; [ADR-011](./adr/011-without-k.md) gives the reasons and what they mean for the Cubical port.
+  `--safe` prohibits `postulate`, `primitive`, unsafe `TERMINATING` pragmas, and other escape hatches; the library's theorems rest on a specific foundation; `--safe` ensures they're not silently dependent on ambient assumptions.
+  `--exact-split` requires every clause matches the type of the function being defined, preventing definitional-equality surprises that trip up proof automation and the training-corpus consumers.

The frozen `src/Legacy/Base/` tree carries the same pragma as the rest of `src/`, although new contributions do not land there (see [Milestone 2][ROADMAP]).  It could not have kept `--cubical-compatible`: its modules import `Setoid/` modules, and a `--cubical-compatible` module cannot import a `--without-K` one.

**Exception**.  The generated aggregators, `src/Everything.agda` and `src/EverythingLegacy.agda`, carry `{-# OPTIONS --without-K --safe #-}`.  They omit `--exact-split`, which constrains definitions, and an aggregator holds nothing but imports.  The Makefile writes them; do not edit them by hand.

### Module header

Immediately after the pragma (possibly separated by imports required by the module header's own arguments), the module is declared.  The module name must match the filename under the `src/` include root, with `/` replaced by `.`; e.g.,

+  `src/Base.lagda.md` → `module Base where`.
+  `src/Setoid/Algebras/Basic.lagda.md` → `module Setoid.Algebras.Basic where`.
+  `src/Classical/Structures/Semigroup.lagda.md` → `module Classical.Structures.Semigroup where`.

The generic `Setoid/` core does *not* fix the signature as a module parameter.  Instead `𝑆` is a public generalized `variable` — declared once in `Overture.Signatures` and imported by name — so a generic definition ranges over an arbitrary signature by mentioning `𝑆` in its type and letting Agda generalize it.  A core module header therefore takes no signature parameter:

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

open import Overture.Signatures using ( 𝓞 ; 𝓥 ; Signature ; 𝑆 )

module Setoid.Algebras.Basic where
```

A module that genuinely needs parameters still declares them in the header: a frozen `Legacy/` module keeps its `{𝑆 : Signature 𝓞 𝓥}`, and a `Classical/` module may fix a concrete signature.  This is the ADR-009 convention, detailed in the next subsection.  The only imports allowed *before* the module header are those required to state the header's own parameters (here, `Overture.Signatures`' `𝓞`, `𝓥`, `Signature`, and the generalized `𝑆`).  All other imports go after the header.

### Generalizing the signature `𝑆` (ADR-009)

The generic `Setoid/` core generalizes over its signature rather than fixing it as a module parameter.  Following [ADR-009](./adr/009-signature-genericity-generalized-variables.md), `𝑆` is declared once — public, co-located with `Signature` and the level variables it depends on — in `Overture.Signatures`:

```agda
variable 𝑆 : Signature 𝓞 𝓥
```

and re-exported through the `Overture` barrel.  A generic module imports it by name from the module that defines it (`open import Overture.Signatures using ( 𝓞 ; 𝓥 ; Signature ; 𝑆 )`), never re-declaring it, and writes definitions whose type signatures mention `𝑆`; Agda generalizes it, together with its levels `𝓞` and `𝓥`, as an implicit argument.  For the definitions that dominate the API, those taking an algebra or other structure whose type already carries `𝑆` (`Con 𝑨`, `Sub 𝑮`, `hom 𝑨 𝑩`), `𝑆` is inferred from that argument and never written.

Where a definition is signature-dependent but has no signature-carrying argument, pin `𝑆` explicitly rather than parametrizing the module: anchor it at the use site (`Algebra {𝑆 = 𝑆} α ρ`, `Term {𝑆 = 𝑆} X`, `ov {𝑆 = 𝑆} ℓ`), or, when several definitions in a block share it — or a sort names `𝓞 ⊔ 𝓥` — bind it once on an enclosing anonymous module (`module _ {𝑆 : Signature 𝓞 𝓥} … where`).  Because the generalized `𝑆` is inserted ahead of the level variables in a definition's telescope, a value that was passed by *position* before de-parametrization may need to move to a *named* implicit (`_≅_ {α = α}{ρᵃ = ρᵃ}{𝑆 = 𝑆}`) to keep binding the argument it intends.

The `Classical/` tree is the deliberate exception.  It builds specific theories over concrete signatures (`Sig-Group`, `Sig-Lattice`, …), so it *may* fix a signature — as a module parameter or a concrete value pinned at each use (`Algebra {𝑆 = Sig-Semigroup} …`) — whenever the whole module concerns one signature and saying so improves clarity.  A `Classical/` module that is genuinely generic over signatures follows the core convention instead.  Within any single barrel-and-submodule re-export chain the style is uniform, so `open import Sub public` never applies `{𝑆 = 𝑆}` to an un-parametrized module (or omits it from a parametrized one).

### Line length

Prefer lines of at most 100 characters.  This is a soft limit: breaking a long type signature to respect it is almost always worth the extra line, while breaking an equational-reasoning chain is usually not.

### Trailing whitespace and blank lines

+  Trailing whitespace is not allowed in Agda code, but is allowed in Markdown prose (to force a line break).
+  Files end in exactly one newline.
+  At most one consecutive blank line between top-level declarations.

(A `.editorconfig` file in the repo root would enforce these mechanically.  Until one exists, we try to catch violations in review.)

### Section headings

Write section headings as plain Markdown ATX headings; do not wrap the heading text in an HTML `<a id="…">…</a>` anchor.

+  Bad: `### <a id="examples-classical-cayley">Cayley tables for finite operations</a>`.
+  Good: `### Cayley tables for finite operations`.

The inline anchors were a Jekyll-era device for stable in-page links.  They clutter the unrendered source and are redundant under MkDocs, which slugifies heading text into anchors automatically.  Existing files still carry them; strip them opportunistically when you touch a file, but a dedicated sweep is out of scope for unrelated PRs.

---

## Module structure and organization

### One concept per module, where feasible

A module named `Congruences` is about congruences.  A module named `Products` is about products.  When a module grows to the point where it spans multiple mathematical concepts, split it along the conceptual line rather than an implementation-convenience line.

### Umbrella modules re-export

A module whose name has no final segment past the conceptual theme (e.g. `Base.Homomorphisms`, `Setoid.Algebras`) acts as a barrel of submodules, which it re-exports (using the `public` keyword); e.g.,

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Setoid.Algebras where

open import Setoid.Algebras.Basic                public
open import Setoid.Algebras.Finite               public
open import Setoid.Algebras.Finite.Irredundant   public
open import Setoid.Algebras.Products             public
open import Setoid.Algebras.Products.Finite      public
open import Setoid.Algebras.Reduct               public
```

Because the core is uniformly generalized over `𝑆` (see [ADR-009](./adr/009-signature-genericity-generalized-variables.md)), the barrel neither parametrizes its own header nor threads `{𝑆 = 𝑆}` into each re-export; `open import Sub public` is uniform across the chain.

A barrel organizes the library and documents a theme: a reader, an Emacs session, or a scratch file can `open import Setoid.Algebras` to get the whole theme at once.  A module of the library does not: it imports each name from the module that defines it (`open import Setoid.Algebras.Basic using ( Algebra )`), and imports no barrel, so that whoever imports it pays for what it uses and nothing more (see [Imports](#imports) below).  A barrel may import barrels, since that is organization.

A barrel leaves out any module that is slow to check; the next section says which modules those are, and how both rules are enforced.

### Barrels and slow modules

The build does not need barrels: `make check` type-checks the generated aggregators, `src/Everything.agda` and `src/EverythingLegacy.agda`, which import every module directly.  So whatever a barrel imports is paid for only by whoever imports the barrel (a reader loading the root module `agda-algebras.lagda.md` in Emacs, an agda-mcp load, a scratch file, a downstream library), and usually for an example that reader did not ask for.  The library therefore keeps slow modules out of barrels, and barrels out of the imports of its other modules.  The policy is as follows:

+  **A barrel** is a module whose code defines nothing.  Once its comments, pragmas, import statements, and `open` statements are set aside, what remains is module headers: its own, perhaps parameterized, and perhaps a `module _ {α : Level} where` around an import that needs a parameter.  Whether its imports are `public` does not matter; a barrel that only opens its submodules, as the root does, costs its importers the same.
+  **A heavy module** is one whose own check takes 3 seconds or more in `make PROFILE=modules profile` from an empty build (`make clean` first), under the Makefile's RTS options.  A module that imports a heavy module, directly or through others, is heavy too, and needs no marker of its own.
+  **The marker**.  A heavy module says so in its front matter, with the entry `check-cost: heavy`, and states its measured cost in its prose.  The `A₅` modules, `Examples.Classical.Groups.AlternatingGroup5` and its tables, are the examples; a generated module, as the tables are, carries the marker and the sentence in its generator's template.
+  **The rule for barrels**.  No barrel imports a heavy module.  A heavy module stays in the aggregators, so `make check` and CI check it exactly as before, and the barrel it would have belonged to keeps a prose link to it and says why it does not import it, as `Examples.Classical.Groups` does for `AlternatingGroup5`.
+  **The rule for every other module**.  A module that is not a barrel imports each name from the module that defines it, and imports no barrel, whether by `open import`, by `import`, or by `import … as`, and whether `public` or not.  What a module imports is paid for by every importer of the module, so an import of a barrel for a few names makes each of them check the barrel's whole family in an empty build: before the rule, the group record `Classical.Structures.Group.Basic` cost a fresh checkout 91 modules, and with precise imports it costs 28 ([M1-21][ROADMAP] has the measurements).  A barrel may import barrels, and the generated aggregators, which are not modules of the library, are exempt.  The barrels stay, for the library's organization and its documentation.  When a module reaches several modules of a family through one qualified name (`import Classical.Structures.Group as Polymorphic`), it keeps the name with a private module that re-exports what it uses of each, as `Examples.Classical.Groups.AlternatingGroup5` does.
+  **The gate**.  `make barrels` (CI's *Barrels and slow modules* job) reads the markers and never a clock, so it is deterministic.  It fails when a barrel reaches a marked module, naming the barrel, the import, and the chain between them; when a module that is not a barrel imports one, naming the module, the line, and the barrel; when a marked module is missing from the generated aggregators; and when it cannot read a module's front matter, header, or imports, since each of those could hide a barrel, a marker, or an import.  The frozen `Legacy/` tree is reported, not gated: its barrels, and its modules' imports of barrels, which the summary counts and `make barrels` with `--list` names.
+  **The evidence**.  A profile is what justifies adding a marker or removing one, and `python3 scripts/python/barrels.py --audit LOG …` compares profile logs with the markers, listing the modules at or over the line without a marker and the marked ones under it.  The figures are CPU seconds, but they depend on the core that ran the check.  On a processor with performance and efficiency cores, one module's check took 4.3 to 4.9 s on a performance core and 9.3 to 10.3 s on an efficiency core, and in unpinned profiles another module measured 2.4, 5.4, and 2.0 s in three runs of the same build.  So pin the profile to a performance core (`taskset -c 2 make PROFILE=modules profile` on Linux; two such runs agreed within 3 percent), and otherwise judge a module near the line by its least time over several runs, which is what the audit takes when it is given several logs.

The line is a judgment call, drawn on 2026-10-12 from a profile of the whole library under Agda 2.9.0.  Measured again on 2026-10-13, pinned to a performance core of a laptop with 6 performance and 8 efficiency cores (Intel i9-12900H), the two `A₅` modules were the only ones over it: 5.1 s for the tables and 3.3 s for `AlternatingGroup5`, against 1.7 s for the next slowest, `Examples.Demos.HSP`, and 47 s for the whole profile.  Together they are about 18 percent of that; if heavy modules ever grow past about a fifth of the build, revisit the alternative the policy set aside: a separate aggregator for them, checked by its own target and CI lane.

### Classical structures quintuple

In upcoming versions of agda-algebras (to land in [Milestone 3][ROADMAP]), each classical algebraic structure `X` will ship as a quintuple of modules under `src/Classical/`:

+  `Classical/Signatures/X.agda`: the signature (operation symbols + arities).
+  `Classical/Theories/X.agda`: the equational theory (the axioms as `Theory 𝑆ₓ`).
+  `Classical/Structures/X.agda`: the Σ-typed structure itself (polymorphic over levels).
+  `Classical/Bundles/X.agda`: the record-typed "bundle view" matching stdlib's `Algebra.Bundles.X`.
+  `Classical/Small/Structures/X.agda`: a level-fixed veneer at `ℓ₀` for the common case.

This pattern is to be ratified in ADR-002 (to land with [M3-1][ROADMAP]) and exemplified in `Classical/Structures/Semigroup.lagda.md` (M3-2) as the pattern-setting first structure.

### Module headers have comment blocks

Every non-trivial module should have a prose comment block near the top.  In a literate `.lagda.md` module that block is Markdown — the section heading and an introductory paragraph or two — and it *precedes* the opening code fence, rather than sitting in a `-- |` block inside it.  For example, `Setoid.Algebras.Basic` would open with prose like

> ### Basic definitions
>
> An `Algebra` over signature `𝑆` is a setoid (the domain) equipped with an interpretation of each operation symbol in `𝑆` as a function on the carrier that respects the setoid's equivalence relation.  This module is the canonical entry point for the Setoid tree; see `Setoid.Algebras.Products` for indexed products, `Setoid.Algebras.Congruences` for the congruence relations used to build quotients, and `Setoid.Homomorphisms.Basic` for homomorphisms between algebras.

and only then the opening fence:

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

open import Overture using ( 𝓞 ; 𝓥 ; Signature ; 𝑆 )

module Setoid.Algebras.Basic where
```

The content of these blocks matters — see [Comments and documentation](#comments-and-documentation) below.

---

## Imports

### Use tight `using` clauses

Bare `open import X` brings every name from `X` into scope, which is convenient but obscures provenance and collides with other imports unpredictably.  Always use `using (...)` to name what you're importing; e.g.,

```agda
-- Preferred.
open import Data.Product  using ( _,_ ; _×_ ; Σ-syntax )
open import Level         using ( Level ; _⊔_ ; suc )

-- Avoid.
open import Data.Product
open import Level
```

### Import each name from the module that defines it

A module that is not a barrel takes each name from the module that defines it, never from a barrel; e.g.,

```agda
-- Preferred.
open import Setoid.Algebras.Basic     using ( Algebra ; 𝔻[_] )
open import Setoid.Algebras.Products  using ( ⨅ )

-- Avoid: Setoid.Algebras is a barrel.
open import Setoid.Algebras           using ( Algebra ; 𝔻[_] ; ⨅ )
```

The barrels stay, for the library's organization and its documentation, and a barrel may import barrels; the reason for the rule, and the gate that keeps it, are in [Barrels and slow modules](#barrels-and-slow-modules).  To find the module that defines a name, ask Agda: in the output of `agda --html --html-highlight=all --html-dir=DIR src/Everything.agda`, every name, those in `using` clauses included, links to its definition.  A name of the standard library that a module of the library re-exports (`proj₁` and `proj₂`, which `Overture.Basic` re-exports) comes from the standard library, as the library's own modules take it (`open import Data.Product using ( proj₁ ; proj₂ )`).

### Group imports by origin

Imports are grouped into blocks with blank lines between.

1.  Agda primitives (`Agda.Primitive`).
2.  Standard library.
3.  Internal agda-algebras modules.

Within each block, alphabetize by module name; e.g.,

```agda
-- Imports from Agda primitives and the standard library.
open import Agda.Primitive   using () renaming ( Set to Type )
open import Data.Product     using ( _,_ ; _×_ ; Σ-syntax )
open import Level            using ( Level ; _⊔_ ; suc )
open import Relation.Binary  using ( IsEquivalence ) renaming ( Rel to BinaryRel )
open import Relation.Unary   using ( _∈_ ; Pred )

-- Imports from the agda-algebras library.
open import Overture.Operations        using ( Op )
open import Setoid.Relations.Discrete  using ( fkerPred )
```

### Prefer `renaming` for clarity, not obfuscation

`renaming` is appropriate when a stdlib name clashes with a local one, or when a stdlib name is awkward (`Set` → `Type` is our project-wide convention; `Rel` → `BinaryRel` disambiguates stdlib's `Relation.Binary.Rel` from our own `Base.Relations.Rel`, and is the preferred rename throughout the canonical tree).  Other `renaming` for cosmetic and stylistic preference is strongly discouraged.

---

## Naming

### The core decision: match stdlib's `IsX` / `x` idiom

Agda's standard library names predicates `IsSemigroup`, `IsMonoid`, `IsHomomorphism` and the corresponding Σ-or-record-typed structure `Semigroup`, `Monoid`, `Homomorphism`.  The `agda-algebras` Setoid tree has adopted this: `IsHom`, `IsMon`, `IsEpi` for the record/predicate forms, `hom`, `mon`, `epi` for the Σ-typed pairs.

**This is the canonical form going forward**.  It has three advantages.

1.  **Stdlib compatibility**.  Our bundle bridges to `Algebra.Bundles` interoperate naturally when our types share stdlib's idiom.
2.  **Disambiguation**.  `IsHom` (the property) is structurally a different kind of object from `hom` (the Σ of the function and the property), and the typographic difference makes that clear.
3.  **Established in canonical code**.  `Setoid/Homomorphisms/Basic.lagda.md`, `Examples/Demos/HSP.lagda.md`, and the `Setoid/Varieties/` tree already use this form.

**Deprecated synonyms** (existing in `Base/` and some early `Setoid/`-ish code):

+  `is-hom` / `is-homomorphism` / `is-mon` / `is-epi` — the hyphen-case predicate forms; these stay in `Legacy/Base/` unchanged; anywhere else they are renamed during the M4-1 sweep with deprecation warnings.
+  Record-form synonyms that capitalize the Σ-form (`Hom` as a record-typed alias for `hom`).  Pick one; the lowercase Σ-form wins.

**Other naming rules**.

+  **Types** start with uppercase: `Algebra`, `Congruence`, `Homomorphism`, `Subalgebra`.
+  **Terms (definitions at `Type α`-level)** start with lowercase: `hom`, `mon`, `epi`, `compatible-map`.
+  **Level variables** are lowercase Greek: `α`, `β`, `γ`, `δ`, `ℓ`, `ρ`, `ρᵃ`, `ρᵇ`.  The superscript convention (`ρᵃ` for "the second level of `𝑨`") is idiomatic (in `agda-algebras`) and preserved.
+  **Mathematical italic/bold variables**.  Bold italic capitals `𝑨`, `𝑩`, `𝑪` for algebras; italic capital `𝑆` for signatures; italic lowercase `𝑓`, `𝑔` for operation symbols; script `𝒽` for homomorphisms; italic lowercase `𝑎`, `𝑏` optionally for algebra elements (plain ASCII `a`, `b` is the more common practice and remains acceptable).  Plain-text `A`, `B` is used for carrier types and stdlib-aligned names.
+  **Predicates on a single thing** use `IsX` (record-typed) when the predicate carries useful structure, or `is-x` (function-typed, Legacy-only) when it's a plain proposition.
+  **The type of things satisfying `IsX`** is `x` (the Σ-pair of the subject and its `IsX` proof).
+  **Relations** use symbolic names where they exist conventionally (`_≅_`, `_≈_`, `_≤_`).  Text-named relations follow the stdlib convention of `_IsXOf_` (e.g., `_IsSubalgebraOf_`, `_IsHomImageOf_`).

### Avoid Hungarian-style suffixes

Don't decorate names to indicate implementation/type choices; avoid suffixes like `SigmaRecord`, `AsRecord`, `Record`, `Sigma` (e.g., `AlgebraAsRecord` or `AlgebraAsSigma`).  If two forms exist (e.g., record and Σ), then use a different organizing principle — separate modules, or a `Bundles/` suffix for the record form and bare naming for the canonical Σ form.

---

## Notation and symbol table

`agda-algebras` uses Unicode heavily.  The following table catalogues the canonical notation.  New code uses these symbols; old code is migrated during M4-1.

### Projections and pair operations

| Symbol | Meaning | Source | Status/Plan |
|---|---|---|---|
| `proj₁` | First projection of a Σ-type | stdlib `Data.Product` (re-exported by `Overture`) | **canonical** |
| `proj₂` | Second projection of a Σ-type | stdlib `Data.Product` (re-exported by `Overture`) | **canonical** |
| `OperationSymbolsOf` | A signature's operation symbols (`proj₁ 𝑆`) | `Overture.Signatures` | **canonical** for signature components |
| `ArityOf` | A signature's arity function (`proj₂ 𝑆`) | `Overture.Signatures` | **canonical** for signature components |
| `∣_∣` | First projection of a Σ-type | `Overture.Basic` | **deprecated** (v3.0); the live-tree sweep to `proj₁` and the `WARNING_ON_USAGE` land with #367, after which it is retained for `Legacy/` |
| `∥_∥` | Second projection of a Σ-type | `Overture.Basic` | **deprecated** (v3.0); the live-tree sweep to `proj₂` and the `WARNING_ON_USAGE` land with #367, after which it is retained for `Legacy/` |
| `_,_` | Σ-type constructor | stdlib `Data.Product` | **standard** |
| `Σ[_∈_]_` | Σ-type binder syntax | stdlib `Data.Product` | **standard** |

The mechanical sweep replacing `∣_∣` / `∥_∥` with the standard `proj₁` / `proj₂` across the live trees is M4-1 (#367).  The vertical-bars convention was an `agda-algebras` idiom carried over from earlier `TypeTopology`-style developments; the bars read *less* clearly for mathematicians who reserve them for absolute value and norm, and the stdlib names bridge more cleanly to `Data.Product`.  Signature components use the self-documenting `OperationSymbolsOf` / `ArityOf` (definitionally `proj₁` / `proj₂` of the signature); see [ADR-002][] §1.

**Scope note**.  Once #367 lands, the live trees (`Overture/`, `Setoid/`, `Classical/`, `Examples/Demos/ContraX`, `Examples/`) are on `proj₁` / `proj₂`, and the bracket definitions remain in `Overture.Basic` under a `WARNING_ON_USAGE` so `Legacy/` keeps compiling.  The `∣` glyph legitimately survives outside `Legacy/` in the `_∣≈_` / `_∥≈_` operators, the `∣_∣=∣_∣` / `∣_∣≈∣_∣` bijection operators (`Examples.FunctionTypeBijections`), the `∣A∣`-style Carrier-alias identifiers, and CSP math prose; and the self-contained `Examples/Demos/HSP` keeps its own bracket notation.


### Operations

| Symbol | Meaning | Source | Status/Plan |
|---|---|---|---|
| `Op` | `Op I A = (I → A) → A`, the type of `I`-ary operations on a carrier `A` — **arity first, carrier second** | `Overture.Operations` (re-exported by `Overture` and `Classical.Operations`) | **canonical** |

There is exactly one `Op` library-wide, declared in `Overture.Operations` with the arity-first argument order `Op I A`.  Arity first lets `Op (Fin 2)` partially apply as "the type of binary operations on any carrier," the convention the `Curry` / `Uncurry` / `pair` family in `Classical.Operations` is built on.  `Classical.Operations` re-exports it (the former arity-first duplicate there is now that re-export), and the carrier-first uses in `Legacy/` were migrated to arity-first in the same sweep (#354).

### Universe levels

| Symbol | Meaning |
|---|---|
| `𝓞` | Level of *operation-symbol* types in a signature |
| `𝓥` | Level of *arity* types in a signature |
| `α`, `β`, `γ`, `δ` | Generic level variables for algebra carriers |
| `ρ`, `ρᵃ`, `ρᵇ`, `ρᶜ` | Relation/equivalence levels (the "second level" of a setoid algebra) |
| `ℓ` | Generic level variable |

`𝓞` and `𝓥` are semantically charged; see the [Universe levels](#universe-levels) section below.

### Algebras and homomorphisms

| Symbol | Meaning |
|---|---|
| `𝑨`, `𝑩`, `𝑪` | Algebras (mathematical bold uppercase) |
| `𝑎`, `𝑏`, `𝑐` | Elements of an algebra's carrier |
| `𝑆` | A signature |
| `𝑓`, `𝑔` | Operation symbols, or (in `hom`-context) homomorphisms |
| `𝒽` | A homomorphism or family of homomorphisms |
| `𝒾𝒹` | Identity homomorphism |
| `𝓁𝒾𝒻𝓉`, `𝓁ℴ𝓌ℯ𝓇` | Universe-lifting homomorphism and its inverse |

Plain-text `A`, `B` denote carrier types; mathematical bold italic `𝑨`, `𝑩` denote models (e.g., algebraic or relational structures); italic `𝑆` denotes the signature.

### Equivalence, equality, isomorphism

| Symbol | Meaning |
|---|---|
| `_≡_` | Intensional propositional equality (stdlib) |
| `_≈_` | Setoid equivalence on the `Domain` of an algebra |
| `_≅_` | Isomorphism between algebras |
| `_≃_` | Reserved for Cubical equivalence (`Cubical/` tree only) |
| `_∙_` | Composition in the Setoid/Cubical contexts |

`_≃_` is held in reserve for the cubical tree so that `Setoid/` and `Cubical/` can later be unified without symbol collision.

### Orders and lattices

| Symbol | Meaning |
|---|---|
| `_≤_` | Subalgebra / partial order |
| `_≥_` | Superalgebra / reversed partial order |
| `⊥`, `⊤` | Lattice bottom and top |
| `_∧_`, `_∨_` | Lattice meet and join |

### Set-theoretic

| Symbol | Meaning |
|---|---|
| `_∈_` | Membership (stdlib `Relation.Unary`) |
| `_⊆_` | Subset (stdlib) |
| `Pred` | Unary predicate type (stdlib) |

### Products

| Symbol | Meaning |
|---|---|
| `⨅_` | Indexed product of algebras |
| `_×ᴬ_` | Binary product of algebras (pair carrier) |
| `_×_` | Binary Cartesian product of types |
| `_^_` | Natural-number-indexed power (rare; prefer `⨅`) |

### Interpretation

| Symbol | Meaning |
|---|---|
| `_^_` | interpretation of an operation symbol in an algebra or other structure (`𝑓 ^ 𝑨`) |
| `_̂_` | deprecated (v3.0) combining-caret alias of `_^_`; the live-tree sweep to `_^_` lands with #368, after which it is retained for `Legacy/` |
| `Domain` | underlying setoid of an algebra or other structure |
| `Interp` | `Func`-typed interpretation of operations |

### Term algebra

| Symbol | Meaning |
|---|---|
| `𝑻 X` | The term algebra over generators `X` |
| `Term X` | The type of `𝑆`-terms over generators `X` |

### When to introduce new notation

Do not introduce new notation for a concept that already has notation elsewhere in
the library.

If you're defining a new concept, consult the tables above and/or the
existing code base (e.g., the file
[`Setoid/Homomorphisms/Basic.lagda.md`](./src/Setoid/Homomorphisms/Basic.lagda.md))
for local conventions before picking a new symbol.

Prefer Unicode symbols already used in the Agda ecosystem (stdlib, `cubical`, `TypeTopology`) over inventing new ones.

When you *do* introduce new notation, add it in a table above in the same PR.

---

## Universe levels

### The `𝓞` / `𝓥` convention

`𝓞` and `𝓥` always denote the universe levels of *operation-symbol* types and *arity* types, respectively.  They are declared once, in `Overture.Signatures`:

```agda
variable 𝓞 𝓥 : Level
```

**Using `𝓞` or `𝓥` for anything else is a bug**.

Every signature-parametrized module imports these by name from `Overture`.  Never re-declare them as `variable` in a downstream module.

This convention is settled by [ADR-005](adr/005-universe-level-variable-scope.md): `𝓞` and `𝓥` remain public `variable`s in `Overture.Signatures`, co-located with the `Signature` type whose levels they name, and downstream modules import them by name.  Options 2 (`private` + re-declare downstream) and 3 (a dedicated `Overture.UniverseLevels` module) were weighed and rejected there.

### Other level variables

Level variables for algebra carriers and relations are declared `private` in each module that uses them:

```agda
private variable α β ρ : Level
```

This keeps them from leaking into the module's public interface.

### Minimal universe levels

When stating a type that involves levels, write the explicit level expression (e.g., `𝓞 ⊔ 𝓥 ⊔ α ⊔ ρ`) rather than letting Agda infer a `Level`.  The explicit form is more informative for readers and for training-corpus consumers, and it catches universe-polymorphism bugs early.

### Closure operators and the eight-level shape of `V`

The variety closure operator `Setoid.Varieties.Closure.V` is parameterized by *eight* universe levels:

```agda
module _ {α ρᵃ β ρᵇ γ ρᶜ δ ρᵈ : Level} where
 private a = α ⊔ ρᵃ ; b = β ⊔ ρᵇ ; c = γ ⊔ ρᶜ ; d = δ ⊔ ρᵈ
 V : ∀ ℓ ι → Pred(Algebra α ρᵃ) (a ⊔ ov ℓ) → Pred(Algebra δ ρᵈ) (d ⊔ ov(a ⊔ b ⊔ c ⊔ ℓ ⊔ ι))
 V ℓ ι 𝒦 = H{γ}{ρᶜ}{δ}{ρᵈ} (a ⊔ b ⊔ ℓ ⊔ ι) (S{β}{ρᵇ} (a ⊔ ℓ ⊔ ι) (P ℓ ι 𝒦))
```

The input class lives at `(α, ρᵃ)` and the output algebra at `(δ, ρᵈ)`; the intermediate pairs `(β, ρᵇ)` and `(γ, ρᶜ)` are the levels of the algebras threaded through the `H ∘ S ∘ P` composition.  They are determined by nothing in the input or output, so they remain free metavariables whenever `V` is applied without a goal that already pins them.  A bare `𝑨 ∈ V ℓ ι 𝒦` at a fixed algebra therefore fails with unsolved metas.  This full generality is needed by the HSP theorem and must stay.

For the common case in which the generated variety is considered at the same levels as the class that generates it, use the specialization `V′`, which collapses all four algebra positions to the input levels (`β = γ = δ = α` and `ρᵇ = ρᶜ = ρᵈ = ρᵃ`) — exactly the pinning `is-variety` performs.  Under that collapse the output level `d ⊔ ov(a ⊔ b ⊔ c ⊔ ℓ ⊔ ι)` reduces to `a ⊔ ov(a ⊔ ℓ ⊔ ι)`:

```agda
V′ : ∀ ℓ ι → Pred(Algebra α ρᵃ)(a ⊔ ov ℓ) → Pred(Algebra α ρᵃ) (a ⊔ ov(a ⊔ ℓ ⊔ ι))
V′ ℓ ι 𝒦 = V {α}{ρᵃ}{α}{ρᵃ}{α}{ρᵃ}{α}{ρᵃ} ℓ ι 𝒦
```

`V′` is a documented narrowing, not a synonym: `V` remains the canonical level-polymorphic operator, and `V′` is the fixed-level entry point that downstream examples and tests should prefer.  When a *membership* rather than a predicate is wanted, the explicit-class lemma `V-expa′ : ∀ ℓ ι (𝒦 : …) {𝑨} → 𝑨 ∈ 𝒦 → 𝑨 ∈ V ℓ ι 𝒦` supplies `𝑨 ∈ V ℓ ι 𝒦` from `𝑨 ∈ 𝒦` directly, sidestepping the higher-order unification that the `_⊆_`-stated `V-expa` forces on the caller.

---

## Record vs Σ

### The foundational decision

The core `Algebra` type is a **record**.  It has named projections (`Domain`, `Interp`) and is inhabited many times across the library; named projections make the code substantially more readable than anonymous Σ-components would.

**Classical algebraic structures** (`Semigroup`, `Monoid`, `Group`, `Ring`, `Lattice`, etc.), on the other hand, are **Σ-typed** at the core, with a **record-typed "bundle view"** in a parallel `Classical/Bundles/` module for stdlib interoperability; e.g.,

```agda
-- File: Classical/Structures/Semigroup.lagda.md
module Classical.Structures.Semigroup where
open import Classical.Signatures.Semigroup using ( 𝑆ₛ )
open import Setoid.Algebras.Basic using ( Algebra )
-- ...
Semigroup : (α ρ : Level) → Type _
Semigroup α ρ = Σ[ 𝑨 ∈ Algebra {𝑆 = 𝑆ₛ} α ρ ] 𝑨 ⊨ Eₛ

-- File: Classical/Bundles/Semigroup.lagda.md
record SemigroupBundle α ρ : Type _ where ...
```

The reasoning, ratified in ADR-002 (landing with M3-1) is as follows: the mathematical reading "a semigroup *is* an algebra equipped with a proof it satisfies the semigroup theory" is exactly what a Σ-type expresses.  The record-typed bundle view exists for stdlib bridge compatibility.

### When to use which, in new code

A **record** is appropriate when
+  the structure has multiple meaningful named projections (three or more, typically);
+  the structure will be inhabited many times, and readers will benefit from named-projection access;
+  stdlib interop requires a matching record shape.

A **Σ-type** is appropriate when
+  the structure has a natural "bundled-together" mathematical reading; e.g., "X is a Y equipped with a proof that Y satisfies Z;"
+  you expect to project primarily with `proj₁` / `proj₂`;
+  the code is producing a canonical Classical structure.

### Don't create parallel record/Σ variants of the same concept

If the library already has a record for `Foo`, don't add a Σ version of `Foo` as a convenience.  Either convert the existing record to Σ (with deprecation cycle) or leave it.  The `Base/Structures/Basic` vs `Base/Structures/Sigma` split is an example of **what not to do** (and M2-2 will clean it up).

---

## Proof style

### Prefer many small theorems

A theorem whose proof is more than roughly 20 lines should usually be restructured as two or three named lemmas.  This serves two goals: the proof becomes easier to review, and the named lemmas become individually-retrievable artifacts in the training corpus.

### Named helpers over `where` clauses

When a proof needs a non-trivial helper, prefer defining it as a named module-level (or `private`) lemma rather than burying it in a `where` clause; e.g.,

```agda
-- Preferred.
hom-compose-cong : ∀ {𝑓} → ...
hom-compose-cong = ...

my-theorem : ...
my-theorem = ... hom-compose-cong ...

-- Avoid for non-trivial helpers.
my-theorem : ...
my-theorem = ... helper ...
  where
    helper = ...  -- A ten-line auxiliary proof hidden here.
```

A one-line `where`-bound value is fine.  A ten-line `where`-bound proof is a missed opportunity to name something potentially useful.

### Explicit type signatures

Every top-level definition has an explicit type signature, even when Agda can infer it.  Signatures document intent; inferred signatures require readers to type-check the definition mentally to know what they're reading.

### Equational reasoning

Use stdlib's `≡-Reasoning` / `≈-Reasoning` modules for equational-reasoning proofs.  Prefer this style over manual `trans` / `sym` / `cong` chains, especially when the proof involves more than two steps; e.g.,

```agda
-- Preferred for multi-step equational reasoning.
open ≈-Reasoning (Domain 𝑩)

proof : f (g x) ≈ h x
proof = begin
  f (g x)   ≈⟨ f-respects (g-eq x) ⟩
  f (g' x)  ≈⟨ composite-eq x ⟩
  h x       ∎
```

### Avoid opaque tactics

`tactic` macros and reflection-based automation can make proofs shorter but obscure the proof term.  For training-corpus purposes, an explicit proof term is worth more than a shorter-but-opaque one.  Use tactics sparingly and only when the explicit form would be substantially longer *and* less informative.

`RingSolver` and similar domain-specific solvers are fine — they produce legible proof terms.  General-purpose tactics that produce `solve`-typed proof terms are not.

### Comparisons at a concrete structure

When Agda checks that a term has the type it is given, it compares two spellings of the same element, and at an arbitrary structure that costs nothing.  At a concrete structure whose operations compute (a group of permutations, a group given by its table, a product or wreath product of such groups, the integers under multiplication), two spellings of one product are compared by reducing both, and the time grows exponentially with the number of factors: 0.9 s at eight factors of the standard library's permutations, 4 s at six factors of A₅, and out of a 4 GB heap at eight.  Three rules keep it harmless, as follows:

+  **State lemmas for an arbitrary structure**.  A lemma about groups is stated and proved for an arbitrary group, `(𝒢 : Group α ρ)`, and applied at a concrete one with its elements given.
+  **Apply lemmas in the sealed view**.  A module that applies lemmas at a concrete group works in its sealed view `Sealedᵍᵖ 𝒢` (`Classical.Sealed.Group`; `Sealedʳᵍ` and `Sealedᶜʳᵍ` for rings), whose operations do not unfold, so that every such comparison is argument by argument (under 10 ms at every structure measured).  It computes (by `refl`, by a decision procedure) in `𝒢` itself, and it carries results between `𝒢` and the sealed view as follows:
    +  **Moving a product**.  To move a product between `𝒢` and its sealed view is to prove that the product taken in one equals the same product taken in the other.  That proof is itself a comparison at `𝒢`, so the next rule, "Otherwise, one spelling on both sides", applies to it: a product moves by `sealed-∙-cong-group`, one factor at a time, with the side of `𝒢` written in `Group-Op`'s own names and every element given (34 ms at eight factors of S₃ × V₄, versus 6 s with the names of two openings on the side of `𝒢`).
    +  **Implicit elements**.  The seal leaves the equality as it is, so an implicit element that Agda would read off an equation is given in the sealed view, as it is in `𝒢`.  The same goes for the element of an inclusion `A ⊆ B` whose `A` is a predicate of `𝒢`: at a concrete group a use gives it (`sealed-centralizer 𝒢 N {g}`), since Agda finds it by unification at `𝒢` (at S₃ × V₄ the centralizer took 10 and 11 ms with the element left to Agda, and under 10 ms with it given; `probes/README.md`, sitting S6).
    +  **Subgroups and other predicates**.  Subgroups move with `sealed-subgroup` and `unsealed-subgroup` (`Classical.Sealed.Group`).  Normality, normal subgroups in both forms, and the other predicates of `Classical/Structures/Group/` built from the operations move with the lemmas of `Classical.Sealed.GroupTheory`: `sealed-isNormal`, `sealed-normalSubgroup`, `sealed-isNormalSubgroup`, `sealed-isSimple` and the rest, each with its converse `unsealed-…`, and `sealed-conj-group` and `sealed-commutator-group` for the conjugate and the commutator.  These lemmas never open the seal, so the ones that apply a predicate to an element built from the operations (`sealed-isNormal`, for one) take the hypothesis that the predicate respects the equality, which a subgroup supplies.  What is built from the congruences of the group's algebra (the normal closure, the lattice of normal subgroups) has no such lemma, and for rings only the operations move.
    +  **Standard-library lemmas**.  A standard-library lemma is applied at the bundle view of the sealed view, `⟨ Sealedᵍᵖ 𝒢 ⟩ᵍᵖ`; the bundle view of `𝒢` itself costs what `Group-Op` costs.
    +  **Opening the seal**.  The seal can be opened, by an `opaque` block with `unfolding sealed-interp`, and inside that block a comparison costs what it costs at `𝒢`.  That suits a small fact about named elements, and it is not a way around this rule.
+  **Otherwise, one spelling on both sides**.  A module that does not seal writes a statement that meets a term or another module's lemma with the names the other side uses: `Group-Op`'s own names (`open Group-Op using () renaming ( _∙_ to mul )`, then `mul 𝒢`), or the module's own definitions on both sides.  Or it leaves the element to Agda (`_ , p`).  Names opened at an argument (`open Group-Op 𝒢`) are copies, which Agda keeps in a type and replaces by the original in a term, so a statement written with them never matches syntactically.

[ADR-002](adr/002-classical-layer-design.md) section 1 has the cause and the measurements, and `make probes` measures them again (`probes/README.md`).

---

## Comments and documentation

### Every public definition has a prose comment block

This is non-negotiable for public API.  A public definition — anything re-exported from a barrel module, anything documented in the user-facing literate-Agda files — is introduced by a prose comment block.  In a literate `.lagda.md` module that prose is Markdown preceding the code fence (not `-- |` comments inside it); e.g.,

`hom 𝑨 𝑩` is the type of homomorphisms from `𝑨` to `𝑩`.  A homomorphism is a setoid function on carriers that respects every operation of the signature: for every operation symbol `𝑓`, the map commutes with `𝑓 ^ 𝑨` and `𝑓 ^ 𝑩`.  See also `IsHom` for the predicate form, `∘-hom` for composition, and `Setoid.Homomorphisms.Isomorphisms` for the isomorphism variant.

```agda
hom : (𝑨 : Algebra α ρᵃ) (𝑩 : Algebra β ρᵇ) → Type _
hom 𝑨 𝑩 = Σ (Domain 𝑨 ⟶ Domain 𝑩) (IsHom 𝑨 𝑩)
```

The unit the rule attaches to is the **code fence**, not the individual definition: every fence is preceded by a real paragraph, and a fence may introduce a family of related definitions under one block.  One definition per fence is *not* required, and is deliberately not the repository-wide rule — see [ADR-010](adr/010-documentation-coverage-policy.md), which weighs it and rejects it, because that reading enforces layout rather than content and fragments pages that are meant to read as an exposition.  Where a block does cover several definitions it should mention each of them by name, so that a reader — and the corpus extractor of the training set — can tell which sentence belongs to which definition.

`make docstrings` enforces this, and holds the count of undocumented definitions and boilerplate-only module headers at a ceiling that only ever falls.

### What a good comment block contains

1.  **What the definition is**, stated in the language a mathematician would use; e.g., "a homomorphism from `𝑨` to `𝑩`"; **not** "a Σ-type whose first projection is ...".
2.  **When a reader would reach for it**.  The mathematical motivation; what problem the definition solves.
3.  **Cross-references**.  The closest mathematical neighbors; e.g., a related definition, the predicate form, the canonical theorem about it.  Don't list everything possibly related; list the two or three most useful jumps.
4.  **Citation** if the concept comes from a specific source; textbook and page, or paper and theorem number; this is especially valuable for the training corpus.

### What a good comment block is not

+  **Not a restatement of the type signature**.  "`Hom 𝑨 𝑩 : Type _` is a type parametrized by two algebras that returns a type" adds nothing.
+  **Not marketing copy**.  "An elegant formulation of the homomorphism concept using cutting-edge type theory" is noise.

### Module-level comment blocks

See [Module structure and organization](#module-structure-and-organization) above.  A module header gets a comment block describing what the module is about, what's in it, and its closest-neighbor modules.

### Literate-Agda files

Every module under `src/` is a literate-Agda file (`.lagda.md`); see [File format](#file-format) above.  The in-source-comment rules above apply to the Agda content inside fenced ```` ```agda ```` blocks; the surrounding Markdown prose can be more expansive and is the primary vehicle for tutorial-style documentation.  Tutorial-style chapters that historically lived under `docs/lagda/` are now ordinary modules under `src/` (typically under `Examples/Demos/` or `Overture/`).

### Prose belongs in Markdown

`.lagda.md` files give us first-class natural-language sections; use them.  Reserve in-code comments for syntax-adjacent annotations: argument-level type clarifications, termination justifications, naming choices a reader needs while reading that line.  Module-level framing, definition-level exposition, and motivating discussion all belong in the surrounding Markdown prose, not in `-- |` blocks inside code fences.  The corpus serves both human readers and downstream ML training; prose-as-Markdown serves both better than prose-as-line-comments.

### Wrapping prose

Either form is acceptable.  A paragraph may be a single source line, left to soft-wrap to the viewport, or hard-wrapped at a fixed column; most of the corpus wraps at roughly 80.  What is *not* acceptable is mixing the two inside one file: the choice is per file, so match what the file already does, and leave an unwrapped file unwrapped.

Neither form is mandated because the trade-off is real in both directions.  An unwrapped paragraph keeps a one-word edit to a one-line diff, and never collides with the long inline code spans common in this library (e.g., `Π[ t ∈ ((i : I) → J → 𝒜 i) ] eval-REL R t`).  A wrapped paragraph is legible in a narrow editor and reviewable in a side-by-side diff, which is why most of the library reads that way.

**Do not reflow a paragraph you are not otherwise changing**, in either direction.  Rewrapping turns an unrelated edit into a whole-paragraph diff and buries the substantive change.

Bullet items and numbered list items may wrap as well; indent the continuation lines to align with the item's text, so that the list structure survives in the source.  YAML front matter and link-reference blocks keep their own per-entry-per-line conventions.

#### Where a wrap does damage

Pages render through Python-Markdown under MkDocs (see [ADR-007](adr/007-mkdocs-rendering-pipeline.md)), which does not treat a single newline as a line break, so wrapping is safe in general.  Three breaks are not, and the first two fail silently in the source while being obvious on the page.  They are the following:

+  **Never break between an inline code span and its attribute list**.  `attr_list` requires them adjacent, so `` `Algebra` `` followed by a newline and then `{.AgdaRecord}` emits `<code>Algebra</code>` with the braces as literal text.  Since attribute spans are how every Agda name in the corpus is marked up, this is the costliest of the three.
+  **Never break inside a reference-style link's label at a point where the label has no space**.  Wrapping `[Setoid.Algebras.Products][]` mid-name yields the label `Setoid.Algebras. Products`, which matches no definition in `docs/_links.md` and renders literally.  Breaking at a space the label already contains is fine: `[Agda Universal Algebra Library][]` may be wrapped between any two of its words.
+  **Avoid breaking inside an inline code span**.  It does render, because the newline collapses to a space, but it leaves the span unfindable by `grep` and by the tooling that reads these spans, including the corpus extractor of [#275](https://github.com/ualib/agda-algebras/issues/275).

### Hard-wrapping is still wrong in GitHub bodies

The section above governs files in the repository.  Pull request descriptions, issue descriptions, and review comments are a different renderer: GitHub enables hard line breaks in those fields, so every newline in the source becomes a `<br>` and wrapped text displays ragged.  Write one line per paragraph and per bullet item there, and let GitHub do the wrapping.

### The `docs/` tree: notes versus papers

The `docs/` tree sorts its contents by kind, and the sort is by directory.  Markdown working notes, design notes, and session handoffs live in `docs/notes/` (lowercase); LaTeX papers and their build assets — `.tex` sources, conference and arXiv submissions, `.cls`/`.sty`/`.bib` files, and figure PDFs — live under `docs/papers/`, one subdirectory per paper.  Architecture Decision Records (ADRs) keep their own `docs/adr/` home, and style and quality audits live in `docs/audits/`.

Two rules keep this stable.  Never create two `docs/` directories whose names differ only in case: the `docs/notes/` versus `docs/Notes/` pair that motivated this section collides on case-insensitive filesystems, where a checkout folds the two into one directory and can silently clobber files.  And never file a paper under a "notes" name: if it has a `.tex` source and a document class it is a paper, and it belongs in `docs/papers/<paper-name>/` alongside the arXiv source and `TYPES2021/`.

---

## Deprecation policy

### The public API stability contract

Breaking changes to names or signatures in *publicly-exported* definitions go through at least one minor-version deprecation cycle.  "Publicly exported" means: re-exported from a barrel module, or documented in user-facing literate-Agda files.

Internal helpers (not re-exported from barrel modules, not documented publicly) can change without notice.

### The deprecation procedure

Deprecate a public definition as follows:

1.  **Add the new form**.  The new definition lives alongside the old one.
2.  **Mark the old form**.  Add a `{-# WARNING_ON_USAGE old-name "Use new-name instead." #-}` pragma.
3.  **Announce in CHANGELOG.md**.  Under `### Deprecated` for the in-progress `[Unreleased]` section.
4.  **Remove after at least one minor version**.  If the deprecation landed in 3.1, the removal can happen no earlier than 3.2.  This is a deliberate departure from Semantic Versioning, under which a removal waits for the next major version (decided 2026-12-01, after the release of 3.0.0).

### What counts as "breaking"

+  Renaming a public definition.
+  Changing the type of a public definition (including reordering its arguments).
+  Changing the semantics of a public definition (e.g., what elements satisfy a predicate).
+  Removing a public definition.

### What is "non-breaking"

+  Strengthening a type (if old callers still type-check against the new type).
+  Adding a new definition.
+  Internal refactorings that don't change the public type signature or semantics.

---

## Checklists

### Before opening a PR

+  [ ] `make check` passes locally under `nix develop`.
+  [ ] Every new public definition has a prose comment block.
+  [ ] Every new module has a module-header comment block.
+  [ ] A new module whose own check takes 3 s or more carries `check-cost: heavy`, states its cost, and is in no barrel (`make barrels` passes; see [Barrels and slow modules](#barrels-and-slow-modules)).
+  [ ] A module that is not a barrel imports each name from the module that defines it, and no barrel (`make barrels` passes; see [Import each name from the module that defines it](#import-each-name-from-the-module-that-defines-it)).
+  [ ] No new synonyms for concepts already named elsewhere.
+  [ ] New notation is added to the [Notation and symbol table](#notation-and-symbol-table) section of this document.
+  [ ] Commit messages are coherent and explain the "why," not just the "what."
+  [ ] If the PR touches `src/`, the target is `Setoid/` or `Classical/` or the shared `Overture/` — not `Legacy/Base/`.

### When reviewing a PR

+  [ ] Every public definition has a comment block that passes the "would a mathematician know why to reach for this?" test.
+  [ ] Names consistent with the surrounding code.
+  [ ] Imports are tight, grouped, and ordered alphabetically within a group.
+  [ ] The PR does not introduce notation that collides with existing notation.
+  [ ] Large proofs are broken into named helper lemmas.

### When auditing a module during the M4-1 sweep

+  [ ] Module has a header comment block.
+  [ ] Every public definition has a prose comment block.
+  [ ] Names match the canonical convention (`IsX` / `x`, not `is-x` / `x`).
+  [ ] Notation matches the canonical table.
+  [ ] Imports use `using (...)` clauses.
+  [ ] No commented-out code.
+  [ ] No synonym pairs in the module's exports.

---

## References

+  Project roadmap: [`docs/GITHUB_PROJECT.md`][ROADMAP].
+  Architecture Decision Records: [`docs/adr/`](adr/) (scaffolding in M1-6).
+  Contributing guide: [`../CONTRIBUTING.md`](../CONTRIBUTING.md).
+  Related Agda-ecosystem style references:
  +  [Agda standard library style guide](https://github.com/agda/agda-stdlib/blob/master/notes/style-guide.md).
  +  [Martin Escardó's TypeTopology](https://github.com/martinescardo/TypeTopology).
  +  [1Lab contribution guide](https://1lab.dev/1Lab.Contributing.html) — similar philosophy on prose-paired formal content.

---

*This document will evolve.  Specific decisions flagged as "tracked in M4-*" will be resolved as those issues close.  When you encounter an undocumented convention while working on the library, please open a PR or Issue to document it — style guides die when maintenance becomes someone-else's-problem.*
