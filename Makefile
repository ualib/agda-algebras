# =============================================================================
# agda-algebras — Makefile
# =============================================================================
#
# Run from repo root inside `nix develop` so `agda` and the pinned stdlib
# are on PATH.  If running outside the Nix shell, ensure your Agda and
# standard-library versions match the targets declared in flake.nix and
# agda-algebras.agda-lib.
#
# Primary targets:
#   make                     Regenerate the aggregators from the current tree.
#   make check               Type-check the library and the Legacy tree.
#   make test                Alias for `make check`.
#   make site                Build the MkDocs documentation site (in ./site/).
#   make serve               Preview the docs site locally (http://127.0.0.1:8000).
#   make profile             Type-check with Agda profiling enabled.
#   make probes              Check the conversion-cost probes of probes/ and print their times.
#   make clean               Remove .agdai artifacts and the generated aggregators.
#
# The two aggregators:
#   +  Everything.agda              the canonical library.
#   +  EverythingLegacy.agda        the frozen Legacy/ tree.
#
# Notes:
#   +  The aggregators are PHONY targets — always regenerated — so that
#      adding or removing a module is picked up without the user having
#      to remember.
#   +  We use `find` rather than `git ls-tree` so that untracked-but-present
#      files in the working tree are included.  This matters during active
#      development.
#   +  The sed pipeline strips ONLY the trailing `.agda` extension
#      (anchored with `$` and an escaped `\.`), avoiding a class of bugs
#      where a path segment happens to contain the substring `agda`.
# =============================================================================

.PHONY: default all check test clean site serve serve-full html agda-md site-full fonts fonts-check fonts-test offline-check offline-check-test contrast-audit font-audit offline-audit design-audit profile project-plan unused-imports unused-imports-test check-links check-links-test gen-links barrels barrels-test span-classes span-classes-test corpus-stats corpus-stats-check corpus-stats-test docstrings docstrings-test docstrings-list docstrings-unused docstrings-json groups-test certificates-test probes Everything.agda EverythingLegacy.agda

# -- Configuration -----------------------------------------------------------
SRCDIR    := src
AGDA      ?= agda
RTS_OPTS  := +RTS -M6G -A128M -RTS
AGDA_OPTS ?=
REPO      ?= ualib/agda-algebras

# The docstring-coverage ratchet (issue #268).  `make docstrings` fails only
# when the number of public definitions lacking a prose block exceeds this
# ceiling, so the backlog can only shrink while the per-subtree prose PRs land.
# Lower it whenever a PR clears definitions; never raise it.
DOCSTRING_MAX_GAPS ?= 7
# The other half of the bar ADR-010 states: modules whose header is only the
# boilerplate sentence.  Ratcheted the same way; never raise it.
DOCSTRING_MAX_WEAK_HEADERS ?= 0

# -- Targets -----------------------------------------------------------------

# Bare `make` refreshes both aggregators, so that adding or removing a module
# anywhere is picked up in one command.
default: Everything.agda EverythingLegacy.agda

# On the OPTIONS pragma the two aggregators emit: `--exact-split` is
# deliberately absent.  It constrains *definitions* (it requires a definition's
# clauses to hold as definitional equalities), and an aggregator contains
# nothing but imports, so the flag has nothing to check here.  It is neither
# infective nor coinfective, so omitting it does not weaken the modules being
# imported: each library module carries `--exact-split` in its own header and is
# checked under it.  Both aggregators therefore share one pragma.

# The canonical library aggregator.  Excludes Legacy/.  Feeds HTML rendering
# and is the natural entry point for downstream consumers.
Everything.agda:
	@echo "target: $@"
	@{ \
	  echo "{-# OPTIONS --without-K --safe #-}"; \
	  echo ""; \
	  echo "module Everything where"; \
	  echo ""; \
	  find $(SRCDIR) \
	      \( -name '*.lagda.md' -o -name '*.agda' \) \
	      ! -name 'Everything.agda' \
	      ! -name 'EverythingLegacy.agda' \
	      ! -path '$(SRCDIR)/Legacy/*' \
	    | sed -e 's|^$(SRCDIR)/||' \
	          -e 's|\.lagda\.md$$||' \
	          -e 's|\.agda$$||' \
	          -e 's|/|.|g' \
	          -e 's|^|import |' \
	    | LC_ALL=C sort; \
	} > $(SRCDIR)/Everything.agda
	@echo "  wrote $(SRCDIR)/Everything.agda ($$(grep -c '^import' $(SRCDIR)/Everything.agda) modules)"

# CI gate over the frozen Legacy/ tree.  Not part of the canonical library;
# not rendered to HTML.  Exists so that make check catches any breakage in
# Legacy/Base/* introduced by changes to its dependencies (most importantly,
# Setoid/* modules whose definitions Legacy.Base depends on transitively).
# See docs/adr/001-setoid-as-canonical.md and src/Legacy/Base/DEPRECATED.md.
EverythingLegacy.agda:
	@echo "target: $@"
	@{ \
	  echo "{-# OPTIONS --without-K --safe #-}"; \
	  echo ""; \
	  echo "-- This file exists to gate CI on the Legacy/ tree."; \
	  echo "-- It is NOT part of the canonical library and is NOT rendered to HTML."; \
	  echo "-- See docs/adr/001-setoid-as-canonical.md and src/Legacy/Base/DEPRECATED.md."; \
	  echo ""; \
	  echo "module EverythingLegacy where"; \
	  echo ""; \
	  find $(SRCDIR)/Legacy \
	      \( -name '*.lagda.md' -o -name '*.agda' \) \
	    | sed -e 's|^$(SRCDIR)/||' \
	          -e 's|\.lagda\.md$$||' \
	          -e 's|\.agda$$||' \
	          -e 's|/|.|g' \
	          -e 's|^|import |' \
	    | LC_ALL=C sort; \
	} > $(SRCDIR)/EverythingLegacy.agda
	@echo "  wrote $(SRCDIR)/EverythingLegacy.agda ($$(grep -c '^import' $(SRCDIR)/EverythingLegacy.agda) modules)"

check test: Everything.agda EverythingLegacy.agda
	@echo "target: $@"
	$(AGDA) $(RTS_OPTS) $(AGDA_OPTS) $(SRCDIR)/Everything.agda
	$(AGDA) $(RTS_OPTS) $(AGDA_OPTS) $(SRCDIR)/EverythingLegacy.agda

# Build the documentation site (ADR-007).  MkDocs reads the `.lagda.md`
# sources directly via scripts/python/mkdocs_gen_library.py.  Output goes to
# ./site (gitignored).  Run inside `nix develop` so mkdocs and the Material
# theme + plugins pinned in flake.nix are on PATH.
#
#   make site        Fast build: code blocks are plain monospace unless
#                    `make agda-md` has already produced highlighted output.
#   make agda-md     agda --html --html-highlight=code -> .agda-html/md
#                    (highlighted, hyperlinked code blocks for the site, #3a).
#   make html        Classic clickable HTML (agda-categories style) -> ./html,
#                    Everything.html as index; also published at /classic/ (#1).
#   make site-full   html + agda-md + site: the fully-featured published site
#                    (what CI builds and deploys).
MKDOCS    ?= mkdocs
AGDA_HTML := .agda-html

# The Nix shell sets SOURCE_DATE_EPOCH to 1980-01-01 (for reproducible
# derivations), and MkDocs stamps that date into every sitemap <lastmod>, so
# the variable is unset for the site build: the sitemap then carries the date
# the site was built.
site:
	@echo "target: $@"
	@test -d $(AGDA_HTML)/md || echo "  note: code blocks will be PLAIN — run 'make site-full' for agda --html highlighting + /classic/."
	env -u SOURCE_DATE_EPOCH $(MKDOCS) build --strict --clean

# Live-reloading local preview at http://127.0.0.1:8000 (Ctrl-C to stop).
# Plain code blocks unless the agda --html output already exists; use
# `make serve-full` for the fully-rendered preview (highlighting + /classic/).
serve:
	@echo "target: $@"
	@test -d $(AGDA_HTML)/md && test -d html || echo "  note: code blocks PLAIN and /classic/ absent — run 'make serve-full' for the full preview."
	$(MKDOCS) serve

# Full local preview: build the agda --html outputs first, then live-serve.
serve-full:
	@echo "target: $@"
	$(MAKE) html
	$(MAKE) agda-md
	$(MKDOCS) serve

# Classic agda --html site: full-page HTML with token highlighting + per-token
# hyperlinks, Everything.html as the index.  Standalone in ./html (gitignored);
# gen-files also publishes it at /classic/ and points the highlighted code's
# stdlib links there.  Type-checks (warm .agdai cache makes it quick).  The
# directory is cleared first, as agda-md clears its own, so that a module no
# longer in the library leaves no page behind (CI restores ./html from its
# cache).
html: Everything.agda EverythingLegacy.agda
	@echo "target: $@"
	rm -rf html
	$(AGDA) $(RTS_OPTS) $(AGDA_OPTS) --html --html-dir=html $(SRCDIR)/Everything.agda
	$(AGDA) $(RTS_OPTS) $(AGDA_OPTS) --html --html-dir=html $(SRCDIR)/EverythingLegacy.agda

# Highlighted Markdown for embedding in the MkDocs pages (#3a).
agda-md: Everything.agda EverythingLegacy.agda
	@echo "target: $@"
	rm -rf $(AGDA_HTML)/md
	$(AGDA) $(RTS_OPTS) $(AGDA_OPTS) --html --html-highlight=code --html-dir=$(AGDA_HTML)/md $(SRCDIR)/Everything.agda
	$(AGDA) $(RTS_OPTS) $(AGDA_OPTS) --html --html-highlight=code --html-dir=$(AGDA_HTML)/md $(SRCDIR)/EverythingLegacy.agda

# The fully-featured published site.  Recursive make keeps the steps ordered
# even under `make -j`.
site-full:
	@echo "target: $@"
	$(MAKE) html
	$(MAKE) agda-md
	$(MAKE) site

# -- The theme (#621) -----------------------------------------------------------
# The site's look is the Constellation theme (docs/site-guide.md, ADR-007
# Decision 8), and three of its properties cannot be read off the CSS: every
# font is self-hosted and covers Agda's notation, no page requests anything
# from another origin, and every text color clears WCAG AA in both schemes.
#
#   fonts               regenerate docs/assets/fonts/ from the pinned sources
#                       (needs the network once; the outputs are committed)
#   fonts-check         fail if a committed font, fonts.css or license differs
#                       from what the pins produce; writes nothing
#   fonts-test          the check's own tests (needs fontTools: nix develop)
#   offline-check       fail if a built page or stylesheet references another
#                       origin (the CI gate, run after the site is built)
#   offline-check-test  the checker's own test suite (pure Python)
#
# The three audits load the built site in a real browser (node 22 and a
# Chromium; set CHROME=/path/to/chrome if none is found), so they are local
# targets, run before a pull request that touches the theme.  They read
# ./site as it stands: build it first with `make site-full`.  AUDIT_PAGES
# restricts a run to pages whose path starts with one of its words, for
# example `make contrast-audit AUDIT_PAGES="index.html Setoid/Algebras"`.
#   contrast-audit      WCAG contrast of every text element, both schemes
#   font-audit          the face Chromium rasterized every character with
#   offline-audit       every request every page makes
#   design-audit        all three
SITE_DIR    ?= site
AUDIT_PAGES ?=
NODE        ?= node

fonts:
	@echo "target: $@"
	python3 scripts/python/theme/build_fonts.py

fonts-check:
	@echo "target: $@"
	python3 scripts/python/theme/build_fonts.py --check

fonts-test:
	@echo "target: $@"
	python3 scripts/python/theme/test_build_fonts.py

offline-check:
	@echo "target: $@"
	python3 scripts/python/theme/check_offline.py $(SITE_DIR)

offline-check-test:
	@echo "target: $@"
	python3 scripts/python/theme/test_check_offline.py

AUDIT_SCRIPT_contrast-audit := audit_contrast.mjs
AUDIT_SCRIPT_font-audit     := audit_fonts.mjs
AUDIT_SCRIPT_offline-audit  := audit_offline.mjs

contrast-audit font-audit offline-audit:
	@echo "target: $@"
	@command -v $(NODE) >/dev/null || { echo "  error: node 22 or later is required for $@"; exit 2; }
	@test -f $(SITE_DIR)/index.html || { echo "  error: $(SITE_DIR)/index.html missing; run 'make site-full' first."; exit 2; }
	$(NODE) scripts/js/$(AUDIT_SCRIPT_$@) $(SITE_DIR) $(AUDIT_PAGES)

design-audit: contrast-audit font-audit offline-audit

# Profile a whole-library type-check.  Agda accepts one profiling mode at a time,
# so override PROFILE to choose:
#   internal     phases (Coverage, Serialization, InterfaceInstantiateFull, ...)
#                — the one that says *what to fix*; the cost is rarely the typing
#   modules      per-module ranking — says *which module* to look at
#   definitions  per-definition attribution (its `Miscellaneous` line absorbs
#                everything not attributable to a definition, and is often the
#                largest)
# Measure from an empty build (`make clean`), or only stale modules are timed.
# (The pre-2.8 spelling `-v profile:7 -v profile.definitions:15` prints nothing.)
PROFILE ?= modules

profile: Everything.agda
	@echo "target: $@"
	$(AGDA) $(RTS_OPTS) --profile=$(PROFILE) $(SRCDIR)/Everything.agda

clean:
	@echo "target: $@"
	find . -name '*.agdai' -delete
	rm -f $(SRCDIR)/Everything.agda $(SRCDIR)/EverythingLegacy.agda
	rm -rf site html .agda-html .cache .fonts-cache

# Regenerate the issue listings in docs/GITHUB_PROJECT.md from current
# GitHub state.  Hand-edited prose outside the BEGIN/END GENERATED markers
# is preserved verbatim.  Requires the `gh` CLI authenticated against $(REPO).
project-plan:
	@echo "target: $@"
	python3 scripts/python/gh_project_render.py docs/GITHUB_PROJECT.md --repo $(REPO)

# Report import/open statements that bring in names the module never uses.
# Scans $(SRCDIR) (skipping the frozen Legacy tree); exits non-zero when
# anything is flagged, so it can gate CI.  Run `make unused-imports-test` to
# exercise the analyzer's own test suite.
unused-imports:
	@echo "target: $@"
	python3 scripts/python/unused_imports.py $(SRCDIR)

unused-imports-test:
	@echo "target: $@"
	python3 scripts/python/test_unused_imports.py

# Guard the site's reference-style cross-links (ADR-007), the recurring
# broken-link failure mode: undefined `[label][]` references render as literal
# text and slip past `mkdocs build --strict`.  Two pure-Python checks, no Agda or
# MkDocs needed, so CI runs them cheaply and they point at the offending source:
#   1. gen_links.py --check — docs/_links.md's generated module + ADR sections
#      are exactly what the src/ and docs/adr/ trees imply (no hand-drift);
#   2. check_links.py — every reference used in the rendered corpus resolves.
# Run `make gen-links` to regenerate _links.md after adding a module or an ADR.
check-links:
	@echo "target: $@"
	python3 scripts/python/gen_links.py --check
	python3 scripts/python/check_links.py

check-links-test:
	@echo "target: $@"
	python3 scripts/python/test_check_links.py

gen-links:
	@echo "target: $@"
	python3 scripts/python/gen_links.py

# Keep slow-to-check modules out of barrels (issue #603; STYLE_GUIDE § "Barrels
# and slow modules").  A barrel imports a family of modules for the reader's
# convenience.  The build does not need it, since the two aggregators import
# every module directly, so whatever a barrel imports is paid for by whoever
# imports the barrel: Emacs on the root module, an agda-mcp load, a downstream
# library.
# A module whose own check takes 3 s or more carries `check-cost: heavy` in its
# front matter, stays in the build, and is imported by no barrel.  The checker
# reads the markers and never a clock, so the gate is deterministic: it fails
# when a barrel reaches a marked module (naming the chain) or when a marked
# module is missing from the aggregators.  Pure Python; no Agda needed.
#   barrels        the CI gate
#   barrels-test   the checker's own test suite
# Whether the markers still match the costs is a separate, advisory question,
# answered from a profile of an empty build, pinned to a performance core on a
# processor that also has efficiency cores (where the same check takes twice as
# long, so an unpinned profile varies from run to run):
#   make clean && taskset -c 2 make PROFILE=modules profile > profile.log 2>&1
#   python3 scripts/python/barrels.py --audit profile.log
barrels: Everything.agda EverythingLegacy.agda
	@echo "target: $@"
	python3 scripts/python/barrels.py $(SRCDIR)

barrels-test:
	@echo "target: $@"
	python3 scripts/python/test_barrels.py

# The conversion-cost probes of probes/ (issue M1-24, ADR-002 section 1): each
# module of probes/Probes/ is checked from a removed interface, under the
# library's flags (its own pragma), a 4 GB heap and a 600 s timeout, with
# --profile=definitions, and the definitions the profile lists are printed with
# their times; a definition it does not list took under about 10 ms.  The
# target fails when a probe does not check.  It is not part of `make check`,
# and the modules under probes/agda-groups/, which need agda-groups, are not
# checked here (their headers say how).  For times that compare, pin it to one
# performance core and read the power state first (probes/README.md):
#   cat /sys/class/power_supply/AC*/online && taskset -c 2 make probes
PROBES := $(sort $(wildcard probes/Probes/*.agda))

probes:
	@echo "target: $@"
	@log=$$(mktemp); status=0; \
	for f in $(PROBES); do \
	  m=$$(basename $$f .agda); \
	  find _build -path "*/probes/Probes/$$m.agdai" -delete 2>/dev/null; \
	  echo "== Probes.$$m"; \
	  timeout 600 $(AGDA) +RTS -M4G -RTS -i probes --profile=definitions $$f > $$log 2>&1; \
	  rc=$$?; \
	  grep -E "^Probes\.$$m\." $$log | sed -E "s/^Probes\.$$m\.//"; \
	  if [ $$rc -eq 124 ]; then \
	    echo "   timed out after 600 s (the profile of a check that times out is lost)"; status=1; \
	  elif [ $$rc -ne 0 ]; then \
	    grep -v '^ *Checking' $$log | head -20; echo "   failed (exit $$rc)"; status=1; \
	  fi; \
	done; rm -f $$log; exit $$status

# Validate the kramdown attribute spans on inline Agda names in the prose
# (`` `Algebra`{.AgdaRecord} `` and kin) against Agda's own classification
# (issue #553).  Nothing else checks that the class is the right one: a wrong
# class only changes how the name is coloured, so it sails through every other
# gate.  The ground truth is the `agda --html --html-highlight=code` render
# (`make agda-md`): its anchors carry Agda's per-occurrence classification,
# resolved in the scope of the file, which is what a global name table cannot
# do.  The checker reads the spans from the sources and the aspects from the
# render, joins on (module, name), and fails on any disagreement; legitimate
# markup it cannot resolve is recorded in scripts/python/span_classes.allowlist
# (stale entries fail, so the list cannot rot).
#   span-classes        the CI gate; needs a render (run `make agda-md` first)
#   span-classes-test   the checker's own test suite (pure Python, no Agda)
span-classes:
	@echo "target: $@"
	@test -d $(AGDA_HTML)/md || { echo "  error: $(AGDA_HTML)/md missing; run 'make agda-md' first (the checker diffs against Agda's own render)."; exit 2; }
	python3 scripts/python/span_classes.py --html-dir $(AGDA_HTML)/md $(SRCDIR)

span-classes-test:
	@echo "target: $@"
	python3 scripts/python/test_span_classes.py

# The landing page's headline figures (issue #575).  docs/index.md advertises a
# module count, a line count, a machine-checked share, and the pinned toolchain;
# every one is a fact about this repository, so scripts/python/corpus_stats.py
# counts them (from src/ minus Legacy/, and from the toolchain pins) and writes
# them into the page's `ualib:stat` markers.  The MkDocs hook substitutes the
# same values at build time, but it rewrites only the *rendered* page: before
# this gate, nothing refreshed the committed values, which are the ones GitHub
# renders, and they sat at July's numbers for six weeks while the library grew
# 12.7%.  The check is therefore the point: a PR that moves a number cannot
# merge without refreshing the page.
#   corpus-stats        refresh docs/index.md from the tree
#   corpus-stats-check  fail (with a diff) if a committed value has drifted
#   corpus-stats-test   the tool's own test suite
corpus-stats:
	@echo "target: $@"
	python3 scripts/python/corpus_stats.py

corpus-stats-check:
	@echo "target: $@"
	python3 scripts/python/corpus_stats.py --check

corpus-stats-test:
	@echo "target: $@"
	python3 scripts/python/test_corpus_stats.py

# Audit the prose block attached to every public definition (STYLE_GUIDE
# § "Every public definition has a prose comment block", issue #268, ADR-010).
# A grep cannot do this: the corpus documents definitions in Markdown *outside*
# the ```agda fences, so the check has to parse literate structure and Agda's
# layout rule.  The report's last two columns are advisory rather than gated --
# `named` is the share of definitions their own prose mentions by name, `used`
# the share referenced anywhere in the live trees (which is where documentation
# effort pays off, not a dead-code measure: a terminal theorem is correctly
# unreferenced).
#   docstrings         the CI gate; holds both halves of the bar ADR-010 states,
#                      at DOCSTRING_MAX_GAPS and DOCSTRING_MAX_WEAK_HEADERS
#   docstrings-list    name every definition missing a prose block
#   docstrings-unused  name every definition nothing references
#   docstrings-json    harvest (qname, prose, used) records for the training
#                      corpus (issue #275)
#   docstrings-test    the analyzer's own test suite
docstrings:
	@echo "target: $@"
	python3 scripts/python/docstring_audit.py --modules --max-gaps $(DOCSTRING_MAX_GAPS) \
	  --max-weak-headers $(DOCSTRING_MAX_WEAK_HEADERS) $(SRCDIR)

docstrings-list:
	@echo "target: $@"
	python3 scripts/python/docstring_audit.py --list --exit-zero $(SRCDIR)

docstrings-unused:
	@echo "target: $@"
	python3 scripts/python/docstring_audit.py --unused --exit-zero $(SRCDIR)

docstrings-json:
	@echo "target: $@"
	python3 scripts/python/docstring_audit.py --json $(SRCDIR)

docstrings-test:
	@echo "target: $@"
	python3 scripts/python/test_docstring_audit.py

# Test the generator of the certified A5 tables (scripts/python/groups/): the
# group construction, an engine-side replay of the certificate, and a golden test
# that re-emits the committed
# src/Examples/Classical/Groups/AlternatingGroup5/Tables.lagda.md byte for byte.
# The Agda side needs no separate harness: the tables module is part of the
# library, so `make check` replays every claim in it.
groups-test:
	@echo "target: $@"
	python3 scripts/python/groups/test_a5_simple_cert.py

# Test the generator of the whole-lattice certificate benchmark
# (scripts/python/certificates/): the partition primitives, the congruence
# lattice against a brute-force oracle on small unary algebras, an engine-side
# replay of the certificate with rejection controls (two changed entries and six
# malformed certificates), a golden test that re-emits the committed
# src/Examples/Setoid/Certificates/Cyclic30.lagda.md byte for byte, and the
# decision route's rendering.  As with groups-test, `make check` replays every
# claim in the module.
certificates-test:
	@echo "target: $@"
	python3 scripts/python/certificates/test_unary_lattice_cert.py
