<!-- File: README.md -->
# agda-algebras

[![CI](https://github.com/ualib/agda-algebras/actions/workflows/ci.yml/badge.svg?branch=master)](https://github.com/ualib/agda-algebras/actions/workflows/ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](./LICENSE)
[![Docs License: CC BY 4.0](https://img.shields.io/badge/Docs-CC_BY_4.0-lightgrey.svg)](./LICENSE-docs)
[![Agda 2.9.0](https://img.shields.io/badge/Agda-2.9.0-purple.svg)](https://github.com/agda/agda/releases/tag/v2.9.0)
[![stdlib 2.4.1](https://img.shields.io/badge/stdlib-2.4.1-orange.svg)](https://github.com/agda/agda-stdlib/releases/tag/v2.4.1)

A formalization of universal algebra in [Agda][], built on the [Agda standard library][].  The library defines algebras, homomorphisms, congruences, terms, varieties, and the equational logic that underlies them, with a fully constructive proof of [Birkhoff's HSP theorem](https://agda-algebras.universalalgebra.org/Setoid/Varieties/HSP/#proof-of-the-hsp-theorem) at the centre.  It is being developed both as a working substrate for research in universal algebra and as a high-quality training corpus of Agda proofs for machine learning on formal mathematics.

> **Status**.  Version 3.1.0 is the current release; it targets Agda 2.9.0 and standard-library 2.4.1.  Development continues on `master` toward further 3.x releases, in which a public name that changes is first deprecated, as the [deprecation policy](docs/STYLE_GUIDE.md#deprecation-policy) says.  See [`CHANGELOG.md`](CHANGELOG.md) for what each release holds and [`docs/GITHUB_PROJECT.md`](docs/GITHUB_PROJECT.md) for the milestone plan.
>
> **Nix recommended**.  `nix develop` gives the exact toolchain CI tests; nixpkgs does not package Agda 2.9.0 yet, so the flake builds it from the release's sources.  [`INSTALL.md`](INSTALL.md) also covers Agda's prebuilt binaries and `cabal`.

The **previous** version (called `UALib`, built against [TypeTopology](https://github.com/martinescardo/TypeTopology)) is no longer maintained but remains available:

+  Source: [https://gitlab.com/ualib/ualib.gitlab.io](https://gitlab.com/ualib/ualib.gitlab.io)
+  Docs: [https://ualib.gitlab.io](https://ualib.gitlab.io)

---

## Quickstart

From a clean checkout to a green build, assuming [Nix][] 2.28 or later with flakes enabled (see [`INSTALL.md`](INSTALL.md) for installation and flake-activation instructions):

```bash
git clone https://github.com/ualib/agda-algebras.git
cd agda-algebras
nix develop          # pins Agda 2.9.0 + standard-library 2.4.1
make check           # type-check the library and the frozen Legacy tree
make site            # (optional) build the documentation site under ./site
```

The first `nix develop` downloads and builds the pinned Agda and standard library (and the MkDocs toolchain); subsequent entries into the shell are essentially instantaneous.  Non-Nix installation paths (Agda's prebuilt binaries, `cabal` from source) are documented in [`INSTALL.md`](INSTALL.md).

`make check` covers everything under `src/`: the library and the frozen `Legacy/` tree, through the generated aggregators `Everything.agda` and `EverythingLegacy.agda`.  CI runs the same command.

---

## Documentation

+  Rendered documentation: [https://agda-algebras.universalalgebra.org](https://agda-algebras.universalalgebra.org) (the pre-3.0 site is archived at [ualib.org](https://ualib.org)).
+  Installation guide: [`INSTALL.md`](INSTALL.md).
+  Contributor's guide: [`CONTRIBUTING.md`](CONTRIBUTING.md).
+  Style guide: [`docs/STYLE_GUIDE.md`](docs/STYLE_GUIDE.md).
+  Roadmap and milestone plan: [`docs/GITHUB_PROJECT.md`](docs/GITHUB_PROJECT.md).
+  Changelog: [`CHANGELOG.md`](CHANGELOG.md).
+  Architecture decision records roadmap: [`docs/GITHUB_PROJECT.md`](docs/GITHUB_PROJECT.md) (ADR scaffolding tracked in M1-6).
+  Code of conduct: [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md).

---

## Library structure

The 3.0 reconstruction organizes the source tree around a canonical foundation with optional layers built on top of it.

+  **`src/Setoid/`** is the **canonical** development tree for 3.0.  Algebras are sets-with-equivalence (setoids) carrying a signature interpretation that respects the equivalence; homomorphisms preserve both the operations and the equivalence.  Definitions are stated in terms of the `Algebra.Domain` equivalence rather than propositional equality, which makes the eventual port to Cubical Agda largely mechanical.
+  **`src/Classical/`** builds specific algebraic theories (magmas, semigroups, monoids, groups, semilattices, lattices, rings) on the universal-algebra foundation.  Core structures are Σ-typed for mathematical elegance, with parallel record-typed *bundle views* in `Classical/Bundles/` for stdlib interop.  See [ADR-002](docs/adr/002-classical-layer-design.md) for the design.  Lattice theory beyond the lattice foundation (free lattices, distributive and modular lattices, duals, products, ordinal sums) is the library [ualib/agda-lattices](https://github.com/ualib/agda-lattices), which builds on this one.
+  **`src/Cubical/`** *(planned, v4.0, tracked in M5)* is the long-term canonical target: cubical-Agda counterparts of the `Setoid/` and `Classical/` developments, using the structure identity principle in place of setoid equivalence.
+  **`src/Legacy/Base/`** holds the frozen pre-reconstruction development, which still type-checks; new contributions do not land there, and [`src/Legacy/Base/DEPRECATED.md`](src/Legacy/Base/DEPRECATED.md) says where each of its definitions now lives.
+  **`src/Overture/`** holds the small set of definitions shared across `Setoid/`, `Classical/`, and (eventually) `Cubical/`.
+  **`src/Examples/Demos/`** holds self-contained pedagogical presentations of marquee results.  [`src/Examples/Demos/HSP`](src/Examples/Demos/HSP.lagda.md) is a single-file rendition of Birkhoff's variety theorem suitable for teaching; the canonical proof lives in [`src/Setoid/Varieties/HSP`](src/Setoid/Varieties/HSP.lagda.md), designated canonical under M2-4 (#259).

The contributor's guide gives more detail on which tree a new piece of work belongs in; when in doubt, please open an issue with the `design-discussion` label.

---

## Installation

The recommended development environment is [Nix][] (Option 1 in [`INSTALL.md`](INSTALL.md)):

```bash
nix develop
```

inside a clone of the repository.  This pins Agda 2.9.0 and standard-library 2.4.1, writes a project-local Agda library configuration under `.agda/`, and bypasses any Agda or standard-library versions registered elsewhere on the host machine.

A library that depends on agda-algebras can take this repository as a flake input and load its interface files instead of checking its modules: the flake exports the library with an interface file for every module as `packages.<system>.agda-algebras`, which CI pushes to the formalverification cache, and the downstream's libraries file names `${agda-algebras.packages.${system}.agda-algebras}/agda-algebras.agda-lib` beside the standard library, or its Agda is `agda.withPackages [ standard-library agda-algebras ]` from the package set `legacyPackages.<system>.agdaPackages`.  The cache holds the package for a commit CI built, such as the release `v3.1.0` (`github:ualib/agda-algebras/v3.1.0`), so pin the release or such a commit and let the downstream's nixpkgs follow agda-algebras' own; see [Using the library from another flake](INSTALL.md#using-the-library-from-another-flake) in `INSTALL.md`.

[`INSTALL.md`](INSTALL.md) also has two paths without Nix, Agda's prebuilt binary and a `cabal` build from source, each with standard-library 2.4.1; CI tests only the toolchain the flake pins.

### Requirements

+  [Nix][] 2.28 or later, with flakes enabled (recommended)
+  [Agda](https://agda.readthedocs.io) [2.9.0](https://github.com/agda/agda/releases/tag/v2.9.0), which the flake builds from the release's sources until nixpkgs packages it
+  [standard-library](https://github.com/agda/agda-stdlib) [2.4.1](https://github.com/agda/agda-stdlib/releases/tag/v2.4.1), the release made for Agda 2.9.0
+  GNU Make

Older versions of either component are **not** supported on the `master` branch.  To work against the v2.0.1 archival release (which targets Agda 2.6.2 / stdlib 1.7), check out the [`v.2.0.1` tag](https://github.com/ualib/agda-algebras/releases/tag/v.2.0.1).

---

## Contributing

Contributions are welcome — bug reports, design discussions, pull requests, and documentation improvements alike.  Before contributing code, please read

+  [`CONTRIBUTING.md`](CONTRIBUTING.md) — development workflow, branching, and review expectations;
+  [`docs/STYLE_GUIDE.md`](docs/STYLE_GUIDE.md) — file format, naming, notation, proof style, and the *library-as-training-corpus* considerations that shape how we write proofs;
+  [`docs/GITHUB_PROJECT.md`](docs/GITHUB_PROJECT.md) — the 3.0 milestone roadmap (check whether your contribution fits an existing track before opening a fresh issue);
+  [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) — community standards.

For questions about mathematical content or larger design changes, please open a GitHub issue with the `design-discussion` label before writing code.

---

## Licensing

agda-algebras is licensed to match the several natures of the project.

+  **Source code** (under `src/`) is licensed under the [Apache License 2.0](./LICENSE), a permissive industry-standard software license compatible with essentially all other open-source licenses and with commercial use.
+  **Documentation, papers, and tutorials** (under `docs/`) are licensed under the [Creative Commons Attribution 4.0 International License](./LICENSE-docs), the standard license for academic-style written material; it permits sharing and adaptation with attribution.
+  **Machine-extracted representations** of the library — type signatures, proof terms as Agda renders them, names, dependency metadata, structural encodings, statistics, and corpora built from these — carry an [additional permission](./LICENSE-data): they may be used under Apache-2.0 or under [CC0-1.0](https://creativecommons.org/publicdomain/zero/1.0/), at the recipient's option.  This is a grant, not a restriction; it exists so that using this library as machine-learning training or retrieval data does not require per-row attribution bookkeeping.  Citation is requested rather than required in that case — see [Citing](#citing).

If you are redistributing or building on agda-algebras, please respect these licenses for their respective parts of the repository.

---

## Citing

[![DOI](https://zenodo.org/badge/360493064.svg)](https://doi.org/10.5281/zenodo.5730533)

Zenodo archives every release of agda-algebras under the concept DOI [10.5281/zenodo.5730533](https://doi.org/10.5281/zenodo.5730533), which resolves to the latest release, and gives each release a version DOI of its own; a paper that used one release should cite that release's version DOI, which its Zenodo record lists.  [`CITATION.cff`](CITATION.cff) holds the citation metadata, which GitHub's "Cite this repository" box offers in APA and BibTeX form.

For v3.1.0, whose version DOI is [10.5281/zenodo.25576196](https://doi.org/10.5281/zenodo.25576196):

```bibtex
@software{agda-algebras_v3.1.0,
  author    = {De{M}eo, William and Carette, Jacques},
  title     = {agda-algebras: the {A}gda {U}niversal {A}lgebra {L}ibrary},
  version   = {3.1.0},
  year      = 2026,
  doi       = {10.5281/zenodo.25576196},
  url       = {https://github.com/ualib/agda-algebras},
}
```

For v3.0.0, whose version DOI is [10.5281/zenodo.24706697](https://doi.org/10.5281/zenodo.24706697):

```bibtex
@software{agda-algebras_v3.0.0,
  author    = {De{M}eo, William and Carette, Jacques},
  title     = {agda-algebras: the {A}gda {U}niversal {A}lgebra {L}ibrary},
  version   = {3.0.0},
  year      = 2026,
  doi       = {10.5281/zenodo.24706697},
  url       = {https://github.com/ualib/agda-algebras},
}
```

The archival reference for v2.0.1, the version described in the TYPES 2021 submission, is its Zenodo deposit:

```bibtex
@misc{ualib_v2.0.1,
  author       = {De{M}eo, William and Carette, Jacques},
  title        = {{T}he {A}gda {U}niversal {A}lgebra {L}ibrary (agda-algebras)},
  year         = 2021,
  note         = {{D}ocumentation available at https://ualib.org},
  version      = {2.0.1},
  doi          = {10.5281/zenodo.5765793},
  howpublished = {{G}it{H}ub.com},
  note         = {{V}er.~2.0.1; source code: \href{https://zenodo.org/record/5765793/files/ualib/agda-algebras-v.2.0.1.zip?download=1}{agda-algebras-v.2.0.1.zip}, {G}it{H}ub repo: \href{https://github.com/ualib/agda-algebras}{github.com/ualib/agda-algebras}},
}
```

For work done against `master` between releases, cite the latest release and give the commit hash.

To cite the [formalization of Birkhoff's HSP theorem](https://agda-algebras.universalalgebra.org/Setoid/Varieties/HSP/#proof-of-the-hsp-theorem):

```bibtex
@article{DeMeo:2021,
  author        = {De{M}eo, William and Carette, Jacques},
  title         = {A {M}achine-checked {P}roof of {B}irkhoff's {V}ariety {T}heorem
                   in {M}artin-{L}\"of {T}ype {T}heory},
  journal       = {CoRR},
  volume        = {abs/2101.10166},
  year          = {2021},
  eprint        = {2101.10166},
  archivePrefix = {arXiv},
  primaryClass  = {cs.LO},
  url           = {https://arxiv.org/abs/2101.10166},
  note          = {Source code: \href{https://github.com/ualib/agda-algebras/blob/master/src/Examples/Demos/HSP.lagda.md}{https://github.com/ualib/agda-algebras/blob/master/src/Examples/Demos/HSP.lagda.md}}
}
```

The current canonical setoid-based formalization of Birkhoff's theorem is in the [Setoid.Varieties.HSP][] module, with the proof anchor in the rendered site at [https://agda-algebras.universalalgebra.org/Setoid/Varieties/HSP/#proof-of-the-hsp-theorem](https://agda-algebras.universalalgebra.org/Setoid/Varieties/HSP/#proof-of-the-hsp-theorem).

---

## Credits

The `agda-algebras` library is developed and maintained by the *agda-algebras development team*:

+  [Jacques Carette][]
+  [William DeMeo][]

### Acknowledgements

We thank [Andreas Abel][], [Jeremy Avigad][], [Andrej Bauer][], [Clifford Bergman][], [Venanzio Capretta][], [Martín Escardó][], [Ralph Freese][], [Hyeyoung Shin][], and [Siva Somayyajula][] for helpful discussions, corrections, advice, inspiration, and encouragement.  Most of the mathematical results formalized in agda-algebras are well known; the novelty is in the formalization itself, which is mainly due to the contributors and acknowledgees listed above.

### References

The following Agda documentation and tutorials informed the development of agda-algebras:

+  Escardó, [Introduction to Univalent Foundations of Mathematics with Agda][]
+  Wadler, [Programming Languages Foundations in Agda][]
+  Bove and Dybjer, [Dependent Types at Work][]
+  Gunther, Gadea, Pagano, [Formalization of Universal Algebra in Agda][]
+  Norell and Chapman, [Dependently Typed Programming in Agda][]

The official [Agda Wiki][], [Agda User's Manual][], [Agda Language Reference][], and the open-source [Agda Standard Library][] source code are also indispensable.

---

<!-- Link definitions — kept at the bottom for readability above. -->

[Agda]: https://wiki.portal.chalmers.se/agda/pmwiki.php
[Agda Language Reference]: https://agda.readthedocs.io/en/latest/language/
[Agda standard library]: https://github.com/agda/agda-stdlib
[Agda Standard Library]: https://github.com/agda/agda-stdlib
[Agda User's Manual]: https://agda.readthedocs.io/en/latest/
[Agda Wiki]: https://wiki.portal.chalmers.se/agda/pmwiki.php
[Andreas Abel]: http://www.cse.chalmers.se/~abela/
[Andrej Bauer]: http://www.andrej.com/
[Clifford Bergman]: https://orion.math.iastate.edu/cbergman/
[Dependent Types at Work]: https://www.cse.chalmers.se/~peterd/papers/DependentTypesAtWork.pdf
[Dependently Typed Programming in Agda]: https://link.springer.com/chapter/10.1007/978-3-642-04652-0_5
[Formalization of Universal Algebra in Agda]: https://www.sciencedirect.com/science/article/pii/S1571066118300768
[Hyeyoung Shin]: https://hyeyoungshin.github.io/
[Introduction to Univalent Foundations of Mathematics with Agda]: https://www.cs.bham.ac.uk/~mhe/HoTT-UF-in-Agda-Lecture-Notes/
[Jacques Carette]: https://www.cas.mcmaster.ca/~carette/
[Jeremy Avigad]: https://www.andrew.cmu.edu/user/avigad/
[Martín Escardó]: https://www.cs.bham.ac.uk/~mhe/
[Nix]: https://nixos.org/download.html
[Programming Languages Foundations in Agda]: https://plfa.github.io/
[Ralph Freese]: https://math.hawaii.edu/~ralph/
[Setoid.Varieties.HSP]: src/Setoid/Varieties/HSP.lagda.md
[Siva Somayyajula]: https://cs.stanford.edu/~siva/
[Venanzio Capretta]: https://www.cs.nott.ac.uk/~pszvc/
[William DeMeo]: https://williamdemeo.github.io/
