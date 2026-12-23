---
layout: default
file: "src/Classical/Sealed.lagda.md"
title: "Classical.Sealed module"
date: "2026-12-20"
author: "the agda-algebras development team"
---

### Sealed views of classical structures

This is the [Classical.Sealed][] module of the [Agda Universal Algebra Library][].

The `Classical/Sealed/` subtree houses the *sealed views* of the classical
structures.  Each per-structure file `Classical/Sealed/X.lagda.md` takes a
structure to the one on the same setoid whose operations are behind the seal of
[Setoid.Algebras.Sealed][], with the structure's equations carried across, and
proves that each sealed operation agrees with the original.  A sealed view
satisfies the same identities as the structure it seals; what it gives up is
evaluation through its operations, and what it gains is that Agda compares two
spellings of a term argument by argument: each side reduces to an application of
the sealed interpretation and no further.  The reason is the cost of those
comparisons at structures whose operations compute, which [ADR-002][ADR-002]
records with its measurements; the sealed views are the remedy it adopts.
Beside the view for groups, [Classical.Sealed.GroupTheory][] moves the rest of
the group theory of `Classical/Structures/Group/` that is built from the
operations (normality, normal subgroups, centralizers, simplicity and the rest)
between a group and its sealed view.

There are views for groups, rings and commutative rings, the structures at which
the cost was measured.  The lemmas that every view has, one for each operation,
carry a per-structure suffix (`-group`, `-ring`, `-cr`), as in
[Classical.Bundles][], so that this umbrella can export every view without
collision, and so do the other lemmas that say an element built from a group's
operations agrees with the same element built in the sealed view
(`sealed-∙-cong-group`{.AgdaFunction}, `sealed-conj-group`{.AgdaFunction},
`sealed-commutator-group`{.AgdaFunction}).  The lemmas that move a predicate or a
property (subgroups, normality, simplicity and the rest) belong to groups alone
and carry none.

```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Classical.Sealed where

open import Classical.Sealed.CommutativeRing public
open import Classical.Sealed.Group public
open import Classical.Sealed.GroupTheory public
open import Classical.Sealed.Ring public
```
