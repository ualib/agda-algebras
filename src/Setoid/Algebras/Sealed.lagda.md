---
layout: default
file: "src/Setoid/Algebras/Sealed.lagda.md"
title: "Setoid.Algebras.Sealed module"
date: "2026-12-20"
author: "the agda-algebras development team"
---

### Sealed views of algebras

This is the [Setoid.Algebras.Sealed][] module of the [Agda Universal Algebra Library][].

The *sealed view* of an algebra `𝑨` has the same domain as `𝑨` and interprets
each operation symbol as `𝑨` does, but through a definition that is `opaque`.
That is, an operation of the sealed view unfolds to the operation of `𝑨` only
inside the `opaque` block where `sealed-interp`{.AgdaFunction} is defined
(below), or inside an `opaque` block whose `unfolding` clause names it.  The
identity map is an isomorphism between the two, in each direction, so `𝑨` and
the sealed view of `𝑨` satisfy the same identities.  What the seal takes away is
evaluation, and nothing more.

The motivation is the cost of comparing terms at a concrete algebra.  When Agda
compares two spellings of one term (say, a product arising from one application
of a module, and the same product appearing in a lemma that another module
states), it reduces both sides to weak head normal form before it compares them.
At an algebra whose operations compute, the term that Agda's reduction machine
hands back can be far larger than either spelling.

The curried operations of the classical structures read each of their arguments
off one argument tuple, and at a structure whose operations compute (the
permutations of a finite set, a group given by its table, a product or wreath
product of such groups, the integers under multiplication, etc.) the time of such
a comparison grows exponentially with the number of factors of a nested product;
the place of each second factor, which holds the whole tuple, is where the growth
comes from.  At a structure whose operations are stuck on variables, nothing
grows.  At the sealed view, reduction stops at `sealed-interp`{.AgdaFunction}, and
the two sides are compared argument by argument, at a cost in proportion to their
size.  [ADR-002][] (its first section) records the measurements.

So a development that works at a concrete algebra computes in the algebra itself
(by `refl`, or by running a decision procedure) and applies lemmas in its sealed
view.  Identities pass between the two by `sealed-⊧`{.AgdaFunction} and
`unsealed-⊧`{.AgdaFunction}, and the value of a term by
`sealed-⟦⟧`{.AgdaFunction}.  The classical structures have sealed views of their
own, built from this one in the modules under `Classical/Sealed/`, which add
what each structure needs: [Classical.Sealed.Group][], for instance, moves
products and subgroups between a group and its sealed view, and
[Classical.Sealed.GroupTheory][] moves normality, normal subgroups and the rest
of the group theory built from the operations.  Moving the value of
an operation across, that is, proving that the operation applied in the algebra
equals the same operation applied in the sealed view, is itself a comparison at
the algebra, so the lemma that makes the move is given its elements explicitly.

A later module can open the seal.  Inside an `opaque` block with
`unfolding sealed-interp`, a sealed operation computes, and every comparison in
that block costs what it costs at `𝑨`.  Opening the seal is possible, but it is
not the library's rule: the rule is to compute in `𝑨` and move the result across.
An unfolding block suits a small fact about named elements that one proof needs,
and never a product of variables, which is the case the seal exists to handle.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Setoid.Algebras.Sealed where

-- Imports from Agda and the Agda Standard Library ----------------------------
open import Agda.Primitive                        using () renaming ( Set to Type )
open import Data.Product                          using ( _,_ )
open import Function                              using ( Func )
open import Level                                 using ( Level )
open import Relation.Binary                       using ( Setoid )
open import Relation.Binary.PropositionalEquality using () renaming ( refl to ≡refl )

open Func renaming ( to to _⟨$⟩_ ; cong to ≈cong )

-- Imports from the Agda Universal Algebra Library ----------------------------
open import Overture.Operations                using  ( Op )
open import Overture.Signatures                using  ( 𝓞 ; 𝓥 ; OperationSymbolsOf
                                                      ; ArityOf ; Signature )
open import Overture.Terms.Basic               using  ( Term ; ℊ ; node )
open import Setoid.Algebras.Basic              using  ( Algebra ; mkAlgebra ; _^_
                                                      ; 𝔻[_] ; 𝕌[_] )
open import Setoid.Homomorphisms.Isomorphisms  using  ( _≅_ ; ≅-mkAlgebra )
open import Setoid.Terms.Basic                 using  ( module Environment )
open import Setoid.Varieties.EquationalLogic   using  ( _⊧_≈_ )

open Algebra using ( Interp )

private variable α ρ χ : Level
```
-->

#### The sealed interpretation

`sealed-interp`{.AgdaFunction}` f` is `𝑨`'s interpretation of the symbol `f`,
behind `opaque`.  Its two companions are proved where it unfolds, and they are all
that the rest of the library knows of it:
`sealed-interp-cong`{.AgdaFunction} says that it respects pointwise equality of
argument tuples, as an interpretation must, and
`sealed-interp-≈`{.AgdaFunction} says that it agrees with `𝑨`'s interpretation.

```agda
module _ {𝑆 : Signature 𝓞 𝓥} (𝑨 : Algebra {𝑆 = 𝑆} α ρ) where
  open Setoid 𝔻[ 𝑨 ] using ( _≈_ ; refl ; sym ; trans )

  opaque
    -- 𝑨's interpretation of a symbol, behind a name that does not unfold.
    sealed-interp : (f : OperationSymbolsOf 𝑆) → Op (ArityOf 𝑆 f) 𝕌[ 𝑨 ]
    sealed-interp f = f ^ 𝑨

    -- The sealed interpretation respects pointwise equality of argument tuples.
    sealed-interp-cong : (f : OperationSymbolsOf 𝑆) {u v : ArityOf 𝑆 f → 𝕌[ 𝑨 ]}
      → (∀ i → u i ≈ v i) → sealed-interp f u ≈ sealed-interp f v
    sealed-interp-cong f u≈v = ≈cong (Interp 𝑨) (≡refl , u≈v)

    -- The sealed interpretation is 𝑨's interpretation.
    sealed-interp-≈ : (f : OperationSymbolsOf 𝑆) (a : ArityOf 𝑆 f → 𝕌[ 𝑨 ])
      → (f ^ 𝑨) a ≈ sealed-interp f a
    sealed-interp-≈ f a = refl
```

#### The sealed view

`Sealed`{.AgdaFunction}` 𝑨` is the algebra on `𝑨`'s domain whose interpretation is
the sealed one.  For every symbol `f` and tuple `a`, `(f ^ Sealed 𝑨) a` unfolds to
`sealed-interp f a` and no further.

```agda
  -- The sealed view of 𝑨: its domain, with the sealed interpretation.
  Sealed : Algebra {𝑆 = 𝑆} α ρ
  Sealed = mkAlgebra 𝔻[ 𝑨 ] sealed-interp sealed-interp-cong
```

#### The identity isomorphism

The identity map on `𝔻[ 𝑨 ]` is a homomorphism from `𝑨` to its sealed view and
from the sealed view back, by `sealed-interp-≈`{.AgdaFunction} and its symmetric
form, and the two composites are the identity on the nose.  So `𝑨` and `Sealed 𝑨`
are isomorphic, and `≅-mkAlgebra`{.AgdaFunction} of
[Setoid.Homomorphisms.Isomorphisms][] builds the isomorphism from the sealed
interpretation and its two companions.  A property that isomorphisms preserve
holds of `𝑨` exactly when it holds of `Sealed 𝑨`; the lemmas that carry a property
across are those of the next section, for identities, and those of the modules
under `Classical/Sealed/`.

```agda
  -- An algebra and its sealed view are isomorphic, by the identity both ways.
  Sealed-≅ : 𝑨 ≅ Sealed
  Sealed-≅ = ≅-mkAlgebra sealed-interp sealed-interp-cong sealed-interp-≈
```

#### Terms and identities

A term has the same value in `𝑨` and in its sealed view, in every environment, by
induction on the term: a variable is looked up in the same environment, and a node
is interpreted by `𝑨`'s interpretation on one side and the sealed one on the
other, which agree by `sealed-interp-≈`{.AgdaFunction}, at argument tuples that
agree by the induction hypothesis.  An identity therefore holds in `𝑨` if and only
if it holds in the sealed view, which is how the classical structures carry their
theories over to their sealed views.

The three lemmas are instances of general ones at the isomorphism
`Sealed-≅`{.AgdaFunction}: `sealed-⟦⟧`{.AgdaFunction} is
`comm-hom-term`{.AgdaFunction} of [Setoid.Terms.Operations][], and
`sealed-⊧`{.AgdaFunction} and `unsealed-⊧`{.AgdaFunction} are
`⊧-I-invar`{.AgdaFunction} of [Setoid.Varieties.Properties][].  They are proved
directly here, in a few lines each, so that this module, which every sealed
structure imports, imports neither of those two.

```agda
  open Environment 𝑨       using () renaming ( ⟦_⟧ to ⟦_⟧ᴬ )
  open Environment Sealed  using () renaming ( ⟦_⟧ to ⟦_⟧ˢ )

  -- A term has the same value in 𝑨 and in its sealed view.
  sealed-⟦⟧ : {X : Type χ} (t : Term {𝑆 = 𝑆} X) (η : X → 𝕌[ 𝑨 ])
    → ⟦ t ⟧ᴬ ⟨$⟩ η ≈ ⟦ t ⟧ˢ ⟨$⟩ η
  sealed-⟦⟧ (ℊ x) η = refl
  sealed-⟦⟧ (node f ts) η =
    trans  (≈cong (Interp 𝑨) (≡refl , λ i → sealed-⟦⟧ (ts i) η))
           (sealed-interp-≈ f (λ i → ⟦ ts i ⟧ˢ ⟨$⟩ η))

  -- An identity of 𝑨 holds in its sealed view.
  sealed-⊧ : {X : Type χ} (p q : Term {𝑆 = 𝑆} X) → 𝑨 ⊧ p ≈ q → Sealed ⊧ p ≈ q
  sealed-⊧ p q p≈q η = trans (sym (sealed-⟦⟧ p η)) (trans (p≈q η) (sealed-⟦⟧ q η))

  -- An identity of the sealed view holds in 𝑨.
  unsealed-⊧ : {X : Type χ} (p q : Term {𝑆 = 𝑆} X) → Sealed ⊧ p ≈ q → 𝑨 ⊧ p ≈ q
  unsealed-⊧ p q p≈q η = trans (sealed-⟦⟧ p η) (trans (p≈q η) (sym (sealed-⟦⟧ q η)))
```
