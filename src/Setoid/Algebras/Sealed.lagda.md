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
each operation symbol as `𝑨` does, but through a definition that is `opaque`, so
that outside this module an operation of the sealed view does not unfold to the
operation of `𝑨`.  The identity map is an isomorphism between the two, in each
direction, so the sealed view satisfies exactly the identities that `𝑨` satisfies.
What the seal takes away is evaluation, and only that.

The reason to want it is the cost of comparing terms at a concrete algebra.  When
Agda compares two spellings of one term (say, a product written in a statement
with names opened from one application of a module, and the same product in the
type of a lemma that another module states), it reduces both sides to weak head
normal form before it compares them.  At an algebra whose operations compute, the
term that Agda's reduction machine hands back can be far larger than either
spelling.  In the classical structures, whose curried operations read both of
their arguments off one argument tuple, the time of such a comparison grows
exponentially with the number of factors of a nested product, and the place of
each second factor, which holds the whole tuple, is where the growth comes from.
At the sealed view, reduction stops at `sealed-interp`{.AgdaFunction}, and the two
sides are compared argument by argument, at a cost in proportion to their size.
[ADR-002][] (its first section) records the measurements.

So a development that works at a concrete algebra computes in the algebra itself
(by `refl`, or by running a decision procedure) and applies lemmas in its sealed
view, moving what it needs across the isomorphism `Sealed-≅`{.AgdaFunction}.  The
classical structures have sealed views of their own, built from this one in the
modules under `Classical/Sealed/`: [Classical.Sealed.Group][] for groups, for
instance.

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
open import Overture.Signatures                using  ( OperationSymbolsOf ; ArityOf ; 𝓞 ; 𝓥
                                                      ; Signature )
open import Overture.Terms.Basic               using  ( Term ; ℊ ; node )
open import Setoid.Algebras.Basic              using  ( Algebra ; _^_ ; 𝔻[_] ; 𝕌[_] ; mkAlgebra )
open import Setoid.Homomorphisms.Basic         using  ( mkhom )
open import Setoid.Homomorphisms.Isomorphisms  using  ( _≅_ ; mkiso )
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

The identity map on `𝔻[ 𝑨 ]` is a homomorphism from `𝑨` to its sealed view and from
the sealed view back, by `sealed-interp-≈`{.AgdaFunction} and its symmetric form,
and the two composites are the identity on the nose.  So `𝑨` and
`Sealed 𝑨` are isomorphic, and every property that isomorphisms preserve passes
between them.

```agda
  private
    -- The identity map on 𝑨's domain.
    idᴰ : Func 𝔻[ 𝑨 ] 𝔻[ 𝑨 ]
    idᴰ = record { to = λ x → x ; cong = λ x≈y → x≈y }

  -- An algebra and its sealed view are isomorphic, by the identity both ways.
  Sealed-≅ : 𝑨 ≅ Sealed
  Sealed-≅ = mkiso  (mkhom 𝑨 Sealed idᴰ λ {f} {a} → sealed-interp-≈ f a)
                    (mkhom Sealed 𝑨 idᴰ λ {f} {a} → sym (sealed-interp-≈ f a))
                    (λ _ → refl) (λ _ → refl)
```

#### Terms and identities

A term has the same value in `𝑨` and in its sealed view, in every environment, by
induction on the term: a variable is looked up in the same environment, and a node
is interpreted by `𝑨`'s interpretation on one side and the sealed one on the
other, which agree by `sealed-interp-≈`{.AgdaFunction}, at argument tuples that
agree by the induction hypothesis.  An identity therefore holds in `𝑨` if and
only if it holds in the sealed view, which is how the classical structures carry
their theories over to their sealed views.

```agda
  open Environment 𝑨       using () renaming ( ⟦_⟧ to ⟦_⟧ᴬ )
  open Environment Sealed  using () renaming ( ⟦_⟧ to ⟦_⟧ˢ )

  -- A term has the same value in 𝑨 and in its sealed view.
  sealed-⟦⟧ : {X : Type χ} (t : Term {𝑆 = 𝑆} X) (η : X → 𝕌[ 𝑨 ])
    → ⟦ t ⟧ᴬ ⟨$⟩ η ≈ ⟦ t ⟧ˢ ⟨$⟩ η
  sealed-⟦⟧ (ℊ x)       η = refl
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
