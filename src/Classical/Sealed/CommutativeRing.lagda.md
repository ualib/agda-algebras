---
layout: default
file: "src/Classical/Sealed/CommutativeRing.lagda.md"
title: "Classical.Sealed.CommutativeRing module"
date: "2026-12-20"
author: "the agda-algebras development team"
---

### The sealed view of a commutative ring

This is the [Classical.Sealed.CommutativeRing][] module of the [Agda Universal Algebra Library][].

The sealed view `Sealedᶜʳᵍ`{.AgdaFunction}` 𝒞` of a commutative ring `𝒞` is the
commutative ring on the same setoid whose five operations are `𝒞`'s behind the seal
of [Setoid.Algebras.Sealed][], with `𝒞`'s twelve equations carried across by
`sealed-⊧`{.AgdaFunction}; it is the commutative counterpart of
[Classical.Sealed.Ring][], and the reason for it is the same.  At a ring whose
operations compute, the multiplication of the integers for instance, two
spellings of a long product are compared by reducing both, at a cost that grows
exponentially with the number of factors; in the sealed view they are compared
argument by argument.  A development computes in `𝒞` and applies lemmas in its
sealed view, and the lemmas below say that each operation of the sealed view
agrees with `𝒞`'s.  They are stated with the names of `CommutativeRing-Op`
itself, opened without arguments, for the reason the group module gives.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Classical.Sealed.CommutativeRing where

-- Imports from Agda and the Agda Standard Library ----------------------------
open import Data.Product     using ( _,_ ; proj₁ ; proj₂ )
open import Level            using ( Level )
open import Relation.Binary  using ( Setoid )

-- Imports from the Agda Universal Algebra Library ----------------------------
open import Classical.Operations        using  ( pair )
open import Classical.Signatures.Ring   using  ( +-Op ; 0-Op ; -Op ; ·-Op ; 1-Op )
open import Classical.Structures.CommutativeRing  using  ( CommutativeRing ; module CommutativeRing-Op )
open import Classical.Theories.CommutativeRing    using  ( Th-CommutativeRing )
open import Setoid.Algebras.Basic       using  ( 𝔻[_] ; 𝕌[_] )
open import Setoid.Algebras.Sealed      using  ( Sealed ; sealed-interp-≈ ; sealed-⊧ )

open CommutativeRing-Op using () renaming ( _+_ to add ; _·_ to mul ; -_ to neg ; 0R to zero ; 1R to one )

private variable α ρ : Level
```
-->

#### The view

`Sealedᶜʳᵍ`{.AgdaFunction} seals the commutative ring's algebra and carries each of its
equations across.

```agda
-- The sealed view of a commutative ring: its algebra sealed, its equations carried across.
Sealedᶜʳᵍ : CommutativeRing α ρ → CommutativeRing α ρ
Sealedᶜʳᵍ (𝑨 , equations) = Sealed 𝑨 , λ i →
  sealed-⊧ 𝑨 (proj₁ (Th-CommutativeRing i)) (proj₂ (Th-CommutativeRing i)) (equations i)
```

#### The operations agree

Each operation of the sealed view is, up to the ring's equality, the operation of
`𝒞`, at the same argument tuple: `pair x y` for the two binary symbols, the empty
tuple for the two constants, and the tuple constantly `x` for the negation.

```agda
module _ (𝒞 : CommutativeRing α ρ) where
  private
    𝑹 = proj₁ 𝒞
  open Setoid 𝔻[ 𝑹 ] using ( _≈_ ; sym )

  -- The sum of the sealed view is the sum of 𝒞.
  sealed-+-cr : (x y : 𝕌[ 𝑹 ]) → add (Sealedᶜʳᵍ 𝒞) x y ≈ add 𝒞 x y
  sealed-+-cr x y = sym (sealed-interp-≈ 𝑹 +-Op (pair x y))

  -- The product of the sealed view is the product of 𝒞.
  sealed-·-cr : (x y : 𝕌[ 𝑹 ]) → mul (Sealedᶜʳᵍ 𝒞) x y ≈ mul 𝒞 x y
  sealed-·-cr x y = sym (sealed-interp-≈ 𝑹 ·-Op (pair x y))

  -- The negation of the sealed view is the negation of 𝒞.
  sealed-neg-cr : (x : 𝕌[ 𝑹 ]) → neg (Sealedᶜʳᵍ 𝒞) x ≈ neg 𝒞 x
  sealed-neg-cr x = sym (sealed-interp-≈ 𝑹 -Op (λ _ → x))

  -- The zero of the sealed view is the zero of 𝒞.
  sealed-0-cr : zero (Sealedᶜʳᵍ 𝒞) ≈ zero 𝒞
  sealed-0-cr = sym (sealed-interp-≈ 𝑹 0-Op (λ ()))

  -- The one of the sealed view is the one of 𝒞.
  sealed-1-cr : one (Sealedᶜʳᵍ 𝒞) ≈ one 𝒞
  sealed-1-cr = sym (sealed-interp-≈ 𝑹 1-Op (λ ()))
```
