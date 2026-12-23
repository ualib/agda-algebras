---
layout: default
file: "src/Classical/Sealed/Ring.lagda.md"
title: "Classical.Sealed.Ring module"
date: "2026-12-20"
author: "the agda-algebras development team"
---

### The sealed view of a ring

This is the [Classical.Sealed.Ring][] module of the [Agda Universal Algebra Library][].

The sealed view `Sealedʳᵍ`{.AgdaFunction}` ℛ` of a ring `ℛ` is the ring on the same
setoid whose five operations are `ℛ`'s behind the seal of [Setoid.Algebras.Sealed][],
with `ℛ`'s eleven equations carried across by `sealed-⊧`{.AgdaFunction}; it is to
rings what [Classical.Sealed.Group][] is to groups, and the reason for it is the
same.  At a ring whose operations compute, the multiplication of the integers for
instance, two spellings of a long product are compared by reducing both, at a
cost that grows exponentially with the number of factors; in the sealed view they
are compared argument by argument.  A development computes in `ℛ` and applies
lemmas in its sealed view, and the lemmas below say that each operation of the
sealed view agrees with `ℛ`'s.  They are stated with the names of `Ring-Op`
itself, opened without arguments, for the reason the group module gives.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Classical.Sealed.Ring where

-- Imports from Agda and the Agda Standard Library ----------------------------
open import Data.Product     using ( _,_ ; proj₁ ; proj₂ )
open import Level            using ( Level )
open import Relation.Binary  using ( Setoid )

-- Imports from the Agda Universal Algebra Library ----------------------------
open import Classical.Operations        using  ( pair )
open import Classical.Signatures.Ring   using  ( +-Op ; 0-Op ; -Op ; ·-Op ; 1-Op )
open import Classical.Structures.Ring   using  ( Ring ; module Ring-Op )
open import Classical.Theories.Ring     using  ( Th-Ring )
open import Setoid.Algebras.Basic       using  ( 𝔻[_] ; 𝕌[_] )
open import Setoid.Algebras.Sealed      using  ( Sealed ; sealed-interp-≈ ; sealed-⊧ )

open Ring-Op using () renaming ( _+_ to add ; _·_ to mul ; -_ to neg ; 0R to zero ; 1R to one )

private variable α ρ : Level
```
-->

#### The view

`Sealedʳᵍ`{.AgdaFunction} seals the ring's algebra and carries each of its
equations across.

```agda
-- The sealed view of a ring: its algebra sealed, its equations carried across.
Sealedʳᵍ : Ring α ρ → Ring α ρ
Sealedʳᵍ (𝑹 , equations) =
  Sealed 𝑹 , λ i → sealed-⊧ 𝑹 (proj₁ (Th-Ring i)) (proj₂ (Th-Ring i)) (equations i)
```

#### The operations agree

Each operation of the sealed view is, up to the ring's equality, the operation of
`ℛ`, at the same argument tuple: `pair x y` for the two binary symbols, the empty
tuple for the two constants, and the tuple constantly `x` for the negation.

```agda
module _ (ℛ : Ring α ρ) where
  private
    𝑹 = proj₁ ℛ
  open Setoid 𝔻[ 𝑹 ] using ( _≈_ ; sym )

  -- The sum of the sealed view is the sum of ℛ.
  sealed-+-ring : (x y : 𝕌[ 𝑹 ]) → add (Sealedʳᵍ ℛ) x y ≈ add ℛ x y
  sealed-+-ring x y = sym (sealed-interp-≈ 𝑹 +-Op (pair x y))

  -- The product of the sealed view is the product of ℛ.
  sealed-·-ring : (x y : 𝕌[ 𝑹 ]) → mul (Sealedʳᵍ ℛ) x y ≈ mul ℛ x y
  sealed-·-ring x y = sym (sealed-interp-≈ 𝑹 ·-Op (pair x y))

  -- The negation of the sealed view is the negation of ℛ.
  sealed-neg-ring : (x : 𝕌[ 𝑹 ]) → neg (Sealedʳᵍ ℛ) x ≈ neg ℛ x
  sealed-neg-ring x = sym (sealed-interp-≈ 𝑹 -Op (λ _ → x))

  -- The zero of the sealed view is the zero of ℛ.
  sealed-0-ring : zero (Sealedʳᵍ ℛ) ≈ zero ℛ
  sealed-0-ring = sym (sealed-interp-≈ 𝑹 0-Op (λ ()))

  -- The one of the sealed view is the one of ℛ.
  sealed-1-ring : one (Sealedʳᵍ ℛ) ≈ one ℛ
  sealed-1-ring = sym (sealed-interp-≈ 𝑹 1-Op (λ ()))
```
