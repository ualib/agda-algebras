---
layout: default
file: "src/Classical/Structures/Group/Arithmetic.lagda.md"
title: "Classical.Structures.Group.Arithmetic module"
date: "2026-12-20"
author: "the agda-algebras development team"
---

### Identities of groups

This is the [Classical.Structures.Group.Arithmetic][] module of the [Agda Universal Algebra Library][].

This module proves six identities of an arbitrary group about its left and right
divisions, `x ⁻¹ ∙ y` and `x ∙ y ⁻¹`.  They are the equations behind the two coset
relations of the library: the left-coset relation `x ⁻¹ ∙ y ∈ H` of
[Classical.Structures.Group.Cosets][] and the right-coset relation `x ∙ y ⁻¹ ∈ N` of
[Classical.Structures.Group.Congruences][], whose reflexivity, symmetry, transitivity
and translation lemmas are proved from them.

Each identity is stated with the operations of `Group-Op`{.AgdaModule}, and each
takes its elements explicitly, in the order its statement reads them.  So a module
that works with coset memberships can apply an identity to named elements, and Agda
never has to recover the elements from a membership proof, which at a group whose
operations compute it may fail to do.  The coset lemmas themselves leave their
elements implicit.

A name reads its identity, in the style of the standard library's
`Algebra.Properties.Group` (`x≈y⇒x∙y⁻¹≈ε`, say), with `x\\y` for the left division
`x ⁻¹ ∙ y` and `x//y` for the right division `x ∙ y ⁻¹`, the standard library's
`_\\_` and `_//_`.  The two identities that the standard library already proves
keep its names, `⁻¹-anti-homo-\\` and `⁻¹-anti-homo-//`, and are proved from its
lemmas.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Classical.Structures.Group.Arithmetic where

-- Imports from the Agda Standard Library ---------------------------------------
open import Data.Product     using ( proj₁ )
open import Level            using ( Level )
open import Relation.Binary  using ( Setoid )

import Algebra.Properties.Group as GroupProperties
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

-- Imports from the Agda Universal Algebra Library ------------------------------
open import Classical.Bundles.Group           using ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic  using ( Group ; module Group-Op )
open import Setoid.Algebras.Basic             using ( 𝕌[_] ; 𝔻[_] )
```
-->

#### Group arithmetic

The identities are stated inside one module, `Group-Arithmetic`{.AgdaModule},
parameterized by the group alone, so that a use names no subgroup:
`open Group-Arithmetic 𝒢 using ( ⁻¹-anti-homo-\\ )`, say.  Its proofs use the group
laws of [Classical.Structures.Group.Basic][] and the cancellation laws of the
standard library's `Algebra.Properties.Group`, at the bundle view
`⟨_⟩ᵍᵖ`{.AgdaFunction} of [Classical.Bundles.Group][].

```agda
module Group-Arithmetic {α ρ : Level} (𝒢 : Group α ρ) where

  private
    𝑮 = proj₁ 𝒢
    G = 𝕌[ 𝑮 ]

  open Setoid 𝔻[ 𝑮 ]            using ( _≈_ ) renaming ( refl to ≈refl ; trans to ≈trans )
  open SetoidReasoning 𝔻[ 𝑮 ]
  open Group-Op 𝒢               using  ( _∙_ ; ε ; _⁻¹ ; ∙-cong ; ⁻¹-cong
                                       ; assoc-law ; invˡ-law )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( ⁻¹-anti-homo-∙ ; \\-leftDividesˡ ; \\-leftDividesʳ )
```

#### Left division

The four identities of the left division `x ⁻¹ ∙ y` are those behind the left-coset
relation `x ∼ y` of [Classical.Structures.Group.Cosets][], which holds when
`x ⁻¹ ∙ y ∈ H`, as follows:

+  `⁻¹-anti-homo-\\`{.AgdaFunction}: the inverse of `x ⁻¹ ∙ y` is `y ⁻¹ ∙ x`, so the
   relation is symmetric when `H` is closed under inverses.  This is the standard
   library's `⁻¹-anti-homo-\\`, which states it with the left division `_\\_`, and
   it is proved from that lemma.
+  `x\\y∙y\\z≈x\\z`{.AgdaFunction}: the product of `x ⁻¹ ∙ y` and `y ⁻¹ ∙ z` is
   `x ⁻¹ ∙ z`, since the middle `y` cancels; so the relation is transitive when `H`
   is closed under products.
+  `x≈y⇒x\\y≈ε`{.AgdaFunction}: equal elements have the identity as their left
   division, so equal elements are related, since `ε ∈ H`.  It is the left-handed
   form of the standard library's `x≈y⇒x∙y⁻¹≈ε`.
+  `gx\\gy≈x\\y`{.AgdaFunction}: left translation by `g` leaves the left division
   unchanged, since the `g` cancels; so the relation is preserved by left
   translation.

```agda
  -- The inverse of a left division is the left division the other way round.
  ⁻¹-anti-homo-\\ : (x y : G) → (x ⁻¹ ∙ y) ⁻¹ ≈ y ⁻¹ ∙ x
  ⁻¹-anti-homo-\\ x y = GroupProperties.⁻¹-anti-homo-\\ ⟨ 𝒢 ⟩ᵍᵖ x y

  -- Consecutive left divisions compose, the middle element cancelling.
  x\\y∙y\\z≈x\\z : (x y z : G) → (x ⁻¹ ∙ y) ∙ (y ⁻¹ ∙ z) ≈ x ⁻¹ ∙ z
  x\\y∙y\\z≈x\\z x y z = begin
    (x ⁻¹ ∙ y) ∙ (y ⁻¹ ∙ z)  ≈⟨ assoc-law (x ⁻¹) y (y ⁻¹ ∙ z) ⟩
    x ⁻¹ ∙ (y ∙ (y ⁻¹ ∙ z))  ≈⟨ ∙-cong ≈refl (\\-leftDividesˡ y z) ⟩
    x ⁻¹ ∙ z                 ∎

  -- Equal elements have the identity as their left division.
  x≈y⇒x\\y≈ε : (x y : G) → x ≈ y → x ⁻¹ ∙ y ≈ ε
  x≈y⇒x\\y≈ε x y x≈y = ≈trans (∙-cong (⁻¹-cong x≈y) ≈refl) (invˡ-law y)

  -- Left translation by g leaves a left division unchanged.
  gx\\gy≈x\\y : (g x y : G) → (g ∙ x) ⁻¹ ∙ (g ∙ y) ≈ x ⁻¹ ∙ y
  gx\\gy≈x\\y g x y = begin
    (g ∙ x) ⁻¹ ∙ (g ∙ y)     ≈⟨ ∙-cong (⁻¹-anti-homo-∙ g x) ≈refl ⟩
    x ⁻¹ ∙ g ⁻¹ ∙ (g ∙ y)    ≈⟨ assoc-law (x ⁻¹) (g ⁻¹) (g ∙ y) ⟩
    x ⁻¹ ∙ (g ⁻¹ ∙ (g ∙ y))  ≈⟨ ∙-cong ≈refl (\\-leftDividesʳ g y) ⟩
    x ⁻¹ ∙ y                 ∎
```

#### Right division

The two identities of the right division `x ∙ y ⁻¹` are those behind the symmetry
and transitivity of the right-coset relation of
[Classical.Structures.Group.Congruences][], which holds when `x ∙ y ⁻¹ ∈ N`, as
follows:

+  `⁻¹-anti-homo-//`{.AgdaFunction}: the inverse of `x ∙ y ⁻¹` is `y ∙ x ⁻¹`.  This
   is the standard library's `⁻¹-anti-homo-//`, which states it with the right
   division `_//_`, and it is proved from that lemma.
+  `x//y∙y//z≈x//z`{.AgdaFunction}: the product of `x ∙ y ⁻¹` and `y ∙ z ⁻¹` is
   `x ∙ z ⁻¹`, since the middle `y` cancels.

The right-handed form of `x≈y⇒x\\y≈ε`{.AgdaFunction} is the standard library's
`x≈y⇒x∙y⁻¹≈ε`.

```agda
  -- The inverse of a right division is the right division the other way round.
  ⁻¹-anti-homo-// : (x y : G) → (x ∙ y ⁻¹) ⁻¹ ≈ y ∙ x ⁻¹
  ⁻¹-anti-homo-// x y = GroupProperties.⁻¹-anti-homo-// ⟨ 𝒢 ⟩ᵍᵖ x y

  -- Consecutive right divisions compose, the middle element cancelling.
  x//y∙y//z≈x//z : (x y z : G) → (x ∙ y ⁻¹) ∙ (y ∙ z ⁻¹) ≈ x ∙ z ⁻¹
  x//y∙y//z≈x//z x y z = begin
    (x ∙ y ⁻¹) ∙ (y ∙ z ⁻¹)  ≈⟨ assoc-law x (y ⁻¹) (y ∙ z ⁻¹) ⟩
    x ∙ (y ⁻¹ ∙ (y ∙ z ⁻¹))  ≈⟨ ∙-cong ≈refl (\\-leftDividesʳ y (z ⁻¹)) ⟩
    x ∙ z ⁻¹                 ∎
```
