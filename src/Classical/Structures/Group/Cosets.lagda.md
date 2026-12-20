---
layout: default
file: "src/Classical/Structures/Group/Cosets.lagda.md"
title: "Classical.Structures.Group.Cosets module"
date: "2026-07-11"
author: "the agda-algebras development team"
---

### Cosets and the coset space `G/H`

This is the [Classical.Structures.Group.Cosets][] module of the [Agda Universal Algebra Library][].

For a subgroup `H` of a group `𝑮`, we say that two elements, `x, y` in `𝑮`, lie in the same
**left coset**, and we write `x ∼ y`, exactly when `x ⁻¹ ∙ y ∈ H`.

In the setoid discipline the coset space `G / H` is not a new carrier of
equivalence classes but the *same* carrier with a coarser setoid equality: the
relation `_∼_` just described.

This module proves `_∼_` is an equivalence relation and packages the quotient
setoid, `cosetSetoid`{.AgdaFunction}, via the `_/_`{.AgdaFunction} construction of
[Setoid.Relations.Quotients][].

Two further lemmas prepare the ground for the coset action of
[Classical.Structures.Group.GSet][]: the original setoid equality refines the
coset equality (`≈⇒∼`{.AgdaFunction}, well-definedness of the quotient map), and
left translation by any group element preserves the coset equality
(`∼-congˡ`{.AgdaFunction}, which will be the congruence proof of the action).

Of these lemmas, `∼-trans`{.AgdaFunction}, `≈⇒∼`{.AgdaFunction} and
`∼-congˡ`{.AgdaFunction} are each proved from an identity of an arbitrary group
applied to its elements, from [Classical.Structures.Group.Arithmetic][], where every
element is explicit; `∼-sym`{.AgdaFunction} is proved from the standard library's
`⁻¹-anti-homo-\\`{.AgdaFunction}, whose elements are explicit too, and
`∼-refl`{.AgdaFunction} from the group law `invˡ-law`{.AgdaFunction}.  The lemmas
here leave their elements implicit (`∼-congˡ`{.AgdaFunction} takes `g`), to be read
off their arguments.  At a group whose operations compute, Agda may fail to recover
them, and then they have to be given, as in `∼-sym {x} {y}`; the closure lemma
`V-expa`{.AgdaFunction} of [Setoid.Varieties.Closure][] met the same difficulty
with its class, and has the explicit variant `V-expa′`{.AgdaFunction} beside it.  A
use that needs only the identity behind a lemma can apply the identity instead.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Classical.Structures.Group.Cosets where

open import Agda.Primitive using () renaming ( Set to Type )

-- Imports from the Agda Standard Library ---------------------------------------
open import Data.Product     using ( _,_ ; proj₁ )
open import Level            using ( Level )
open import Relation.Binary  using ( Setoid ; IsEquivalence )
open import Relation.Nullary using ( Dec )
open import Relation.Unary   using ( Pred ; _∈_ )

import Algebra.Properties.Group as GroupProperties

-- Imports from the Agda Universal Algebra Library ------------------------------
open import Overture.Relations                     using ( Equivalence )
open import Classical.Bundles.Group                using ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Arithmetic  using ( module Group-Arithmetic )
open import Classical.Structures.Group.Basic       using ( Group ; module Group-Op )
open import Classical.Structures.Group.Subgroups   using ( IsSubgroup )
open import Setoid.Algebras.Basic                  using ( 𝕌[_] ; 𝔻[_] )
open import Setoid.Relations.Quotients             using ( _/_ )
```
-->

#### The coset relation

```agda
module Coset {α ρ : Level} (𝒢 : Group α ρ) {ℓ : Level}
  (H : Pred 𝕌[ proj₁ 𝒢 ] ℓ) (H-isSubgroup : IsSubgroup 𝒢 H)
  where

  private
    𝑮 = proj₁ 𝒢
    G = 𝕌[ 𝑮 ]

  open Setoid 𝔻[ 𝑮 ]            using ( _≈_ ) renaming ( sym to ≈sym )
  open Group-Op 𝒢               using  ( _∙_ ; _⁻¹ ; invˡ-law )
  open GroupProperties ⟨ 𝒢 ⟩ᵍᵖ  using  ( ⁻¹-anti-homo-\\ )
  open Group-Arithmetic 𝒢       using  ( x\\y∙y\\z≈x\\z ; x≈y⇒x\\y≈ε ; gx\\gy≈x\\y )
  open IsSubgroup H-isSubgroup  using  ( respects ; ∙-closed ; ε-closed ; ⁻¹-closed )

  infix 4 _∼_

  -- x and y lie in the same left coset of H when x ⁻¹ ∙ y ∈ H.
  _∼_ : G → G → Type ℓ
  x ∼ y = x ⁻¹ ∙ y ∈ H
```

#### `_∼_` is an equivalence relation

+  Reflexivity is `ε ∈ H` transported along `x ⁻¹ ∙ x ≈ ε`.
+  Symmetry is closure of `H` under inverses, since `(x ⁻¹ ∙ y) ⁻¹ ≈ y ⁻¹ ∙ x`
   (the standard library's `⁻¹-anti-homo-\\`{.AgdaFunction}).
+  Transitivity is closure under products, since `(x ⁻¹ ∙ y) ∙ (y ⁻¹ ∙ z) ≈ x ⁻¹ ∙ z`
   (`x\\y∙y\\z≈x\\z`{.AgdaFunction}).

```agda
  ∼-refl : ∀ {x} → x ∼ x
  ∼-refl {x} = respects (≈sym (invˡ-law x)) ε-closed

  ∼-sym : ∀ {x y} → x ∼ y → y ∼ x
  ∼-sym {x} {y} x∼y = respects (⁻¹-anti-homo-\\ x y) (⁻¹-closed x∼y)

  ∼-trans : ∀ {x y z} → x ∼ y → y ∼ z → x ∼ z
  ∼-trans {x} {y} {z} x∼y y∼z = respects (x\\y∙y\\z≈x\\z x y z) (∙-closed x∼y y∼z)

  ∼-isEquivalence : IsEquivalence _∼_
  ∼-isEquivalence = record { refl = ∼-refl ; sym = ∼-sym ; trans = ∼-trans }

  ∼-equivalence : Equivalence G {ℓ}
  ∼-equivalence = _∼_ , ∼-isEquivalence
```

#### Compatibility lemmas

Two facts are needed before the coset relation can be used as an equality.

`≈⇒∼`{.AgdaFunction} says the group's own setoid equality refines the coset
relation, which is what makes the quotient map well defined: equal elements land
in the same coset.  `∼-congˡ`{.AgdaFunction} says left translation by any group
element preserves the coset relation, which is what lets `g ∙_` descend to the
coset space.

Both are proved the same way, by supplying `respects`{.AgdaField} with an
equality between the relevant `x ⁻¹ ∙ y` witnesses: for `≈⇒∼`{.AgdaFunction} that
witness reduces to `ε` (`x≈y⇒x\\y≈ε`{.AgdaFunction}) and membership follows from
`ε-closed`{.AgdaFunction}, and for `∼-congˡ`{.AgdaFunction} the `g` cancels
(`gx\\gy≈x\\y`{.AgdaFunction}), so the translated witness equals the original.
`∼-congˡ`{.AgdaFunction} is what [Classical.Structures.Group.GSet][] uses to build
the coset algebra.

```agda
  -- The setoid equality refines the coset equality (the quotient map is well defined).
  ≈⇒∼ : ∀ {x y} → x ≈ y → x ∼ y
  ≈⇒∼ {x} {y} x≈y = respects (≈sym (x≈y⇒x\\y≈ε x y x≈y)) ε-closed

  -- Left translation by any group element preserves the coset equality.
  ∼-congˡ : ∀ g {x y} → x ∼ y → (g ∙ x) ∼ (g ∙ y)
  ∼-congˡ g {x} {y} x∼y = respects (≈sym (gx\\gy≈x\\y g x y)) x∼y
```

#### Decidability

The coset relation is decidable exactly when membership in `H`{.AgdaBound} is:
whether `x ∼ y` is, definitionally, whether the single product `x ⁻¹ ∙ y` lies in
`H`{.AgdaBound}.[^1]

```agda
  -- With decidable membership in H, the coset relation is decidable.
  ∼-dec : (∀ x → Dec (x ∈ H)) → ∀ x y → Dec (x ∼ y)
  ∼-dec H-dec x y = H-dec (x ⁻¹ ∙ y)
```

#### The quotient setoid `G/H`

The coset space is the carrier of `𝒢` under the coset equality, assembled by the
quotient construction of [Setoid.Relations.Quotients][].

```agda
  cosetSetoid : Setoid α ℓ
  cosetSetoid = G / ∼-equivalence
```

---

[^1]:  This is the Layer-D decision procedure that sits beside the semantic
       relation, per the two-layer discipline of [ADR-008].
