---
layout: default
file: "src/Classical/Sealed/Group.lagda.md"
title: "Classical.Sealed.Group module"
date: "2026-12-20"
author: "the agda-algebras development team"
---

### The sealed view of a group

This is the [Classical.Sealed.Group][] module of the [Agda Universal Algebra Library][].

The sealed view `Sealedᵍᵖ`{.AgdaFunction}` 𝒢` of a group `𝒢` is the group on the
same setoid whose operations are `𝒢`'s, behind the seal of
[Setoid.Algebras.Sealed][]: its algebra is `Sealed`{.AgdaFunction} of `𝒢`'s algebra,
and its five equations are `𝒢`'s, carried across by `sealed-⊧`{.AgdaFunction}.  A
product of the sealed view does not unfold to a product of `𝒢`, so where two
spellings of a product meet (a statement and the type of a lemma from another
module, say) Agda compares them argument by argument, however the operations of
`𝒢` compute.  At a group whose operations do compute (the permutations of a finite
set, a group given by its table, a product or wreath product of such groups),
working in the sealed view is what keeps a module that applies lemmas from paying
for a comparison that grows exponentially in the length of the products;
[ADR-002][] has the measurements.

Nothing evaluates through the sealed operations.  So a development computes in
`𝒢` (by `refl`, or by deciding a predicate) and applies lemmas in the sealed view
of `𝒢`, and this module gives what the development needs to move between the two,
as follows:

+  each operation of the sealed view agrees with the operation of `𝒢`
   (`sealed-∙-group`{.AgdaFunction} and its two companions);
+  a nested product moves one factor at a time
   (`sealed-∙-cong-group`{.AgdaFunction});
+  a subgroup of either group is a subgroup of the other, with the same
   predicate.

Normality, normal subgroups, and the other definitions of
`Classical/Structures/Group/` that are built from the operations move by the
lemmas of [Classical.Sealed.GroupTheory][], which are built from these.  The
identity isomorphism of the algebras is `Sealed-≅`{.AgdaFunction}.

Moving a product, that is, proving that the product taken in the sealed view
equals the same product taken in `𝒢`, is itself a comparison at `𝒢`, where Agda
compares two spellings of a product by reducing both.  So the lemmas below are
stated with the names of [Group-Op][Classical.Structures.Group.Basic] itself,
opened without arguments (`mul 𝒢`, not the `_∙_` of `open Group-Op 𝒢`), and a
use of one of them compares no copy of an operation with its original when the
statement that uses the lemma writes the side of `𝒢` with the same names and
gives the lemma its elements.  A statement that writes the side of `𝒢` with the
names of its own opening of `Group-Op` pays for the comparison of each copy with
its original, in time that grows exponentially with the length of the product.
The sealed side may be written with any names.

The seal covers the operations and leaves the equality of `𝒢` as it is.  An
implicit element that Agda cannot infer from an equation at `𝒢` is one that Agda
cannot infer at the sealed view either, so it is given there as well.

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Classical.Sealed.Group where

-- Imports from Agda and the Agda Standard Library ----------------------------
open import Data.Product     using ( _,_ ; proj₁ ; proj₂ )
open import Level            using ( Level )
open import Relation.Binary  using ( Setoid )
open import Relation.Unary   using ( Pred )

-- Imports from the Agda Universal Algebra Library ----------------------------
open import Classical.Operations                  using  ( pair )
open import Classical.Signatures.Group            using  ( ∙-Op ; ε-Op ; ⁻¹-Op )
open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Subgroups  using  ( IsSubgroup ; Subgroup ; DecSubgroup )
open import Classical.Theories.Group              using  ( Th-Group )
open import Setoid.Algebras.Basic                 using  ( 𝔻[_] ; 𝕌[_] )
open import Setoid.Algebras.Sealed                using  ( Sealed ; sealed-interp-≈ ; sealed-⊧ )

open Group-Op using () renaming ( _∙_ to mul ; ε to one ; _⁻¹ to inv ; ∙-cong to mul-cong
                                ; ⁻¹-cong to inv-cong )

private variable α ρ ℓ : Level
```
-->

#### The view

`Sealedᵍᵖ`{.AgdaFunction} seals the group's algebra and carries each of its
equations across.

```agda
-- The sealed view of a group: its algebra sealed, its equations carried across.
Sealedᵍᵖ : Group α ρ → Group α ρ
Sealedᵍᵖ (𝑮 , equations) =
  Sealed 𝑮 , λ i → sealed-⊧ 𝑮 (proj₁ (Th-Group i)) (proj₂ (Th-Group i)) (equations i)
```

#### The operations agree

Each operation of the sealed view is, up to the group's equality, the operation of
`𝒢`: the product of `x` and `y` is the binary symbol interpreted at the tuple
`pair x y` on both sides, the identity is the nullary symbol at the empty tuple,
and the inverse of `x` is the unary symbol at the tuple constantly `x`.

```agda
module _ (𝒢 : Group α ρ) where
  private
    𝑮 = proj₁ 𝒢
  open Setoid 𝔻[ 𝑮 ] using ( _≈_ ; sym ; trans )

  -- The product of the sealed view is the product of 𝒢.
  sealed-∙-group : (x y : 𝕌[ 𝑮 ]) → mul (Sealedᵍᵖ 𝒢) x y ≈ mul 𝒢 x y
  sealed-∙-group x y = sym (sealed-interp-≈ 𝑮 ∙-Op (pair x y))

  -- The identity of the sealed view is the identity of 𝒢.
  sealed-ε-group : one (Sealedᵍᵖ 𝒢) ≈ one 𝒢
  sealed-ε-group = sym (sealed-interp-≈ 𝑮 ε-Op (λ ()))

  -- The inverse of the sealed view is the inverse of 𝒢.
  sealed-⁻¹-group : (x : 𝕌[ 𝑮 ]) → inv (Sealedᵍᵖ 𝒢) x ≈ inv 𝒢 x
  sealed-⁻¹-group x = sym (sealed-interp-≈ 𝑮 ⁻¹-Op (λ _ → x))
```

#### Moving a product

A product moves from the sealed view to `𝒢` one factor at a time.
`sealed-∙-cong-group`{.AgdaFunction} takes the sealed product of `p` and `x` to
the product of `q` and `y` in `𝒢`, given `p ≈ q` and `x ≈ y`, so a nested product
moves by nested uses of the lemma, the innermost product first.
`sealed-⁻¹-cong-group`{.AgdaFunction} does the same for an inverse.

The elements are explicit arguments, and the reason is the cost of a use at a
concrete group, where Agda compares the type of the lemma's result with the type
that the use must have.  When the elements are given, and the side of `𝒢` is
written with the names of `Group-Op` itself, the two types are identical terms,
which Agda accepts without reducing either.  The steps that the lemma joins
(`sealed-∙-group`{.AgdaFunction}, the congruence of the product, and
transitivity) are checked once, here, where `𝒢` is a variable and nothing
computes.

```agda
  -- A sealed product, from its factors, is the product of 𝒢.
  sealed-∙-cong-group : (p q x y : 𝕌[ 𝑮 ]) → p ≈ q → x ≈ y → mul (Sealedᵍᵖ 𝒢) p x ≈ mul 𝒢 q y
  sealed-∙-cong-group p q x y p≈q x≈y =
    trans (sealed-∙-group p x) (mul-cong 𝒢 {p} {q} {x} {y} p≈q x≈y)

  -- A sealed inverse, from its argument, is the inverse of 𝒢.
  sealed-⁻¹-cong-group : (x y : 𝕌[ 𝑮 ]) → x ≈ y → inv (Sealedᵍᵖ 𝒢) x ≈ inv 𝒢 y
  sealed-⁻¹-cong-group x y x≈y = trans (sealed-⁻¹-group x) (inv-cong 𝒢 {x} {y} x≈y)
```

#### Subgroups pass both ways

A subgroup is a predicate that respects the equality and is closed under the
operations, and the two groups have one equality and operations that agree, so a
predicate is a subgroup of one exactly when it is a subgroup of the other.  The
closure of an image `(f ^ Sealed 𝑮) a` comes from the closure of `(f ^ 𝑮) a`
by `respects`{.AgdaField} along `sealed-interp-≈`{.AgdaFunction}, and the converse
along its symmetric form.  The same passes to the Σ-types `Subgroup`{.AgdaFunction}
and `DecSubgroup`{.AgdaFunction}, whose predicate, and decision procedure, are
unchanged.

```agda
  -- A subgroup of 𝒢 is a subgroup of its sealed view.
  sealed-isSubgroup : {B : Pred 𝕌[ 𝑮 ] ℓ} → IsSubgroup 𝒢 B → IsSubgroup (Sealedᵍᵖ 𝒢) B
  sealed-isSubgroup B-sub = record
    { respects       = respects
    ; isSubuniverse  = λ f a im → respects (sealed-interp-≈ 𝑮 f a) (isSubuniverse f a im)
    }
    where open IsSubgroup B-sub using ( respects ; isSubuniverse )

  -- A subgroup of the sealed view is a subgroup of 𝒢.
  unsealed-isSubgroup : {B : Pred 𝕌[ 𝑮 ] ℓ} → IsSubgroup (Sealedᵍᵖ 𝒢) B → IsSubgroup 𝒢 B
  unsealed-isSubgroup B-sub = record
    { respects       = respects
    ; isSubuniverse  = λ f a im → respects (sym (sealed-interp-≈ 𝑮 f a)) (isSubuniverse f a im)
    }
    where open IsSubgroup B-sub using ( respects ; isSubuniverse )

  -- A subgroup of 𝒢, as a subgroup of its sealed view.
  sealed-subgroup : Subgroup 𝒢 ℓ → Subgroup (Sealedᵍᵖ 𝒢) ℓ
  sealed-subgroup (B , B-sub) = B , sealed-isSubgroup B-sub

  -- A subgroup of the sealed view, as a subgroup of 𝒢.
  unsealed-subgroup : Subgroup (Sealedᵍᵖ 𝒢) ℓ → Subgroup 𝒢 ℓ
  unsealed-subgroup (B , B-sub) = B , unsealed-isSubgroup B-sub

  -- A decidable subgroup of 𝒢, as one of its sealed view.
  sealed-decSubgroup : DecSubgroup 𝒢 ℓ → DecSubgroup (Sealedᵍᵖ 𝒢) ℓ
  sealed-decSubgroup (H , dec) = sealed-subgroup H , dec

  -- A decidable subgroup of the sealed view, as one of 𝒢.
  unsealed-decSubgroup : DecSubgroup (Sealedᵍᵖ 𝒢) ℓ → DecSubgroup 𝒢 ℓ
  unsealed-decSubgroup (H , dec) = unsealed-subgroup H , dec
```
