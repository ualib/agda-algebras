{-# OPTIONS --without-K --exact-split --safe #-}

-- Normal subgroups of S₃ × V₄, computed at the group itself, with the
-- statements in the modules' own names: the trivial subgroup, the first
-- factor S₃ × 1 (also in the Σ-type form, NormalSubgroup) and the center
-- 1 × V₄ (in the record form, IsNormalSubgroup).  S₃ × 1 is normal by the
-- normality of the trivial subgroup of V₄, which Agda accepts by reducing the
-- product's componentwise conjugation; the center is normal by
-- `center-isNormalSubgroup`, at an arbitrary group.

module Probes.Base.Normal where

open import Data.Fin.Base          using  ( Fin )
open import Data.Product.Base      using  ( _×_ ; _,_ ; proj₁ ; proj₂ )
open import Level                  using  ( 0ℓ )
open import Relation.Unary         using  ( Pred )

open import Classical.Structures.Group.Congruences    using  ( module GroupCongruences )
open import Classical.Structures.Group.Conjugation    using  ( module Conjugate )
open import Classical.Structures.Group.MinimalNormal  using  ( module MinimalNormal )
open import Classical.Structures.Group.Product        using  ( _ᶠ×_ ; module GroupProduct )
open import Classical.Structures.Group.Simple         using  ( module Simple )
open import Classical.Structures.Group.Subgroups      using  ( IsSubgroup ; trivialSubgroup )
open import Examples.Classical.Groups.KleinFourGroup  using  ( v4-group )
open import Examples.Classical.Groups.SymmetricGroup3 using  ( s3-group )

open import Probes.Base.Concrete  using  ( prod-group )

open Conjugate         using ( IsNormal ; trivialSubgroupIsnormal )
open GroupCongruences  using ( NormalSubgroup )
open MinimalNormal     using ( IsNormalSubgroup )
open Simple            using ( center ; center-isNormalSubgroup )

private C = Fin 6 × Fin 4

-- The trivial subgroup.
T : Pred C 0ℓ
T = proj₁ (trivialSubgroup prod-group)

-- The trivial subgroup is a subgroup ...
T-sub : IsSubgroup prod-group T
T-sub = proj₂ (trivialSubgroup prod-group)

-- ... and is normal.
T-nrm : IsNormal prod-group T
T-nrm = trivialSubgroupIsnormal prod-group

-- The first factor, S₃ × 1.
N₁ : Pred C 0ℓ
N₁ = s3-group ᶠ× proj₁ (trivialSubgroup v4-group)

-- S₃ × 1 is a subgroup, by the subgroup lemma of the product ...
N₁-sub : IsSubgroup prod-group N₁
N₁-sub = GroupProduct.ᶠ×-isSubgroup s3-group v4-group (proj₂ (trivialSubgroup v4-group))

-- ... and is normal, by the normality of the trivial subgroup of V₄.
N₁-nrm : IsNormal prod-group N₁
N₁-nrm g {x} x∈N₁ = trivialSubgroupIsnormal v4-group (proj₂ g) x∈N₁

-- S₃ × 1 as a NormalSubgroup.
N₁-normal : NormalSubgroup prod-group 0ℓ
N₁-normal = N₁ , N₁-sub , N₁-nrm

-- The center, 1 × V₄.
Z : Pred C 0ℓ
Z = center prod-group 0ℓ

-- The center is a normal subgroup, in the record form.
Z-nsg : IsNormalSubgroup prod-group 0ℓ Z
Z-nsg = center-isNormalSubgroup prod-group 0ℓ
