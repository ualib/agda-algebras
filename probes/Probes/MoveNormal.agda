{-# OPTIONS --without-K --exact-split --safe #-}

-- Moving normality and normal subgroups between S₃ × V₄ and its sealed view,
-- by the lemmas of Classical.Sealed.GroupTheory, and applying Conjugate's
-- lemmas to what moved.  The normal subgroups are the trivial subgroup, the
-- first factor S₃ × 1 (in the Σ-type form, NormalSubgroup) and the center
-- 1 × V₄ (in the record form, IsNormalSubgroup).  The probes are as follows:
--
--   base-…ᴼ    the normal subgroups of Probes.Base.Normal, restated in the
--              names of one opening;
--   subgroup   the baseline: S₃ × 1 moved as a subgroup by `sealed-subgroup`;
--   own-…      both sides in the modules' own names (`IsNormal 𝒢 B`,
--              `NormalSubgroup 𝒢 ℓ`, `IsNormalSubgroup 𝒢 ℓ₀ N`), opened
--              without arguments;
--   mixed-…    the group's side in the names of one opening
--              (`Conjugate prod-group`, `GroupCongruences prod-group`,
--              `MinimalNormal prod-group 0ℓ`), the sealed side in the
--              modules' own names;
--   opened-…   both sides in the names of two openings, one at each group.
--
-- Within each family, `…-conjugate-⊆` applies `normal-conjugate-⊆` to the
-- normality moved to the sealed view, and `…-action` proves that a conjugate by
-- a product of two elements stays in S₃ × 1, by `conj-action-∙`, whose
-- statement multiplies several elements; each has a twin, marked ᴳ, that
-- applies the same lemma at S₃ × V₄ itself, in the same names.  The
-- `…-action` probes give the normality proofs their elements: left implicit,
-- the outer one is not solved at S₃ × V₄, where the conjugate computes to a
-- pair and S₃ × 1, defined by matching on a pair, is stuck on the
-- metavariable (in the sealed view it is solved, the conjugate being stuck
-- there).  `control₆`
-- compares a product of six factors through two openings of Group-Op, which
-- the profile lists.

module Probes.MoveNormal where

open import Data.Fin.Base          using  ( Fin )
open import Data.Product.Base      using  ( _×_ ; _,_ ; proj₁ ; proj₂ )
open import Level                  using  ( 0ℓ )
open import Relation.Binary        using  ( Setoid )
open import Relation.Unary         using  ( Pred ; _∈_ ; _⊆_ )

open import Classical.Sealed.Group                    using  ( Sealedᵍᵖ ; sealed-subgroup )
open import Classical.Sealed.GroupTheory              using  ( sealed-isNormal ; unsealed-isNormal
                                                             ; sealed-normalSubgroup
                                                             ; unsealed-normalSubgroup
                                                             ; sealed-isNormalSubgroup
                                                             ; unsealed-isNormalSubgroup )
open import Classical.Structures.Group.Basic          using  ( module Group-Op )
open import Classical.Structures.Group.Congruences    using  ( module GroupCongruences )
open import Classical.Structures.Group.Conjugation    using  ( module Conjugate )
open import Classical.Structures.Group.MinimalNormal  using  ( module MinimalNormal )
open import Classical.Structures.Group.Simple         using  ( module Simple )
open import Classical.Structures.Group.Subgroups      using  ( IsSubgroup ; Subgroup )
open import Setoid.Algebras.Basic                     using  ( 𝔻[_] )

open import Probes.Base.Concrete  using  ( prod-group )
open import Probes.Base.Normal    using  ( T ; T-sub ; T-nrm ; N₁ ; N₁-sub ; N₁-nrm ; N₁-normal
                                         ; Z ; Z-nsg )

open Group-Op          using () renaming ( _∙_ to mul )
open Conjugate         using ( conj ; IsNormal ; conjugate ; normal-conjugate-⊆
                             ; conj-action-∙ )
open GroupCongruences  using ( NormalSubgroup )
open MinimalNormal     using ( IsNormalSubgroup )
open Simple            using ( center-isNormalSubgroup )

private C = Fin 6 × Fin 4
open Setoid 𝔻[ proj₁ prod-group ] using ( _≈_ ) renaming ( sym to ≈sym )

-- The openings of the two families that use them.
module PC = Conjugate prod-group
module PS = Conjugate (Sealedᵍᵖ prod-group)
module GC = GroupCongruences prod-group
module GS = GroupCongruences (Sealedᵍᵖ prod-group)
module MC = MinimalNormal prod-group 0ℓ
module MS = MinimalNormal (Sealedᵍᵖ prod-group) 0ℓ
module OC = Group-Op prod-group
module OS = Group-Op (Sealedᵍᵖ prod-group)

------------------------------------------------------------------------------
-- The normal subgroups of Probes.Base.Normal, in the names of one opening.

-- The normality of S₃ × 1, in the names of one opening of Conjugate.
base-N₁-nrmᴼ : PC.IsNormal N₁
base-N₁-nrmᴼ = N₁-nrm

-- S₃ × 1 as a NormalSubgroup, in the names of one opening of GroupCongruences.
base-N₁ᴼ : GC.NormalSubgroup 0ℓ
base-N₁ᴼ = N₁ , N₁-sub , N₁-nrm

-- The center as a normal subgroup, in the names of one opening of MinimalNormal.
base-Zᴼ : MC.IsNormalSubgroup Z
base-Zᴼ = center-isNormalSubgroup prod-group 0ℓ

------------------------------------------------------------------------------
-- The baseline.

-- The baseline: S₃ × 1 moved as a subgroup.
subgroup : Subgroup (Sealedᵍᵖ prod-group) 0ℓ
subgroup = sealed-subgroup prod-group (N₁ , N₁-sub)

------------------------------------------------------------------------------
-- Both sides in the modules' own names.

-- The normality of the trivial subgroup, moved to the sealed view ...
own-T : IsNormal (Sealedᵍᵖ prod-group) T
own-T = sealed-isNormal prod-group (IsSubgroup.respects T-sub) T-nrm

-- ... and back.
own-T-back : IsNormal prod-group T
own-T-back = unsealed-isNormal prod-group (IsSubgroup.respects T-sub) own-T

-- The normality of S₃ × 1, moved to the sealed view.
own-N₁-nrm : IsNormal (Sealedᵍᵖ prod-group) N₁
own-N₁-nrm = sealed-isNormal prod-group (IsSubgroup.respects N₁-sub) N₁-nrm

-- S₃ × 1 as a NormalSubgroup, moved to the sealed view ...
own-N₁ : NormalSubgroup (Sealedᵍᵖ prod-group) 0ℓ
own-N₁ = sealed-normalSubgroup prod-group N₁-normal

-- ... and back.
own-N₁-back : NormalSubgroup prod-group 0ℓ
own-N₁-back = unsealed-normalSubgroup prod-group own-N₁

-- The center as an IsNormalSubgroup, moved to the sealed view ...
own-Z : IsNormalSubgroup (Sealedᵍᵖ prod-group) 0ℓ Z
own-Z = sealed-isNormalSubgroup prod-group 0ℓ Z-nsg

-- ... and back.
own-Z-back : IsNormalSubgroup prod-group 0ℓ Z
own-Z-back = unsealed-isNormalSubgroup prod-group 0ℓ own-Z

-- normal-conjugate-⊆ in the sealed view, at the normality moved there ...
own-conjugate-⊆ : (g : C) → conjugate (Sealedᵍᵖ prod-group) g N₁ ⊆ N₁
own-conjugate-⊆ g =
  normal-conjugate-⊆ (Sealedᵍᵖ prod-group) (IsSubgroup.respects N₁-sub) own-N₁-nrm g

-- ... and at S₃ × V₄ itself.
own-conjugate-⊆ᴳ : (g : C) → conjugate prod-group g N₁ ⊆ N₁
own-conjugate-⊆ᴳ g = normal-conjugate-⊆ prod-group (IsSubgroup.respects N₁-sub) N₁-nrm g

-- A conjugate by a product stays in S₃ × 1, in the sealed view ...
own-action : (g h x : C) → x ∈ N₁
  → conj (Sealedᵍᵖ prod-group) (mul (Sealedᵍᵖ prod-group) g h) x ∈ N₁
own-action g h x x∈N₁ =
  IsSubgroup.respects N₁-sub (≈sym (conj-action-∙ (Sealedᵍᵖ prod-group) g h x))
                             (own-N₁-nrm g {conj (Sealedᵍᵖ prod-group) h x} (own-N₁-nrm h {x} x∈N₁))

-- ... and at S₃ × V₄ itself.
own-actionᴳ : (g h x : C) → x ∈ N₁ → conj prod-group (mul prod-group g h) x ∈ N₁
own-actionᴳ g h x x∈N₁ =
  IsSubgroup.respects N₁-sub (≈sym (conj-action-∙ prod-group g h x))
                             (N₁-nrm g {conj prod-group h x} (N₁-nrm h {x} x∈N₁))

------------------------------------------------------------------------------
-- The group's side in the names of one opening, the sealed side in the
-- modules' own names.

-- The normality of S₃ × 1, from one opening's names to the sealed view ...
mixed-N₁-nrm : IsNormal (Sealedᵍᵖ prod-group) N₁
mixed-N₁-nrm = sealed-isNormal prod-group (IsSubgroup.respects N₁-sub) base-N₁-nrmᴼ

-- ... and back to one opening's names.
mixed-N₁-nrm-back : PC.IsNormal N₁
mixed-N₁-nrm-back = unsealed-isNormal prod-group (IsSubgroup.respects N₁-sub) mixed-N₁-nrm

-- S₃ × 1 as a NormalSubgroup, from one opening's names to the sealed view ...
mixed-N₁ : NormalSubgroup (Sealedᵍᵖ prod-group) 0ℓ
mixed-N₁ = sealed-normalSubgroup prod-group base-N₁ᴼ

-- ... and back to one opening's names.
mixed-N₁-back : GC.NormalSubgroup 0ℓ
mixed-N₁-back = unsealed-normalSubgroup prod-group mixed-N₁

-- The center as an IsNormalSubgroup, from one opening's names to the sealed view ...
mixed-Z : IsNormalSubgroup (Sealedᵍᵖ prod-group) 0ℓ Z
mixed-Z = sealed-isNormalSubgroup prod-group 0ℓ base-Zᴼ

-- ... and back to one opening's names.
mixed-Z-back : MC.IsNormalSubgroup Z
mixed-Z-back = unsealed-isNormalSubgroup prod-group 0ℓ mixed-Z

-- normal-conjugate-⊆ in the sealed view, at the normality moved there ...
mixed-conjugate-⊆ : (g : C) → conjugate (Sealedᵍᵖ prod-group) g N₁ ⊆ N₁
mixed-conjugate-⊆ g =
  normal-conjugate-⊆ (Sealedᵍᵖ prod-group) (IsSubgroup.respects N₁-sub) mixed-N₁-nrm g

-- ... and at S₃ × V₄, in one opening's names.
mixed-conjugate-⊆ᴳ : (g : C) → PC.conjugate g N₁ ⊆ N₁
mixed-conjugate-⊆ᴳ g = PC.normal-conjugate-⊆ (IsSubgroup.respects N₁-sub) base-N₁-nrmᴼ g

-- A conjugate by a product stays in S₃ × 1, in the sealed view ...
mixed-action : (g h x : C) → x ∈ N₁
  → conj (Sealedᵍᵖ prod-group) (mul (Sealedᵍᵖ prod-group) g h) x ∈ N₁
mixed-action g h x x∈N₁ =
  IsSubgroup.respects N₁-sub (≈sym (conj-action-∙ (Sealedᵍᵖ prod-group) g h x))
                             (mixed-N₁-nrm g {conj (Sealedᵍᵖ prod-group) h x} (mixed-N₁-nrm h {x} x∈N₁))

-- ... and at S₃ × V₄, in one opening's names.
mixed-actionᴳ : (g h x : C) → x ∈ N₁ → PC.conj (g OC.∙ h) x ∈ N₁
mixed-actionᴳ g h x x∈N₁ =
  IsSubgroup.respects N₁-sub (≈sym (PC.conj-action-∙ g h x))
                             (base-N₁-nrmᴼ g {PC.conj h x} (base-N₁-nrmᴼ h {x} x∈N₁))

------------------------------------------------------------------------------
-- Both sides in the names of two openings, one at each group.

-- The normality of S₃ × 1, from one opening's names to another's at the sealed view ...
opened-N₁-nrm : PS.IsNormal N₁
opened-N₁-nrm = sealed-isNormal prod-group (IsSubgroup.respects N₁-sub) base-N₁-nrmᴼ

-- ... and back.
opened-N₁-nrm-back : PC.IsNormal N₁
opened-N₁-nrm-back = unsealed-isNormal prod-group (IsSubgroup.respects N₁-sub) opened-N₁-nrm

-- S₃ × 1 as a NormalSubgroup, from one opening's names to another's ...
opened-N₁ : GS.NormalSubgroup 0ℓ
opened-N₁ = sealed-normalSubgroup prod-group base-N₁ᴼ

-- ... and back.
opened-N₁-back : GC.NormalSubgroup 0ℓ
opened-N₁-back = unsealed-normalSubgroup prod-group opened-N₁

-- The center as an IsNormalSubgroup, from one opening's names to another's ...
opened-Z : MS.IsNormalSubgroup Z
opened-Z = sealed-isNormalSubgroup prod-group 0ℓ base-Zᴼ

-- ... and back.
opened-Z-back : MC.IsNormalSubgroup Z
opened-Z-back = unsealed-isNormalSubgroup prod-group 0ℓ opened-Z

-- normal-conjugate-⊆ in the sealed view, in an opening's names.
opened-conjugate-⊆ : (g : C) → PS.conjugate g N₁ ⊆ N₁
opened-conjugate-⊆ g = PS.normal-conjugate-⊆ (IsSubgroup.respects N₁-sub) opened-N₁-nrm g

-- A conjugate by a product stays in S₃ × 1, in the sealed view, in an opening's names.
opened-action : (g h x : C) → x ∈ N₁ → PS.conj (g OS.∙ h) x ∈ N₁
opened-action g h x x∈N₁ =
  IsSubgroup.respects N₁-sub (≈sym (PS.conj-action-∙ g h x))
                             (opened-N₁-nrm g {PS.conj h x} (opened-N₁-nrm h {x} x∈N₁))

------------------------------------------------------------------------------
-- The control: a product of six factors through two openings of Group-Op.

module Control (K : Pred C 0ℓ) where
  module O₁ = Group-Op prod-group
  module O₂ = Group-Op prod-group

  -- 6 factors, through two openings of Group-Op.
  control₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  control₆ a b c d e f p = p
