{-# OPTIONS --without-K --exact-split --safe #-}

-- The subgroup probes of agda-groups' Scratch.Baseline (its issue 58) at the
-- sealed view of a subgroup of Sym(m) taken as a group: a product written
-- through one opening of the group's operations, given where the same product
-- through another opening is expected; and agda-algebras' lemmas on cosets,
-- applied between such memberships, their elements given and implicit.

-- This module imports agda-groups, which agda-algebras does not depend on,
-- so `make probes` skips it.  To check it, enter the shell of a clone of
-- ualib/agda-groups with AGDA_ALGEBRAS_DIR set to the root of this checkout
-- (`AGDA_ALGEBRAS_DIR=<root> nix develop`), read `grep agda-algebras
-- .agda/libraries` (it must print this checkout, not a path in the Nix
-- store), and run, from the clone:
--
--   agda +RTS -M4G -RTS --profile=definitions -i <root>/probes/agda-groups \
--     <root>/probes/agda-groups/Probes/SealedBaseline.agda
--
-- For a timing, pin the run to one performance core (`taskset -c 2 agda …`).
-- The run leaves this module's interface, `SealedBaseline.agdai`, under
-- `<root>/_build`, and a second run that finds the interface prints no
-- times: delete it first (`find <root>/_build -name SealedBaseline.agdai -delete`).

module Probes.SealedBaseline where

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Cosets     using  ( module Coset )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup ; IsSubgroup )
open import Setoid.Algebras.Basic                 using  ( 𝕌[_] )

open import Classical.Sealed.Group               using  ( Sealedᵍᵖ )
open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Subgroups.Group         using  ( module AsGroup )
open import Groups.Permutations.Symmetric  using  ( symGroup ; Sym )

-- In a subgroup of it, as a group.
module InSubgroup {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ)
                  (K : Pred 𝕌[ proj₁ (Sealedᵍᵖ (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G))) ] 0ℓ)
                  (isK : IsSubgroup (Sealedᵍᵖ (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G))) K) where
  private 𝒢 = Sealedᵍᵖ (FiniteGroup.group (AsGroup.asFiniteGroup (Sym m) G))
  module O₁ = Group-Op 𝒢
  module O₂ = Group-Op 𝒢
  private C = 𝕌[ proj₁ 𝒢 ]

  -- A product through one opening, where the other's is expected.
  two : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (a O₂.⁻¹) O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  -- agda-algebras' lemmas on left cosets, between memberships.
  open Coset 𝒢 K isK  using  ( ∼-sym ; ∼-trans ; ∼-congˡ )

  sym-given : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-given a b = ∼-sym {a} {b}

  sym-implicit : (a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ a ∈ K
  sym-implicit a b = ∼-sym

  trans-implicit : (a b c : C) → (a O₁.⁻¹) O₁.∙ b ∈ K → (b O₁.⁻¹) O₁.∙ c ∈ K
    → (a O₁.⁻¹) O₁.∙ c ∈ K
  trans-implicit a b c = ∼-trans

  cong-implicit : (g a b : C) → (a O₁.⁻¹) O₁.∙ b ∈ K
    → ((g O₁.∙ a) O₁.⁻¹) O₁.∙ (g O₁.∙ b) ∈ K
  cong-implicit g a b = ∼-congˡ g
