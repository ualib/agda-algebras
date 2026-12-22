{-# OPTIONS --without-K --exact-split --safe #-}

-- Two openings of a group's operations, compared at agda-groups' Sym(n): as
-- a group of agda-algebras, and as a bundle of the standard library on the
-- same carrier and operations.

-- This module imports agda-groups, which agda-algebras does not depend on,
-- so `make probes` skips it.  To check it, enter the shell of a clone of
-- ualib/agda-groups with AGDA_ALGEBRAS_DIR set to the root of this checkout
-- (`AGDA_ALGEBRAS_DIR=<root> nix develop`), read `grep agda-algebras
-- .agda/libraries` (it must print this checkout, not a path in the Nix
-- store), and run, from the clone:
--
--   agda +RTS -M4G -RTS --profile=definitions -i <root>/probes/agda-groups \
--     <root>/probes/agda-groups/Probes/Encoding.agda
--
-- For a timing, pin the run to one performance core (`taskset -c 2 agda …`).
-- The run leaves this module's interface, `Encoding.agdai`, under
-- `<root>/_build`, and a second run that finds the interface prints no
-- times: delete it first (`find <root>/_build -name Encoding.agdai -delete`).

module Probes.Encoding where

open import Algebra.Bundles              using  () renaming ( Group to StdGroup )
open import Data.Nat.Base                using  ( ℕ )
open import Level                        using  ( 0ℓ )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Bundles.Group           using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic  using  ( module Group-Op )

open import Groups.Permutations.Symmetric  using  ( symGroup ; Perm ; _∘ₚ_ ; idₚ ; _⁻¹ ; _≈_ )

-- The carrier and operations of Sym(n), as a bundle of the standard library.
native : (n : ℕ) → StdGroup 0ℓ 0ℓ
native n = record  { Carrier = Perm n ; _≈_ = _≈_ ; _∙_ = _∘ₚ_ ; ε = idₚ ; _⁻¹ = _⁻¹
                   ; isGroup = StdGroup.isGroup ⟨ symGroup n ⟩ᵍᵖ }

-- Through agda-algebras' operations.
module Encoded {n : ℕ} (K : Pred (Perm n) 0ℓ) where
  module O₁ = Group-Op (symGroup n)
  module O₂ = Group-Op (symGroup n)
  private C = Perm n

  two : (a b : C) → a O₁.∙ b ∈ K
    → a O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K
    → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  six : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  six a b c d e f p = p

-- Through the bundle's fields.
module Native {n : ℕ} (K : Pred (Perm n) 0ℓ) where
  module O₁ = StdGroup (native n)
  module O₂ = StdGroup (native n)
  private C = Perm n

  two : (a b : C) → a O₁.∙ b ∈ K
    → a O₂.∙ b ∈ K
  two a b p = p

  three : (a b c : C) → (a O₁.∙ b) O₁.∙ c ∈ K
    → (a O₂.∙ b) O₂.∙ c ∈ K
  three a b c p = p

  four : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  four a b c d p = p

  five : (a b c d e : C) → (((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e ∈ K
    → (((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e ∈ K
  five a b c d e p = p

  six : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  six a b c d e f p = p
