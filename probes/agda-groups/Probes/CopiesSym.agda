{-# OPTIONS --without-K --exact-split --safe #-}

-- Scratch.Copies at a subgroup of agda-groups' Sym(m), taken as a group: a
-- product in the type of a hypothesis and the same product in the term, and
-- a lemma of one module used from another.

-- This module imports agda-groups, which agda-algebras does not depend on,
-- so `make probes` skips it.  To check it, enter the shell of a clone of
-- ualib/agda-groups with AGDA_ALGEBRAS_DIR set to the root of this checkout
-- (`AGDA_ALGEBRAS_DIR=<root> nix develop`), read `grep agda-algebras
-- .agda/libraries` (it must print this checkout, not a path in the Nix
-- store), and run, from the clone:
--
--   agda +RTS -M4G -RTS --profile=definitions -i <root>/probes/agda-groups \
--     <root>/probes/agda-groups/Probes/CopiesSym.agda
--
-- For a timing, pin the run to one performance core (`taskset -c 2 agda …`).
-- The run leaves this module's interface, `CopiesSym.agdai`, under
-- `<root>/_build`, and a second run that finds the interface prints no
-- times: delete it first (`find <root>/_build -name CopiesSym.agdai -delete`).

module Probes.CopiesSym where

open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( Σ-syntax ; _,_ )
open import Level                        using  ( Level ; 0ℓ )
open import Relation.Unary               using  ( _∈_ )

open import Classical.Structures.Group.Basic      using  ( Group ; module Group-Op )
open import Classical.Structures.Group.Subgroups  using  ( DecSubgroup )

open import Groups.Finite.Group            using  ( FiniteGroup )
open import Groups.Permutations.Symmetric  using  ( symGroup ; Sym )
open import Groups.Subgroups.Basic         using  ( module Subgroups )
open import Groups.Subgroups.Group         using  ( module AsGroup )

-- The names opened from Group-Op, and its own names in full (`mul`, `inv`).
module Probes {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ) {ℓ : Level} where
  private
    𝔾 : FiniteGroup 0ℓ 0ℓ
    𝔾 = AsGroup.asFiniteGroup (Sym m) G

    𝒢 : Group 0ℓ 0ℓ
    𝒢 = FiniteGroup.group 𝔾
  open FiniteGroup 𝔾  using  ( Carrier )
  open Subgroups 𝔾    using  ( set )
  open Group-Op 𝒢     using  ( _∙_ ; _⁻¹ )
  open Group-Op       using  () renaming ( _∙_ to mul ; _⁻¹ to inv )

  module _ (K : DecSubgroup 𝒢 ℓ) where
    -- Opened names in the type, opened names in the term.
    opened-opened : (g h : Carrier) → g ⁻¹ ∙ h ∈ set K → Σ[ x ∈ Carrier ] x ∈ set K
    opened-opened g h p = g ⁻¹ ∙ h , p

    -- Opened names in the type, the element left to Agda.
    opened-left : (g h : Carrier) → g ⁻¹ ∙ h ∈ set K → Σ[ x ∈ Carrier ] x ∈ set K
    opened-left g h p = _ , p

    -- Opened names in the type, full names in the term.
    opened-full : (g h : Carrier) → g ⁻¹ ∙ h ∈ set K → Σ[ x ∈ Carrier ] x ∈ set K
    opened-full g h p = mul 𝒢 (inv 𝒢 g) h , p

    -- Full names in the type, opened names in the term.
    full-opened : (g h : Carrier) → mul 𝒢 (inv 𝒢 g) h ∈ set K → Σ[ x ∈ Carrier ] x ∈ set K
    full-opened g h p = g ⁻¹ ∙ h , p

    -- Full names in both.
    full-full : (g h : Carrier) → mul 𝒢 (inv 𝒢 g) h ∈ set K → Σ[ x ∈ Carrier ] x ∈ set K
    full-full g h p = mul 𝒢 (inv 𝒢 g) h , p

-- A module that names the operations and states a lemma with its names.
module Names {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ) where
  private
    𝔾 : FiniteGroup 0ℓ 0ℓ
    𝔾 = AsGroup.asFiniteGroup (Sym m) G

    𝒢 : Group 0ℓ 0ℓ
    𝒢 = FiniteGroup.group 𝔾
  open FiniteGroup 𝔾  using  ( Carrier )
  open Subgroups 𝔾    using  ( set )

  infixl 7 _∙_
  infix  8 _⁻¹

  _∙_ : Carrier → Carrier → Carrier
  _∙_ = Group-Op._∙_ 𝒢

  _⁻¹ : Carrier → Carrier
  _⁻¹ = Group-Op._⁻¹ 𝒢

  -- In the module itself: its names in the type and in the term.
  own-own : ∀ {ℓ} (K : DecSubgroup 𝒢 ℓ) (g h : Carrier)
    → g ⁻¹ ∙ h ∈ set K → Σ[ x ∈ Carrier ] x ∈ set K
  own-own K g h p = g ⁻¹ ∙ h , p

  lemma : ∀ {ℓ} (K : DecSubgroup 𝒢 ℓ) (g h : Carrier) → g ⁻¹ ∙ h ∈ set K → g ⁻¹ ∙ h ∈ set K
  lemma K g h p = p

-- Another module, which uses the lemma.
module Importer {m : ℕ} (G : DecSubgroup (symGroup m) 0ℓ) {ℓ : Level} where
  private
    𝔾 : FiniteGroup 0ℓ 0ℓ
    𝔾 = AsGroup.asFiniteGroup (Sym m) G

    𝒢 : Group 0ℓ 0ℓ
    𝒢 = FiniteGroup.group 𝔾
  open FiniteGroup 𝔾  using  ( Carrier )
  open Subgroups 𝔾    using  ( set )
  open Names G        using  ( _∙_ ; _⁻¹ ; lemma )

  module _ (K : DecSubgroup 𝒢 ℓ) where
    -- Its own statement, written with the names it opened.
    use-opened : (g h : Carrier) → g ⁻¹ ∙ h ∈ set K → g ⁻¹ ∙ h ∈ set K
    use-opened g h p = lemma K g h p

    -- Its own statement, written with the other module's names in full.
    use-full : (g h : Carrier) → Names._∙_ G (Names._⁻¹ G g) h ∈ set K
      → Names._∙_ G (Names._⁻¹ G g) h ∈ set K
    use-full g h p = lemma K g h p
