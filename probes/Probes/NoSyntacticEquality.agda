{-# OPTIONS --without-K --exact-split --safe --no-syntactic-equality #-}

-- The `opened` probes of Probes.ConcreteGroups.SymN, checked with the
-- syntactic-equality check of Agda's conversion checker turned off
-- (`--no-syntactic-equality`, in this module's pragma alone).  The check is
-- what walks the large term that the reduction returns.  The flag is an
-- instrument, not a remedy: it turns the check off for every comparison in
-- the module, identical terms included.

module Probes.NoSyntacticEquality where

open import Data.Fin.Permutation  using  ( Permutation′ )
open import Data.Nat.Base         using  ( ℕ )
open import Level                 using  ( 0ℓ )
open import Relation.Unary        using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic  using  ( module Group-Op )
open import Probes.Base.StdPerm               using  ( sym-group )

-- The permutations of the standard library (Probes.ConcreteGroups.SymN).
module SymN {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Group-Op (sym-group n)
  module O₂ = Group-Op (sym-group n)

  -- 4 factors, through two openings of Group-Op, with no syntactic-equality check.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op, with no syntactic-equality check.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op, with no syntactic-equality check.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p
