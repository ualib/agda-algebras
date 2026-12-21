{-# OPTIONS --without-K --exact-split --safe --lossy-unification #-}

-- The `opened` probes of Probes.ConcreteGroups.SymN at four and six factors,
-- checked with lossy unification (`--lossy-unification`, in this module's
-- pragma alone), which compares the arguments of two applications of one head
-- before it reduces them.  The flag makes the probes slower, not faster.

module Probes.LossyUnification where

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

  -- 4 factors, through two openings of Group-Op, with lossy unification.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op, with lossy unification.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p
