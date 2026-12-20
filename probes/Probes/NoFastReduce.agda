{-# OPTIONS --without-K --exact-split --safe --no-fast-reduce #-}

-- The `opened` probes of Probes.ConcreteGroups.SymN, checked with Agda's
-- abstract machine for reduction turned off (`--no-fast-reduce`, in this
-- module's pragma alone: on the command line it makes Agda check the
-- standard library again).  The cost of two openings disappears; the flag is
-- an instrument, not a remedy, since a module that evaluates checks about
-- twice as slowly with it.

module Probes.NoFastReduce where

open import Data.Fin.Permutation  using  ( Permutation′ )
open import Data.Nat.Base         using  ( ℕ )
open import Level                 using  ( 0ℓ )
open import Relation.Unary        using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic  using  ( module Group-Op )
open import Probes.Base.StdPerm               using  ( sym-group )

module SymN {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Group-Op (sym-group n)
  module O₂ = Group-Op (sym-group n)

  -- 4 factors, through two openings of Group-Op, with no fast reduction.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op, with no fast reduction.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op, with no fast reduction.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p
