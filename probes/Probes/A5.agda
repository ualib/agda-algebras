{-# OPTIONS --without-K --exact-split --safe #-}

-- Probes.ConcreteGroups's three openings at the alternating group A₅ of
-- the library's examples, whose product looks up a 60-by-60 table.  A module
-- of its own, since it imports a heavy module.  The `opened` probes stop at
-- six factors: at eight they exhaust a 4 GB heap.

module Probes.A5 where

open import Algebra.Bundles       using  () renaming ( Group to StdGroup )
open import Data.Fin.Base         using  ( Fin )
open import Level                 using  ( 0ℓ )
open import Relation.Unary        using  ( Pred ; _∈_ )

open import Classical.Sealed.Group                       using  ( Sealedᵍᵖ )
open import Classical.Structures.Group.Basic             using  ( module Group-Op )
open import Examples.Classical.Groups.AlternatingGroup5  using  ( a5-group )

open import Probes.Base.A5  using  ( a5-native )

module A5 (K : Pred (Fin 60) 0ℓ) where
  private C = Fin 60
  module O₁ = Group-Op a5-group
  module O₂ = Group-Op a5-group
  module B₁ = StdGroup a5-native
  module B₂ = StdGroup a5-native
  module S₁ = Group-Op (Sealedᵍᵖ a5-group)
  module S₂ = Group-Op (Sealedᵍᵖ a5-group)

  -- 4 factors, through two openings of Group-Op.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 4 factors, through two openings of the bundle.
  bundle₄ : (a b c d : C) → ((a B₁.∙ b) B₁.∙ c) B₁.∙ d ∈ K
    → ((a B₂.∙ b) B₂.∙ c) B₂.∙ d ∈ K
  bundle₄ a b c d p = p

  -- 6 factors, through two openings of the bundle.
  bundle₆ : (a b c d e f : C) → ((((a B₁.∙ b) B₁.∙ c) B₁.∙ d) B₁.∙ e) B₁.∙ f ∈ K
    → ((((a B₂.∙ b) B₂.∙ c) B₂.∙ d) B₂.∙ e) B₂.∙ f ∈ K
  bundle₆ a b c d e f p = p

  -- 8 factors, through two openings of the bundle.
  bundle₈ : (a b c d e f g h : C) → ((((((a B₁.∙ b) B₁.∙ c) B₁.∙ d) B₁.∙ e) B₁.∙ f) B₁.∙ g) B₁.∙ h ∈ K
    → ((((((a B₂.∙ b) B₂.∙ c) B₂.∙ d) B₂.∙ e) B₂.∙ f) B₂.∙ g) B₂.∙ h ∈ K
  bundle₈ a b c d e f g h p = p

  -- 4 factors, through two openings of Group-Op at the sealed view.
  sealed₄ : (a b c d : C) → ((a S₁.∙ b) S₁.∙ c) S₁.∙ d ∈ K
    → ((a S₂.∙ b) S₂.∙ c) S₂.∙ d ∈ K
  sealed₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op at the sealed view.
  sealed₆ : (a b c d e f : C) → ((((a S₁.∙ b) S₁.∙ c) S₁.∙ d) S₁.∙ e) S₁.∙ f ∈ K
    → ((((a S₂.∙ b) S₂.∙ c) S₂.∙ d) S₂.∙ e) S₂.∙ f ∈ K
  sealed₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op at the sealed view.
  sealed₈ : (a b c d e f g h : C) → ((((((a S₁.∙ b) S₁.∙ c) S₁.∙ d) S₁.∙ e) S₁.∙ f) S₁.∙ g) S₁.∙ h ∈ K
    → ((((((a S₂.∙ b) S₂.∙ c) S₂.∙ d) S₂.∙ e) S₂.∙ f) S₂.∙ g) S₂.∙ h ∈ K
  sealed₈ a b c d e f g h p = p
