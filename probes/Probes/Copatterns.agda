{-# OPTIONS --without-K --exact-split --safe #-}

-- The size of the group's own term, at the permutations of the standard
-- library: the same group behind a definition by copatterns (sym-groupᶜ of
-- Probes.Base.StdPerm), whose name a reduction leaves in place, against
-- sym-group itself, through two openings of Group-Op at eight and ten
-- factors; and a check that the group defined by copatterns still computes.
-- A module of its own, since the control at ten factors is the heaviest
-- probe (Probes.ConcreteGroups.SymN stops at eight).

module Probes.Copatterns where

open import Data.Fin.Patterns     using  ( 0F ; 1F )
open import Data.Fin.Permutation  using  ( Permutation′ ; _⟨$⟩ʳ_ ; transpose )
open import Data.Nat.Base         using  ( ℕ )
open import Level                 using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality  using  ( _≡_ ; refl )
open import Relation.Unary        using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic  using  ( module Group-Op )
open import Probes.Base.StdPerm               using  ( sym-group ; sym-groupᶜ )

-- Through Group-Op at the same group behind a definition by copatterns
-- (sym-groupᶜ), whose name a reduction leaves in place.
module Copatterns {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Group-Op (sym-groupᶜ n)
  module O₂ = Group-Op (sym-groupᶜ n)

  -- 8 factors, through Group-Op at the group defined by copatterns.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

  -- 10 factors, through Group-Op at the group defined by copatterns.
  probe₁₀ : (a b c d e f g h i j : C) → ((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j ∈ K
    → ((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j ∈ K
  probe₁₀ a b c d e f g h i j p = p

-- The control for Copatterns at ten factors: Group-Op at sym-group itself
-- (Probes.ConcreteGroups.SymN stops at eight).
module Plain {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Group-Op (sym-group n)
  module O₂ = Group-Op (sym-group n)

  -- 10 factors, through Group-Op at sym-group.
  probe₁₀ : (a b c d e f g h i j : C) → ((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j ∈ K
    → ((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j ∈ K
  probe₁₀ a b c d e f g h i j p = p

-- The group defined by copatterns still computes: a transposition of
-- Fin 3, composed with itself through Group-Op, fixes 0F by refl.
module G3 = Group-Op (sym-groupᶜ 3)

-- The transposition squared fixes 0F, by refl.
computes : (transpose 0F 1F G3.∙ transpose 0F 1F) ⟨$⟩ʳ 0F ≡ 0F
computes = refl
