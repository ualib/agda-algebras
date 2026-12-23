{-# OPTIONS --without-K --exact-split --safe #-}

-- Two module applications of one definition, compared at the standard
-- library's permutations: the product's second factor is a closure over
-- both factors (`const y x`), so the abstract machine's result keeps the
-- evaluated first factor in the second factor's place.

module Probes.TwoCopies where

open import Data.Fin.Permutation  using  ( Permutation′ ; _∘ₚ_ )
open import Data.Nat.Base         using  ( ℕ )
open import Function.Base         using  ( const )
open import Level                 using  ( 0ℓ )
open import Relation.Unary        using  ( Pred ; _∈_ )

module Ops (n : ℕ) where
  infixl 7 _⊛_
  _⊛_ : Permutation′ n → Permutation′ n → Permutation′ n
  x ⊛ y = x ∘ₚ const y x

  -- The control: the same product with nothing else in its second place.
  infixl 7 _⊙_
  _⊙_ : Permutation′ n → Permutation′ n → Permutation′ n
  x ⊙ y = x ∘ₚ y

module _ {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  module O₁ = Ops n
  module O₂ = Ops n
  private C = Permutation′ n

  probe6 : (a b c d e f : C) → ((((a O₁.⊛ b) O₁.⊛ c) O₁.⊛ d) O₁.⊛ e) O₁.⊛ f ∈ K
    → ((((a O₂.⊛ b) O₂.⊛ c) O₂.⊛ d) O₂.⊛ e) O₂.⊛ f ∈ K
  probe6 a b c d e f p = p

  probe8 : (a b c d e f g h : C) → ((((((a O₁.⊛ b) O₁.⊛ c) O₁.⊛ d) O₁.⊛ e) O₁.⊛ f) O₁.⊛ g) O₁.⊛ h ∈ K
    → ((((((a O₂.⊛ b) O₂.⊛ c) O₂.⊛ d) O₂.⊛ e) O₂.⊛ f) O₂.⊛ g) O₂.⊛ h ∈ K
  probe8 a b c d e f g h p = p

  probe10 : (a b c d e f g h i j : C) → ((((((((a O₁.⊛ b) O₁.⊛ c) O₁.⊛ d) O₁.⊛ e) O₁.⊛ f) O₁.⊛ g) O₁.⊛ h) O₁.⊛ i) O₁.⊛ j ∈ K
    → ((((((((a O₂.⊛ b) O₂.⊛ c) O₂.⊛ d) O₂.⊛ e) O₂.⊛ f) O₂.⊛ g) O₂.⊛ h) O₂.⊛ i) O₂.⊛ j ∈ K
  probe10 a b c d e f g h i j p = p

  probe12 : (a b c d e f g h i j k l : C) → ((((((((((a O₁.⊛ b) O₁.⊛ c) O₁.⊛ d) O₁.⊛ e) O₁.⊛ f) O₁.⊛ g) O₁.⊛ h) O₁.⊛ i) O₁.⊛ j) O₁.⊛ k) O₁.⊛ l ∈ K
    → ((((((((((a O₂.⊛ b) O₂.⊛ c) O₂.⊛ d) O₂.⊛ e) O₂.⊛ f) O₂.⊛ g) O₂.⊛ h) O₂.⊛ i) O₂.⊛ j) O₂.⊛ k) O₂.⊛ l ∈ K
  probe12 a b c d e f g h i j k l p = p

  control12 : (a b c d e f g h i j k l : C) → ((((((((((a O₁.⊙ b) O₁.⊙ c) O₁.⊙ d) O₁.⊙ e) O₁.⊙ f) O₁.⊙ g) O₁.⊙ h) O₁.⊙ i) O₁.⊙ j) O₁.⊙ k) O₁.⊙ l ∈ K
    → ((((((((((a O₂.⊙ b) O₂.⊙ c) O₂.⊙ d) O₂.⊙ e) O₂.⊙ f) O₂.⊙ g) O₂.⊙ h) O₂.⊙ i) O₂.⊙ j) O₂.⊙ k) O₂.⊙ l ∈ K
  control12 a b c d e f g h i j k l p = p
