{-# OPTIONS --without-K --exact-split --safe #-}

-- Two openings of a group's operations, compared at one concrete group: the
-- permutations of the standard library, as a group of agda-algebras and as
-- a bundle of the standard library on the same carrier and operations.

module Probes.StdlibPermutations where

open import Algebra.Bundles              using  () renaming ( Group to StdGroup )
open import Data.Fin.Permutation         using  ( Permutation′ ; _⟨$⟩ʳ_ ; _⟨$⟩ˡ_ ; _∘ₚ_ ; flip
                                                ; inverseˡ ; inverseʳ ; _≈_ )
                                         renaming ( id to idₚ )
open import Data.Nat.Base                using  ( ℕ )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( refl ; sym ; trans ; cong )
open import Relation.Unary               using  ( Pred ; _∈_ )

open import Classical.Bundles.Group           using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic  using  ( Group ; module Group-Op ; setoidEqsToGroup )

-- The permutations of Fin n, equal when they agree at every point.
perms : ℕ → Setoid 0ℓ 0ℓ
perms n = record
  { Carrier        = Permutation′ n
  ; _≈_            = _≈_
  ; isEquivalence  = record  { refl   = λ _ → refl
                             ; sym    = λ p i → sym (p i)
                             ; trans  = λ p q i → trans (p i) (q i) }
  }

-- The symmetric group, as a group of agda-algebras.
sym-group : (n : ℕ) → Group 0ℓ 0ℓ
sym-group n = setoidEqsToGroup (perms n) _∘ₚ_ idₚ flip
  (λ {x} {y} {u} {v} p q i → trans (cong (u ⟨$⟩ʳ_) (p i)) (q (y ⟨$⟩ʳ i)))
  (λ {x} {y} p i → trans  (cong (x ⟨$⟩ˡ_) (sym (inverseʳ y)))
                          (trans (cong (x ⟨$⟩ˡ_) (sym (p (y ⟨$⟩ˡ i)))) (inverseˡ x)))
  (λ a b c i → refl) (λ a i → refl) (λ a i → refl)
  (λ a i → inverseʳ a) (λ a i → inverseˡ a)

-- The same carrier and operations, as a bundle of the standard library.
native : (n : ℕ) → StdGroup 0ℓ 0ℓ
native n = record  { Carrier = Permutation′ n ; _≈_ = _≈_ ; _∙_ = _∘ₚ_ ; ε = idₚ ; _⁻¹ = flip
                   ; isGroup = StdGroup.isGroup ⟨ sym-group n ⟩ᵍᵖ }

-- Through agda-algebras' operations.
module Encoded {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  module O₁ = Group-Op (sym-group n)
  module O₂ = Group-Op (sym-group n)
  private C = Permutation′ n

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

  seven : (a b c d e f g : C) → (((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g ∈ K
    → (((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g ∈ K
  seven a b c d e f g p = p

  eight : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  eight a b c d e f g h p = p

-- Through the bundle's fields.
module Native {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  module O₁ = StdGroup (native n)
  module O₂ = StdGroup (native n)
  private C = Permutation′ n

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

  seven : (a b c d e f g : C) → (((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g ∈ K
    → (((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g ∈ K
  seven a b c d e f g p = p

  eight : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  eight a b c d e f g h p = p
