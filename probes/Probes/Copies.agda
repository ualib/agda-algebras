{-# OPTIONS --without-K --exact-split --safe #-}

-- A product in the type of a hypothesis, and the same product written again
-- in the term: with names opened from Group-Op (copies), with Group-Op's own
-- names in full, and with names that the module defines.  The group is the
-- permutations of the standard library, made a group by setoidEqsToGroup.

module Probes.Copies where

open import Data.Fin.Permutation         using  ( Permutation′ ; _⟨$⟩ʳ_ ; _⟨$⟩ˡ_ ; _∘ₚ_ ; flip
                                                ; inverseˡ ; inverseʳ ; _≈_ )
                                         renaming ( id to idₚ )
open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( Σ-syntax ; _,_ )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( refl ; sym ; trans ; cong )
open import Relation.Unary               using  ( Pred ; _∈_ )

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

-- The names opened from Group-Op, and its own names in full (`mul`).
module Probes {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private
    C = Permutation′ n
    𝒢 = sym-group n
  open Group-Op 𝒢  using  ( _∙_ )
  open Group-Op    using  () renaming ( _∙_ to mul )

  -- Opened names in the type, opened names in the term.
  opened-opened₆ : (a b c d e f : C) → ((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f ∈ K → Σ[ x ∈ C ] x ∈ K
  opened-opened₆ a b c d e f p = ((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f , p

  -- Opened names in the type, the element left to Agda.
  opened-left₆ : (a b c d e f : C) → ((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f ∈ K → Σ[ x ∈ C ] x ∈ K
  opened-left₆ a b c d e f p = _ , p

  -- Opened names in the type, full names in the term.
  opened-full₆ : (a b c d e f : C) → ((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f ∈ K → Σ[ x ∈ C ] x ∈ K
  opened-full₆ a b c d e f p = mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e) f , p

  -- Full names in the type, opened names in the term.
  full-opened₆ : (a b c d e f : C) → mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e) f ∈ K
    → Σ[ x ∈ C ] x ∈ K
  full-opened₆ a b c d e f p = ((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f , p

  -- Full names in both.
  full-full₆ : (a b c d e f : C) → mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e) f ∈ K
    → Σ[ x ∈ C ] x ∈ K
  full-full₆ a b c d e f p = mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e) f , p

  -- Opened names in the type, opened names in the term.
  opened-opened₈ : (a b c d e f g h : C) → ((((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f) ∙ g) ∙ h ∈ K → Σ[ x ∈ C ] x ∈ K
  opened-opened₈ a b c d e f g h p = ((((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f) ∙ g) ∙ h , p

  -- Opened names in the type, the element left to Agda.
  opened-left₈ : (a b c d e f g h : C) → ((((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f) ∙ g) ∙ h ∈ K → Σ[ x ∈ C ] x ∈ K
  opened-left₈ a b c d e f g h p = _ , p

  -- Opened names in the type, full names in the term.
  opened-full₈ : (a b c d e f g h : C) → ((((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f) ∙ g) ∙ h ∈ K → Σ[ x ∈ C ] x ∈ K
  opened-full₈ a b c d e f g h p = mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e) f) g) h , p

  -- Full names in the type, opened names in the term.
  full-opened₈ : (a b c d e f g h : C) → mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e) f) g) h ∈ K
    → Σ[ x ∈ C ] x ∈ K
  full-opened₈ a b c d e f g h p = ((((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f) ∙ g) ∙ h , p

  -- Full names in both.
  full-full₈ : (a b c d e f g h : C) → mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e) f) g) h ∈ K
    → Σ[ x ∈ C ] x ∈ K
  full-full₈ a b c d e f g h p = mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 (mul 𝒢 a b) c) d) e) f) g) h , p

-- Names that the module defines.
module Own {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private
    C = Permutation′ n
    𝒢 = sym-group n

  _·_ : C → C → C
  _·_ = Group-Op._∙_ 𝒢

  own-own₆ : (a b c d e f : C) → ((((a · b) · c) · d) · e) · f ∈ K → Σ[ x ∈ C ] x ∈ K
  own-own₆ a b c d e f p = ((((a · b) · c) · d) · e) · f , p

  own-own₈ : (a b c d e f g h : C) → ((((((a · b) · c) · d) · e) · f) · g) · h ∈ K → Σ[ x ∈ C ] x ∈ K
  own-own₈ a b c d e f g h p = ((((((a · b) · c) · d) · e) · f) · g) · h , p
