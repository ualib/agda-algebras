{-# OPTIONS --without-K --exact-split --safe #-}

-- Two spellings of one product compared at one concrete instance of each
-- structure with an operations module: through two openings of the
-- structure's operations module (`opened`), and through two openings of a
-- module whose operation is the carrier's own (`own`).  At the rings, whose
-- multiplication of integers is where the cost appears, also through two
-- openings of the operations module at the sealed view (`sealed`).

module Probes.Structures where

open import Data.Bool.Base       using  ( Bool ) renaming ( _∧_ to and )
open import Data.Integer.Base    using  ( ℤ ) renaming ( _+_ to plusℤ ; _*_ to timesℤ )
open import Data.List.Base       using  ( List ) renaming ( _++_ to append )
open import Data.Nat.Base        using  ( ℕ ) renaming ( _+_ to plusℕ )
open import Data.Unit.Base       using  ( ⊤ ; tt )
open import Level                using  ( 0ℓ )
open import Relation.Unary       using  ( Pred ; _∈_ )

open import Classical.Sealed.CommutativeRing           using  ( Sealedᶜʳᵍ )
open import Classical.Sealed.Ring                      using  ( Sealedʳᵍ )
open import Classical.Structures.CommutativeMonoid     using  ( module CommutativeMonoid-Op )
open import Classical.Structures.CommutativeRing       using  ( module CommutativeRing-Op
                                                              ; commutativeRing→ring )
open import Classical.Structures.CommutativeSemigroup  using  ( module CommutativeSemigroup-Op )
open import Classical.Structures.Group.AbelianGroup    using  ( module AbelianGroup-Op )
open import Classical.Structures.Lattice.Basic         using  ( module Lattice-Op )
open import Classical.Structures.Magma                 using  ( module Magma-Op )
open import Classical.Structures.Monoid                using  ( module Monoid-Op )
open import Classical.Structures.Ring                  using  ( module Ring-Op )
open import Classical.Structures.Semigroup             using  ( module Semigroup-Op )
open import Classical.Structures.Semilattice           using  ( module Semilattice-Op )
open import Examples.Classical.CommutativeMonoid       using  ( ℕ-commutativeMonoid )
open import Examples.Classical.CommutativeRing         using  ( ℤ-commutativeRing )
open import Examples.Classical.CommutativeSemigroup    using  ( ℕ-commutativeSemigroup )
open import Examples.Classical.Groups.AbelianGroup     using  ( ℤ-abelianGroup )
open import Examples.Classical.Lattices.L2             using  ( 𝑳𝟚 )
open import Examples.Classical.Magma                   using  ( ℕ-magma )
open import Examples.Classical.Monoid                  using  ( list-monoid )
open import Examples.Classical.Semigroup               using  ( ℕ-semigroup )
open import Examples.Classical.Semilattice             using  ( Bool-meet-semilattice )

-- Modules whose one operation is the carrier's own, for two openings each.
module Ownℕ (_ : ⊤) where
  infixl 7 _∙_
  _∙_ : ℕ → ℕ → ℕ
  _∙_ = plusℕ

module OwnList (_ : ⊤) where
  infixl 7 _∙_
  _∙_ : List ℕ → List ℕ → List ℕ
  _∙_ = append

module Ownℤ+ (_ : ⊤) where
  infixl 7 _∙_
  _∙_ : ℤ → ℤ → ℤ
  _∙_ = plusℤ

module Ownℤ* (_ : ⊤) where
  infixl 7 _∙_
  _∙_ : ℤ → ℤ → ℤ
  _∙_ = timesℤ

module OwnBool (_ : ⊤) where
  infixl 7 _∙_
  _∙_ : Bool → Bool → Bool
  _∙_ = and

module Magma (K : Pred ℕ 0ℓ) where
  private C = ℕ
  module O₁ = Magma-Op ℕ-magma
  module O₂ = Magma-Op ℕ-magma
  module N₁ = Ownℕ tt
  module N₂ = Ownℕ tt

  -- 4 factors, through two openings of the operations module.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of the operations module.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of the operations module.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

  -- 4 factors, through two openings of the carrier's own operation.
  own₄ : (a b c d : C) → ((a N₁.∙ b) N₁.∙ c) N₁.∙ d ∈ K
    → ((a N₂.∙ b) N₂.∙ c) N₂.∙ d ∈ K
  own₄ a b c d p = p

  -- 6 factors, through two openings of the carrier's own operation.
  own₆ : (a b c d e f : C) → ((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f ∈ K
    → ((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f ∈ K
  own₆ a b c d e f p = p

  -- 8 factors, through two openings of the carrier's own operation.
  own₈ : (a b c d e f g h : C) → ((((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f) N₁.∙ g) N₁.∙ h ∈ K
    → ((((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f) N₂.∙ g) N₂.∙ h ∈ K
  own₈ a b c d e f g h p = p

module Semigroup (K : Pred ℕ 0ℓ) where
  private C = ℕ
  module O₁ = Semigroup-Op ℕ-semigroup
  module O₂ = Semigroup-Op ℕ-semigroup
  module N₁ = Ownℕ tt
  module N₂ = Ownℕ tt

  -- 4 factors, through two openings of the operations module.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of the operations module.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of the operations module.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

  -- 4 factors, through two openings of the carrier's own operation.
  own₄ : (a b c d : C) → ((a N₁.∙ b) N₁.∙ c) N₁.∙ d ∈ K
    → ((a N₂.∙ b) N₂.∙ c) N₂.∙ d ∈ K
  own₄ a b c d p = p

  -- 6 factors, through two openings of the carrier's own operation.
  own₆ : (a b c d e f : C) → ((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f ∈ K
    → ((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f ∈ K
  own₆ a b c d e f p = p

  -- 8 factors, through two openings of the carrier's own operation.
  own₈ : (a b c d e f g h : C) → ((((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f) N₁.∙ g) N₁.∙ h ∈ K
    → ((((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f) N₂.∙ g) N₂.∙ h ∈ K
  own₈ a b c d e f g h p = p

module CommutativeSemigroup (K : Pred ℕ 0ℓ) where
  private C = ℕ
  module O₁ = CommutativeSemigroup-Op ℕ-commutativeSemigroup
  module O₂ = CommutativeSemigroup-Op ℕ-commutativeSemigroup
  module N₁ = Ownℕ tt
  module N₂ = Ownℕ tt

  -- 4 factors, through two openings of the operations module.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of the operations module.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of the operations module.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

  -- 4 factors, through two openings of the carrier's own operation.
  own₄ : (a b c d : C) → ((a N₁.∙ b) N₁.∙ c) N₁.∙ d ∈ K
    → ((a N₂.∙ b) N₂.∙ c) N₂.∙ d ∈ K
  own₄ a b c d p = p

  -- 6 factors, through two openings of the carrier's own operation.
  own₆ : (a b c d e f : C) → ((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f ∈ K
    → ((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f ∈ K
  own₆ a b c d e f p = p

  -- 8 factors, through two openings of the carrier's own operation.
  own₈ : (a b c d e f g h : C) → ((((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f) N₁.∙ g) N₁.∙ h ∈ K
    → ((((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f) N₂.∙ g) N₂.∙ h ∈ K
  own₈ a b c d e f g h p = p

module Monoid (K : Pred (List ℕ) 0ℓ) where
  private C = (List ℕ)
  module O₁ = Monoid-Op list-monoid
  module O₂ = Monoid-Op list-monoid
  module N₁ = OwnList tt
  module N₂ = OwnList tt

  -- 4 factors, through two openings of the operations module.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of the operations module.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of the operations module.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

  -- 4 factors, through two openings of the carrier's own operation.
  own₄ : (a b c d : C) → ((a N₁.∙ b) N₁.∙ c) N₁.∙ d ∈ K
    → ((a N₂.∙ b) N₂.∙ c) N₂.∙ d ∈ K
  own₄ a b c d p = p

  -- 6 factors, through two openings of the carrier's own operation.
  own₆ : (a b c d e f : C) → ((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f ∈ K
    → ((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f ∈ K
  own₆ a b c d e f p = p

  -- 8 factors, through two openings of the carrier's own operation.
  own₈ : (a b c d e f g h : C) → ((((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f) N₁.∙ g) N₁.∙ h ∈ K
    → ((((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f) N₂.∙ g) N₂.∙ h ∈ K
  own₈ a b c d e f g h p = p

module CommutativeMonoid (K : Pred ℕ 0ℓ) where
  private C = ℕ
  module O₁ = CommutativeMonoid-Op ℕ-commutativeMonoid
  module O₂ = CommutativeMonoid-Op ℕ-commutativeMonoid
  module N₁ = Ownℕ tt
  module N₂ = Ownℕ tt

  -- 4 factors, through two openings of the operations module.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of the operations module.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of the operations module.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

  -- 4 factors, through two openings of the carrier's own operation.
  own₄ : (a b c d : C) → ((a N₁.∙ b) N₁.∙ c) N₁.∙ d ∈ K
    → ((a N₂.∙ b) N₂.∙ c) N₂.∙ d ∈ K
  own₄ a b c d p = p

  -- 6 factors, through two openings of the carrier's own operation.
  own₆ : (a b c d e f : C) → ((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f ∈ K
    → ((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f ∈ K
  own₆ a b c d e f p = p

  -- 8 factors, through two openings of the carrier's own operation.
  own₈ : (a b c d e f g h : C) → ((((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f) N₁.∙ g) N₁.∙ h ∈ K
    → ((((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f) N₂.∙ g) N₂.∙ h ∈ K
  own₈ a b c d e f g h p = p

module AbelianGroup (K : Pred ℤ 0ℓ) where
  private C = ℤ
  module O₁ = AbelianGroup-Op ℤ-abelianGroup
  module O₂ = AbelianGroup-Op ℤ-abelianGroup
  module N₁ = Ownℤ+ tt
  module N₂ = Ownℤ+ tt

  -- 4 factors, through two openings of the operations module.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of the operations module.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of the operations module.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

  -- 4 factors, through two openings of the carrier's own operation.
  own₄ : (a b c d : C) → ((a N₁.∙ b) N₁.∙ c) N₁.∙ d ∈ K
    → ((a N₂.∙ b) N₂.∙ c) N₂.∙ d ∈ K
  own₄ a b c d p = p

  -- 6 factors, through two openings of the carrier's own operation.
  own₆ : (a b c d e f : C) → ((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f ∈ K
    → ((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f ∈ K
  own₆ a b c d e f p = p

  -- 8 factors, through two openings of the carrier's own operation.
  own₈ : (a b c d e f g h : C) → ((((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f) N₁.∙ g) N₁.∙ h ∈ K
    → ((((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f) N₂.∙ g) N₂.∙ h ∈ K
  own₈ a b c d e f g h p = p

module Ring (K : Pred ℤ 0ℓ) where
  private C = ℤ
  module O₁ = Ring-Op (commutativeRing→ring ℤ-commutativeRing)
  module O₂ = Ring-Op (commutativeRing→ring ℤ-commutativeRing)
  module N₁ = Ownℤ* tt
  module N₂ = Ownℤ* tt
  module S₁ = Ring-Op (Sealedʳᵍ (commutativeRing→ring ℤ-commutativeRing))
  module S₂ = Ring-Op (Sealedʳᵍ (commutativeRing→ring ℤ-commutativeRing))

  -- 4 factors, through two openings of Ring-Op.
  opened₄ : (a b c d : C) → ((a O₁.· b) O₁.· c) O₁.· d ∈ K
    → ((a O₂.· b) O₂.· c) O₂.· d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Ring-Op.
  opened₆ : (a b c d e f : C) → ((((a O₁.· b) O₁.· c) O₁.· d) O₁.· e) O₁.· f ∈ K
    → ((((a O₂.· b) O₂.· c) O₂.· d) O₂.· e) O₂.· f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Ring-Op.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.· b) O₁.· c) O₁.· d) O₁.· e) O₁.· f) O₁.· g) O₁.· h ∈ K
    → ((((((a O₂.· b) O₂.· c) O₂.· d) O₂.· e) O₂.· f) O₂.· g) O₂.· h ∈ K
  opened₈ a b c d e f g h p = p

  -- 4 factors, through two openings of the carrier's own operation.
  own₄ : (a b c d : C) → ((a N₁.∙ b) N₁.∙ c) N₁.∙ d ∈ K
    → ((a N₂.∙ b) N₂.∙ c) N₂.∙ d ∈ K
  own₄ a b c d p = p

  -- 6 factors, through two openings of the carrier's own operation.
  own₆ : (a b c d e f : C) → ((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f ∈ K
    → ((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f ∈ K
  own₆ a b c d e f p = p

  -- 8 factors, through two openings of the carrier's own operation.
  own₈ : (a b c d e f g h : C) → ((((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f) N₁.∙ g) N₁.∙ h ∈ K
    → ((((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f) N₂.∙ g) N₂.∙ h ∈ K
  own₈ a b c d e f g h p = p

  -- 4 factors, through two openings of Ring-Op at the sealed view.
  sealed₄ : (a b c d : C) → ((a S₁.· b) S₁.· c) S₁.· d ∈ K
    → ((a S₂.· b) S₂.· c) S₂.· d ∈ K
  sealed₄ a b c d p = p

  -- 6 factors, through two openings of Ring-Op at the sealed view.
  sealed₆ : (a b c d e f : C) → ((((a S₁.· b) S₁.· c) S₁.· d) S₁.· e) S₁.· f ∈ K
    → ((((a S₂.· b) S₂.· c) S₂.· d) S₂.· e) S₂.· f ∈ K
  sealed₆ a b c d e f p = p

  -- 8 factors, through two openings of Ring-Op at the sealed view.
  sealed₈ : (a b c d e f g h : C) → ((((((a S₁.· b) S₁.· c) S₁.· d) S₁.· e) S₁.· f) S₁.· g) S₁.· h ∈ K
    → ((((((a S₂.· b) S₂.· c) S₂.· d) S₂.· e) S₂.· f) S₂.· g) S₂.· h ∈ K
  sealed₈ a b c d e f g h p = p

module CommutativeRing (K : Pred ℤ 0ℓ) where
  private C = ℤ
  module O₁ = CommutativeRing-Op ℤ-commutativeRing
  module O₂ = CommutativeRing-Op ℤ-commutativeRing
  module S₁ = CommutativeRing-Op (Sealedᶜʳᵍ ℤ-commutativeRing)
  module S₂ = CommutativeRing-Op (Sealedᶜʳᵍ ℤ-commutativeRing)

  -- 4 factors, through two openings of CommutativeRing-Op.
  opened₄ : (a b c d : C) → ((a O₁.· b) O₁.· c) O₁.· d ∈ K
    → ((a O₂.· b) O₂.· c) O₂.· d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of CommutativeRing-Op.
  opened₆ : (a b c d e f : C) → ((((a O₁.· b) O₁.· c) O₁.· d) O₁.· e) O₁.· f ∈ K
    → ((((a O₂.· b) O₂.· c) O₂.· d) O₂.· e) O₂.· f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of CommutativeRing-Op.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.· b) O₁.· c) O₁.· d) O₁.· e) O₁.· f) O₁.· g) O₁.· h ∈ K
    → ((((((a O₂.· b) O₂.· c) O₂.· d) O₂.· e) O₂.· f) O₂.· g) O₂.· h ∈ K
  opened₈ a b c d e f g h p = p

  -- 4 factors, through two openings of CommutativeRing-Op at the sealed view.
  sealed₄ : (a b c d : C) → ((a S₁.· b) S₁.· c) S₁.· d ∈ K
    → ((a S₂.· b) S₂.· c) S₂.· d ∈ K
  sealed₄ a b c d p = p

  -- 6 factors, through two openings of CommutativeRing-Op at the sealed view.
  sealed₆ : (a b c d e f : C) → ((((a S₁.· b) S₁.· c) S₁.· d) S₁.· e) S₁.· f ∈ K
    → ((((a S₂.· b) S₂.· c) S₂.· d) S₂.· e) S₂.· f ∈ K
  sealed₆ a b c d e f p = p

  -- 8 factors, through two openings of CommutativeRing-Op at the sealed view.
  sealed₈ : (a b c d e f g h : C) → ((((((a S₁.· b) S₁.· c) S₁.· d) S₁.· e) S₁.· f) S₁.· g) S₁.· h ∈ K
    → ((((((a S₂.· b) S₂.· c) S₂.· d) S₂.· e) S₂.· f) S₂.· g) S₂.· h ∈ K
  sealed₈ a b c d e f g h p = p

module Semilattice (K : Pred Bool 0ℓ) where
  private C = Bool
  module O₁ = Semilattice-Op Bool-meet-semilattice
  module O₂ = Semilattice-Op Bool-meet-semilattice
  module N₁ = OwnBool tt
  module N₂ = OwnBool tt

  -- 4 factors, through two openings of the operations module.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of the operations module.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of the operations module.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

  -- 4 factors, through two openings of the carrier's own operation.
  own₄ : (a b c d : C) → ((a N₁.∙ b) N₁.∙ c) N₁.∙ d ∈ K
    → ((a N₂.∙ b) N₂.∙ c) N₂.∙ d ∈ K
  own₄ a b c d p = p

  -- 6 factors, through two openings of the carrier's own operation.
  own₆ : (a b c d e f : C) → ((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f ∈ K
    → ((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f ∈ K
  own₆ a b c d e f p = p

  -- 8 factors, through two openings of the carrier's own operation.
  own₈ : (a b c d e f g h : C) → ((((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f) N₁.∙ g) N₁.∙ h ∈ K
    → ((((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f) N₂.∙ g) N₂.∙ h ∈ K
  own₈ a b c d e f g h p = p

module Lattice (K : Pred Bool 0ℓ) where
  private C = Bool
  module O₁ = Lattice-Op 𝑳𝟚
  module O₂ = Lattice-Op 𝑳𝟚
  module N₁ = OwnBool tt
  module N₂ = OwnBool tt

  -- 4 factors, through two openings of the operations module.
  opened₄ : (a b c d : C) → ((a O₁.∧ b) O₁.∧ c) O₁.∧ d ∈ K
    → ((a O₂.∧ b) O₂.∧ c) O₂.∧ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of the operations module.
  opened₆ : (a b c d e f : C) → ((((a O₁.∧ b) O₁.∧ c) O₁.∧ d) O₁.∧ e) O₁.∧ f ∈ K
    → ((((a O₂.∧ b) O₂.∧ c) O₂.∧ d) O₂.∧ e) O₂.∧ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of the operations module.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∧ b) O₁.∧ c) O₁.∧ d) O₁.∧ e) O₁.∧ f) O₁.∧ g) O₁.∧ h ∈ K
    → ((((((a O₂.∧ b) O₂.∧ c) O₂.∧ d) O₂.∧ e) O₂.∧ f) O₂.∧ g) O₂.∧ h ∈ K
  opened₈ a b c d e f g h p = p

  -- 4 factors, through two openings of the carrier's own operation.
  own₄ : (a b c d : C) → ((a N₁.∙ b) N₁.∙ c) N₁.∙ d ∈ K
    → ((a N₂.∙ b) N₂.∙ c) N₂.∙ d ∈ K
  own₄ a b c d p = p

  -- 6 factors, through two openings of the carrier's own operation.
  own₆ : (a b c d e f : C) → ((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f ∈ K
    → ((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f ∈ K
  own₆ a b c d e f p = p

  -- 8 factors, through two openings of the carrier's own operation.
  own₈ : (a b c d e f g h : C) → ((((((a N₁.∙ b) N₁.∙ c) N₁.∙ d) N₁.∙ e) N₁.∙ f) N₁.∙ g) N₁.∙ h ∈ K
    → ((((((a N₂.∙ b) N₂.∙ c) N₂.∙ d) N₂.∙ e) N₂.∙ f) N₂.∙ g) N₂.∙ h ∈ K
  own₈ a b c d e f g h p = p
