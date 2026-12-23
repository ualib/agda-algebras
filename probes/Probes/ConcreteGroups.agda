{-# OPTIONS --without-K --exact-split --safe #-}

-- Two spellings of one product compared at each of the library's concrete
-- groups.  For a variable predicate K, each probe takes a proof that a
-- product of k factors, written with one opening's names, lies in K, and
-- returns it where the same membership with another opening's names is
-- expected.  The openings are of Group-Op at the group (`opened`), of a
-- standard-library bundle on the same carrier whose product is the
-- carrier's own (`bundle`), and of Group-Op at the group's sealed view
-- (`sealed`).  The wreath product's `opened` stops at six factors: at eight
-- it exhausts a 4 GB heap.

module Probes.ConcreteGroups where

open import Algebra.Bundles       using  () renaming ( Group to StdGroup )
open import Data.Fin.Base         using  ( Fin )
open import Data.Fin.Permutation  using  ( Permutation′ )
open import Data.Integer.Base     using  ( ℤ )
open import Data.Nat.Base         using  ( ℕ )
open import Data.Product.Base     using  ( _×_ ; proj₁ )
open import Level                 using  ( 0ℓ )
open import Relation.Unary        using  ( Pred ; _∈_ )

open import Classical.Sealed.Group                     using  ( Sealedᵍᵖ )
open import Classical.Structures.Group.Basic           using  ( module Group-Op )
open import Examples.Classical.Groups.CyclicGroup      using  ( ℤ-group )
open import Examples.Classical.Groups.KleinFourGroup   using  ( v4-group )
open import Examples.Classical.Groups.SymmetricGroup3  using  ( s3-group )
open import Setoid.Algebras.Basic                      using  ( 𝕌[_] )

open import Probes.Base.Concrete  using  ( s3-native ; v4-native ; ℤ-native ; prod-group ; prod-native
                                         ; pow-group ; pow-native ; wr-group ; wr-native )
open import Probes.Base.StdPerm   using  ( sym-group ; native )

-- The permutations of the standard library (Probes.Base.StdPerm).
module SymN {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Group-Op (sym-group n)
  module O₂ = Group-Op (sym-group n)
  module B₁ = StdGroup (native n)
  module B₂ = StdGroup (native n)
  module S₁ = Group-Op (Sealedᵍᵖ (sym-group n))
  module S₂ = Group-Op (Sealedᵍᵖ (sym-group n))

  -- 4 factors, through two openings of Group-Op.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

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

-- S₃, by its Cayley table.
module S3 (K : Pred (Fin 6) 0ℓ) where
  private C = Fin 6
  module O₁ = Group-Op s3-group
  module O₂ = Group-Op s3-group
  module B₁ = StdGroup s3-native
  module B₂ = StdGroup s3-native
  module S₁ = Group-Op (Sealedᵍᵖ s3-group)
  module S₂ = Group-Op (Sealedᵍᵖ s3-group)

  -- 4 factors, through two openings of Group-Op.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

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

-- V₄, by its Cayley table.
module V4 (K : Pred (Fin 4) 0ℓ) where
  private C = Fin 4
  module O₁ = Group-Op v4-group
  module O₂ = Group-Op v4-group
  module B₁ = StdGroup v4-native
  module B₂ = StdGroup v4-native
  module S₁ = Group-Op (Sealedᵍᵖ v4-group)
  module S₂ = Group-Op (Sealedᵍᵖ v4-group)

  -- 4 factors, through two openings of Group-Op.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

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

-- The integers under addition.
module Integers (K : Pred ℤ 0ℓ) where
  private C = ℤ
  module O₁ = Group-Op ℤ-group
  module O₂ = Group-Op ℤ-group
  module B₁ = StdGroup ℤ-native
  module B₂ = StdGroup ℤ-native
  module S₁ = Group-Op (Sealedᵍᵖ ℤ-group)
  module S₂ = Group-Op (Sealedᵍᵖ ℤ-group)

  -- 4 factors, through two openings of Group-Op.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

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

-- The product S₃ × V₄.
module Product (K : Pred (Fin 6 × Fin 4) 0ℓ) where
  private C = Fin 6 × Fin 4
  module O₁ = Group-Op prod-group
  module O₂ = Group-Op prod-group
  module B₁ = StdGroup prod-native
  module B₂ = StdGroup prod-native
  module S₁ = Group-Op (Sealedᵍᵖ prod-group)
  module S₂ = Group-Op (Sealedᵍᵖ prod-group)

  -- 4 factors, through two openings of Group-Op.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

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

-- The power S₃².
module Power (K : Pred (Fin 2 → Fin 6) 0ℓ) where
  private C = Fin 2 → Fin 6
  module O₁ = Group-Op pow-group
  module O₂ = Group-Op pow-group
  module B₁ = StdGroup pow-native
  module B₂ = StdGroup pow-native
  module S₁ = Group-Op (Sealedᵍᵖ pow-group)
  module S₂ = Group-Op (Sealedᵍᵖ pow-group)

  -- 4 factors, through two openings of Group-Op.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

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

-- The wreath product of S₃ by V₄ acting trivially on Fin 2.
module Wreath (K : Pred 𝕌[ proj₁ wr-group ] 0ℓ) where
  private C = 𝕌[ proj₁ wr-group ]
  module O₁ = Group-Op wr-group
  module O₂ = Group-Op wr-group
  module B₁ = StdGroup wr-native
  module B₂ = StdGroup wr-native
  module S₁ = Group-Op (Sealedᵍᵖ wr-group)
  module S₂ = Group-Op (Sealedᵍᵖ wr-group)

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
