{-# OPTIONS --without-K --exact-split --safe #-}

-- Remedies that were measured and not adopted, at the permutations of the
-- standard library: the group's operations behind `opaque` (agda-groups
-- measured the same at its symmetric groups; the library's sealed views
-- generalize it); a statement given by a definition, whose body Agda checks
-- as a term and so with the copies replaced by their originals; and the
-- product with the group found by instance search, which makes no copies
-- at all but costs seconds to write out in a term.

module Probes.Remedies where

open import Data.Fin.Permutation  using  ( Permutation′ )
open import Data.Nat.Base         using  ( ℕ )
open import Data.Product.Base     using  ( Σ-syntax ; _,_ ; proj₁ )
open import Level                 using  ( 0ℓ )
open import Relation.Unary        using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic  using  ( Group ; module Group-Op )
open import Setoid.Algebras.Basic             using  ( 𝕌[_] )
open import Probes.Base.StdPerm               using  ( sym-group )
open import Probes.Base.StdPermOpaque         using  ( sym-groupᵒ )

-- Through Group-Op at the group whose operations are opaque.
module Opaque {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Group-Op (sym-groupᵒ n)
  module O₂ = Group-Op (sym-groupᵒ n)

  -- 4 factors, through Group-Op at the group of opaque operations.
  probe₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  probe₄ a b c d p = p

  -- 6 factors, through Group-Op at the group of opaque operations.
  probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  probe₆ a b c d e f p = p

  -- 8 factors, through Group-Op at the group of opaque operations.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

-- A statement given by a definition, with opened names in its body.
module Defined {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  open Group-Op (sym-group n)  using  ( _∙_ )

  -- The membership of an eight-factor product, as a definition.
  Statement : (a b c d e f g h : C) → Set
  Statement a b c d e f g h = ((((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f) ∙ g) ∙ h ∈ K

  -- The defined statement, against the product written in the term.
  defined₈ : (a b c d e f g h : C) → Statement a b c d e f g h → Σ[ x ∈ C ] x ∈ K
  defined₈ a b c d e f g h p = ((((((a ∙ b) ∙ c) ∙ d) ∙ e) ∙ f) ∙ g) ∙ h , p

-- The product, with the group found by instance search.
infixl 7 _⊙_
_⊙_ : ⦃ 𝒢 : Group 0ℓ 0ℓ ⦄ → 𝕌[ proj₁ 𝒢 ] → 𝕌[ proj₁ 𝒢 ] → 𝕌[ proj₁ 𝒢 ]
_⊙_ ⦃ 𝒢 ⦄ = Group-Op._∙_ 𝒢

-- A lemma for an arbitrary group, with the instance-found product.  Left to
-- instance search, the group in the statement is not found before Agda
-- unfolds `_⊙_`, and constraints are left not solved; so it is written out.
instance-lemma : ⦃ 𝒢 : Group 0ℓ 0ℓ ⦄ (K : Pred 𝕌[ proj₁ 𝒢 ] 0ℓ) (a b c d e f g h : 𝕌[ proj₁ 𝒢 ])
  → ((((((a ⊙ b) ⊙ c) ⊙ d) ⊙ e) ⊙ f) ⊙ g) ⊙ h ∈ K → ((((((a ⊙ b) ⊙ c) ⊙ d) ⊙ e) ⊙ f) ⊙ g) ⊙ h ∈ K
instance-lemma K a b c d e f g h p = p

-- The instance-found product at the symmetric group.
module Instances {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  instance
    𝒢 : Group 0ℓ 0ℓ
    𝒢 = sym-group n

  -- Six factors written out in the term against the statement.
  instanced₆ : (a b c d e f : C) → ((((a ⊙ b) ⊙ c) ⊙ d) ⊙ e) ⊙ f ∈ K → Σ[ x ∈ C ] x ∈ K
  instanced₆ a b c d e f p = ((((a ⊙ b) ⊙ c) ⊙ d) ⊙ e) ⊙ f , p

  -- The arbitrary-group lemma, applied at the symmetric group.
  instanced-lemma₈ : (a b c d e f g h : C) → ((((((a ⊙ b) ⊙ c) ⊙ d) ⊙ e) ⊙ f) ⊙ g) ⊙ h ∈ K → ((((((a ⊙ b) ⊙ c) ⊙ d) ⊙ e) ⊙ f) ⊙ g) ⊙ h ∈ K
  instanced-lemma₈ a b c d e f g h p = instance-lemma K a b c d e f g h p
