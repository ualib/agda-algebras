{-# OPTIONS --without-K --exact-split --safe --call-by-name #-}

-- The `opened` probes of Probes.ConcreteGroups and Probes.A5, and the probe
-- of Probes.TwoCopies, checked with call-by-name evaluation in Agda's
-- abstract machine (`--call-by-name`, in this module's pragma alone, which
-- rechecks nothing).  The flag was added for Agda issue 4060, whose cause
-- (call-by-need, with the sharing lost when the machine's result is turned
-- back into a term) is the cause of the exponential growth here.  What the
-- flag costs where a module computes is measured by probes/flag-cost.sh.

module Probes.CallByName where

open import Data.Fin.Base         using  ( Fin )
open import Data.Fin.Permutation  using  ( Permutation′ ; _∘ₚ_ )
open import Data.Nat.Base         using  ( ℕ )
open import Data.Product.Base     using  ( _×_ ; proj₁ )
open import Function.Base         using  ( const )
open import Level                 using  ( 0ℓ )
open import Relation.Unary        using  ( Pred ; _∈_ )

open import Classical.Structures.Group.Basic             using  ( module Group-Op )
open import Examples.Classical.Groups.AlternatingGroup5  using  ( a5-group )
open import Setoid.Algebras.Basic                        using  ( 𝕌[_] )

open import Probes.Base.Concrete  using  ( prod-group ; wr-group )
open import Probes.Base.StdPerm   using  ( sym-group )

-- The permutations of the standard library (Probes.ConcreteGroups.SymN).
module SymN {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Group-Op (sym-group n)
  module O₂ = Group-Op (sym-group n)

  -- 4 factors, through two openings of Group-Op, with call-by-name.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op, with call-by-name.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op, with call-by-name.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

  -- 10 factors, through two openings of Group-Op, with call-by-name.
  opened₁₀ : (a b c d e f g h i j : C) → ((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j ∈ K
    → ((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j ∈ K
  opened₁₀ a b c d e f g h i j p = p

-- The product S₃ × V₄ of two Cayley tables (Probes.ConcreteGroups.Product).
module Product (K : Pred (Fin 6 × Fin 4) 0ℓ) where
  private C = Fin 6 × Fin 4
  module O₁ = Group-Op prod-group
  module O₂ = Group-Op prod-group

  -- 4 factors, through two openings of Group-Op, with call-by-name.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op, with call-by-name.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op, with call-by-name.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

-- The wreath product of S₃ by V₄ (Probes.ConcreteGroups.Wreath), whose
-- `opened₈` exhausts a 4 GB heap without the flag.
module Wreath (K : Pred 𝕌[ proj₁ wr-group ] 0ℓ) where
  private C = 𝕌[ proj₁ wr-group ]
  module O₁ = Group-Op wr-group
  module O₂ = Group-Op wr-group

  -- 4 factors, through two openings of Group-Op, with call-by-name.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op, with call-by-name.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op, with call-by-name.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

-- The alternating group A₅ of the library's examples (Probes.A5), whose
-- `opened₈` exhausts a 4 GB heap without the flag.
module A5 (K : Pred (Fin 60) 0ℓ) where
  private C = Fin 60
  module O₁ = Group-Op a5-group
  module O₂ = Group-Op a5-group

  -- 4 factors, through two openings of Group-Op, with call-by-name.
  opened₄ : (a b c d : C) → ((a O₁.∙ b) O₁.∙ c) O₁.∙ d ∈ K
    → ((a O₂.∙ b) O₂.∙ c) O₂.∙ d ∈ K
  opened₄ a b c d p = p

  -- 6 factors, through two openings of Group-Op, with call-by-name.
  opened₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  opened₆ a b c d e f p = p

  -- 8 factors, through two openings of Group-Op, with call-by-name.
  opened₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  opened₈ a b c d e f g h p = p

-- The module of Probes.TwoCopies: a product whose second factor is a closure
-- over both factors.
module Ops (n : ℕ) where
  infixl 7 _⊛_
  _⊛_ : Permutation′ n → Permutation′ n → Permutation′ n
  x ⊛ y = x ∘ₚ const y x

-- Probes.TwoCopies's probe at twelve factors, with call-by-name.
module TwoCopies {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Ops n
  module O₂ = Ops n

  -- 12 factors, through two applications of Ops, with call-by-name.
  probe₁₂ : (a b c d e f g h i j k l : C) → ((((((((((a O₁.⊛ b) O₁.⊛ c) O₁.⊛ d) O₁.⊛ e) O₁.⊛ f) O₁.⊛ g) O₁.⊛ h) O₁.⊛ i) O₁.⊛ j) O₁.⊛ k) O₁.⊛ l ∈ K
    → ((((((((((a O₂.⊛ b) O₂.⊛ c) O₂.⊛ d) O₂.⊛ e) O₂.⊛ f) O₂.⊛ g) O₂.⊛ h) O₂.⊛ i) O₂.⊛ j) O₂.⊛ k) O₂.⊛ l ∈ K
  probe₁₂ a b c d e f g h i j k l p = p
