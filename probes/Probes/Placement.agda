{-# OPTIONS --without-K --exact-split --safe #-}

-- Where the exponential growth of two openings comes from, at the
-- permutations of the standard library.  Each family changes one thing
-- against Probes.ConcreteGroups.SymN: the bundle's product written as the
-- encoding unfolds it (`pair x y 0F ∘ₚ pair x y 1F`), read off one tuple,
-- with the tuple in the first factor's place only or in the second's only,
-- or with a closure over both factors in the second place and no tuple
-- (`x ∘ₚ const y x`), each at six to twelve factors; the bundle view of the
-- group, and of its sealed view; Group-Op at the library's group from the
-- bundle, at the group built
-- from named proofs, and at a group built by setoidEqsToGroup from
-- operations that are module parameters; and one field of the product at a
-- time (its images, whose head is the last factor, and its preimages, whose
-- head is the first).  At eight factors the bundles' rows are tens of
-- milliseconds, where garbage collection alone moves a row; at ten and
-- twelve the difference between the places is plain.

module Probes.Placement where

open import Algebra.Bundles       using  () renaming ( Group to StdGroup )
open import Data.Fin.Base         using  ( Fin )
open import Data.Fin.Permutation  using  ( Permutation′ ; _⟨$⟩ʳ_ ; _⟨$⟩ˡ_ )
open import Data.Nat.Base         using  ( ℕ )
open import Level                 using  ( 0ℓ )
open import Relation.Binary.Bundles  using  ( Setoid )
open import Relation.Unary        using  ( Pred ; _∈_ )

open import Classical.Bundles.Group           using  ( ⟨_⟩ᵍᵖ )
open import Classical.Sealed.Group            using  ( Sealedᵍᵖ )
open import Classical.Structures.Group.Basic  using  ( module Group-Op ; setoidEqsToGroup )
open import Probes.Base.StdPerm               using  ( sym-group ; pair-native ; tuple-native
                                                     ; fst-native ; snd-native ; const-native
                                                     ; from-native ; sym-group-named )

-- Through a bundle whose product is pair x y 0F ∘ₚ pair x y 1F.
module Pair {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = StdGroup (pair-native n)
  module O₂ = StdGroup (pair-native n)

  -- 6 factors, through a bundle whose product is pair x y 0F ∘ₚ pair x y 1F.
  probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  probe₆ a b c d e f p = p

  -- 8 factors, through a bundle whose product is pair x y 0F ∘ₚ pair x y 1F.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

  -- 10 factors, through a bundle whose product is pair x y 0F ∘ₚ pair x y 1F.
  probe₁₀ : (a b c d e f g h i j : C) → ((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j ∈ K
    → ((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j ∈ K
  probe₁₀ a b c d e f g h i j p = p

  -- 12 factors, through a bundle whose product is pair x y 0F ∘ₚ pair x y 1F.
  probe₁₂ : (a b c d e f g h i j k l : C) → ((((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j) O₁.∙ k) O₁.∙ l ∈ K
    → ((((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j) O₂.∙ k) O₂.∙ l ∈ K
  probe₁₂ a b c d e f g h i j k l p = p

-- Through a bundle whose product reads its arguments off one tuple.
module Tuple {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = StdGroup (tuple-native n)
  module O₂ = StdGroup (tuple-native n)

  -- 6 factors, through a bundle whose product reads its arguments off one tuple.
  probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  probe₆ a b c d e f p = p

  -- 8 factors, through a bundle whose product reads its arguments off one tuple.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

  -- 10 factors, through a bundle whose product reads its arguments off one tuple.
  probe₁₀ : (a b c d e f g h i j : C) → ((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j ∈ K
    → ((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j ∈ K
  probe₁₀ a b c d e f g h i j p = p

  -- 12 factors, through a bundle whose product reads its arguments off one tuple.
  probe₁₂ : (a b c d e f g h i j k l : C) → ((((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j) O₁.∙ k) O₁.∙ l ∈ K
    → ((((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j) O₂.∙ k) O₂.∙ l ∈ K
  probe₁₂ a b c d e f g h i j k l p = p

-- Through a bundle with the tuple in the first factor's place only.
module First {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = StdGroup (fst-native n)
  module O₂ = StdGroup (fst-native n)

  -- 6 factors, through a bundle with the tuple in the first factor's place only.
  probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  probe₆ a b c d e f p = p

  -- 8 factors, through a bundle with the tuple in the first factor's place only.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

  -- 10 factors, through a bundle with the tuple in the first factor's place only.
  probe₁₀ : (a b c d e f g h i j : C) → ((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j ∈ K
    → ((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j ∈ K
  probe₁₀ a b c d e f g h i j p = p

  -- 12 factors, through a bundle with the tuple in the first factor's place only.
  probe₁₂ : (a b c d e f g h i j k l : C) → ((((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j) O₁.∙ k) O₁.∙ l ∈ K
    → ((((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j) O₂.∙ k) O₂.∙ l ∈ K
  probe₁₂ a b c d e f g h i j k l p = p

-- Through a bundle with the tuple in the second factor's place only.
module Second {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = StdGroup (snd-native n)
  module O₂ = StdGroup (snd-native n)

  -- 6 factors, through a bundle with the tuple in the second factor's place only.
  probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  probe₆ a b c d e f p = p

  -- 8 factors, through a bundle with the tuple in the second factor's place only.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

  -- 10 factors, through a bundle with the tuple in the second factor's place only.
  probe₁₀ : (a b c d e f g h i j : C) → ((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j ∈ K
    → ((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j ∈ K
  probe₁₀ a b c d e f g h i j p = p

  -- 12 factors, through a bundle with the tuple in the second factor's place only.
  probe₁₂ : (a b c d e f g h i j k l : C) → ((((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j) O₁.∙ k) O₁.∙ l ∈ K
    → ((((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j) O₂.∙ k) O₂.∙ l ∈ K
  probe₁₂ a b c d e f g h i j k l p = p

-- Through a bundle whose product is x ∘ₚ const y x.
module Const {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = StdGroup (const-native n)
  module O₂ = StdGroup (const-native n)

  -- 6 factors, through a bundle whose product is x ∘ₚ const y x.
  probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  probe₆ a b c d e f p = p

  -- 8 factors, through a bundle whose product is x ∘ₚ const y x.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

  -- 10 factors, through a bundle whose product is x ∘ₚ const y x.
  probe₁₀ : (a b c d e f g h i j : C) → ((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j ∈ K
    → ((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j ∈ K
  probe₁₀ a b c d e f g h i j p = p

  -- 12 factors, through a bundle whose product is x ∘ₚ const y x.
  probe₁₂ : (a b c d e f g h i j k l : C) → ((((((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) O₁.∙ i) O₁.∙ j) O₁.∙ k) O₁.∙ l ∈ K
    → ((((((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) O₂.∙ i) O₂.∙ j) O₂.∙ k) O₂.∙ l ∈ K
  probe₁₂ a b c d e f g h i j k l p = p

-- Through two openings of the bundle view.
module View {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = StdGroup ⟨ sym-group n ⟩ᵍᵖ
  module O₂ = StdGroup ⟨ sym-group n ⟩ᵍᵖ

  -- 6 factors, through two openings of the bundle view.
  probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  probe₆ a b c d e f p = p

  -- 8 factors, through two openings of the bundle view.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

-- Through two openings of the bundle view of the sealed view.
module SealedView {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = StdGroup ⟨ Sealedᵍᵖ (sym-group n) ⟩ᵍᵖ
  module O₂ = StdGroup ⟨ Sealedᵍᵖ (sym-group n) ⟩ᵍᵖ

  -- 6 factors, through two openings of the bundle view of the sealed view.
  probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  probe₆ a b c d e f p = p

  -- 8 factors, through two openings of the bundle view of the sealed view.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

-- Through Group-Op at the group of the bundle.
module FromBundle {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Group-Op (from-native n)
  module O₂ = Group-Op (from-native n)

  -- 6 factors, through Group-Op at the group of the bundle.
  probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  probe₆ a b c d e f p = p

  -- 8 factors, through Group-Op at the group of the bundle.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

-- Through Group-Op at the group of named proofs.
module Named {n : ℕ} (K : Pred (Permutation′ n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Group-Op (sym-group-named n)
  module O₂ = Group-Op (sym-group-named n)

  -- 6 factors, through Group-Op at the group of named proofs.
  probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
    → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
  probe₆ a b c d e f p = p

  -- 8 factors, through Group-Op at the group of named proofs.
  probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
    → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
  probe₈ a b c d e f g h p = p

-- Group-Op at a group built by setoidEqsToGroup from operations that are
-- module parameters, where nothing computes.
module Parameters (D : Setoid 0ℓ 0ℓ) where
  open Setoid D using ( _≈_ ) renaming ( Carrier to C )
  module _ (_·_ : C → C → C) (e : C) (i : C → C)
           (·-cong : ∀ {x y u v} → x ≈ y → u ≈ v → (x · u) ≈ (y · v))
           (i-cong : ∀ {x y} → x ≈ y → i x ≈ i y)
           (as : ∀ a b c → ((a · b) · c) ≈ (a · (b · c)))
           (il : ∀ a → (e · a) ≈ a) (ir : ∀ a → (a · e) ≈ a)
           (vl : ∀ a → (i a · a) ≈ e) (vr : ∀ a → (a · i a) ≈ e)
           (K : Pred C 0ℓ) where
    module O₁ = Group-Op (setoidEqsToGroup D _·_ e i ·-cong i-cong as il ir vl vr)
    module O₂ = Group-Op (setoidEqsToGroup D _·_ e i ·-cong i-cong as il ir vl vr)

    -- 6 factors, through Group-Op at a group whose operations are parameters.
    probe₆ : (a b c d e f : C) → ((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f ∈ K
      → ((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f ∈ K
    probe₆ a b c d e f p = p

    -- 8 factors, through Group-Op at a group whose operations are parameters.
    probe₈ : (a b c d e f g h : C) → ((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h ∈ K
      → ((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h ∈ K
    probe₈ a b c d e f g h p = p

-- One field of an eight-factor product at a time.
module Fields {n : ℕ} (K : Pred (Fin n) 0ℓ) where
  private C = Permutation′ n
  module O₁ = Group-Op (sym-group n)
  module O₂ = Group-Op (sym-group n)

  -- The images of the product, whose head is its last factor.
  images : (a b c d e f g h : C) (i : Fin n) → (((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) ⟨$⟩ʳ i ∈ K
    → (((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) ⟨$⟩ʳ i ∈ K
  images a b c d e f g h i p = p

  -- The preimages of the product, whose head is its first factor.
  preimages : (a b c d e f g h : C) (i : Fin n) → (((((((a O₁.∙ b) O₁.∙ c) O₁.∙ d) O₁.∙ e) O₁.∙ f) O₁.∙ g) O₁.∙ h) ⟨$⟩ˡ i ∈ K
    → (((((((a O₂.∙ b) O₂.∙ c) O₂.∙ d) O₂.∙ e) O₂.∙ f) O₂.∙ g) O₂.∙ h) ⟨$⟩ˡ i ∈ K
  preimages a b c d e f g h i p = p
