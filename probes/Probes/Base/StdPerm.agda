{-# OPTIONS --without-K --exact-split --safe #-}

-- The permutations of the standard library as a group of agda-algebras
-- (setoidEqsToGroup) and as a standard-library bundle on the same carrier
-- and operations: Probes.StdlibPermutations's two groups, in a module of
-- their own so that a probe module checks nothing else.

module Probes.Base.StdPerm where

open import Algebra.Bundles              using  () renaming ( Group to StdGroup )
open import Data.Fin.Permutation         using  ( Permutation′ ; _⟨$⟩ʳ_ ; _⟨$⟩ˡ_ ; _∘ₚ_ ; flip
                                                ; inverseˡ ; inverseʳ ; _≈_ )
                                         renaming ( id to idₚ )
open import Data.Fin.Patterns            using  ( 0F ; 1F )
open import Data.Nat.Base                using  ( ℕ )
open import Data.Product.Base            using  ( proj₁ ; proj₂ )
open import Function.Base                using  ( const )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( refl ; sym ; trans ; cong )

open import Classical.Bundles.Group           using  ( ⟨_⟩ᵍᵖ ; ⟪_⟫ᵍᵖ )
open import Classical.Operations              using  ( pair )
open import Classical.Structures.Group.Basic  using  ( Group ; setoidEqsToGroup )

-- The permutations of Fin n, equal when they agree at every point.
perms : ℕ → Setoid 0ℓ 0ℓ
perms n = record
  { Carrier        = Permutation′ n
  ; _≈_            = _≈_
  ; isEquivalence  = record  { refl   = λ _ → refl
                             ; sym    = λ p i → sym (p i)
                             ; trans  = λ p q i → trans (p i) (q i) }
  }

-- The symmetric group, as a group of agda-algebras (the issue's definition,
-- unchanged).
sym-group : (n : ℕ) → Group 0ℓ 0ℓ
sym-group n = setoidEqsToGroup (perms n) _∘ₚ_ idₚ flip
  (λ {x} {y} {u} {v} p q i → trans (cong (u ⟨$⟩ʳ_) (p i)) (q (y ⟨$⟩ʳ i)))
  (λ {x} {y} p i → trans  (cong (x ⟨$⟩ˡ_) (sym (inverseʳ y)))
                          (trans (cong (x ⟨$⟩ˡ_) (sym (p (y ⟨$⟩ˡ i)))) (inverseˡ x)))
  (λ a b c i → refl) (λ a i → refl) (λ a i → refl)
  (λ a i → inverseʳ a) (λ a i → inverseˡ a)

-- The same group behind a definition by copatterns: its two components are
-- those of `sym-group`, so it computes as `sym-group` does, but a reduction
-- that meets `sym-groupᶜ n` leaves the name in place until a component is
-- taken.
sym-groupᶜ : (n : ℕ) → Group 0ℓ 0ℓ
proj₁ (sym-groupᶜ n) = proj₁ (sym-group n)
proj₂ (sym-groupᶜ n) = proj₂ (sym-group n)

-- The same carrier and operations, as a bundle of the standard library.
native : (n : ℕ) → StdGroup 0ℓ 0ℓ
native n = record  { Carrier = Permutation′ n ; _≈_ = _≈_ ; _∙_ = _∘ₚ_ ; ε = idₚ ; _⁻¹ = flip
                   ; isGroup = StdGroup.isGroup ⟨ sym-group n ⟩ᵍᵖ }

-- A bundle whose product is the encoding's unfolding of `x ∙ y`, written
-- with `pair`: the same carrier, operations and laws as `native`.
pair-native : (n : ℕ) → StdGroup 0ℓ 0ℓ
pair-native n = record  { Carrier = Permutation′ n ; _≈_ = _≈_
                        ; _∙_ = λ x y → pair x y 0F ∘ₚ pair x y 1F ; ε = idₚ ; _⁻¹ = flip
                        ; isGroup = StdGroup.isGroup ⟨ sym-group n ⟩ᵍᵖ }

-- A bundle whose product reads its two arguments off one tuple, as the
-- interpretation of `setoidEqsToGroup` does.
tuple-native : (n : ℕ) → StdGroup 0ℓ 0ℓ
tuple-native n = record  { Carrier = Permutation′ n ; _≈_ = _≈_
                         ; _∙_ = λ x y → (λ t → t 0F ∘ₚ t 1F) (pair x y) ; ε = idₚ ; _⁻¹ = flip
                         ; isGroup = StdGroup.isGroup ⟨ sym-group n ⟩ᵍᵖ }

-- Bundles whose product holds a tuple in one place only: in the first
-- factor's place (`fst-native`), or in the second's (`snd-native`); and one
-- whose second place is a closure over both factors that returns the second
-- (`const-native`).
fst-native : (n : ℕ) → StdGroup 0ℓ 0ℓ
fst-native n = record  { Carrier = Permutation′ n ; _≈_ = _≈_
                       ; _∙_ = λ x y → pair x y 0F ∘ₚ y ; ε = idₚ ; _⁻¹ = flip
                       ; isGroup = StdGroup.isGroup ⟨ sym-group n ⟩ᵍᵖ }

snd-native : (n : ℕ) → StdGroup 0ℓ 0ℓ
snd-native n = record  { Carrier = Permutation′ n ; _≈_ = _≈_
                       ; _∙_ = λ x y → x ∘ₚ pair x y 1F ; ε = idₚ ; _⁻¹ = flip
                       ; isGroup = StdGroup.isGroup ⟨ sym-group n ⟩ᵍᵖ }

const-native : (n : ℕ) → StdGroup 0ℓ 0ℓ
const-native n = record  { Carrier = Permutation′ n ; _≈_ = _≈_
                         ; _∙_ = λ x y → x ∘ₚ const y x ; ε = idₚ ; _⁻¹ = flip
                         ; isGroup = StdGroup.isGroup ⟨ sym-group n ⟩ᵍᵖ }

-- The library's group from a bundle, at `native`.
from-native : (n : ℕ) → Group 0ℓ 0ℓ
from-native n = ⟪ native n ⟫ᵍᵖ

-- The congruence of the product, named.
∘ₚ-cong : {n : ℕ} {x y u v : Permutation′ n} → x ≈ y → u ≈ v → (x ∘ₚ u) ≈ (y ∘ₚ v)
∘ₚ-cong {y = y} {u = u} p q i = trans (cong (u ⟨$⟩ʳ_) (p i)) (q (y ⟨$⟩ʳ i))

-- The congruence of the inverse, named.
flip-cong : {n : ℕ} {x y : Permutation′ n} → x ≈ y → flip x ≈ flip y
flip-cong {x = x} {y} p i = trans  (cong (x ⟨$⟩ˡ_) (sym (inverseʳ y)))
                                   (trans (cong (x ⟨$⟩ˡ_) (sym (p (y ⟨$⟩ˡ i)))) (inverseˡ x))

-- The five laws, named.
∘ₚ-assoc : {n : ℕ} (a b c : Permutation′ n) → ((a ∘ₚ b) ∘ₚ c) ≈ (a ∘ₚ (b ∘ₚ c))
∘ₚ-assoc a b c i = refl

∘ₚ-idˡ : {n : ℕ} (a : Permutation′ n) → (idₚ ∘ₚ a) ≈ a
∘ₚ-idˡ a i = refl

∘ₚ-idʳ : {n : ℕ} (a : Permutation′ n) → (a ∘ₚ idₚ) ≈ a
∘ₚ-idʳ a i = refl

∘ₚ-invˡ : {n : ℕ} (a : Permutation′ n) → (flip a ∘ₚ a) ≈ idₚ
∘ₚ-invˡ a i = inverseʳ a

∘ₚ-invʳ : {n : ℕ} (a : Permutation′ n) → (a ∘ₚ flip a) ≈ idₚ
∘ₚ-invʳ a i = inverseˡ a

-- The symmetric group from the named proofs: the same carrier, operations
-- and laws as `sym-group`.
sym-group-named : (n : ℕ) → Group 0ℓ 0ℓ
sym-group-named n = setoidEqsToGroup (perms n) _∘ₚ_ idₚ flip
  (λ {x} {y} {u} {v} → ∘ₚ-cong {n} {x} {y} {u} {v}) (λ {x} {y} → flip-cong {n} {x} {y})
  ∘ₚ-assoc ∘ₚ-idˡ ∘ₚ-idʳ ∘ₚ-invˡ ∘ₚ-invʳ
