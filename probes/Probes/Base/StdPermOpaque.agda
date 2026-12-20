{-# OPTIONS --without-K --exact-split --safe #-}

-- The symmetric group of Probes.Base.StdPerm with its three operations
-- behind `opaque`: the same carrier, setoid, operations and laws.

module Probes.Base.StdPermOpaque where

open import Data.Fin.Permutation         using  ( Permutation′ ; _⟨$⟩ʳ_ ; _⟨$⟩ˡ_ ; _∘ₚ_ ; flip
                                                ; inverseˡ ; inverseʳ ; _≈_ )
                                         renaming ( id to idₚ )
open import Data.Nat.Base                using  ( ℕ )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.PropositionalEquality
                                         using  ( refl ; sym ; trans ; cong )

open import Classical.Structures.Group.Basic  using  ( Group ; setoidEqsToGroup )
open import Probes.Base.StdPerm               using  ( perms )

module _ {n : ℕ} where
  opaque
    -- The product, the identity and the inverse.
    mul : Permutation′ n → Permutation′ n → Permutation′ n
    mul = _∘ₚ_

    one : Permutation′ n
    one = idₚ

    inv : Permutation′ n → Permutation′ n
    inv = flip

    -- The congruences and the five laws, proved where the three unfold.
    mul-cong : {x y u v : Permutation′ n} → x ≈ y → u ≈ v → mul x u ≈ mul y v
    mul-cong {y = y} {u = u} p q i = trans (cong (u ⟨$⟩ʳ_) (p i)) (q (y ⟨$⟩ʳ i))

    inv-cong : {x y : Permutation′ n} → x ≈ y → inv x ≈ inv y
    inv-cong {x} {y} p i = trans  (cong (x ⟨$⟩ˡ_) (sym (inverseʳ y)))
                                  (trans (cong (x ⟨$⟩ˡ_) (sym (p (y ⟨$⟩ˡ i)))) (inverseˡ x))

    assoc : (a b c : Permutation′ n) → mul (mul a b) c ≈ mul a (mul b c)
    assoc a b c i = refl

    idˡ : (a : Permutation′ n) → mul one a ≈ a
    idˡ a i = refl

    idʳ : (a : Permutation′ n) → mul a one ≈ a
    idʳ a i = refl

    invˡ : (a : Permutation′ n) → mul (inv a) a ≈ one
    invˡ a i = inverseʳ a

    invʳ : (a : Permutation′ n) → mul a (inv a) ≈ one
    invʳ a i = inverseˡ a

-- The symmetric group from the opaque operations.
sym-groupᵒ : (n : ℕ) → Group 0ℓ 0ℓ
sym-groupᵒ n = setoidEqsToGroup (perms n) mul one inv
  (λ {x} {y} {u} {v} → mul-cong {n} {x} {y} {u} {v}) (λ {x} {y} → inv-cong {n} {x} {y})
  assoc idˡ idʳ invˡ invʳ
