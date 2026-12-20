{-# OPTIONS --without-K --exact-split --safe #-}

-- The library's concrete groups, each beside a standard-library bundle on
-- the same carrier, equality and operations whose product is the carrier's
-- own (its `isGroup` is the one of the bundle view): S₃ and V₄ (Cayley
-- tables), ℤ, the product S₃ × V₄, the power S₃², and the wreath product of
-- S₃ by V₄ acting trivially on Fin 2.

module Probes.Base.Concrete where

open import Algebra.Bundles              using  () renaming ( Group to StdGroup )
open import Data.Fin.Base                using  ( Fin )
open import Data.Integer.Base            using  ( ℤ ; _+_ ; -_ ; 0ℤ )
open import Data.Product.Base            using  ( _×_ ; _,_ ; proj₁ ; proj₂ )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )
open import Relation.Binary.PropositionalEquality
                                         using  ( refl )

open import Classical.Bundles.Group                 using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic        using  ( Group ; module Group-Op )
open import Classical.Structures.Group.IndexAction  using  ( RightAction )
open import Classical.Structures.Group.Power        using  ( _^ᵍ_ )
open import Classical.Structures.Group.Product      using  ( _×ᵍ_ )
open import Classical.Structures.Group.Wreath       using  ( _≀ᵍ_ ; module WreathProduct )
open import Examples.Classical.Groups.CyclicGroup      using  ( ℤ-group )
open import Examples.Classical.Groups.KleinFourGroup   using  ( v4-group ; v4-inv )
                                                       renaming ( _·_ to _·ᵛ_ )
open import Examples.Classical.Groups.SymmetricGroup3  using  ( s3-group ; s3-inv )
                                                       renaming ( _·_ to _·ˢ_ )
open import Setoid.Algebras.Basic                      using  ( 𝔻[_] ; 𝕌[_] )

-- The bundle of a group with its own carrier, equality and operations
-- replaced by the carrier's: each `isGroup` is the bundle view's, so the
-- operations given must be the group's up to unfolding.
s3-native : StdGroup 0ℓ 0ℓ
s3-native = record  { Carrier = Fin 6 ; _≈_ = Setoid._≈_ 𝔻[ proj₁ s3-group ]
                    ; _∙_ = _·ˢ_ ; ε = Group-Op.ε s3-group ; _⁻¹ = s3-inv
                    ; isGroup = StdGroup.isGroup ⟨ s3-group ⟩ᵍᵖ }

v4-native : StdGroup 0ℓ 0ℓ
v4-native = record  { Carrier = Fin 4 ; _≈_ = Setoid._≈_ 𝔻[ proj₁ v4-group ]
                    ; _∙_ = _·ᵛ_ ; ε = Group-Op.ε v4-group ; _⁻¹ = v4-inv
                    ; isGroup = StdGroup.isGroup ⟨ v4-group ⟩ᵍᵖ }

ℤ-native : StdGroup 0ℓ 0ℓ
ℤ-native = record  { Carrier = ℤ ; _≈_ = Setoid._≈_ 𝔻[ proj₁ ℤ-group ]
                   ; _∙_ = _+_ ; ε = 0ℤ ; _⁻¹ = -_
                   ; isGroup = StdGroup.isGroup ⟨ ℤ-group ⟩ᵍᵖ }

-- The product S₃ × V₄.
prod-group : Group 0ℓ 0ℓ
prod-group = s3-group ×ᵍ v4-group

prod-native : StdGroup 0ℓ 0ℓ
prod-native = record  { Carrier = Fin 6 × Fin 4 ; _≈_ = Setoid._≈_ 𝔻[ proj₁ prod-group ]
                      ; _∙_ = λ p q → (proj₁ p ·ˢ proj₁ q) , (proj₂ p ·ᵛ proj₂ q)
                      ; ε = Group-Op.ε prod-group ; _⁻¹ = λ p → s3-inv (proj₁ p) , v4-inv (proj₂ p)
                      ; isGroup = StdGroup.isGroup ⟨ prod-group ⟩ᵍᵖ }

-- The power S₃².
pow-group : Group 0ℓ 0ℓ
pow-group = s3-group ^ᵍ 2

pow-native : StdGroup 0ℓ 0ℓ
pow-native = record  { Carrier = (Fin 2 → Fin 6) ; _≈_ = Setoid._≈_ 𝔻[ proj₁ pow-group ]
                     ; _∙_ = λ f g i → f i ·ˢ g i ; ε = Group-Op.ε pow-group
                     ; _⁻¹ = λ f i → s3-inv (f i)
                     ; isGroup = StdGroup.isGroup ⟨ pow-group ⟩ᵍᵖ }

-- V₄ acting trivially on Fin 2, and the wreath product of S₃ by it.
trivial : RightAction (Fin 2) v4-group
trivial = record  { act = λ _ i → i ; act-cong = λ _ _ → refl
                  ; act-ε = λ _ → refl ; act-∙ = λ _ _ _ → refl }

wr-group : Group 0ℓ 0ℓ
wr-group = s3-group ≀ᵍ trivial

wr-native : StdGroup 0ℓ 0ℓ
wr-native = record  { Carrier = 𝕌[ proj₁ wr-group ] ; _≈_ = Setoid._≈_ 𝔻[ proj₁ wr-group ]
                    ; _∙_ = WreathProduct.≀-mul s3-group trivial
                    ; ε = WreathProduct.≀-one s3-group trivial
                    ; _⁻¹ = WreathProduct.≀-inv s3-group trivial
                    ; isGroup = StdGroup.isGroup ⟨ wr-group ⟩ᵍᵖ }
