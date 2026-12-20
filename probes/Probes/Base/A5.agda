{-# OPTIONS --without-K --exact-split --safe #-}

-- The alternating group A₅ of the library's examples, beside a
-- standard-library bundle on the same carrier and operations.  It imports
-- a heavy module, so it is a module of its own.

module Probes.Base.A5 where

open import Algebra.Bundles              using  () renaming ( Group to StdGroup )
open import Data.Fin.Base                using  ( Fin )
open import Data.Product.Base            using  ( proj₁ )
open import Level                        using  ( 0ℓ )
open import Relation.Binary.Bundles      using  ( Setoid )

open import Classical.Bundles.Group                     using  ( ⟨_⟩ᵍᵖ )
open import Classical.Structures.Group.Basic            using  ( module Group-Op )
open import Examples.Classical.Groups.AlternatingGroup5  using  ( a5-group ; _·_ ; a5-inv )
open import Setoid.Algebras.Basic                       using  ( 𝔻[_] )

-- A₅'s carrier, equality and operations, as a bundle.
a5-native : StdGroup 0ℓ 0ℓ
a5-native = record  { Carrier = Fin 60 ; _≈_ = Setoid._≈_ 𝔻[ proj₁ a5-group ]
                    ; _∙_ = _·_ ; ε = Group-Op.ε a5-group ; _⁻¹ = a5-inv
                    ; isGroup = StdGroup.isGroup ⟨ a5-group ⟩ᵍᵖ }
