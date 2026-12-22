{-# OPTIONS --without-K --exact-split --safe #-}

-- Two spellings of one product compared at the sealed view of S₃ × V₄, at
-- sixteen, thirty-two and sixty-four factors: at the sealed view the time of
-- a comparison is in proportion to the size of the two terms.

module Probes.SealedLength where

open import Data.Fin.Base      using  ( Fin )
open import Data.Product.Base  using  ( _×_ )
open import Level              using  ( 0ℓ )
open import Relation.Unary     using  ( Pred ; _∈_ )

open import Classical.Sealed.Group            using  ( Sealedᵍᵖ )
open import Classical.Structures.Group.Basic  using  ( module Group-Op )

open import Probes.Base.Concrete  using  ( prod-group )

module _ (K : Pred (Fin 6 × Fin 4) 0ℓ) where
  private C = Fin 6 × Fin 4
  module S₁ = Group-Op (Sealedᵍᵖ prod-group)
  module S₂ = Group-Op (Sealedᵍᵖ prod-group)

  -- 16 factors, through two openings of Group-Op at the sealed view.
  sealed₁₆ : (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : C) → ((((((((((((((a0 S₁.∙ a1) S₁.∙ a2) S₁.∙ a3) S₁.∙ a4) S₁.∙ a5) S₁.∙ a6) S₁.∙ a7) S₁.∙ a8) S₁.∙ a9) S₁.∙ a10) S₁.∙ a11) S₁.∙ a12) S₁.∙ a13) S₁.∙ a14) S₁.∙ a15 ∈ K
    → ((((((((((((((a0 S₂.∙ a1) S₂.∙ a2) S₂.∙ a3) S₂.∙ a4) S₂.∙ a5) S₂.∙ a6) S₂.∙ a7) S₂.∙ a8) S₂.∙ a9) S₂.∙ a10) S₂.∙ a11) S₂.∙ a12) S₂.∙ a13) S₂.∙ a14) S₂.∙ a15 ∈ K
  sealed₁₆ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 p = p

  -- 32 factors, through two openings of Group-Op at the sealed view.
  sealed₃₂ : (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : C) → ((((((((((((((((((((((((((((((a0 S₁.∙ a1) S₁.∙ a2) S₁.∙ a3) S₁.∙ a4) S₁.∙ a5) S₁.∙ a6) S₁.∙ a7) S₁.∙ a8) S₁.∙ a9) S₁.∙ a10) S₁.∙ a11) S₁.∙ a12) S₁.∙ a13) S₁.∙ a14) S₁.∙ a15) S₁.∙ a16) S₁.∙ a17) S₁.∙ a18) S₁.∙ a19) S₁.∙ a20) S₁.∙ a21) S₁.∙ a22) S₁.∙ a23) S₁.∙ a24) S₁.∙ a25) S₁.∙ a26) S₁.∙ a27) S₁.∙ a28) S₁.∙ a29) S₁.∙ a30) S₁.∙ a31 ∈ K
    → ((((((((((((((((((((((((((((((a0 S₂.∙ a1) S₂.∙ a2) S₂.∙ a3) S₂.∙ a4) S₂.∙ a5) S₂.∙ a6) S₂.∙ a7) S₂.∙ a8) S₂.∙ a9) S₂.∙ a10) S₂.∙ a11) S₂.∙ a12) S₂.∙ a13) S₂.∙ a14) S₂.∙ a15) S₂.∙ a16) S₂.∙ a17) S₂.∙ a18) S₂.∙ a19) S₂.∙ a20) S₂.∙ a21) S₂.∙ a22) S₂.∙ a23) S₂.∙ a24) S₂.∙ a25) S₂.∙ a26) S₂.∙ a27) S₂.∙ a28) S₂.∙ a29) S₂.∙ a30) S₂.∙ a31 ∈ K
  sealed₃₂ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 p = p

  -- 64 factors, through two openings of Group-Op at the sealed view.
  sealed₆₄ : (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 : C) → ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a0 S₁.∙ a1) S₁.∙ a2) S₁.∙ a3) S₁.∙ a4) S₁.∙ a5) S₁.∙ a6) S₁.∙ a7) S₁.∙ a8) S₁.∙ a9) S₁.∙ a10) S₁.∙ a11) S₁.∙ a12) S₁.∙ a13) S₁.∙ a14) S₁.∙ a15) S₁.∙ a16) S₁.∙ a17) S₁.∙ a18) S₁.∙ a19) S₁.∙ a20) S₁.∙ a21) S₁.∙ a22) S₁.∙ a23) S₁.∙ a24) S₁.∙ a25) S₁.∙ a26) S₁.∙ a27) S₁.∙ a28) S₁.∙ a29) S₁.∙ a30) S₁.∙ a31) S₁.∙ a32) S₁.∙ a33) S₁.∙ a34) S₁.∙ a35) S₁.∙ a36) S₁.∙ a37) S₁.∙ a38) S₁.∙ a39) S₁.∙ a40) S₁.∙ a41) S₁.∙ a42) S₁.∙ a43) S₁.∙ a44) S₁.∙ a45) S₁.∙ a46) S₁.∙ a47) S₁.∙ a48) S₁.∙ a49) S₁.∙ a50) S₁.∙ a51) S₁.∙ a52) S₁.∙ a53) S₁.∙ a54) S₁.∙ a55) S₁.∙ a56) S₁.∙ a57) S₁.∙ a58) S₁.∙ a59) S₁.∙ a60) S₁.∙ a61) S₁.∙ a62) S₁.∙ a63 ∈ K
    → ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a0 S₂.∙ a1) S₂.∙ a2) S₂.∙ a3) S₂.∙ a4) S₂.∙ a5) S₂.∙ a6) S₂.∙ a7) S₂.∙ a8) S₂.∙ a9) S₂.∙ a10) S₂.∙ a11) S₂.∙ a12) S₂.∙ a13) S₂.∙ a14) S₂.∙ a15) S₂.∙ a16) S₂.∙ a17) S₂.∙ a18) S₂.∙ a19) S₂.∙ a20) S₂.∙ a21) S₂.∙ a22) S₂.∙ a23) S₂.∙ a24) S₂.∙ a25) S₂.∙ a26) S₂.∙ a27) S₂.∙ a28) S₂.∙ a29) S₂.∙ a30) S₂.∙ a31) S₂.∙ a32) S₂.∙ a33) S₂.∙ a34) S₂.∙ a35) S₂.∙ a36) S₂.∙ a37) S₂.∙ a38) S₂.∙ a39) S₂.∙ a40) S₂.∙ a41) S₂.∙ a42) S₂.∙ a43) S₂.∙ a44) S₂.∙ a45) S₂.∙ a46) S₂.∙ a47) S₂.∙ a48) S₂.∙ a49) S₂.∙ a50) S₂.∙ a51) S₂.∙ a52) S₂.∙ a53) S₂.∙ a54) S₂.∙ a55) S₂.∙ a56) S₂.∙ a57) S₂.∙ a58) S₂.∙ a59) S₂.∙ a60) S₂.∙ a61) S₂.∙ a62) S₂.∙ a63 ∈ K
  sealed₆₄ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 p = p
