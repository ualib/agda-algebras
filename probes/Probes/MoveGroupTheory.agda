{-# OPTIONS --without-K --exact-split --safe #-}

-- The lemmas of Classical.Sealed.GroupTheory beyond those of Probes.MoveNormal,
-- each used once in each direction at S₃ × V₄, with both sides in the modules'
-- own names and every element given, as the rule says.  Where the library has
-- a fact about S₃ × V₄ at hand, or one that Agda decides by computing in the
-- group (`concrete-…`), the lemma moves that fact; otherwise the probe states
-- the move of an arbitrary hypothesis (a minimal normal subgroup, simplicity),
-- which is the comparison of the statement with the lemma's type at the group.
-- A lemma whose statement is an inclusion `A ⊆ B` has its element implicit;
-- the probe of the rule gives it (`(x : C) → x ∈ A → x ∈ B`, by the lemma at
-- `{x}`), and the variant `…⊆` states the inclusion and leaves the element to
-- Agda.

module Probes.MoveGroupTheory where

open import Data.Fin.Base          using  ( Fin )
open import Data.Fin.Patterns      using  ( 0F ; 1F ; 3F )
open import Data.Product.Base      using  ( _×_ ; _,_ ; proj₁ ; proj₂ )
open import Level                  using  ( 0ℓ ; lift )
open import Relation.Binary.PropositionalEquality
                                   using  ( refl )
open import Relation.Unary         using  ( Pred ; _∈_ ; _⊆_ )

open import Classical.Sealed.Group        using  ( Sealedᵍᵖ ; sealed-isSubgroup ; unsealed-isSubgroup )
open import Classical.Sealed.GroupTheory
  using  ( sealed-conj-group ; sealed-conjugate ; unsealed-conjugate
         ; sealed-trivial ; unsealed-trivial ; sealed-belowTrivial ; unsealed-belowTrivial
         ; sealed-nontrivialᴺ ; unsealed-nontrivialᴺ ; sealed-nontrivial ; unsealed-nontrivial
         ; sealed-meetTrivially ; unsealed-meetTrivially
         ; sealed-hasNontrivialWitness ; unsealed-hasNontrivialWitness
         ; sealed-stable-≈ε ; unsealed-stable-≈ε
         ; sealed-commutes ; unsealed-commutes ; sealed-centralizer ; unsealed-centralizer
         ; sealed-center ; unsealed-center ; sealed-abelian ; unsealed-abelian
         ; sealed-noncommutingPair ; unsealed-noncommutingPair ; sealed-commutator-group
         ; sealed-complexProduct ; unsealed-complexProduct ; sealed-permutes ; unsealed-permutes
         ; sealed-factors ; unsealed-factors
         ; sealed-cosetRel ; unsealed-cosetRel ; sealed-normalRel ; unsealed-normalRel
         ; sealed-isMinimalNormal ; unsealed-isMinimalNormal
         ; sealed-isMinimalNormalʷ ; unsealed-isMinimalNormalʷ
         ; sealed-isMonolithᵍ ; unsealed-isMonolithᵍ ; sealed-hasMonolithᵍ ; unsealed-hasMonolithᵍ
         ; sealed-witnessedNontriviality ; unsealed-witnessedNontriviality
         ; sealed-isSimple ; unsealed-isSimple ; sealed-isNonabelianSimple
         ; unsealed-isNonabelianSimple ; sealed-isMaximalSubgroup ; unsealed-isMaximalSubgroup )
open import Classical.Structures.Group.Centralizer     using  ( module Centralizer )
open import Classical.Structures.Group.Commutator      using  ( module Commutator )
open import Classical.Structures.Group.Complements     using  ( module Complements )
open import Classical.Structures.Group.Complexes       using  ( module Complex )
open import Classical.Structures.Group.Congruences     using  ( module GroupCongruences )
open import Classical.Structures.Group.Conjugation     using  ( module Conjugate )
open import Classical.Structures.Group.Cosets          using  ( module Coset )
open import Classical.Structures.Group.MaximalSubgroup using  ( module MaximalSubgroup )
open import Classical.Structures.Group.MinimalNormal   using  ( module MinimalNormal )
open import Classical.Structures.Group.Simple          using  ( module Simple )
open import Classical.Structures.Group.Subgroups       using  ( IsSubgroup ; trivialSubgroup )
open import Setoid.Algebras.Basic                      using  ( 𝔻[_] )
open import Relation.Binary                            using  ( Setoid )

open import Probes.Base.Concrete  using  ( prod-group )
open import Probes.Base.Normal    using  ( T ; N₁ ; N₁-sub ; Z )

open Conjugate         using ( conj ; conjugate )
open GroupCongruences  using ( NormalRel ; BelowTrivial ; Nontrivialᴺ )
open MinimalNormal     using ( Nontrivial ; MeetTrivially ; HasNontrivialWitness
                             ; IsMinimalNormal ; IsMinimalNormalʷ ; IsMonolithᵍ ; HasMonolithᵍ
                             ; WitnessedNontriviality ; Abelian )
open Simple            using ( IsSimple ; NoncommutingPair ; IsNonabelianSimple
                             ; Stable-≈ε ; center )
open Centralizer       using () renaming ( C[_] to centralizer )
open Commutator        using ( Commutes ) renaming ( [_⸴_] to commutator )
open Complex           using () renaming ( _∙ᶜ_ to complexProduct )
open Complements       using ( Factors ) renaming ( _permutes_ to permutes )
open Coset             using () renaming ( _∼_ to cosetRel )
open MaximalSubgroup   using ( IsMaximalSubgroup )

private C = Fin 6 × Fin 4
open Setoid 𝔻[ proj₁ prod-group ] using ( _≈_ )

------------------------------------------------------------------------------
-- Facts about S₃ × V₄, decided by computing in the group.

-- (1, 0) is in S₃ × 1 and is not the identity.
concrete-witness : HasNontrivialWitness prod-group 0ℓ N₁
concrete-witness = (1F , 0F) , refl , λ { (() , _) }

-- S₃ × 1 is not below the trivial subgroup, in both readings.
concrete-nontrivialᴺ : Nontrivialᴺ prod-group N₁
concrete-nontrivialᴺ N₁⊆1 with N₁⊆1 {1F , 0F} refl
... | () , _

-- ... and in the reading of minimal normal subgroups.
concrete-nontrivial : Nontrivial prod-group 0ℓ N₁
concrete-nontrivial N₁⊆1 with N₁⊆1 {1F , 0F} refl
... | () , _

-- (0, 1) and (1, 0) commute.
concrete-commutes : Commutes prod-group (0F , 1F) (1F , 0F)
concrete-commutes = refl , refl

-- (1, 0) and (3, 0) do not commute: their products in S₃ are 4 and 5.
concrete-noncommuting : NoncommutingPair prod-group 0ℓ
concrete-noncommuting = (1F , 0F) , (3F , 0F) , λ { (() , _) }

-- The center is abelian.
concrete-abelian : Abelian prod-group 0ℓ Z
concrete-abelian x y x∈Z _ = x∈Z y (lift _)

-- (1, 0) and (3, 0) are in one coset of S₃ × 1.
concrete-coset : cosetRel prod-group N₁ N₁-sub (1F , 0F) (3F , 0F)
concrete-coset = refl

------------------------------------------------------------------------------
-- Conjugation and the conjugate of a subset.

-- The conjugate in the sealed view agrees with the conjugate in the group.
conj-agrees : (g x : C) → conj (Sealedᵍᵖ prod-group) g x ≈ conj prod-group g x
conj-agrees g x = sealed-conj-group prod-group g x

-- The conjugate of S₃ × 1 by g, moved to the sealed view.
conjugate-in : (g x : C) → x ∈ conjugate prod-group g N₁ → x ∈ conjugate (Sealedᵍᵖ prod-group) g N₁
conjugate-in g x = sealed-conjugate prod-group g N₁ {x}

-- The same, as an inclusion, its element left to Agda.
conjugate-in⊆ : (g : C) → conjugate prod-group g N₁ ⊆ conjugate (Sealedᵍᵖ prod-group) g N₁
conjugate-in⊆ g = sealed-conjugate prod-group g N₁

-- The conjugate of S₃ × 1 by g, moved back to the group.
conjugate-out : (g x : C) → x ∈ conjugate (Sealedᵍᵖ prod-group) g N₁ → x ∈ conjugate prod-group g N₁
conjugate-out g x = unsealed-conjugate prod-group g N₁ {x}

-- The same, as an inclusion, its element left to Agda.
conjugate-out⊆ : (g : C) → conjugate (Sealedᵍᵖ prod-group) g N₁ ⊆ conjugate prod-group g N₁
conjugate-out⊆ g = unsealed-conjugate prod-group g N₁

------------------------------------------------------------------------------
-- The trivial subgroup and nontriviality.

-- Membership of the trivial subgroup, moved to the sealed view.
trivial-in : (x : C) → x ∈ proj₁ (trivialSubgroup prod-group) → x ∈ proj₁ (trivialSubgroup (Sealedᵍᵖ prod-group))
trivial-in x = sealed-trivial prod-group {x}

-- The same, as an inclusion, its element left to Agda.
trivial-in⊆ : proj₁ (trivialSubgroup prod-group) ⊆ proj₁ (trivialSubgroup (Sealedᵍᵖ prod-group))
trivial-in⊆ = sealed-trivial prod-group

-- Membership of the trivial subgroup, moved back to the group.
trivial-out : (x : C) → x ∈ proj₁ (trivialSubgroup (Sealedᵍᵖ prod-group)) → x ∈ proj₁ (trivialSubgroup prod-group)
trivial-out x = unsealed-trivial prod-group {x}

-- The same, as an inclusion, its element left to Agda.
trivial-out⊆ : proj₁ (trivialSubgroup (Sealedᵍᵖ prod-group)) ⊆ proj₁ (trivialSubgroup prod-group)
trivial-out⊆ = unsealed-trivial prod-group

-- The trivial subgroup, below the trivial subgroup, moved to the sealed view.
belowTrivial-in : BelowTrivial (Sealedᵍᵖ prod-group) T
belowTrivial-in = sealed-belowTrivial prod-group (λ x∈T → x∈T)

-- The trivial subgroup, below the trivial subgroup, moved back to the group.
belowTrivial-out : BelowTrivial prod-group T
belowTrivial-out = unsealed-belowTrivial prod-group belowTrivial-in

-- The nontriviality of S₃ × 1, moved to the sealed view.
nontrivialᴺ-in : Nontrivialᴺ (Sealedᵍᵖ prod-group) N₁
nontrivialᴺ-in = sealed-nontrivialᴺ prod-group concrete-nontrivialᴺ

-- The nontriviality of S₃ × 1, moved back to the group.
nontrivialᴺ-out : Nontrivialᴺ prod-group N₁
nontrivialᴺ-out = unsealed-nontrivialᴺ prod-group nontrivialᴺ-in

-- The nontriviality of S₃ × 1, in the reading of minimal normal subgroups, moved to the sealed view.
nontrivial-in : Nontrivial (Sealedᵍᵖ prod-group) 0ℓ N₁
nontrivial-in = sealed-nontrivial prod-group 0ℓ concrete-nontrivial

-- The nontriviality of S₃ × 1, in the reading of minimal normal subgroups, moved back to the group.
nontrivial-out : Nontrivial prod-group 0ℓ N₁
nontrivial-out = unsealed-nontrivial prod-group 0ℓ nontrivial-in

-- A trivial meet of S₃ × 1 and the center, moved to the sealed view.
meetTrivially-in : MeetTrivially prod-group 0ℓ N₁ Z → MeetTrivially (Sealedᵍᵖ prod-group) 0ℓ N₁ Z
meetTrivially-in = sealed-meetTrivially prod-group 0ℓ

-- A trivial meet of S₃ × 1 and the center, moved back to the group.
meetTrivially-out : MeetTrivially (Sealedᵍᵖ prod-group) 0ℓ N₁ Z → MeetTrivially prod-group 0ℓ N₁ Z
meetTrivially-out = unsealed-meetTrivially prod-group 0ℓ

-- A member of S₃ × 1 that is not the identity, moved to the sealed view.
witness-in : HasNontrivialWitness (Sealedᵍᵖ prod-group) 0ℓ N₁
witness-in = sealed-hasNontrivialWitness prod-group 0ℓ concrete-witness

-- A member of S₃ × 1 that is not the identity, moved back to the group.
witness-out : HasNontrivialWitness prod-group 0ℓ N₁
witness-out = unsealed-hasNontrivialWitness prod-group 0ℓ witness-in

-- The stability of the equations x ≈ ε, moved to the sealed view.
stable-in : Stable-≈ε prod-group 0ℓ → Stable-≈ε (Sealedᵍᵖ prod-group) 0ℓ
stable-in = sealed-stable-≈ε prod-group 0ℓ

-- The stability of the equations x ≈ ε, moved back to the group.
stable-out : Stable-≈ε (Sealedᵍᵖ prod-group) 0ℓ → Stable-≈ε prod-group 0ℓ
stable-out = unsealed-stable-≈ε prod-group 0ℓ

------------------------------------------------------------------------------
-- Commuting elements, centralizers and commutators.

-- Two elements that commute, moved to the sealed view.
commutes-in : Commutes (Sealedᵍᵖ prod-group) (0F , 1F) (1F , 0F)
commutes-in = sealed-commutes prod-group (0F , 1F) (1F , 0F) concrete-commutes

-- Two elements that commute, moved back to the group.
commutes-out : Commutes prod-group (0F , 1F) (1F , 0F)
commutes-out = unsealed-commutes prod-group (0F , 1F) (1F , 0F) commutes-in

-- Membership of the centralizer of S₃ × 1, moved to the sealed view.
centralizer-in : (x : C) → x ∈ centralizer prod-group N₁ → x ∈ centralizer (Sealedᵍᵖ prod-group) N₁
centralizer-in x = sealed-centralizer prod-group N₁ {x}

-- The same, as an inclusion, its element left to Agda.
centralizer-in⊆ : centralizer prod-group N₁ ⊆ centralizer (Sealedᵍᵖ prod-group) N₁
centralizer-in⊆ = sealed-centralizer prod-group N₁

-- Membership of the centralizer of S₃ × 1, moved back to the group.
centralizer-out : (x : C) → x ∈ centralizer (Sealedᵍᵖ prod-group) N₁ → x ∈ centralizer prod-group N₁
centralizer-out x = unsealed-centralizer prod-group N₁ {x}

-- The same, as an inclusion, its element left to Agda.
centralizer-out⊆ : centralizer (Sealedᵍᵖ prod-group) N₁ ⊆ centralizer prod-group N₁
centralizer-out⊆ = unsealed-centralizer prod-group N₁

-- Membership of the center, moved to the sealed view.
center-in : (x : C) → x ∈ center prod-group 0ℓ → x ∈ center (Sealedᵍᵖ prod-group) 0ℓ
center-in x = sealed-center prod-group 0ℓ {x}

-- The same, as an inclusion, its element left to Agda.
center-in⊆ : center prod-group 0ℓ ⊆ center (Sealedᵍᵖ prod-group) 0ℓ
center-in⊆ = sealed-center prod-group 0ℓ

-- Membership of the center, moved back to the group.
center-out : (x : C) → x ∈ center (Sealedᵍᵖ prod-group) 0ℓ → x ∈ center prod-group 0ℓ
center-out x = unsealed-center prod-group 0ℓ {x}

-- The same, as an inclusion, its element left to Agda.
center-out⊆ : center (Sealedᵍᵖ prod-group) 0ℓ ⊆ center prod-group 0ℓ
center-out⊆ = unsealed-center prod-group 0ℓ

-- The commutativity of the center, moved to the sealed view.
abelian-in : Abelian (Sealedᵍᵖ prod-group) 0ℓ Z
abelian-in = sealed-abelian prod-group 0ℓ concrete-abelian

-- The commutativity of the center, moved back to the group.
abelian-out : Abelian prod-group 0ℓ Z
abelian-out = unsealed-abelian prod-group 0ℓ abelian-in

-- Two elements that do not commute, moved to the sealed view.
noncommuting-in : NoncommutingPair (Sealedᵍᵖ prod-group) 0ℓ
noncommuting-in = sealed-noncommutingPair prod-group 0ℓ concrete-noncommuting

-- Two elements that do not commute, moved back to the group.
noncommuting-out : NoncommutingPair prod-group 0ℓ
noncommuting-out = unsealed-noncommutingPair prod-group 0ℓ noncommuting-in

-- The commutator in the sealed view agrees with the commutator in the group.
commutator-agrees : (x y : C) → commutator (Sealedᵍᵖ prod-group) x y ≈ commutator prod-group x y
commutator-agrees x y = sealed-commutator-group prod-group x y

------------------------------------------------------------------------------
-- Products of complexes.

-- Membership of the product of S₃ × 1 and the center, moved to the sealed view.
complexProduct-in : (x : C) → x ∈ complexProduct prod-group N₁ Z → x ∈ complexProduct (Sealedᵍᵖ prod-group) N₁ Z
complexProduct-in x = sealed-complexProduct prod-group N₁ Z {x}

-- The same, as an inclusion, its element left to Agda.
complexProduct-in⊆ : complexProduct prod-group N₁ Z ⊆ complexProduct (Sealedᵍᵖ prod-group) N₁ Z
complexProduct-in⊆ = sealed-complexProduct prod-group N₁ Z

-- Membership of the product of S₃ × 1 and the center, moved back to the group.
complexProduct-out : (x : C) → x ∈ complexProduct (Sealedᵍᵖ prod-group) N₁ Z → x ∈ complexProduct prod-group N₁ Z
complexProduct-out x = unsealed-complexProduct prod-group N₁ Z {x}

-- The same, as an inclusion, its element left to Agda.
complexProduct-out⊆ : complexProduct (Sealedᵍᵖ prod-group) N₁ Z ⊆ complexProduct prod-group N₁ Z
complexProduct-out⊆ = unsealed-complexProduct prod-group N₁ Z

-- That S₃ × 1 and the center permute, moved to the sealed view.
permutes-in : permutes prod-group N₁ Z → permutes (Sealedᵍᵖ prod-group) N₁ Z
permutes-in = sealed-permutes prod-group N₁ Z

-- That S₃ × 1 and the center permute, moved back to the group.
permutes-out : permutes (Sealedᵍᵖ prod-group) N₁ Z → permutes prod-group N₁ Z
permutes-out = unsealed-permutes prod-group N₁ Z

-- A factorization by S₃ × 1 and the center, moved to the sealed view.
factors-in : Factors prod-group N₁ Z → Factors (Sealedᵍᵖ prod-group) N₁ Z
factors-in = sealed-factors prod-group N₁ Z

-- A factorization by S₃ × 1 and the center, moved back to the group.
factors-out : Factors (Sealedᵍᵖ prod-group) N₁ Z → Factors prod-group N₁ Z
factors-out = unsealed-factors prod-group N₁ Z

------------------------------------------------------------------------------
-- The coset relation.

-- Two elements in one coset of S₃ × 1, moved to the sealed view.
coset-in : cosetRel (Sealedᵍᵖ prod-group) N₁ (sealed-isSubgroup prod-group N₁-sub) (1F , 0F) (3F , 0F)
coset-in = sealed-cosetRel prod-group N₁-sub (1F , 0F) (3F , 0F) concrete-coset

-- Two elements in one coset of S₃ × 1, moved back to the group.
coset-out : cosetRel prod-group N₁ (unsealed-isSubgroup prod-group (sealed-isSubgroup prod-group N₁-sub))
                     (1F , 0F) (3F , 0F)
coset-out = unsealed-cosetRel prod-group (sealed-isSubgroup prod-group N₁-sub) (1F , 0F) (3F , 0F) coset-in

-- Two elements related by NormalRel of S₃ × 1, moved to the sealed view.
normalRel-in : (x y : C) → NormalRel prod-group N₁ x y → NormalRel (Sealedᵍᵖ prod-group) N₁ x y
normalRel-in x y = sealed-normalRel prod-group (IsSubgroup.respects N₁-sub) x y

-- Two elements related by NormalRel of S₃ × 1, moved back to the group.
normalRel-out : (x y : C) → NormalRel (Sealedᵍᵖ prod-group) N₁ x y → NormalRel prod-group N₁ x y
normalRel-out x y = unsealed-normalRel prod-group (IsSubgroup.respects N₁-sub) x y

------------------------------------------------------------------------------
-- Minimal normal subgroups and monoliths.

-- A minimal normal subgroup, moved to the sealed view.
minimal-in : IsMinimalNormal prod-group 0ℓ N₁ → IsMinimalNormal (Sealedᵍᵖ prod-group) 0ℓ N₁
minimal-in = sealed-isMinimalNormal prod-group 0ℓ

-- A minimal normal subgroup, moved back to the group.
minimal-out : IsMinimalNormal (Sealedᵍᵖ prod-group) 0ℓ N₁ → IsMinimalNormal prod-group 0ℓ N₁
minimal-out = unsealed-isMinimalNormal prod-group 0ℓ

-- A minimal normal subgroup, against witnessed subgroups, moved to the sealed view.
minimalʷ-in : IsMinimalNormalʷ prod-group 0ℓ N₁ → IsMinimalNormalʷ (Sealedᵍᵖ prod-group) 0ℓ N₁
minimalʷ-in = sealed-isMinimalNormalʷ prod-group 0ℓ

-- A minimal normal subgroup, against witnessed subgroups, moved back to the group.
minimalʷ-out : IsMinimalNormalʷ (Sealedᵍᵖ prod-group) 0ℓ N₁ → IsMinimalNormalʷ prod-group 0ℓ N₁
minimalʷ-out = unsealed-isMinimalNormalʷ prod-group 0ℓ

-- A monolith, moved to the sealed view.
monolith-in : IsMonolithᵍ prod-group 0ℓ N₁ → IsMonolithᵍ (Sealedᵍᵖ prod-group) 0ℓ N₁
monolith-in = sealed-isMonolithᵍ prod-group 0ℓ

-- A monolith, moved back to the group.
monolith-out : IsMonolithᵍ (Sealedᵍᵖ prod-group) 0ℓ N₁ → IsMonolithᵍ prod-group 0ℓ N₁
monolith-out = unsealed-isMonolithᵍ prod-group 0ℓ

-- The existence of a monolith, moved to the sealed view.
hasMonolith-in : HasMonolithᵍ prod-group 0ℓ → HasMonolithᵍ (Sealedᵍᵖ prod-group) 0ℓ
hasMonolith-in = sealed-hasMonolithᵍ prod-group 0ℓ

-- The existence of a monolith, moved back to the group.
hasMonolith-out : HasMonolithᵍ (Sealedᵍᵖ prod-group) 0ℓ → HasMonolithᵍ prod-group 0ℓ
hasMonolith-out = unsealed-hasMonolithᵍ prod-group 0ℓ

-- Witnessed nontriviality, moved to the sealed view.
witnessed-in : WitnessedNontriviality prod-group 0ℓ → WitnessedNontriviality (Sealedᵍᵖ prod-group) 0ℓ
witnessed-in = sealed-witnessedNontriviality prod-group 0ℓ

-- Witnessed nontriviality, moved back to the group.
witnessed-out : WitnessedNontriviality (Sealedᵍᵖ prod-group) 0ℓ → WitnessedNontriviality prod-group 0ℓ
witnessed-out = unsealed-witnessedNontriviality prod-group 0ℓ

------------------------------------------------------------------------------
-- Simple groups and maximal subgroups.

-- Simplicity, moved to the sealed view.
simple-in : IsSimple prod-group 0ℓ → IsSimple (Sealedᵍᵖ prod-group) 0ℓ
simple-in = sealed-isSimple prod-group 0ℓ

-- Simplicity, moved back to the group.
simple-out : IsSimple (Sealedᵍᵖ prod-group) 0ℓ → IsSimple prod-group 0ℓ
simple-out = unsealed-isSimple prod-group 0ℓ

-- Nonabelian simplicity, moved to the sealed view.
nonabelianSimple-in : IsNonabelianSimple prod-group 0ℓ → IsNonabelianSimple (Sealedᵍᵖ prod-group) 0ℓ
nonabelianSimple-in = sealed-isNonabelianSimple prod-group 0ℓ

-- Nonabelian simplicity, moved back to the group.
nonabelianSimple-out : IsNonabelianSimple (Sealedᵍᵖ prod-group) 0ℓ → IsNonabelianSimple prod-group 0ℓ
nonabelianSimple-out = unsealed-isNonabelianSimple prod-group 0ℓ

-- A maximal subgroup, moved to the sealed view.
maximal-in : IsMaximalSubgroup prod-group 0ℓ N₁ → IsMaximalSubgroup (Sealedᵍᵖ prod-group) 0ℓ N₁
maximal-in = sealed-isMaximalSubgroup prod-group 0ℓ

-- A maximal subgroup, moved back to the group.
maximal-out : IsMaximalSubgroup (Sealedᵍᵖ prod-group) 0ℓ N₁ → IsMaximalSubgroup prod-group 0ℓ N₁
maximal-out = unsealed-isMaximalSubgroup prod-group 0ℓ
