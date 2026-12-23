---
layout: default
file: "src/Classical/Sealed/GroupTheory.lagda.md"
title: "Classical.Sealed.GroupTheory module"
date: "2026-12-22"
author: "the agda-algebras development team"
---

### Group theory and the sealed view of a group

This is the [Classical.Sealed.GroupTheory][] module of the [Agda Universal Algebra Library][].

[Classical.Sealed.Group][] gives the sealed view `Sealedᵍᵖ`{.AgdaFunction}` 𝒢`
of a group `𝒢`, and moves the operations, nested products and subgroups between
the two.  The modules of `Classical/Structures/Group/` define more from the
operations: conjugation and normality, normal subgroups, the trivial subgroup and
the predicates of nontriviality built from it, centralizers, commuting elements
and commutators, products of complexes, the coset relation, minimal normal
subgroups, monoliths, simple groups and maximal subgroups.  Each of these, stated
in the sealed view, is stated with the sealed operations, so a fact that a
development computes in `𝒢` (simplicity by a certificate, say) does not hold in
the sealed view as it stands.  This module moves each of them across, in both
directions where both make sense, as follows:

+  an element built from the operations (a conjugate, a commutator) agrees, up to
   the group's equality, with the same element built in `𝒢`;
+  a predicate on elements built from the operations (the conjugate of a subset,
   the centralizer, the product of two complexes, the trivial subgroup) holds of
   the same elements in both groups;
+  a property of a predicate or of the group (normality, the two forms of a
   normal subgroup, nontriviality, simplicity, minimal normality) holds in one
   group exactly when it holds in the other.

These lemmas never open the seal, so two elements built from the operations of
the two groups are equal but are not the same term.  A lemma that applies a
predicate on elements to such an element (`sealed-isNormal`{.AgdaFunction} and
`sealed-normalRel`{.AgdaFunction}, with their converses) takes the hypothesis
that the predicate respects the equality, which the two groups share, and a
subgroup supplies it by its field `respects`{.AgdaField}.  The hypothesis comes
from the closed seal, not from the mathematics: inside an `opaque` block with
`unfolding sealed-interp` the two conjugates are equal by definition, and
normality moves by the identity.  The other lemmas take no such hypothesis.
Those on normal subgroups, minimal normal subgroups and simple groups take it
from the subgroup, and the predicates the rest move (the conjugate of a subset,
the centralizer, the product of complexes) are stated up to the equality by
their definitions.

Each lemma is stated with the names of the modules of
`Classical/Structures/Group/` opened without arguments (`IsNormal 𝒢 B`, not the
`IsNormal B` of `open Conjugate 𝒢`), for the reason that [Classical.Sealed.Group][]
gives: a statement that uses one of these lemmas at a concrete group, written with
the same names, meets the lemma's type without a comparison by reduction.  Where a
module's name is an operator (`C[_]`{.AgdaFunction}, `[_⸴_]`{.AgdaFunction},
`_∙ᶜ_`{.AgdaFunction}, `_permutes_`{.AgdaFunction}, `_∼_`{.AgdaFunction} of
[Classical.Structures.Group.Cosets][]), it is renamed to a word here, since the
group comes first and fills the operator's first place.  Every proof is built from
the lemmas of [Classical.Sealed.Group][], and none opens the seal.

The lemmas whose statement is an inclusion `A ⊆ B` (the conjugate of a subset,
the trivial subgroup, the centralizer and the center, the product of complexes)
leave its element implicit, as an inclusion does.  When `A` is a predicate of
`𝒢`, Agda finds that element at a concrete group by reducing `A` there, so a use
at a concrete group gives it (`sealed-centralizer 𝒢 N {g}`), as the style guide
asks of every implicit element at a concrete group.  The elements of the other
lemmas are explicit arguments, as in [Classical.Sealed.Group][].

<!--
```agda
{-# OPTIONS --without-K --exact-split --safe #-}

module Classical.Sealed.GroupTheory where

-- Imports from Agda and the Agda Standard Library ----------------------------
open import Data.Product                 using ( _,_ ; proj₁ )
open import Level                        using ( Level ; _⊔_ )
open import Relation.Binary              using ( Setoid )
open import Relation.Binary.Definitions  using ( _Respects_ )
open import Relation.Unary               using ( Pred ; _⊆_ )

-- Imports from the Agda Universal Algebra Library ----------------------------
open import Classical.Sealed.Group                     using  ( Sealedᵍᵖ ; sealed-∙-group
                                                              ; sealed-ε-group
                                                              ; sealed-⁻¹-group
                                                              ; sealed-∙-cong-group
                                                              ; sealed-isSubgroup
                                                              ; unsealed-isSubgroup )
open import Classical.Structures.Group.Basic           using  ( Group ; module Group-Op )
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
open import Setoid.Algebras.Basic                      using  ( 𝔻[_] ; 𝕌[_] )

open Group-Op          using () renaming ( _∙_ to mul ; _⁻¹ to inv )
open Conjugate         using ( conj ; IsNormal ; conjugate )
open GroupCongruences  using ( NormalSubgroup ; NormalRel ; BelowTrivial ; Nontrivialᴺ )
open MinimalNormal     using ( IsNormalSubgroup ; Nontrivial ; MeetTrivially
                             ; HasNontrivialWitness ; IsMinimalNormal ; IsMinimalNormalʷ
                             ; IsMonolithᵍ ; HasMonolithᵍ ; WitnessedNontriviality
                             ; Abelian )
open Simple            using ( IsSimple ; NoncommutingPair ; IsNonabelianSimple
                             ; Stable-≈ε ; center )
open Centralizer       using () renaming ( C[_] to centralizer )
open Commutator        using ( Commutes ) renaming ( [_⸴_] to commutator )
open Complex           using () renaming ( _∙ᶜ_ to complexProduct )
open Complements       using ( Factors ) renaming ( _permutes_ to permutes )
open Coset             using () renaming ( _∼_ to cosetRel )
open MaximalSubgroup   using ( IsMaximalSubgroup )

private variable α ρ ℓ ℓ' : Level
```
-->

```agda
module _ (𝒢 : Group α ρ) where
  private
    𝑮 = proj₁ 𝒢
  open Setoid 𝔻[ 𝑮 ] using ( _≈_ ; refl ; sym ; trans )
```

#### Conjugation and normality

The conjugate `conj g x = g ∙ x ∙ g ⁻¹` is built from the operations, so the
conjugate taken in the sealed view agrees with the conjugate taken in `𝒢`, by two
nested uses of `sealed-∙-cong-group`{.AgdaFunction}.  A predicate is normal when
it is closed under conjugation by every element, and a normal predicate of one
group that respects the equality is a normal predicate of the other.  The
conjugate `[ B ]^ g` of a subset `B` is the set of elements equal to a conjugate
of a member of `B`, so it holds of the same elements in the two groups, with no
hypothesis on `B`.

```agda
  -- Conjugation in the sealed view is conjugation in 𝒢.
  sealed-conj-group : (g x : 𝕌[ 𝑮 ]) → conj (Sealedᵍᵖ 𝒢) g x ≈ conj 𝒢 g x
  sealed-conj-group g x =
    sealed-∙-cong-group 𝒢  (mul (Sealedᵍᵖ 𝒢) g x) (mul 𝒢 g x) (inv (Sealedᵍᵖ 𝒢) g) (inv 𝒢 g)
                           (sealed-∙-group 𝒢 g x) (sealed-⁻¹-group 𝒢 g)

  -- A normal predicate of 𝒢 that respects the equality is normal in the sealed view.
  sealed-isNormal : {B : Pred 𝕌[ 𝑮 ] ℓ} → B Respects _≈_ → IsNormal 𝒢 B → IsNormal (Sealedᵍᵖ 𝒢) B
  sealed-isNormal resp B-nrm g {x} x∈B = resp (sym (sealed-conj-group g x)) (B-nrm g x∈B)

  -- A normal predicate of the sealed view that respects the equality is normal in 𝒢.
  unsealed-isNormal : {B : Pred 𝕌[ 𝑮 ] ℓ} → B Respects _≈_ → IsNormal (Sealedᵍᵖ 𝒢) B → IsNormal 𝒢 B
  unsealed-isNormal resp B-nrm g {x} x∈B = resp (sealed-conj-group g x) (B-nrm g x∈B)

  -- The conjugate of a subset in 𝒢 lies in its conjugate in the sealed view ...
  sealed-conjugate : (g : 𝕌[ 𝑮 ]) (B : Pred 𝕌[ 𝑮 ] ℓ)
    →  conjugate 𝒢 g B ⊆ conjugate (Sealedᵍᵖ 𝒢) g B
  sealed-conjugate g B (h , h∈B , x≈c) = h , h∈B , trans x≈c (sym (sealed-conj-group g h))

  -- ... and conversely.
  unsealed-conjugate : (g : 𝕌[ 𝑮 ]) (B : Pred 𝕌[ 𝑮 ] ℓ)
    →  conjugate (Sealedᵍᵖ 𝒢) g B ⊆ conjugate 𝒢 g B
  unsealed-conjugate g B (h , h∈B , x≈c) = h , h∈B , trans x≈c (sealed-conj-group g h)
```

#### Normal subgroups

The library has two forms of a normal subgroup: the Σ-type
`NormalSubgroup`{.AgdaFunction} of [Classical.Structures.Group.Congruences][], a
predicate with a proof that it is a subgroup and a proof that it is normal, and
the record `IsNormalSubgroup`{.AgdaRecord} of
[Classical.Structures.Group.MinimalNormal][], whose two fields are those proofs.
Each moves with the same predicate: the subgroup part by
`sealed-isSubgroup`{.AgdaFunction} and `unsealed-isSubgroup`{.AgdaFunction}, and
the normality part by the lemmas above, with the subgroup's field
`respects`{.AgdaField}.

The record is defined in a module that takes the base level `ℓ₀` of the subgroup
lattice as a parameter, and its predicates live at the level `α ⊔ ℓ₀`.  The same
holds of the other definitions of that module and of
[Classical.Structures.Group.Simple][] below, and each lemma about them takes
`ℓ₀` as its first argument after the group.

```agda
  -- A normal subgroup of 𝒢, as a normal subgroup of its sealed view.
  sealed-normalSubgroup : NormalSubgroup 𝒢 ℓ → NormalSubgroup (Sealedᵍᵖ 𝒢) ℓ
  sealed-normalSubgroup (N , N-sub , N-nrm) =
    N , sealed-isSubgroup 𝒢 N-sub , sealed-isNormal (IsSubgroup.respects N-sub) N-nrm

  -- A normal subgroup of the sealed view, as a normal subgroup of 𝒢.
  unsealed-normalSubgroup : NormalSubgroup (Sealedᵍᵖ 𝒢) ℓ → NormalSubgroup 𝒢 ℓ
  unsealed-normalSubgroup (N , N-sub , N-nrm) =
    N , unsealed-isSubgroup 𝒢 N-sub , unsealed-isNormal (IsSubgroup.respects N-sub) N-nrm

  -- A predicate that is a normal subgroup of 𝒢 is one of its sealed view.
  sealed-isNormalSubgroup : (ℓ₀ : Level) {N : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  IsNormalSubgroup 𝒢 ℓ₀ N → IsNormalSubgroup (Sealedᵍᵖ 𝒢) ℓ₀ N
  sealed-isNormalSubgroup ℓ₀ {N} N-nsg = record
    { isSubgroup  = sealed-isSubgroup 𝒢 N-sub
    ; isNormal    = sealed-isNormal (IsSubgroup.respects N-sub)
                                    (MinimalNormal.IsNormalSubgroup.isNormal N-nsg)
    }
    where
    N-sub : IsSubgroup 𝒢 N
    N-sub = MinimalNormal.IsNormalSubgroup.isSubgroup N-nsg

  -- A predicate that is a normal subgroup of the sealed view is one of 𝒢.
  unsealed-isNormalSubgroup : (ℓ₀ : Level) {N : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  IsNormalSubgroup (Sealedᵍᵖ 𝒢) ℓ₀ N → IsNormalSubgroup 𝒢 ℓ₀ N
  unsealed-isNormalSubgroup ℓ₀ {N} N-nsg = record
    { isSubgroup  = unsealed-isSubgroup 𝒢 N-sub
    ; isNormal    = unsealed-isNormal (IsSubgroup.respects N-sub)
                                      (MinimalNormal.IsNormalSubgroup.isNormal N-nsg)
    }
    where
    N-sub : IsSubgroup (Sealedᵍᵖ 𝒢) N
    N-sub = MinimalNormal.IsNormalSubgroup.isSubgroup N-nsg
```

#### The trivial subgroup and nontriviality

The trivial subgroup of a group is the class of its identity, so it holds of the
same elements in the two groups, by `sealed-ε-group`{.AgdaFunction}.  The
predicates built from it move with it: a predicate below the trivial subgroup, a
nontrivial one in each of the library's two readings (not below the trivial
subgroup, and with a member that is not the identity), two predicates that meet
trivially, and the stability of the equations `x ≈ ε`.

```agda
  -- An element equal to the identity of 𝒢 is equal to that of the sealed view ...
  sealed-trivial : proj₁ (trivialSubgroup 𝒢) ⊆ proj₁ (trivialSubgroup (Sealedᵍᵖ 𝒢))
  sealed-trivial x≈ε = trans x≈ε (sym (sealed-ε-group 𝒢))

  -- ... and conversely.
  unsealed-trivial : proj₁ (trivialSubgroup (Sealedᵍᵖ 𝒢)) ⊆ proj₁ (trivialSubgroup 𝒢)
  unsealed-trivial x≈ε = trans x≈ε (sealed-ε-group 𝒢)

  -- A predicate below the trivial subgroup of 𝒢 is below that of the sealed view ...
  sealed-belowTrivial : {N : Pred 𝕌[ 𝑮 ] ℓ} → BelowTrivial 𝒢 N → BelowTrivial (Sealedᵍᵖ 𝒢) N
  sealed-belowTrivial N⊆1 x∈N = sealed-trivial (N⊆1 x∈N)

  -- ... and conversely.
  unsealed-belowTrivial : {N : Pred 𝕌[ 𝑮 ] ℓ} → BelowTrivial (Sealedᵍᵖ 𝒢) N → BelowTrivial 𝒢 N
  unsealed-belowTrivial N⊆1 x∈N = unsealed-trivial (N⊆1 x∈N)

  -- A predicate not below the trivial subgroup of 𝒢 is not below that of the sealed view ...
  sealed-nontrivialᴺ : {N : Pred 𝕌[ 𝑮 ] ℓ} → Nontrivialᴺ 𝒢 N → Nontrivialᴺ (Sealedᵍᵖ 𝒢) N
  sealed-nontrivialᴺ N-nt N⊆1 = N-nt (unsealed-belowTrivial N⊆1)

  -- ... and conversely.
  unsealed-nontrivialᴺ : {N : Pred 𝕌[ 𝑮 ] ℓ} → Nontrivialᴺ (Sealedᵍᵖ 𝒢) N → Nontrivialᴺ 𝒢 N
  unsealed-nontrivialᴺ N-nt N⊆1 = N-nt (sealed-belowTrivial N⊆1)

  -- Nontriviality, in the reading of minimal normal subgroups, moves to the sealed view ...
  sealed-nontrivial : (ℓ₀ : Level) {N : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  Nontrivial 𝒢 ℓ₀ N → Nontrivial (Sealedᵍᵖ 𝒢) ℓ₀ N
  sealed-nontrivial ℓ₀ N-nt N⊆1 = N-nt (λ x∈N → unsealed-trivial (N⊆1 x∈N))

  -- ... and back.
  unsealed-nontrivial : (ℓ₀ : Level) {N : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  Nontrivial (Sealedᵍᵖ 𝒢) ℓ₀ N → Nontrivial 𝒢 ℓ₀ N
  unsealed-nontrivial ℓ₀ N-nt N⊆1 = N-nt (λ x∈N → sealed-trivial (N⊆1 x∈N))

  -- Two predicates that meet trivially in 𝒢 meet trivially in the sealed view ...
  sealed-meetTrivially : (ℓ₀ : Level) {M N : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  MeetTrivially 𝒢 ℓ₀ M N → MeetTrivially (Sealedᵍᵖ 𝒢) ℓ₀ M N
  sealed-meetTrivially ℓ₀ M∩N⊆1 x∈M∩N = sealed-trivial (M∩N⊆1 x∈M∩N)

  -- ... and conversely.
  unsealed-meetTrivially : (ℓ₀ : Level) {M N : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  MeetTrivially (Sealedᵍᵖ 𝒢) ℓ₀ M N → MeetTrivially 𝒢 ℓ₀ M N
  unsealed-meetTrivially ℓ₀ M∩N⊆1 x∈M∩N = unsealed-trivial (M∩N⊆1 x∈M∩N)

  -- A member of N that is not the identity of 𝒢 is not the identity of the sealed view ...
  sealed-hasNontrivialWitness : (ℓ₀ : Level) {N : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  HasNontrivialWitness 𝒢 ℓ₀ N → HasNontrivialWitness (Sealedᵍᵖ 𝒢) ℓ₀ N
  sealed-hasNontrivialWitness ℓ₀ (y , y∈N , y≉ε) = y , y∈N , λ y≈ε → y≉ε (unsealed-trivial y≈ε)

  -- ... and conversely.
  unsealed-hasNontrivialWitness : (ℓ₀ : Level) {N : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  HasNontrivialWitness (Sealedᵍᵖ 𝒢) ℓ₀ N → HasNontrivialWitness 𝒢 ℓ₀ N
  unsealed-hasNontrivialWitness ℓ₀ (y , y∈N , y≉ε) = y , y∈N , λ y≈ε → y≉ε (sealed-trivial y≈ε)

  -- The equations x ≈ ε are stable in the sealed view when they are stable in 𝒢 ...
  sealed-stable-≈ε : (ℓ₀ : Level) → Stable-≈ε 𝒢 ℓ₀ → Stable-≈ε (Sealedᵍᵖ 𝒢) ℓ₀
  sealed-stable-≈ε ℓ₀ st x ¬¬x≈ε =
    sealed-trivial (st x (λ x≉ε → ¬¬x≈ε (λ x≈ε → x≉ε (unsealed-trivial x≈ε))))

  -- ... and conversely.
  unsealed-stable-≈ε : (ℓ₀ : Level) → Stable-≈ε (Sealedᵍᵖ 𝒢) ℓ₀ → Stable-≈ε 𝒢 ℓ₀
  unsealed-stable-≈ε ℓ₀ st x ¬¬x≈ε =
    unsealed-trivial (st x (λ x≉ε → ¬¬x≈ε (λ x≈ε → x≉ε (sealed-trivial x≈ε))))
```

#### Commuting elements, centralizers and commutators

Two elements commute in the sealed view exactly when they commute in `𝒢`, by
`sealed-∙-group`{.AgdaFunction} on both sides of the equation.  So the
centralizer `C[ N ]` of a predicate `N` holds of the same elements in the two
groups, with no hypothesis on `N`, and with it the center; a predicate whose
members commute in one group has members that commute in the other; and a pair
of elements that do not commute in one group do not commute in the other.  The
commutator `[ x ⸴ y ] = x ∙ y ∙ x ⁻¹ ∙ y ⁻¹` is built from the operations, and the
commutator of the sealed view agrees with that of `𝒢`, by nested uses of
`sealed-∙-cong-group`{.AgdaFunction}.

```agda
  -- Elements that commute in 𝒢 commute in the sealed view ...
  sealed-commutes : (x y : 𝕌[ 𝑮 ]) → Commutes 𝒢 x y → Commutes (Sealedᵍᵖ 𝒢) x y
  sealed-commutes x y xy≈yx =
    trans (sealed-∙-group 𝒢 x y) (trans xy≈yx (sym (sealed-∙-group 𝒢 y x)))

  -- ... and conversely.
  unsealed-commutes : (x y : 𝕌[ 𝑮 ]) → Commutes (Sealedᵍᵖ 𝒢) x y → Commutes 𝒢 x y
  unsealed-commutes x y xy≈yx =
    trans (sym (sealed-∙-group 𝒢 x y)) (trans xy≈yx (sealed-∙-group 𝒢 y x))

  -- The centralizer of N in 𝒢 lies in its centralizer in the sealed view ...
  sealed-centralizer : (N : Pred 𝕌[ 𝑮 ] ℓ) → centralizer 𝒢 N ⊆ centralizer (Sealedᵍᵖ 𝒢) N
  sealed-centralizer N {g} g∈C x x∈N = sealed-commutes g x (g∈C x x∈N)

  -- ... and conversely.
  unsealed-centralizer : (N : Pred 𝕌[ 𝑮 ] ℓ) → centralizer (Sealedᵍᵖ 𝒢) N ⊆ centralizer 𝒢 N
  unsealed-centralizer N {g} g∈C x x∈N = unsealed-commutes g x (g∈C x x∈N)

  -- The center of 𝒢 lies in the center of the sealed view ...
  sealed-center : (ℓ₀ : Level) → center 𝒢 ℓ₀ ⊆ center (Sealedᵍᵖ 𝒢) ℓ₀
  sealed-center ℓ₀ = sealed-centralizer (Simple.Full 𝒢 ℓ₀)

  -- ... and conversely.
  unsealed-center : (ℓ₀ : Level) → center (Sealedᵍᵖ 𝒢) ℓ₀ ⊆ center 𝒢 ℓ₀
  unsealed-center ℓ₀ = unsealed-centralizer (Simple.Full 𝒢 ℓ₀)

  -- A predicate whose members commute in 𝒢 has members that commute in the sealed view ...
  sealed-abelian : (ℓ₀ : Level) {N : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  Abelian 𝒢 ℓ₀ N → Abelian (Sealedᵍᵖ 𝒢) ℓ₀ N
  sealed-abelian ℓ₀ N-ab x y x∈N y∈N = sealed-commutes x y (N-ab x y x∈N y∈N)

  -- ... and conversely.
  unsealed-abelian : (ℓ₀ : Level) {N : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  Abelian (Sealedᵍᵖ 𝒢) ℓ₀ N → Abelian 𝒢 ℓ₀ N
  unsealed-abelian ℓ₀ N-ab x y x∈N y∈N = unsealed-commutes x y (N-ab x y x∈N y∈N)

  -- A pair that does not commute in 𝒢 does not commute in the sealed view ...
  sealed-noncommutingPair : (ℓ₀ : Level) → NoncommutingPair 𝒢 ℓ₀ → NoncommutingPair (Sealedᵍᵖ 𝒢) ℓ₀
  sealed-noncommutingPair ℓ₀ (a , b , ab≉ba) = a , b , λ ab≈ba → ab≉ba (unsealed-commutes a b ab≈ba)

  -- ... and conversely.
  unsealed-noncommutingPair : (ℓ₀ : Level) → NoncommutingPair (Sealedᵍᵖ 𝒢) ℓ₀ → NoncommutingPair 𝒢 ℓ₀
  unsealed-noncommutingPair ℓ₀ (a , b , ab≉ba) = a , b , λ ab≈ba → ab≉ba (sealed-commutes a b ab≈ba)

  -- The commutator in the sealed view is the commutator in 𝒢.
  sealed-commutator-group : (x y : 𝕌[ 𝑮 ]) → commutator (Sealedᵍᵖ 𝒢) x y ≈ commutator 𝒢 x y
  sealed-commutator-group x y =
    sealed-∙-cong-group 𝒢  (mul (Sealedᵍᵖ 𝒢) (mul (Sealedᵍᵖ 𝒢) x y) (inv (Sealedᵍᵖ 𝒢) x))
                           (mul 𝒢 (mul 𝒢 x y) (inv 𝒢 x)) (inv (Sealedᵍᵖ 𝒢) y) (inv 𝒢 y)
      (sealed-∙-cong-group 𝒢 (mul (Sealedᵍᵖ 𝒢) x y) (mul 𝒢 x y) (inv (Sealedᵍᵖ 𝒢) x) (inv 𝒢 x)
                             (sealed-∙-group 𝒢 x y) (sealed-⁻¹-group 𝒢 x))
      (sealed-⁻¹-group 𝒢 y)
```

#### Products of complexes

The product `P ∙ᶜ Q` of two complexes is the set of elements equal to a product
of a member of `P` and a member of `Q`, so it holds of the same elements in the
two groups, with no hypothesis on `P` or `Q`.  With it move the two predicates
of [Classical.Structures.Group.Complements][] that are built from it: that `P`
and `Q` permute (`P ∙ᶜ Q` and `Q ∙ᶜ P` are equal), and that every element
factors as a product of a member of `P` and a member of `Q`.

```agda
  -- The product of two complexes in 𝒢 lies in their product in the sealed view ...
  sealed-complexProduct : (P : Pred 𝕌[ 𝑮 ] ℓ) (Q : Pred 𝕌[ 𝑮 ] ℓ')
    →  complexProduct 𝒢 P Q ⊆ complexProduct (Sealedᵍᵖ 𝒢) P Q
  sealed-complexProduct P Q (p , q , p∈P , q∈Q , x≈pq) =
    p , q , p∈P , q∈Q , trans x≈pq (sym (sealed-∙-group 𝒢 p q))

  -- ... and conversely.
  unsealed-complexProduct : (P : Pred 𝕌[ 𝑮 ] ℓ) (Q : Pred 𝕌[ 𝑮 ] ℓ')
    →  complexProduct (Sealedᵍᵖ 𝒢) P Q ⊆ complexProduct 𝒢 P Q
  unsealed-complexProduct P Q (p , q , p∈P , q∈Q , x≈pq) =
    p , q , p∈P , q∈Q , trans x≈pq (sealed-∙-group 𝒢 p q)

  -- Complexes that permute in 𝒢 permute in the sealed view ...
  sealed-permutes : (P : Pred 𝕌[ 𝑮 ] ℓ) (Q : Pred 𝕌[ 𝑮 ] ℓ')
    →  permutes 𝒢 P Q → permutes (Sealedᵍᵖ 𝒢) P Q
  sealed-permutes P Q (PQ⊆QP , QP⊆PQ) =
      (λ x∈PQ → sealed-complexProduct Q P (PQ⊆QP (unsealed-complexProduct P Q x∈PQ)))
    , (λ x∈QP → sealed-complexProduct P Q (QP⊆PQ (unsealed-complexProduct Q P x∈QP)))

  -- ... and conversely.
  unsealed-permutes : (P : Pred 𝕌[ 𝑮 ] ℓ) (Q : Pred 𝕌[ 𝑮 ] ℓ')
    →  permutes (Sealedᵍᵖ 𝒢) P Q → permutes 𝒢 P Q
  unsealed-permutes P Q (PQ⊆QP , QP⊆PQ) =
      (λ x∈PQ → unsealed-complexProduct Q P (PQ⊆QP (sealed-complexProduct P Q x∈PQ)))
    , (λ x∈QP → unsealed-complexProduct P Q (QP⊆PQ (sealed-complexProduct Q P x∈QP)))

  -- A factorization of 𝒢 by P and Q is one of the sealed view ...
  sealed-factors : (P : Pred 𝕌[ 𝑮 ] ℓ) (Q : Pred 𝕌[ 𝑮 ] ℓ')
    →  Factors 𝒢 P Q → Factors (Sealedᵍᵖ 𝒢) P Q
  sealed-factors P Q PQ x = sealed-complexProduct P Q (PQ x)

  -- ... and conversely.
  unsealed-factors : (P : Pred 𝕌[ 𝑮 ] ℓ) (Q : Pred 𝕌[ 𝑮 ] ℓ')
    →  Factors (Sealedᵍᵖ 𝒢) P Q → Factors 𝒢 P Q
  unsealed-factors P Q PQ x = unsealed-complexProduct P Q (PQ x)
```

#### The coset relation

Two elements `x` and `y` are related by the coset relation of a subgroup `H`
when `x ⁻¹ ∙ y` is in `H` ([Classical.Structures.Group.Cosets][]), and by the
relation `NormalRel`{.AgdaFunction} of [Classical.Structures.Group.Congruences][]
when `x ∙ y ⁻¹` is.  The two quotients, taken in the two groups, are equal but
are not the same term, so each relation moves when the predicate respects the
equality: a subgroup does, and the coset relation of a subgroup of one group is
that of the same subgroup of the other.

```agda
  -- Elements related by the coset relation of H in 𝒢 are related in the sealed view ...
  sealed-cosetRel : {H : Pred 𝕌[ 𝑮 ] ℓ} (H-sub : IsSubgroup 𝒢 H) (x y : 𝕌[ 𝑮 ])
    →  cosetRel 𝒢 H H-sub x y → cosetRel (Sealedᵍᵖ 𝒢) H (sealed-isSubgroup 𝒢 H-sub) x y
  sealed-cosetRel H-sub x y x∼y = IsSubgroup.respects H-sub (sym x⁻¹y≈) x∼y
    where
    x⁻¹y≈ : mul (Sealedᵍᵖ 𝒢) (inv (Sealedᵍᵖ 𝒢) x) y ≈ mul 𝒢 (inv 𝒢 x) y
    x⁻¹y≈ = sealed-∙-cong-group 𝒢 (inv (Sealedᵍᵖ 𝒢) x) (inv 𝒢 x) y y (sealed-⁻¹-group 𝒢 x) refl

  -- ... and conversely.
  unsealed-cosetRel : {H : Pred 𝕌[ 𝑮 ] ℓ} (H-sub : IsSubgroup (Sealedᵍᵖ 𝒢) H) (x y : 𝕌[ 𝑮 ])
    →  cosetRel (Sealedᵍᵖ 𝒢) H H-sub x y → cosetRel 𝒢 H (unsealed-isSubgroup 𝒢 H-sub) x y
  unsealed-cosetRel H-sub x y x∼y = IsSubgroup.respects H-sub x⁻¹y≈ x∼y
    where
    x⁻¹y≈ : mul (Sealedᵍᵖ 𝒢) (inv (Sealedᵍᵖ 𝒢) x) y ≈ mul 𝒢 (inv 𝒢 x) y
    x⁻¹y≈ = sealed-∙-cong-group 𝒢 (inv (Sealedᵍᵖ 𝒢) x) (inv 𝒢 x) y y (sealed-⁻¹-group 𝒢 x) refl

  -- Elements related by NormalRel N in 𝒢 are related in the sealed view ...
  sealed-normalRel : {N : Pred 𝕌[ 𝑮 ] ℓ} → N Respects _≈_ → (x y : 𝕌[ 𝑮 ])
    →  NormalRel 𝒢 N x y → NormalRel (Sealedᵍᵖ 𝒢) N x y
  sealed-normalRel resp x y x∼y = resp (sym xy⁻¹≈) x∼y
    where
    xy⁻¹≈ : mul (Sealedᵍᵖ 𝒢) x (inv (Sealedᵍᵖ 𝒢) y) ≈ mul 𝒢 x (inv 𝒢 y)
    xy⁻¹≈ = sealed-∙-cong-group 𝒢 x x (inv (Sealedᵍᵖ 𝒢) y) (inv 𝒢 y) refl (sealed-⁻¹-group 𝒢 y)

  -- ... and conversely.
  unsealed-normalRel : {N : Pred 𝕌[ 𝑮 ] ℓ} → N Respects _≈_ → (x y : 𝕌[ 𝑮 ])
    →  NormalRel (Sealedᵍᵖ 𝒢) N x y → NormalRel 𝒢 N x y
  unsealed-normalRel resp x y x∼y = resp xy⁻¹≈ x∼y
    where
    xy⁻¹≈ : mul (Sealedᵍᵖ 𝒢) x (inv (Sealedᵍᵖ 𝒢) y) ≈ mul 𝒢 x (inv 𝒢 y)
    xy⁻¹≈ = sealed-∙-cong-group 𝒢 x x (inv (Sealedᵍᵖ 𝒢) y) (inv 𝒢 y) refl (sealed-⁻¹-group 𝒢 y)
```

#### Minimal normal subgroups and monoliths

The records of [Classical.Structures.Group.MinimalNormal][] quantify over normal
subgroups and nontrivial predicates.  A record of `𝒢` gives the record of the
sealed view by moving its own normal subgroup and its nontriviality to the sealed
view, and by moving each normal subgroup and nontrivial predicate it is applied to
back to `𝒢`; the converse is the same with the directions exchanged.

```agda
  -- A minimal normal subgroup of 𝒢 is one of the sealed view ...
  sealed-isMinimalNormal : (ℓ₀ : Level) {M : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  IsMinimalNormal 𝒢 ℓ₀ M → IsMinimalNormal (Sealedᵍᵖ 𝒢) ℓ₀ M
  sealed-isMinimalNormal ℓ₀ M-min = record
    { normalSubgroup  = sealed-isNormalSubgroup ℓ₀ (MinimalNormal.IsMinimalNormal.normalSubgroup M-min)
    ; nontrivial      = sealed-nontrivial ℓ₀ (MinimalNormal.IsMinimalNormal.nontrivial M-min)
    ; minimal         = λ N N-nsg N⊆M N-nt →
        MinimalNormal.IsMinimalNormal.minimal M-min N  (unsealed-isNormalSubgroup ℓ₀ N-nsg) N⊆M
                                                       (unsealed-nontrivial ℓ₀ N-nt)
    }

  -- ... and conversely.
  unsealed-isMinimalNormal : (ℓ₀ : Level) {M : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  IsMinimalNormal (Sealedᵍᵖ 𝒢) ℓ₀ M → IsMinimalNormal 𝒢 ℓ₀ M
  unsealed-isMinimalNormal ℓ₀ M-min = record
    { normalSubgroup  = unsealed-isNormalSubgroup ℓ₀ (MinimalNormal.IsMinimalNormal.normalSubgroup M-min)
    ; nontrivial      = unsealed-nontrivial ℓ₀ (MinimalNormal.IsMinimalNormal.nontrivial M-min)
    ; minimal         = λ N N-nsg N⊆M N-nt →
        MinimalNormal.IsMinimalNormal.minimal M-min N  (sealed-isNormalSubgroup ℓ₀ N-nsg) N⊆M
                                                       (sealed-nontrivial ℓ₀ N-nt)
    }

  -- A minimal normal subgroup of 𝒢 against witnessed subgroups is one of the sealed view ...
  sealed-isMinimalNormalʷ : (ℓ₀ : Level) {M : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  IsMinimalNormalʷ 𝒢 ℓ₀ M → IsMinimalNormalʷ (Sealedᵍᵖ 𝒢) ℓ₀ M
  sealed-isMinimalNormalʷ ℓ₀ M-min = record
    { normalSubgroupʷ  = sealed-isNormalSubgroup ℓ₀ (MinimalNormal.IsMinimalNormalʷ.normalSubgroupʷ M-min)
    ; witnessedʷ       = sealed-hasNontrivialWitness ℓ₀ (MinimalNormal.IsMinimalNormalʷ.witnessedʷ M-min)
    ; minimalʷ         = λ N N-nsg N⊆M N-wit →
        MinimalNormal.IsMinimalNormalʷ.minimalʷ M-min N  (unsealed-isNormalSubgroup ℓ₀ N-nsg) N⊆M
                                                         (unsealed-hasNontrivialWitness ℓ₀ N-wit)
    }

  -- ... and conversely.
  unsealed-isMinimalNormalʷ : (ℓ₀ : Level) {M : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  IsMinimalNormalʷ (Sealedᵍᵖ 𝒢) ℓ₀ M → IsMinimalNormalʷ 𝒢 ℓ₀ M
  unsealed-isMinimalNormalʷ ℓ₀ M-min = record
    { normalSubgroupʷ  = unsealed-isNormalSubgroup ℓ₀ (MinimalNormal.IsMinimalNormalʷ.normalSubgroupʷ M-min)
    ; witnessedʷ       = unsealed-hasNontrivialWitness ℓ₀ (MinimalNormal.IsMinimalNormalʷ.witnessedʷ M-min)
    ; minimalʷ         = λ N N-nsg N⊆M N-wit →
        MinimalNormal.IsMinimalNormalʷ.minimalʷ M-min N  (sealed-isNormalSubgroup ℓ₀ N-nsg) N⊆M
                                                         (sealed-hasNontrivialWitness ℓ₀ N-wit)
    }

  -- A monolith of 𝒢 is a monolith of the sealed view ...
  sealed-isMonolithᵍ : (ℓ₀ : Level) {M : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  IsMonolithᵍ 𝒢 ℓ₀ M → IsMonolithᵍ (Sealedᵍᵖ 𝒢) ℓ₀ M
  sealed-isMonolithᵍ ℓ₀ M-mono = record
    { isMinimalNormal  = sealed-isMinimalNormal ℓ₀ (MinimalNormal.IsMonolithᵍ.isMinimalNormal M-mono)
    ; least            = λ N N-nsg N-nt →
        MinimalNormal.IsMonolithᵍ.least M-mono N  (unsealed-isNormalSubgroup ℓ₀ N-nsg)
                                                  (unsealed-nontrivial ℓ₀ N-nt)
    }

  -- ... and conversely.
  unsealed-isMonolithᵍ : (ℓ₀ : Level) {M : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  IsMonolithᵍ (Sealedᵍᵖ 𝒢) ℓ₀ M → IsMonolithᵍ 𝒢 ℓ₀ M
  unsealed-isMonolithᵍ ℓ₀ M-mono = record
    { isMinimalNormal  = unsealed-isMinimalNormal ℓ₀ (MinimalNormal.IsMonolithᵍ.isMinimalNormal M-mono)
    ; least            = λ N N-nsg N-nt →
        MinimalNormal.IsMonolithᵍ.least M-mono N  (sealed-isNormalSubgroup ℓ₀ N-nsg)
                                                  (sealed-nontrivial ℓ₀ N-nt)
    }

  -- A group with a monolith has a sealed view with the same monolith ...
  sealed-hasMonolithᵍ : (ℓ₀ : Level) → HasMonolithᵍ 𝒢 ℓ₀ → HasMonolithᵍ (Sealedᵍᵖ 𝒢) ℓ₀
  sealed-hasMonolithᵍ ℓ₀ (M , M-mono) = M , sealed-isMonolithᵍ ℓ₀ M-mono

  -- ... and conversely.
  unsealed-hasMonolithᵍ : (ℓ₀ : Level) → HasMonolithᵍ (Sealedᵍᵖ 𝒢) ℓ₀ → HasMonolithᵍ 𝒢 ℓ₀
  unsealed-hasMonolithᵍ ℓ₀ (M , M-mono) = M , unsealed-isMonolithᵍ ℓ₀ M-mono

  -- Witnessed nontriviality in 𝒢 gives it in the sealed view ...
  sealed-witnessedNontriviality : (ℓ₀ : Level)
    →  WitnessedNontriviality 𝒢 ℓ₀ → WitnessedNontriviality (Sealedᵍᵖ 𝒢) ℓ₀
  sealed-witnessedNontriviality ℓ₀ wit N N-nsg N-nt =
    sealed-hasNontrivialWitness ℓ₀ (wit N (unsealed-isNormalSubgroup ℓ₀ N-nsg) (unsealed-nontrivial ℓ₀ N-nt))

  -- ... and conversely.
  unsealed-witnessedNontriviality : (ℓ₀ : Level)
    →  WitnessedNontriviality (Sealedᵍᵖ 𝒢) ℓ₀ → WitnessedNontriviality 𝒢 ℓ₀
  unsealed-witnessedNontriviality ℓ₀ wit N N-nsg N-nt =
    unsealed-hasNontrivialWitness ℓ₀ (wit N (sealed-isNormalSubgroup ℓ₀ N-nsg) (sealed-nontrivial ℓ₀ N-nt))
```

#### Simple groups

A group is simple when every normal subgroup with a member that is not the
identity is the whole group ([Classical.Structures.Group.Simple][]).  The
definition quantifies over normal subgroups and their witnesses, so simplicity
moves as the records above do.  In particular a group whose simplicity is
computed (by a certificate, say) has a simple sealed view.  The module of simple
groups opens [Classical.Structures.Group.MinimalNormal][] at the level `ρ ⊔ ℓ₀`,
which is the level at which the lemmas below apply those above.

```agda
  -- The sealed view of a simple group is simple ...
  sealed-isSimple : (ℓ₀ : Level) → IsSimple 𝒢 ℓ₀ → IsSimple (Sealedᵍᵖ 𝒢) ℓ₀
  sealed-isSimple ℓ₀ simple N N-nsg N-wit =
    simple N (unsealed-isNormalSubgroup (ρ ⊔ ℓ₀) N-nsg) (unsealed-hasNontrivialWitness (ρ ⊔ ℓ₀) N-wit)

  -- ... and a group whose sealed view is simple is simple.
  unsealed-isSimple : (ℓ₀ : Level) → IsSimple (Sealedᵍᵖ 𝒢) ℓ₀ → IsSimple 𝒢 ℓ₀
  unsealed-isSimple ℓ₀ simple N N-nsg N-wit =
    simple N (sealed-isNormalSubgroup (ρ ⊔ ℓ₀) N-nsg) (sealed-hasNontrivialWitness (ρ ⊔ ℓ₀) N-wit)

  -- The sealed view of a nonabelian simple group is nonabelian simple ...
  sealed-isNonabelianSimple : (ℓ₀ : Level)
    →  IsNonabelianSimple 𝒢 ℓ₀ → IsNonabelianSimple (Sealedᵍᵖ 𝒢) ℓ₀
  sealed-isNonabelianSimple ℓ₀ nas = record
    { simple        = sealed-isSimple ℓ₀ (Simple.IsNonabelianSimple.simple nas)
    ; noncommuting  = sealed-noncommutingPair ℓ₀ (Simple.IsNonabelianSimple.noncommuting nas)
    }

  -- ... and conversely.
  unsealed-isNonabelianSimple : (ℓ₀ : Level)
    →  IsNonabelianSimple (Sealedᵍᵖ 𝒢) ℓ₀ → IsNonabelianSimple 𝒢 ℓ₀
  unsealed-isNonabelianSimple ℓ₀ nas = record
    { simple        = unsealed-isSimple ℓ₀ (Simple.IsNonabelianSimple.simple nas)
    ; noncommuting  = unsealed-noncommutingPair ℓ₀ (Simple.IsNonabelianSimple.noncommuting nas)
    }
```

#### Maximal subgroups

A maximal subgroup is a proper subgroup below which every subgroup containing it
is either the subgroup itself or the whole group
([Classical.Structures.Group.MaximalSubgroup][]).  It is built from subgroups
alone, so it moves by the subgroup lemmas.

```agda
  -- A maximal subgroup of 𝒢 is a maximal subgroup of the sealed view ...
  sealed-isMaximalSubgroup : (ℓ₀ : Level) {H : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  IsMaximalSubgroup 𝒢 ℓ₀ H → IsMaximalSubgroup (Sealedᵍᵖ 𝒢) ℓ₀ H
  sealed-isMaximalSubgroup ℓ₀ H-max = record
    { isSubgroup  = sealed-isSubgroup 𝒢 (MaximalSubgroup.IsMaximalSubgroup.isSubgroup H-max)
    ; proper      = MaximalSubgroup.IsMaximalSubgroup.proper H-max
    ; classify    = λ K K-sub H⊆K →
        MaximalSubgroup.IsMaximalSubgroup.classify H-max K (unsealed-isSubgroup 𝒢 K-sub) H⊆K
    }

  -- ... and conversely.
  unsealed-isMaximalSubgroup : (ℓ₀ : Level) {H : Pred 𝕌[ 𝑮 ] (α ⊔ ℓ₀)}
    →  IsMaximalSubgroup (Sealedᵍᵖ 𝒢) ℓ₀ H → IsMaximalSubgroup 𝒢 ℓ₀ H
  unsealed-isMaximalSubgroup ℓ₀ H-max = record
    { isSubgroup  = unsealed-isSubgroup 𝒢 (MaximalSubgroup.IsMaximalSubgroup.isSubgroup H-max)
    ; proper      = MaximalSubgroup.IsMaximalSubgroup.proper H-max
    ; classify    = λ K K-sub H⊆K →
        MaximalSubgroup.IsMaximalSubgroup.classify H-max K (sealed-isSubgroup 𝒢 K-sub) H⊆K
    }
```
