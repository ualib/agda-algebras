<!-- File: probes/README.md -->

# The conversion-cost probes

These modules measure what it costs Agda to compare two spellings of one
element at a concrete algebraic structure, the question of issue M1-24.  The
cause, the decision it led to (the sealed views of `Setoid.Algebras.Sealed` and
`Classical/Sealed/`), and the rule for contributors are recorded in [ADR-002],
section 1, and in the style guide's [Comparisons at a concrete
structure][style].  The cause is the one that Agda issue [4060][agda-4060]
records.  This file is the record of the measurements.

## Running them

`make probes` checks each module of `probes/Probes/` from a removed interface,
under the module's own pragma (the library's flags, with one flag more in
`Probes.CallByName`, `Probes.LossyUnification`, `Probes.NoFastReduce` and
`Probes.NoSyntacticEquality`), a 4 GB heap and a 600 s timeout, with
`--profile=definitions`, and prints each definition that the profile lists with
its time.  A definition the profile does not list took under about 10 ms.  The
target fails when a probe does not check or times out, and it is not part of
`make check`, the aggregators, the site or the package.

`probes/flag-cost.sh FLAG MODULE...` measures what a pragma flag costs in
modules of the library: it checks a copy of each module with the flag added to
its pragma, and a copy without, alternating, twice.  `probes/flag-cost.sh FLAG
--library` does the same for `make check`, with the flag in the pragma of every
module.  The flag goes in a pragma, never on the command line, where it makes
Agda check the standard library again.  The script's header says how to run it.

The times depend on the machine, on the core that ran the check, and on the
power state: on a laptop with performance and efficiency cores (an Intel
i9-12900H), every row took nearly twice as long on battery as on mains power,
with the ratios between the rows unchanged.  So pin the run to one performance
core, read the power state first (1 is mains power), and compare only figures
from one sitting, by their ratios, as follows:

    cat /sys/class/power_supply/AC*/online
    taskset -c 2 make probes

The modules under `probes/agda-groups/` import agda-groups, which this library
does not depend on, so the target does not check them; each one's header says
how to check it from a clone of agda-groups.

CI runs `make probes` after `make check`, so that a change to the library that
breaks a probe fails there.  CI judges only whether each probe checks; the times
of a shared runner mean nothing.

## The modules

+  `Probes.StdlibPermutations` and `Probes.Copies` are the modules of the issue
   and of its first comment (there named `Scratch.StdlibPermutations` and
   `Scratch.Copies`).
+  `Probes.ConcreteGroups` and `Probes.A5` compare a product of four, six and
   eight factors at each of the library's concrete groups, through two openings
   of `Group-Op` (`opened`), of a standard-library bundle whose product is the
   carrier's own (`bundle`), and of `Group-Op` at the sealed view (`sealed`).
+  `Probes.Structures` does the same for each other structure with an operations
   module, at one concrete instance, against a module whose operation is the
   carrier's own (`own`).
+  `Probes.Placement` changes one thing at a time, at six to twelve factors, to
   find where the exponential growth comes from; `Probes.Copatterns` measures
   what the group's own term adds, with the same group behind a definition by
   copatterns; and `Probes.TwoCopies` reproduces the cost with the standard
   library alone.
+  `Probes.CallByName`, `Probes.LossyUnification`, `Probes.NoFastReduce` and
   `Probes.NoSyntacticEquality` check probes of the modules above with one flag
   more in their pragma, and `Probes.Remedies` measures the remedies that were
   not adopted.
+  `Probes.Move` moves a product from the sealed view to the group, five ways,
   and `Probes.SealedLength` compares products of sixteen to sixty-four factors
   at the sealed view.
+  `Probes.MoveNormal` moves normality and normal subgroups of both forms
   between S₃ × V₄ and its sealed view, in three spellings, with
   `sealed-subgroup` as the baseline, and applies `normal-conjugate-⊆` and
   `conj-action-∙` to what moved, in each group; `Probes.MoveGroupTheory` uses
   every other lemma of `Classical.Sealed.GroupTheory` once in each direction.
+  `probes/agda-groups/Probes/` holds the issue's `Scratch.Encoding`, at
   agda-groups' symmetric groups, the comment's `Scratch.CopiesSym`, at a
   subgroup of Sym(m) taken as a group, and `Probes.SealedBaseline`, which runs
   the subgroup probes of agda-groups' issue 58 at the sealed view.
+  `probes/Probes/Base/` defines the groups and bundles that the probes share,
   and the normal subgroups of S₃ × V₄ (`Probes.Base.Normal`).
+  `probes/flag-cost.sh` measures what a pragma flag costs where the library
   computes.

## The sittings

Each figure below names its sitting, and figures from two sittings are not
compared.  Every sitting ran Agda 2.9.0, the standard library 2.4.1 and this
library on the branch of M1-24 (S1 to S5) or of M3-16 (S6), on mains power,
pinned to one performance core of an Intel i9-12900H, while other sessions'
Agda checks ran at times on other cores.  The sittings were as follows:

| Sitting | When | Core | What ran |
| --- | --- | --- | --- |
| S1 | 2026-12-20, 09:03 to 09:12 | 2 | the probes of `probes/agda-groups/`, against agda-groups at `cf8c969` |
| S2 | 2026-12-20, 22:09 to 22:22 | 10 | copies of `Cyclic30` with and without `--call-by-name` |
| S3 | 2026-12-20, 22:28 to 22:43 | 10 | everything else: `make probes` twice, with a copy of every probe module with `--call-by-name` after each run, and the rest once or twice |
| S4 | 2026-12-20, 22:42 to 23:45 | 10 | `probes/flag-cost.sh --call-by-name --library` |
| S5 | 2026-12-22, 00:10 to 00:40 | 10 | `Probes.Move`, `Probes.SealedLength` and `Probes.Placement`, and copies of `Probes.Move` with eight factors |
| S6 | 2026-12-22, 22:10 to 22:14 | 2 | `make probes` twice, with `Probes.MoveNormal` and `Probes.MoveGroupTheory` |

In S3 the two runs of `make probes` agreed within 22 percent on every row of
100 ms or more (the median difference was 8 percent), and the first is given.
Below 100 ms, garbage collection alone moves a row by tens of milliseconds.
"Under 10 ms" means that the profile did not list the definition.

## The measurements

At the library's concrete groups, a product of k factors (milliseconds, S3) was
as follows.  The last column is the same probe with `--call-by-name` in its
pragma: `Probes.CallByName` for the permutations, the product, the wreath
product and A₅, and the copy of `Probes.ConcreteGroups` for the others.

| Group | Through | 4 | 6 | 8 | 8, with `--call-by-name` |
| --- | --- | --- | --- | --- | --- |
| permutations of `Fin n` (`SymN`) | `Group-Op` | 27 | 131 | 1,011 | 14 |
| S₃ (Cayley table) | `Group-Op` | under 10 | under 10 | 19 | under 10 |
| V₄ (Cayley table) | `Group-Op` | under 10 | under 10 | under 10 | under 10 |
| ℤ under addition | `Group-Op` | under 10 | under 10 | under 10 | under 10 |
| S₃ × V₄ | `Group-Op` | 18 | 208 | 2,774 | under 10 |
| S₃² | `Group-Op` | under 10 | under 10 | 22 | under 10 |
| wreath product of S₃ by V₄ | `Group-Op` | 71 | 1,970 | heap exhausted | under 10 |
| A₅ (Cayley table, 60 elements) | `Group-Op` | 938 | 5,268 | heap exhausted | under 10 |
| each of the above | the bundle | under 10 | under 10 | under 10 (wreath: 30) | |
| each of the above | `Group-Op` at the sealed view | under 10 | under 10 | under 10 | |

The two entries "heap exhausted" come from copies of `Probes.ConcreteGroups` and
`Probes.A5` with `opened₈` added, one run each in S3: the wreath product ran
out of a 4 GB heap after 38 s, and A₅ after 14 s.  The probe modules stop short
of them.  The wreath product's bundle is listed at eight factors because its
product is built from `Group-Op`'s products of its factors.

At the other structures (S3), every product through two openings of the
operations module was under 10 ms at four, six and eight factors (`Magma-Op`,
`Semigroup-Op`, `CommutativeSemigroup-Op` and `CommutativeMonoid-Op` at the
naturals, `Monoid-Op` at lists, `AbelianGroup-Op` at the integers under
addition, `Semilattice-Op` and `Lattice-Op` at the Booleans), except at the
multiplication of the integers: `Ring-Op` took 23 and 452 ms at six and eight
factors, and `CommutativeRing-Op` 19 and 302 ms, against 25 ms each at eight
with `--call-by-name`, and both were under 10 ms at the sealed views.  Every
`own` probe was under 10 ms.  The operations of the instances other than the
rings are stuck on variables (`+` on the naturals and the integers, `++`, `∧`),
so their figures show that a stuck operation costs nothing, not that every such
structure is safe: a monoid or a lattice whose operations compute meets the same
mechanism.  No sealed view is packaged for those structures; `Sealed` with
`sealed-⊧` gives one.

At the permutations of the standard library (`Probes.StdlibPermutations`,
through `Group-Op`, S3), a product took 16, 25, 52, 157, 316 and 1,043 ms at
three to eight factors, 17 ms at eight with `--call-by-name`, and under 10 ms
through the bundle at every length.  At agda-groups' Sym(n) (`Probes.Encoding`,
S1) it took 312, 728, 1,203 and 1,910 ms at three to six factors through
`Group-Op`, against 10, 22, 40 and 63 ms through the bundle.

In a subgroup of Sym(m) taken as a group, agda-groups' `Scratch.Baseline` (from
its branch for issue 58, at `d6dae87`, checked in a clone of agda-groups at
`cf8c969`; S3) took the following, with a copy of it with `--call-by-name` in
its pragma beside each figure:

+  1,759, 2,744, 11,689 and 27,655 ms at two to five factors, against 48, 51,
   232 and 612 ms;
+  2,807 ms for `Coset.∼-sym` with its elements given, against 93 ms;
+  4,947, 9,215 and 18,896 ms for `∼-sym`, `∼-trans` and `∼-congˡ` with their
   elements implicit, against 224, 445 and 567 ms;
+  85.5 s for the whole module, against 4.6 s (the second run: 76.1 s against
   4.4 s).

At the sealed view of the same subgroup (`Probes.SealedBaseline`, S1) every one
of those probes was under 10 ms, the three lemmas with implicit elements
included.

## Moving between a group and its sealed view

Moving a product from the sealed view to the group, that is, proving that it
equals the same product taken in the group, is itself a comparison at the group,
so the cost above waits at the boundary.  `Probes.Move` moves a product of k
factors from the sealed view of S₃ × V₄ to the group, with the statement and the
proof written in different ways (milliseconds, S5):

| The group's side written with | The proof | 4 | 6 | 8 |
| --- | --- | --- | --- | --- |
| `Group-Op`'s own names (`own-lemma`) | `sealed-∙-cong-group`, every element given | under 10 | 18 | 34 |
| `Group-Op`'s own names, the sealed side in an opening's names (`mixed-lemma`) | the same | under 10 | 14 | 23 |
| `Group-Op`'s own names (`own-full`) | `sealed-∙-group`, `∙-cong` and `trans`, every element given | 19 | 49 | 94 |
| `Group-Op`'s own names (`own-chain`) | the same steps, the elements of `trans` left to Agda | 122 | 1,034 | 9,505 |
| the names of two openings (`opened-lemma`) | `sealed-∙-cong-group`, every element given | 114 | 712 | 6,316 |

The two figures of seconds at eight factors come from copies of the module with
that length added, one run each (the copy of `own-chain` used 3.7 GB of its
4 GB heap, which is why the module stops at six).  With the names of two
openings and the elements left to Agda, the three steps did not check at six
factors: they left metavariables not solved (a copy, one run).  The module ran
twice in S5, and the first run is given.  The two runs agreed within 3 percent
on every row of 30 ms or more but `opened-lemma`, which took 65 and 478 ms at
four and six factors in the second run.

So the lemma with the group's side in `Group-Op`'s own names is the cheap move,
and the sealed side may be written with any names.  The lemma is cheaper than
its own three steps written out because those steps are checked once, in the
lemma, at an arbitrary group.  The elements of `trans` matter as much as the
names: left to Agda, they are found by unification at the group.

At the sealed view itself the time of a comparison is in proportion to the
length of the product (`Probes.SealedLength`, S5): two spellings of a product of
sixteen factors took under 10 ms, of thirty-two factors 14 ms, and of
sixty-four factors 30 ms.

## Moving normality and the rest of the group theory

`Classical.Sealed.GroupTheory` moves what `Classical/Structures/Group/` builds
from the operations (normality, normal subgroups, centralizers, simplicity and
the rest) between a group and its sealed view.  `Probes.MoveNormal` moves the
normality of the trivial subgroup and of S₃ × 1, S₃ × 1 as a `NormalSubgroup`,
and the center 1 × V₄ as an `IsNormalSubgroup`, from S₃ × V₄ to its sealed view
and back, in three spellings: both sides in the modules' own names (`own`), the
group's side in the names of one opening (`mixed`), and both sides in the names
of two openings, one at each group (`opened`).  It then applies two lemmas of
`Conjugate` to the normality moved to the sealed view, and the same lemmas at
S₃ × V₄ itself, in the same names.  In S6 (milliseconds, the two runs given)
every move was under 10 ms, in every spelling, as was `sealed-subgroup` at the
same group, and the rows were as follows:

| Probe | `own` | `mixed` | `opened` |
| --- | --- | --- | --- |
| the moves, to the sealed view and back | under 10 | under 10 | under 10 |
| `normal-conjugate-⊆` in the sealed view | under 10 | under 10 | under 10 |
| `normal-conjugate-⊆` at S₃ × V₄ | under 10 | under 10 | |
| a conjugate by a product, by `conj-action-∙`, in the sealed view | under 10 | under 10 | under 10 |
| the same at S₃ × V₄ | 230, 230 | 187, 183 | |

The control, a product of six factors compared through two openings of
`Group-Op` at S₃ × V₄, took 214 and 216 ms.  So the moves cost nothing in any of
the three spellings, unlike the move of a product (`Probes.Move`): the types of
the normality lemmas hold no product of several factors.  What costs is a lemma
whose statement multiplies several elements, applied at the group itself;
applied in the sealed view after the move it took under 10 ms.  The probes of
`conj-action-∙` give the normality proofs their elements: left implicit, the
outer one is not solved at S₃ × V₄, where the conjugate computes to a pair and
S₃ × 1, defined by matching on a pair, is stuck on the metavariable, while in
the sealed view the conjugate is stuck and the element is solved.

`Probes.MoveGroupTheory` uses each of the other lemmas once in each direction at
S₃ × V₄, with both sides in the modules' own names and every element given, on
facts that Agda decides at the group where there are such (an element of S₃ × 1
that is not the identity, two pairs that commute and two that do not, the
center's commutativity, a coset) and on an arbitrary hypothesis otherwise.  In
S6 every one was under 10 ms.  The lemmas whose statement is an inclusion
`A ⊆ B` leave its element implicit, and the module has a variant of each such
probe that states the inclusion and leaves the element to Agda: the centralizer
of S₃ × 1 and the center, moved to the sealed view, took 11 and 10 ms in each run,
and the other variants, the converse moves among them, were under 10 ms.  The
reading is that Agda finds the element of an inclusion of a predicate of the
group by unification at the group, which reduces the predicate there, and finds
it at once when the predicate is the sealed view's; so a use at a concrete group
gives it.

## Where the cost comes from

### The trigger

The trigger is a *copy*: a name opened from a module applied to arguments.  Each
opening of `Group-Op` at a group makes its own copies of the group's operations.
Agda replaces a copy by its original in a term, but keeps the copy in a type.
So when a hypothesis or a lemma whose type is written with one opening's names
is used where a type written with another opening's names is expected, Agda
compares two different names, and it settles the comparison by reducing both
sides (`Probes.Copies`, the issue's first comment).  With opened names in the
type of the hypothesis, eight factors took 1,058 ms whatever the term was
written with (1,036 ms with `Group-Op`'s names in full; S3).  With names in
full in the type, with the module's own names on both sides, or with the element
left for Agda to infer, eight factors took under 10 ms.

### Two effects

The time has two factors, as follows (S3):

+  **The exponent: the second factor's place holds the first factor**.  In
   `Probes.Placement`, a bundle whose product is the encoding's unfolding,
   `pair x y 0F ∘ₚ pair x y 1F`, took 69, 476 and 3,999 ms at eight, ten and
   twelve factors.  A bundle whose product reads both arguments off one tuple
   took 62, 451 and 3,924 ms; one with the tuple in the second factor's place
   only, 62, 513 and 3,853 ms; and one with `x ∘ₚ const y x`, whose second
   argument mentions both factors and which has no tuple, 77, 691 and 4,873 ms.
   With the tuple in the first factor's place only, the product took under 10,
   11 and 14 ms.  So the time multiplies by seven to nine with every two
   factors when the second factor's place holds the first factor, and only
   then.
+  **The magnitude: the group's own value, read back in place of its name**.
   The same group behind a definition by copatterns (`sym-groupᶜ`, whose two
   components are those of `sym-group`) still computes by `refl`, and through
   two openings of `Group-Op` it took 53 ms at eight factors and 276 ms at ten
   (`Probes.Copatterns`), against 1,011 and 8,580 ms at `sym-group` itself: 15
   to 31 times faster over the two runs, and still growing about fivefold with
   every two factors.  The bundles of `Probes.Placement`, whose products do not
   go through the group, took 62 to 77 ms at eight factors and 451 to 691 ms at
   ten, the same order as the group defined by copatterns.  So the copattern
   definition of a concrete group is a measured mitigation, not a remedy.

The size of the group's own term matters in the same way: the same group built
from named proofs (`Placement.Named`) took 127 ms at eight factors, against
1,011 ms with the issue's inline lambdas; and A₅, whose product looks up a
table of 3,600 entries, took 938 ms at four factors, where S₃, with a table of
36, took 19 ms at eight.  The products and wreath products, whose products are
built from their factors' curried products, grow fastest.  A group of
operations that are module parameters, where nothing computes, was under 10 ms
(`Placement.Parameters`).  The library's own bundle view of the group
(`Placement.View`, two openings of `⟨ sym-group n ⟩ᵍᵖ`) took 955 ms at eight
factors, as much as `Group-Op`, since its fields are `Group-Op`'s operations.
The bundle view of the sealed view (`Placement.SealedView`, two openings of
`⟨ Sealedᵍᵖ (sym-group n) ⟩ᵍᵖ`) took under 10 ms at six and at eight factors
(S5, in which `View` took 757 ms at eight).  So a standard-library lemma is
applied at the bundle view of the sealed view.

### The mechanism

The reading that fits these probes, the flags below and the source of Agda 2.9.0
(`TypeChecking/Reduce/Fast.hs`) is as follows; Ulf Norell gave the same cause
for another example in Agda issue [4060][agda-4060].

1.  Agda reduces a term with an abstract machine, the default `--fast-reduce`.
    The machine holds each argument of a function as a *thunk*: a pointer to a
    closure, which is a term together with the values of its variables.  By
    default the machine evaluates by need: when it evaluates a thunk, it
    overwrites the thunk's closure with that closure's value.
2.  Through `Group-Op 𝒢`, the product `x ∙ y` unfolds to
    `pair x y 0F · pair x y 1F`, where `_·_` is the multiplication of `𝒢` and
    `pair x y` is the tuple of `x` and `y`.  The first factor `x` occurs in both
    arguments of `_·_`: in `pair x y 0F`, and in `pair x y 1F`, which reduces
    to `y`.  Both occurrences point to one thunk for `x`.
3.  At the permutations, the preimage field of `x ∘ₚ z` begins with the
    preimage field of `x`: `Inverse.from (x ∘ₚ z) i` reduces to
    `Inverse.from x (Inverse.from z i)`.  So, to reduce that field, the machine
    evaluates the thunk for `x`, and afterwards the thunk holds the value of
    `x`.  The thunk for `pair x y 1F` is not needed, so that thunk stays
    unevaluated, and its environment still points to the thunk for `x`.
4.  When the machine stops, `decodeClosure` converts the machine's result back
    into a term.  `decodeClosure` decodes the thunk behind a pointer anew at
    each occurrence of the pointer, and it decodes an evaluated thunk as its
    value, not as the term that the thunk started from.  So in the decoded
    term, the place of `pair x y 1F` holds a whole copy of the value of `x`.
5.  In a left-nested product, `x` is itself a product, so the value of `x`
    holds, in its own second place, a copy of the value of its own first
    factor, and so on down the product.  The decoded term doubles in size with
    each factor: this is the exponent.
6.  The operations of `Group-Op 𝒢` also share one pointer to the group `𝒢`,
    which the machine evaluates on its way to the group's multiplication.  So
    every implicit argument whose type mentions the carrier (the implicit type
    of `pair`, and the implicit arguments of the proof fields of `Inverse`) is
    decoded with the whole value of `𝒢` in it: this is the magnitude.  This
    step is the reading of the pull request's review, which `Probes.Copatterns`
    bears out; the share of each field was not measured again.
7.  The decoding is lazy, so the cost falls on whatever walks the decoded term:
    here the syntactic-equality check of the conversion checker.  The two sides
    of a comparison are decoded separately, so they share no subterm, and the
    check walks the long stretches on which they agree before it reaches a place
    where they differ, at each comparison by reduction.

`--profile=internal` puts 5,485 ms of the 6,421 ms that `Probes.TwoCopies`
takes in `Typing.CheckRHS`, the checking of the clauses' right-hand sides (S3).
`Probes.TwoCopies` reproduces the cost with the standard library alone: two
applications of a module whose product is `x ∘ₚ const y x` took 14, 78, 729 and
6,525 ms at six, eight, ten and twelve factors, and the same with `x ∘ₚ y`
13 ms at twelve (S3).

### Agda issue 4060 and the flags

Agda issue [4060][agda-4060], open since 2019, reports a check whose memory use
reached 25 GB in a minute from Agda 2.5.4 on, which a bisection traced to the
introduction of the abstract machine.  There, on 2020-03-25, Ulf Norell measured
a term growing from about 6k to 59M nodes in one reduction step under
call-by-need, against a peak of about 5k under call-by-name.  He traced it to
the sharing lost when the machine's result is turned back into a term, and added
the flag `--call-by-name`, with which the machine evaluates by name: it no
longer overwrites a thunk with its value (step 1 above), and the machine stays
on.  Each of the three flags that
reach the mechanism removes most of the cost, as follows (S3, `SymN` at eight
factors, 1,011 ms without a flag):

+  **`--call-by-name`** (`Probes.CallByName`): 14 ms, and every product of the
   table above under 15 ms with it, the two that exhaust a 4 GB heap without it
   included; `TwoCopies` at twelve factors 27 ms; and agda-groups' subgroup
   probes as listed above.  As a pragma it rechecks nothing, and it is accepted
   with `--safe`.
+  **`--no-fast-reduce`** (`Probes.NoFastReduce`), which turns the abstract
   machine off: 18 ms.
+  **`--no-syntactic-equality`** (`Probes.NoSyntacticEquality`), which turns off
   the check of step 7: 70 ms.

Not every cost of the probes is this mechanism: writing a product of six factors
in a term through operations found by instance argument (`Remedies.Instances`)
took 7,917 ms, and 6,271 ms with `--call-by-name`.

## What the flags cost where the library computes

Measured by `probes/flag-cost.sh`, or in S2 by the same procedure in a scratch
script that came before it, as follows:

+  **`--call-by-name` at the A₅ modules** (S3): a copy of
   `Examples.Classical.Groups.AlternatingGroup5` checked in 4.68 and 4.08 s
   with the flag, against 4.44 and 4.59 s without; one of its `Tables` module
   in 6.07 and 6.12 s, against 5.73 and 5.78 s.
+  **`--call-by-name` at `Cyclic30`** (S2), the certificate checked by Boolean
   folds: 33.0 s without the flag; with it, the check was stopped by its
   600 s timeout, so it costs at least 18 times as much.
+  **`--call-by-name` across the library** (S4): `make check` on a copy of
   `src/` took 78.9 s without the flag, from an empty build.  With the flag in
   every module's pragma it was stopped after 61 minutes, 57 of them in
   `Setoid.Congruences.Certificates.Lattice`, which takes 1.0 s without the
   flag (the profile of the run without it); `Cyclic30`, which waits on that
   module, had not started.
+  **`--no-fast-reduce` at A₅'s module** (S3): 9.56 and 9.26 s with the flag,
   against 4.69 and 4.45 s without, about twice as long.

## What was ruled out

+  **An encoding without the exponential growth**.  No encoding measured keeps
   the first factor out of the second factor's place, and every one of them
   doubles: the bundles of `Probes.Placement`, `x ∘ₚ const y x`, which needs no
   `pair`, and the group behind copatterns.  What an encoding changes is the
   magnitude: the group's own term, written out in every implicit argument that
   mentions the carrier.
+  **Opaque operations at the concrete group** (`Remedies.Opaque`): under 10 ms at
   four, six and eight factors, as agda-groups' issue 58 found at its symmetric
   groups.  The sealed views generalize it, from any group, with no copy of the
   group's construction.
+  **The operations found by instance argument**, which makes no copies at all:
   writing a product of six factors in a term took 7,917 ms
   (`Remedies.Instances`, S3).
+  **A statement given by a definition**, whose body Agda checks as a term:
   under 10 ms (`Remedies.Defined`), but every statement would need a name.
+  **`--no-fast-reduce`** as a remedy: it removes the cost, but a module that
   computes checks in about twice the time with it (the section above), and on
   the command line it makes Agda check the standard library again.
+  **`--no-syntactic-equality`** as a remedy: it turns the check off for every
   comparison in the module, identical terms included.
+  **`--lossy-unification`** (`Probes.LossyUnification`, S3): 114 ms at four
   factors and 11,245 ms at six, against 27 and 131 ms without it.
+  **`--call-by-name` across the library** (S4): `make check` with the flag in
   every pragma was stopped after 61 minutes, against 78.9 s without it.

Whether `--call-by-name` belongs in the pragma of a module that applies lemmas
at a concrete structure, beside the sealed view, is not decided; ADR-002
records it as open.

[ADR-002]: ../docs/adr/002-classical-layer-design.md
[style]: ../docs/STYLE_GUIDE.md#comparisons-at-a-concrete-structure
[agda-4060]: https://github.com/agda/agda/issues/4060
