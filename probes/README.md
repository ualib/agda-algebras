<!-- File: probes/README.md -->

# The conversion-cost probes

These modules measure what it costs Agda to compare two spellings of one
element at a concrete algebraic structure, the question of issue M1-24.  The
cause, the decision it led to (the sealed views of `Setoid.Algebras.Sealed` and
`Classical/Sealed/`), and the rule for contributors are recorded in [ADR-002],
section 1, and in the style guide's [Comparisons at a concrete
structure][style].  This file is the record of the measurements.

## Running them

`make probes` checks each module of `probes/Probes/` from a removed interface,
under the library's flags (each module's own pragma), a 4 GB heap and a 600 s
timeout, with `--profile=definitions`, and prints each definition that the
profile lists with its time.  A definition the profile does not list took under
about 10 ms.  The target fails when a probe does not check, and it is not part of
`make check`, the aggregators, the site or the package.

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
+  `Probes.Placement` changes one thing at a time to find where the cost comes
   from, and `Probes.TwoCopies` reproduces it with the standard library alone.
+  `Probes.Remedies` and `Probes.NoFastReduce` measure the remedies that were not
   adopted.
+  `probes/agda-groups/Probes/` holds the issue's `Scratch.Encoding` and the
   comment's `Scratch.CopiesSym`, at agda-groups' symmetric groups, and
   `Probes.SealedBaseline`, which runs the subgroup probes of agda-groups' issue 58
   at the sealed view.
+  `probes/Probes/Base/` defines the groups and bundles that the probes share.

## The measurements

Measured on 2026-12-20, from 09:03 to 09:12, with Agda 2.9.0, the standard
library 2.4.1, this library on the branch of M1-24, and agda-groups at
`cf8c969`: on mains power, pinned to one performance core of an Intel i9-12900H,
by `taskset -c 2 make probes`, run twice (the two runs agreed within 10 percent;
the first is given).  "Under 10 ms" means that the profile did not list the
definition.

At the library's concrete groups, a product of k factors (milliseconds) was as
follows:

| Group | Through | 4 | 6 | 8 |
| --- | --- | --- | --- | --- |
| permutations of `Fin n` (`SymN`) | `Group-Op` | 23 | 106 | 824 |
| S₃ (Cayley table) | `Group-Op` | under 10 | under 10 | 14 |
| V₄ (Cayley table) | `Group-Op` | under 10 | under 10 | under 10 |
| ℤ under addition | `Group-Op` | under 10 | under 10 | under 10 |
| S₃ × V₄ | `Group-Op` | 15 | 167 | 2,225 |
| S₃² | `Group-Op` | under 10 | under 10 | 17 |
| wreath product of S₃ by V₄ | `Group-Op` | 57 | 1,580 | heap exhausted |
| A₅ (Cayley table, 60 elements) | `Group-Op` | 720 | 4,054 | heap exhausted |
| each of the above | the bundle | under 10 | under 10 | under 10 (wreath: 24) |
| each of the above | `Group-Op` at the sealed view | under 10 | under 10 | under 10 |

The two entries "heap exhausted" are from the night before (one run each, under
a 4 GB heap), and the modules stop short of them.  The wreath product's bundle is
listed at eight factors because its product is built from `Group-Op`'s products
of its factors.

At the other structures, every product through two openings of the operations
module was under 10 ms at four, six and eight factors (`Magma-Op`,
`Semigroup-Op`, `CommutativeSemigroup-Op` and `CommutativeMonoid-Op` at the
naturals, `Monoid-Op` at lists, `AbelianGroup-Op` at the integers under
addition, `Semilattice-Op` and `Lattice-Op` at the Booleans), except at the
multiplication of the integers: `Ring-Op` took 15 and 254 ms at six and eight
factors, and `CommutativeRing-Op` 19 and 296 ms, and both were under 10 ms at
the sealed views.  Every `own` probe was under 10 ms.

At the permutations of the standard library (`Probes.StdlibPermutations`,
through `Group-Op`), a product took 13, 20, 42, 126, 252 and 872 ms at three to
eight factors, and under 10 ms through the bundle at every length.  At
agda-groups' Sym(n) (`Probes.Encoding`, same sitting) it took 312, 728, 1,203 and
1,910 ms at three to six factors through `Group-Op`, against 10, 22, 40 and
63 ms through the bundle.  In a subgroup of Sym(m) taken as a group, agda-groups'
own `Scratch.Baseline` took 1,228, 2,017, 9,119 and 23,014 ms at two to five
factors, and 2,501 ms for `Coset.∼-sym` with its elements given, 4,217, 7,154
and 15,931 ms for `∼-sym`, `∼-trans` and `∼-congˡ` with their elements implicit.
At the sealed view of the same subgroup (`Probes.SealedBaseline`) every one of
those probes was under 10 ms, the three lemmas with implicit elements included.

## Where the cost comes from

The trigger is a *copy*: a name opened from a module applied to arguments.  Agda
keeps a copy in a type and replaces it by the original in a term, so a statement
written with opened names, and the term or the other module's lemma that it
meets, are two spellings that Agda compares by reducing both (`Probes.Copies`,
the issue's first comment).  With opened names in the type of the hypothesis,
eight factors took 853 ms whatever the term was written with (829 ms with
`Group-Op`'s names in full); with names in full in the type, with the module's
own names on both sides, or with the element left to Agda, under 10 ms.

The cost is in the reduction's result, not in the number of comparisons.  The
time is all in `Typing.CheckRHS` (`--profile=internal`), while the counts of
`--profile=conversion` grow only quadratically (33, 69, 98, 134, 177, 227 and 284
comparisons by reduction for two to eight factors).  With Agda's abstract
machine for reduction turned off (`--no-fast-reduce`), eight factors took 17 ms
in place of 1,212 ms; with the syntactic-equality shortcut of the conversion
checker turned off (`--no-syntactic-equality`), 68 ms.  These are from the night
before, in one sitting (from 23:55 to 00:42, mains power, pinned, with another
Agda session running on the machine), one run each.

`Probes.Placement` locates it, at eight factors (this morning's sitting): a
bundle whose product is the encoding's unfolding, `pair x y 0F ∘ₚ pair x y 1F`,
took 53 ms, and one that reads both arguments off one tuple 52 ms; with the
tuple in the second factor's place only, 64 ms, and in the first factor's place
only, under 10 ms; and with `x ∘ₚ const y x`, a closure over both factors in the
second place and no tuple at all, 60 ms.  Of a product's fields, the images
(whose head is the last factor) compared in under 10 ms, the preimages (whose
head is the first) in 53 ms.  So the cost comes from the second factor's place
holding the first factor.  The reading that fits these probes, the two flags and
the source of Agda 2.9.0 (`decodeClosure` in `TypeChecking/Reduce/Fast.hs`) is as
follows: to reduce a product, the machine evaluates the first factor; the place
of the second keeps a closure over the same, now evaluated, first factor; and
when the result is turned back into a term every pointer is decoded once for
each occurrence, an evaluated one as its value.  So the term doubles with each
factor, and the syntactic-equality check walks it.  Every curried operation of
the library has such a closure in its second place, since the interpretation
reads both arguments off one tuple.

The size of the group's own term matters too: the same group built from named
proofs took 115 ms at eight factors, against 824 ms with the issue's inline
lambdas; and A₅, whose product looks up a table of 3,600 entries, took 720 ms at
four factors where S₃, with a table of 36, took under 10 ms at eight.  The
products and wreath products, whose products are built from their factors'
curried products, grow fastest.  A group of operations that are module parameters, where
nothing computes, was under 10 ms (`Placement.Parameters`).

`Probes.TwoCopies` reproduces the cost with the standard library alone, for a
report to Agda: two applications of a module whose product is
`x ∘ₚ const y x` took 11, 63, 597 and 4,422 ms at six, eight, ten and twelve
factors, and the same with `x ∘ₚ y` under 10 ms at twelve.

## What was ruled out

+  **A curried encoding without the cost**.  No encoding of the curried
   operations over the tuple-indexed interpretation avoids it: the second
   argument's place always holds a closure over the tuple, and `x ∘ₚ const y x`
   shows that the cost needs no `pair`.
+  **Opaque operations at the concrete group** (`Remedies.Opaque`): under 10 ms at
   four, six and eight factors, as agda-groups' issue 58 found at its symmetric
   groups.  The sealed views generalize it, from any group, with no copy of the
   group's construction.
+  **The operations found by instance argument**, which makes no copies at all:
   writing a product of six factors in a term took 6,004 ms
   (`Remedies.Instances`), and a lemma for an arbitrary group leaves its
   constraints not solved unless its instance is written out.
+  **A statement given by a definition**, whose body Agda checks as a term:
   under 10 ms (`Remedies.Defined`), but every statement would need a name.
+  **The flags**.  `--no-fast-reduce` removes the cost (`Probes.NoFastReduce`: 14 ms
   at eight factors; at agda-groups' Sym(n), 125 ms at six against the bundle's
   60), but a module that evaluates checks about twice as slowly with it (a copy
   of A₅'s module took 16 to 22 s against 7 to 11 s), and on the command line it
   makes Agda check the standard library again.  `--no-syntactic-equality`
   makes comparisons of identical terms slow (every row of `CopiesSym` took 1.0 to
   2.2 s).  `--lossy-unification` made six factors take 13 s.

[ADR-002]: ../docs/adr/002-classical-layer-design.md
[style]: ../docs/STYLE_GUIDE.md#comparisons-at-a-concrete-structure
