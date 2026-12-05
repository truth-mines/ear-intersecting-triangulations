module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Card

/-!
# Exact Ear-Intersecting Kalai–Meagher Conjecture for Polygon Triangulations

For every convex `sides`-gon (`sides ≥ 4`), let `Triangulation sides` be the type of
triangulations represented as `(sides - 3)`-element sets of pairwise non-crossing internal chords
(`Chord sides`), and let `IsEar` identify the *ear chords* cutting off a single apex vertex
(endpoints at cyclic distance `2`). A family `fam : Finset (Triangulation sides)` is
*ear-intersecting* (`IsEarIntersecting fam`) if every two triangulations in `fam` share at least
one ear chord.

This challenge states the two headline theorems resolving the exact ear-intersecting case of the
Kalai–Meagher conjecture (the primary open problem of Leader and Tan, *Some results on intersecting
families of triangulations*, `arXiv:2610.39116v1`, tightening their Theorem 3 upper bound
`T_{n-1} + T_{n-3}` to the sharp bound `T_{n-1} = C_{n-3}` for all `n ≥ 4`):

1. `earIntersecting_card_le`: every ear-intersecting family of triangulations of a convex
   `sides`-gon (`4 ≤ sides`) has cardinality at most `catalan (sides - 3)`.
2. `earIntersecting_card_eq_iff`: equality `fam.card = catalan (sides - 3)` holds if and only if
   `fam` is the full ear-star of some ear chord (`IsEar ear ∧ IsEarStar ear fam`).

The general diagonal-intersecting Kalai–Meagher conjecture (where pairs of triangulations may share
an arbitrary internal diagonal, not necessarily an ear) remains open.
-/

set_option autoImplicit false

@[expose] public section

namespace EarIntersectingTriangulations

/-- An internal chord (diagonal) of a convex `sides`-gon with vertices `Fin sides` in cyclic
order, represented canonically by endpoints `lo < hi` that are not cyclically adjacent
(`lo.val + 2 ≤ hi.val` and `hi.val + 1 < lo.val + sides`). -/
structure Chord (sides : ℕ) where
  lo : Fin sides
  hi : Fin sides
  lo_add_pair_le : lo.val + 2 ≤ hi.val
  hi_add_succ_lt : hi.val + 1 < lo.val + sides

/-- Two internal chords of a convex `sides`-gon cross if their endpoints strictly alternate in
cyclic order. -/
def ChordsCross {sides : ℕ} (chordA chordB : Chord sides) : Prop :=
  (chordA.lo.val < chordB.lo.val ∧ chordB.lo.val < chordA.hi.val ∧ chordA.hi.val < chordB.hi.val) ∨
  (chordB.lo.val < chordA.lo.val ∧ chordA.lo.val < chordB.hi.val ∧ chordB.hi.val < chordA.hi.val)

/-- A chord of a convex `sides`-gon is an *ear* (cuts off a single apex vertex) if its endpoints
lie at cyclic distance `2`: either `chord.hi = chord.lo + 2` or `chord.lo + sides = chord.hi + 2`. -/
def IsEar {sides : ℕ} (chord : Chord sides) : Prop :=
  chord.hi.val = chord.lo.val + 2 ∨ chord.lo.val + sides = chord.hi.val + 2

/-- A triangulation of a convex `sides`-gon: a set of `sides - 3` pairwise non-crossing internal
chords. -/
def Triangulation (sides : ℕ) : Type :=
  { chords : Finset (Chord sides) //
    chords.card = sides - 3 ∧
      ∀ chordA ∈ chords, ∀ chordB ∈ chords, ¬ ChordsCross chordA chordB }

/-- A family of triangulations of a convex `sides`-gon is *ear-intersecting* if every two
triangulations in the family share at least one ear chord. -/
def IsEarIntersecting {sides : ℕ} (fam : Finset (Triangulation sides)) : Prop :=
  ∀ triA ∈ fam, ∀ triB ∈ fam, ∃ ear : Chord sides, IsEar ear ∧ ear ∈ triA.val ∧ ear ∈ triB.val

/-- A family `fam` of triangulations of a convex `sides`-gon is the *full ear-star* of a chord
`ear` if `fam` consists of exactly every triangulation containing `ear`. -/
def IsEarStar {sides : ℕ} (ear : Chord sides) (fam : Finset (Triangulation sides)) : Prop :=
  ∀ tri : Triangulation sides, tri ∈ fam ↔ ear ∈ tri.val

/-- **Exact Ear-Intersecting Kalai–Meagher Upper Bound**:
For every convex `sides`-gon with `4 ≤ sides` and every ear-intersecting family `fam` of
triangulations, `fam.card ≤ catalan (sides - 3)` (the number `T_{sides - 1} = C_{sides - 3}`
of triangulations of a `(sides - 1)`-gon). -/
theorem earIntersecting_card_le {sides : ℕ} (hsides : 4 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersecting fam) :
    fam.card ≤ catalan (sides - 3) := by
  sorry

/-- **Full Ear-Star Uniqueness for Maximum Ear-Intersecting Families**:
For every convex `sides`-gon with `4 ≤ sides` and every ear-intersecting family `fam` of
triangulations, `fam.card = catalan (sides - 3)` if and only if `fam` is the full ear-star
of some ear chord `ear`. -/
theorem earIntersecting_card_eq_iff {sides : ℕ} (hsides : 4 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersecting fam) :
    fam.card = catalan (sides - 3) ↔
      ∃ ear : Chord sides, IsEar ear ∧ IsEarStar ear fam := by
  sorry

end EarIntersectingTriangulations
