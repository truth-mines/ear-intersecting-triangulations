module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Card

/-!
# Shared Core Definitions for Exact Ear-Intersecting Kalai–Meagher Conjecture

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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

end EarIntersectingTriangulations
