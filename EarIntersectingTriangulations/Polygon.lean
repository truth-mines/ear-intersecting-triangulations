module

public import EarIntersectingTriangulations.CatalanWeights
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith
public import EarIntersectingTriangulations.ChallengeDefs

/-!
# Convex Polygon Chords, Ears, and Triangulations

This module builds the discrete geometry of triangulations of a convex `sides`-gon and their ears,
connecting polygon combinatorics to the Catalan and ear-avoidance weights from `CatalanWeights`.

## Main definitions

* `cyclicShift`, `cyclicSucc`, `cyclicPred`, `cyclicAdj`, `rotateVertex`: cyclic arithmetic and
  rotational symmetries on `Fin sides`.
* `Chord sides`, `mkChord`, `ChordsCross`, `rotateChord`: canonical non-boundary chords, crossing
  relation, and rotational equivalence.
* `earChord`, `allEars`: ear chords cutting off a single apex vertex and the set of all ears.
* `Triangulation sides`, `rotateTriangulation`, `IsEarIntersecting`, `earStar`: triangulations as
  pairwise non-crossing `(sides - 3)`-element chord sets, ear-intersecting families, and ear stars.

## Main results

* `card_noncrossing_le`, `triangulation_maximal`: every pairwise non-crossing chord set has at most
  `sides - 3` chords, so triangulations are inclusion-maximal.
* `apexDecompEquiv`, `card_triangulation_eq`: apex-triangle decomposition and exact Catalan count
  `Fintype.card (Triangulation sides) = polyTriangCount sides` for `sides ≥ 2`.
* `earCutEquiv`, `card_earStar`: ear-cutting bijection and exact ear-star count `T_{sides - 1}`.
* `card_ears_pos`, `pair_le_card_ears`: every triangulation has at least `1` ear for `sides ≥ 4`
  and at least `2` distinct ears for `sides ≥ 5`.
* `card_triangulations_superset_noncrossing`, `card_triangulations_inter_eq_noncrossing`,
  `card_triangulations_withEar_inter_eq`, `card_triangulations_avoidEar_inter_eq`: exact Catalan
  and ear-avoidance fiber counts for pairwise non-crossing ear sets.
* `earSwapEquiv`, `mem_earSwapEquiv_chord_iff`, `mem_earSwapEquiv_iff`: adjacent ear-swap
  bijection preserving membership of all chords disjoint from `{apex, cyclicSucc apex}`.
* `card_triangulations_half_ears`: exact count `2 * T_half` of triangulations of a `(2 * half)`-gon
  containing `half` ears (`half ≥ 3`), specializing to `2` for hexagons and `4` for octagons.
-/

set_option autoImplicit false

@[expose] public section

namespace EarIntersectingTriangulations

open Finset

/-! ### Cyclic arithmetic and rotational symmetries on `Fin sides` -/

/-- Cyclic translation by `shift` vertices on `Fin sides`. -/
def cyclicShift {sides : ℕ} (shift : ℕ) (vertex : Fin sides) : Fin sides :=
  ⟨(vertex.val + shift) % sides,
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) vertex.isLt)⟩

/-- Cyclic successor `(vertex + 1) mod sides` on `Fin sides`. -/
def cyclicSucc {sides : ℕ} (vertex : Fin sides) : Fin sides :=
  cyclicShift 1 vertex

/-- Cyclic predecessor `(vertex + sides - 1) mod sides` on `Fin sides`. -/
def cyclicPred {sides : ℕ} (vertex : Fin sides) : Fin sides :=
  cyclicShift (sides - 1) vertex

/-- Two vertices of a convex `sides`-gon are cyclically adjacent if one is the cyclic successor of
the other. -/
def cyclicAdj (sides : ℕ) (vertexA vertexB : Fin sides) : Prop :=
  vertexB = cyclicSucc vertexA ∨ vertexA = cyclicSucc vertexB

instance (sides : ℕ) : DecidableRel (cyclicAdj sides) := fun vertexA vertexB =>
  inferInstanceAs (Decidable (vertexB = cyclicSucc vertexA ∨ vertexA = cyclicSucc vertexB))

theorem cyclicShift_val {sides : ℕ} (shift : ℕ) (vertex : Fin sides) :
    (cyclicShift shift vertex).val = (vertex.val + shift) % sides := rfl

theorem cyclicSucc_val {sides : ℕ} (vertex : Fin sides) :
    (cyclicSucc vertex).val = (vertex.val + 1) % sides := rfl

theorem cyclicPred_val {sides : ℕ} (vertex : Fin sides) :
    (cyclicPred vertex).val = (vertex.val + (sides - 1)) % sides := rfl

@[simp]
theorem cyclicShift_base {sides : ℕ} (vertex : Fin sides) :
    cyclicShift 0 vertex = vertex := by
  apply Fin.ext
  simp [cyclicShift_val, Nat.mod_eq_of_lt vertex.isLt]

theorem cyclicShift_add {sides : ℕ} (shiftA shiftB : ℕ) (vertex : Fin sides) :
    cyclicShift shiftA (cyclicShift shiftB vertex) = cyclicShift (shiftB + shiftA) vertex := by
  apply Fin.ext
  simp only [cyclicShift_val]
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem cyclicShift_sides {sides : ℕ} (vertex : Fin sides) :
    cyclicShift sides vertex = vertex := by
  apply Fin.ext
  simp [cyclicShift_val, Nat.mod_eq_of_lt vertex.isLt]

theorem cyclicShift_mod {sides : ℕ} (shift : ℕ) (vertex : Fin sides) :
    cyclicShift (shift % sides) vertex = cyclicShift shift vertex := by
  apply Fin.ext
  simp only [cyclicShift_val]
  rw [Nat.add_mod_mod]

@[simp]
theorem cyclicSucc_cyclicPred {sides : ℕ} (vertex : Fin sides) :
    cyclicSucc (cyclicPred vertex) = vertex := by
  have hPos : 0 < sides := Nat.lt_of_le_of_lt (Nat.zero_le _) vertex.isLt
  unfold cyclicSucc cyclicPred
  rw [cyclicShift_add, Nat.sub_add_cancel hPos, cyclicShift_sides]

@[simp]
theorem cyclicPred_cyclicSucc {sides : ℕ} (vertex : Fin sides) :
    cyclicPred (cyclicSucc vertex) = vertex := by
  have hPos : 0 < sides := Nat.lt_of_le_of_lt (Nat.zero_le _) vertex.isLt
  unfold cyclicSucc cyclicPred
  rw [cyclicShift_add, show 1 + (sides - 1) = sides by omega, cyclicShift_sides]

theorem cyclicSucc_injective (sides : ℕ) : Function.Injective (@cyclicSucc sides) := by
  intro vertexA vertexB hEq
  have hApp := congrArg cyclicPred hEq
  simpa only [cyclicPred_cyclicSucc] using hApp

theorem cyclicPred_injective (sides : ℕ) : Function.Injective (@cyclicPred sides) := by
  intro vertexA vertexB hEq
  have hApp := congrArg cyclicSucc hEq
  simpa only [cyclicSucc_cyclicPred] using hApp

theorem cyclicShift_cyclicSucc {sides : ℕ} (shift : ℕ) (vertex : Fin sides) :
    cyclicShift shift (cyclicSucc vertex) = cyclicSucc (cyclicShift shift vertex) := by
  unfold cyclicSucc
  rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]

theorem cyclicShift_cyclicPred {sides : ℕ} (shift : ℕ) (vertex : Fin sides) :
    cyclicShift shift (cyclicPred vertex) = cyclicPred (cyclicShift shift vertex) := by
  unfold cyclicPred
  rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]

theorem add_sub_mod_self_eq {sides shift : ℕ} (hPos : 0 < sides) :
    (shift + (sides - shift % sides)) % sides = 0 := by
  have hModLt : shift % sides < sides := Nat.mod_lt shift hPos
  rw [← Nat.mod_add_mod, show shift % sides + (sides - shift % sides) = sides by omega, Nat.mod_self]

/-- Rotational permutation of the vertices of a `sides`-gon by `shift`. -/
def rotateVertex (sides shift : ℕ) : Fin sides ≃ Fin sides where
  toFun := cyclicShift shift
  invFun := cyclicShift (sides - shift % sides)
  left_inv vertex := by
    have hPos : 0 < sides := Nat.lt_of_le_of_lt (Nat.zero_le _) vertex.isLt
    rw [cyclicShift_add, ← cyclicShift_mod, add_sub_mod_self_eq hPos, cyclicShift_base]
  right_inv vertex := by
    have hPos : 0 < sides := Nat.lt_of_le_of_lt (Nat.zero_le _) vertex.isLt
    rw [cyclicShift_add, ← cyclicShift_mod, Nat.add_comm, add_sub_mod_self_eq hPos, cyclicShift_base]

@[simp]
theorem rotateVertex_apply (sides shift : ℕ) (vertex : Fin sides) :
    rotateVertex sides shift vertex = cyclicShift shift vertex := rfl

theorem cyclicAdj_symm {sides : ℕ} {vertexA vertexB : Fin sides}
    (hAdj : cyclicAdj sides vertexA vertexB) : cyclicAdj sides vertexB vertexA :=
  hAdj.symm

theorem cyclicAdj_irrefl {sides : ℕ} (hSides : 2 ≤ sides) (vertex : Fin sides) :
    ¬ cyclicAdj sides vertex vertex := by
  rintro (hEq | hEq)
  all_goals
    have hVal := congrArg Fin.val hEq
    simp only [cyclicSucc_val] at hVal
    by_cases hWrap : vertex.val + 1 < sides
    · rw [Nat.mod_eq_of_lt hWrap] at hVal; omega
    · have hTop : vertex.val + 1 = sides := by omega
      rw [hTop, Nat.mod_self] at hVal; omega

theorem cyclicAdj_rotateVertex_iff (sides shift : ℕ) (vertexA vertexB : Fin sides) :
    cyclicAdj sides (rotateVertex sides shift vertexA) (rotateVertex sides shift vertexB) ↔
      cyclicAdj sides vertexA vertexB := by
  simp only [cyclicAdj, rotateVertex_apply, ← cyclicShift_cyclicSucc]
  constructor
  · rintro (hEq | hEq)
    · exact Or.inl ((rotateVertex sides shift).injective hEq)
    · exact Or.inr ((rotateVertex sides shift).injective hEq)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem cyclicAdj_iff_val {sides : ℕ} {vertexA vertexB : Fin sides} (hLt : vertexA.val < vertexB.val) :
    cyclicAdj sides vertexA vertexB ↔
      vertexB.val = vertexA.val + 1 ∨ (vertexA.val = 0 ∧ vertexB.val + 1 = sides) := by
  have hA := vertexA.isLt
  have hB := vertexB.isLt
  unfold cyclicAdj
  constructor
  · rintro (hEq | hEq)
    · have hVal := congrArg Fin.val hEq
      simp only [cyclicSucc_val] at hVal
      have hNoWrap : vertexA.val + 1 < sides := by omega
      rw [Nat.mod_eq_of_lt hNoWrap] at hVal
      exact Or.inl hVal
    · have hVal := congrArg Fin.val hEq
      simp only [cyclicSucc_val] at hVal
      by_cases hWrap : vertexB.val + 1 < sides
      · rw [Nat.mod_eq_of_lt hWrap] at hVal; omega
      · have hTop : vertexB.val + 1 = sides := by omega
        rw [hTop, Nat.mod_self] at hVal
        exact Or.inr ⟨hVal, hTop⟩
  · rintro (hInc | ⟨hOrigin, hTop⟩)
    · left
      apply Fin.ext
      simp only [cyclicSucc_val]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hInc
    · right
      apply Fin.ext
      simp only [cyclicSucc_val, hTop, Nat.mod_self]
      exact hOrigin

/-! ### Chords, crossing, and rotational symmetries -/

@[ext]
theorem Chord.ext {sides : ℕ} {chordA chordB : Chord sides}
    (hLo : chordA.lo = chordB.lo) (hHi : chordA.hi = chordB.hi) : chordA = chordB := by
  rcases chordA with ⟨loA, hiA, _, _⟩
  rcases chordB with ⟨loB, hiB, _, _⟩
  dsimp only at hLo hHi
  subst hLo
  subst hHi
  rfl

instance (sides : ℕ) : DecidableEq (Chord sides) := fun chordA chordB =>
  decidable_of_iff (chordA.lo = chordB.lo ∧ chordA.hi = chordB.hi)
    ⟨fun ⟨hL, hH⟩ => Chord.ext hL hH, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- Equivalence between `Chord sides` and the corresponding subtype of `Fin sides × Fin sides`. -/
def chordEquivSubtype (sides : ℕ) :
    Chord sides ≃
      { pair : Fin sides × Fin sides //
        pair.1.val + 2 ≤ pair.2.val ∧ pair.2.val + 1 < pair.1.val + sides } where
  toFun chord := ⟨(chord.lo, chord.hi), chord.lo_add_pair_le, chord.hi_add_succ_lt⟩
  invFun pair := ⟨pair.1.1, pair.1.2, pair.2.1, pair.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (sides : ℕ) : Fintype (Chord sides) :=
  Fintype.ofEquiv _ (chordEquivSubtype sides).symm

theorem chord_lo_lt_hi {sides : ℕ} (chord : Chord sides) : chord.lo < chord.hi := by
  have h := chord.lo_add_pair_le
  show chord.lo.val < chord.hi.val
  omega

theorem chord_lo_ne_hi {sides : ℕ} (chord : Chord sides) : chord.lo ≠ chord.hi :=
  ne_of_lt (chord_lo_lt_hi chord)

theorem chord_not_cyclicAdj {sides : ℕ} (chord : Chord sides) :
    ¬ cyclicAdj sides chord.lo chord.hi := by
  have hLt : chord.lo.val < chord.hi.val := chord_lo_lt_hi chord
  rw [cyclicAdj_iff_val hLt]
  have hA := chord.lo_add_pair_le
  have hB := chord.hi_add_succ_lt
  omega

/-- Smart constructor forming a canonical `Chord sides` from any pair of distinct, cyclically
non-adjacent vertices. -/
def mkChord {sides : ℕ} (vertexA vertexB : Fin sides) (hNe : vertexA ≠ vertexB)
    (hNonAdj : ¬ cyclicAdj sides vertexA vertexB) : Chord sides :=
  if hLt : vertexA.val < vertexB.val then
    { lo := vertexA
      hi := vertexB
      lo_add_pair_le := by
        have hNot := (cyclicAdj_iff_val hLt).not.mp hNonAdj
        omega
      hi_add_succ_lt := by
        have hNot := (cyclicAdj_iff_val hLt).not.mp hNonAdj
        have hB := vertexB.isLt
        omega }
  else
    { lo := vertexB
      hi := vertexA
      lo_add_pair_le := by
        have hGt : vertexB.val < vertexA.val := by
          have hNeVal : vertexA.val ≠ vertexB.val := fun h => hNe (Fin.ext h)
          omega
        have hNot := (cyclicAdj_iff_val hGt).not.mp (fun h => hNonAdj (cyclicAdj_symm h))
        omega
      hi_add_succ_lt := by
        have hGt : vertexB.val < vertexA.val := by
          have hNeVal : vertexA.val ≠ vertexB.val := fun h => hNe (Fin.ext h)
          omega
        have hNot := (cyclicAdj_iff_val hGt).not.mp (fun h => hNonAdj (cyclicAdj_symm h))
        have hA := vertexA.isLt
        omega }

theorem mkChord_lo_hi_of_lt {sides : ℕ} {vertexA vertexB : Fin sides} (hLt : vertexA.val < vertexB.val)
    (hNe : vertexA ≠ vertexB) (hNonAdj : ¬ cyclicAdj sides vertexA vertexB) :
    (mkChord vertexA vertexB hNe hNonAdj).lo = vertexA ∧
      (mkChord vertexA vertexB hNe hNonAdj).hi = vertexB := by
  simp [mkChord, hLt]

theorem mkChord_comm {sides : ℕ} (vertexA vertexB : Fin sides) (hNe : vertexA ≠ vertexB)
    (hNonAdj : ¬ cyclicAdj sides vertexA vertexB) :
    mkChord vertexA vertexB hNe hNonAdj =
      mkChord vertexB vertexA hNe.symm (fun h => hNonAdj (cyclicAdj_symm h)) := by
  have hNeVal : vertexA.val ≠ vertexB.val := fun h => hNe (Fin.ext h)
  by_cases hLt : vertexA.val < vertexB.val
  · have hNotGt : ¬ vertexB.val < vertexA.val := by omega
    ext <;> simp [mkChord, hLt, hNotGt]
  · have hGt : vertexB.val < vertexA.val := by omega
    ext <;> simp [mkChord, hLt, hGt]

theorem mkChord_endpoints {sides : ℕ} (vertexA vertexB : Fin sides) (hNe : vertexA ≠ vertexB)
    (hNonAdj : ¬ cyclicAdj sides vertexA vertexB) :
    ({(mkChord vertexA vertexB hNe hNonAdj).lo,
      (mkChord vertexA vertexB hNe hNonAdj).hi} : Finset (Fin sides)) = {vertexA, vertexB} := by
  by_cases hLt : vertexA.val < vertexB.val
  · simp [mkChord, hLt]
  · simp [mkChord, hLt, Finset.pair_comm]

theorem chord_eq_of_endpoints_eq {sides : ℕ} {chordA chordB : Chord sides}
    (hEq : ({chordA.lo, chordA.hi} : Finset (Fin sides)) = {chordB.lo, chordB.hi}) :
    chordA = chordB := by
  have hLoMem : chordA.lo ∈ ({chordB.lo, chordB.hi} : Finset (Fin sides)) := by
    rw [← hEq]; simp
  have hHiMem : chordA.hi ∈ ({chordB.lo, chordB.hi} : Finset (Fin sides)) := by
    rw [← hEq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hLoMem hHiMem
  have hLtA : chordA.lo.val < chordA.hi.val := chord_lo_lt_hi chordA
  have hLtB : chordB.lo.val < chordB.hi.val := chord_lo_lt_hi chordB
  rcases hLoMem with hLo | hLo <;> rcases hHiMem with hHi | hHi
  · exfalso; rw [hLo, hHi] at hLtA; exact lt_irrefl _ hLtA
  · exact Chord.ext hLo hHi
  · exfalso; rw [hLo, hHi] at hLtA; omega
  · exfalso; rw [hLo, hHi] at hLtA; exact lt_irrefl _ hLtA

theorem mkChord_self {sides : ℕ} (chord : Chord sides) :
    mkChord chord.lo chord.hi (chord_lo_ne_hi chord) (chord_not_cyclicAdj chord) = chord := by
  apply chord_eq_of_endpoints_eq
  exact mkChord_endpoints _ _ _ _

instance (sides : ℕ) : DecidableRel (@ChordsCross sides) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

theorem chordsCross_symm {sides : ℕ} {chordA chordB : Chord sides}
    (hCross : ChordsCross chordA chordB) : ChordsCross chordB chordA :=
  hCross.symm

theorem chordsCross_irrefl {sides : ℕ} (chord : Chord sides) : ¬ ChordsCross chord chord := by
  unfold ChordsCross
  omega

/-- Action of cyclic vertex rotation on a chord. -/
def shiftChord {sides : ℕ} (shift : ℕ) (chord : Chord sides) : Chord sides :=
  mkChord (rotateVertex sides shift chord.lo) (rotateVertex sides shift chord.hi)
    (fun h => chord_lo_ne_hi chord ((rotateVertex sides shift).injective h))
    (fun h => chord_not_cyclicAdj chord ((cyclicAdj_rotateVertex_iff sides shift _ _).mp h))

theorem shiftChord_endpoints {sides : ℕ} (shift : ℕ) (chord : Chord sides) :
    ({(shiftChord shift chord).lo, (shiftChord shift chord).hi} : Finset (Fin sides)) =
      {rotateVertex sides shift chord.lo, rotateVertex sides shift chord.hi} :=
  mkChord_endpoints _ _ _ _

theorem shiftChord_base {sides : ℕ} (chord : Chord sides) :
    shiftChord 0 chord = chord := by
  apply chord_eq_of_endpoints_eq
  rw [shiftChord_endpoints]
  simp [rotateVertex_apply]

theorem shiftChord_add {sides : ℕ} (shiftA shiftB : ℕ) (chord : Chord sides) :
    shiftChord shiftA (shiftChord shiftB chord) = shiftChord (shiftB + shiftA) chord := by
  apply chord_eq_of_endpoints_eq
  have hImg :
      ({(shiftChord shiftA (shiftChord shiftB chord)).lo,
        (shiftChord shiftA (shiftChord shiftB chord)).hi} : Finset (Fin sides)) =
      ({(shiftChord shiftB chord).lo, (shiftChord shiftB chord).hi} : Finset (Fin sides)).image
        (rotateVertex sides shiftA) := by
    rw [shiftChord_endpoints]
    simp [Finset.image_insert, Finset.image_singleton]
  rw [hImg, shiftChord_endpoints, shiftChord_endpoints]
  simp [Finset.image_insert, Finset.image_singleton, rotateVertex_apply, cyclicShift_add]

theorem shiftChord_sides {sides : ℕ} (chord : Chord sides) :
    shiftChord sides chord = chord := by
  apply chord_eq_of_endpoints_eq
  rw [shiftChord_endpoints]
  simp [rotateVertex_apply, cyclicShift_sides]

theorem shiftChord_mod {sides : ℕ} (shift : ℕ) (chord : Chord sides) :
    shiftChord (shift % sides) chord = shiftChord shift chord := by
  apply chord_eq_of_endpoints_eq
  rw [shiftChord_endpoints, shiftChord_endpoints]
  simp [rotateVertex_apply, cyclicShift_mod]

/-- Rotational symmetry equivalence on `Chord sides`. -/
def rotateChord (sides shift : ℕ) : Chord sides ≃ Chord sides where
  toFun := shiftChord shift
  invFun := shiftChord (sides - shift % sides)
  left_inv chord := by
    have hPos : 0 < sides := Nat.lt_of_le_of_lt (Nat.zero_le _) chord.lo.isLt
    rw [shiftChord_add, ← shiftChord_mod, add_sub_mod_self_eq hPos, shiftChord_base]
  right_inv chord := by
    have hPos : 0 < sides := Nat.lt_of_le_of_lt (Nat.zero_le _) chord.lo.isLt
    rw [shiftChord_add, ← shiftChord_mod, Nat.add_comm, add_sub_mod_self_eq hPos, shiftChord_base]

@[simp]
theorem rotateChord_apply (sides shift : ℕ) (chord : Chord sides) :
    rotateChord sides shift chord = shiftChord shift chord := rfl

theorem shiftChord_succ_vals {sides : ℕ} (chord : Chord sides) :
    (chord.hi.val + 1 < sides ∧
      (shiftChord 1 chord).lo.val = chord.lo.val + 1 ∧
      (shiftChord 1 chord).hi.val = chord.hi.val + 1) ∨
    (chord.hi.val + 1 = sides ∧
      (shiftChord 1 chord).lo.val = 0 ∧
      (shiftChord 1 chord).hi.val = chord.lo.val + 1) := by
  have hLoLt : chord.lo.val < chord.hi.val := chord_lo_lt_hi chord
  have hHiLt : chord.hi.val < sides := chord.hi.isLt
  have hLoNoWrap : (rotateVertex sides 1 chord.lo).val = chord.lo.val + 1 := by
    simp [rotateVertex_apply, cyclicShift_val, Nat.mod_eq_of_lt (by omega : chord.lo.val + 1 < sides)]
  by_cases hWrap : chord.hi.val + 1 < sides
  · left
    have hHiNoWrap : (rotateVertex sides 1 chord.hi).val = chord.hi.val + 1 := by
      simp [rotateVertex_apply, cyclicShift_val, Nat.mod_eq_of_lt hWrap]
    have hPair := mkChord_lo_hi_of_lt (by omega : (rotateVertex sides 1 chord.lo).val < (rotateVertex sides 1 chord.hi).val)
      (fun h => chord_lo_ne_hi chord ((rotateVertex sides 1).injective h))
      (fun h => chord_not_cyclicAdj chord ((cyclicAdj_rotateVertex_iff sides 1 _ _).mp h))
    refine ⟨hWrap, ?_, ?_⟩
    · change (mkChord _ _ _ _).lo.val = _; rw [hPair.1, hLoNoWrap]
    · change (mkChord _ _ _ _).hi.val = _; rw [hPair.2, hHiNoWrap]
  · right
    have hTop : chord.hi.val + 1 = sides := by omega
    have hHiWrap : (rotateVertex sides 1 chord.hi).val = 0 := by
      simp [rotateVertex_apply, cyclicShift_val, hTop, Nat.mod_self]
    have hLtSwap : (rotateVertex sides 1 chord.hi).val < (rotateVertex sides 1 chord.lo).val := by
      omega
    have hNotLt : ¬ (rotateVertex sides 1 chord.lo).val < (rotateVertex sides 1 chord.hi).val := by
      omega
    refine ⟨hTop, ?_, ?_⟩
    · unfold shiftChord mkChord
      rw [dif_neg hNotLt]
      exact hHiWrap
    · unfold shiftChord mkChord
      rw [dif_neg hNotLt]
      exact hLoNoWrap

theorem chordsCross_shiftChord_succ_iff {sides : ℕ} (chordA chordB : Chord sides) :
    ChordsCross (shiftChord 1 chordA) (shiftChord 1 chordB) ↔ ChordsCross chordA chordB := by
  have hA := shiftChord_succ_vals chordA
  have hB := shiftChord_succ_vals chordB
  unfold ChordsCross
  rcases hA with ⟨_, hALo, hAHi⟩ | ⟨hATop, hALo, hAHi⟩ <;>
    rcases hB with ⟨_, hBLo, hBHi⟩ | ⟨hBTop, hBLo, hBHi⟩
  · rw [hALo, hAHi, hBLo, hBHi]; omega
  · rw [hALo, hAHi, hBLo, hBHi]
    have hALt := chord_lo_lt_hi chordA
    have hBLt := chord_lo_lt_hi chordB
    have hAHiLt := chordA.hi.isLt
    omega
  · rw [hALo, hAHi, hBLo, hBHi]
    have hALt := chord_lo_lt_hi chordA
    have hBLt := chord_lo_lt_hi chordB
    have hBHiLt := chordB.hi.isLt
    omega
  · rw [hALo, hAHi, hBLo, hBHi]; omega

theorem chordsCross_rotateChord_iff (sides shift : ℕ) (chordA chordB : Chord sides) :
    ChordsCross (rotateChord sides shift chordA) (rotateChord sides shift chordB) ↔
      ChordsCross chordA chordB := by
  simp only [rotateChord_apply]
  induction shift with
  | zero =>
      simp [shiftChord_base]
  | succ shift ih =>
      rw [← shiftChord_add 1 shift chordA, ← shiftChord_add 1 shift chordB,
        chordsCross_shiftChord_succ_iff, ih]

/-! ### Ear chords and all ears -/

theorem cyclicPred_ne_cyclicSucc {sides : ℕ} (hSides : 3 ≤ sides) (apex : Fin sides) :
    cyclicPred apex ≠ cyclicSucc apex := by
  intro hEq
  have hShift := congrArg cyclicSucc hEq
  rw [cyclicSucc_cyclicPred] at hShift
  have hVal := congrArg Fin.val hShift
  simp only [cyclicSucc_val] at hVal
  have hAp := apex.isLt
  have hAdd : ((apex.val + 1) % sides + 1) % sides = (apex.val + 2) % sides := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [hAdd] at hVal
  by_cases hWrap : apex.val + 2 < sides
  · rw [Nat.mod_eq_of_lt hWrap] at hVal; omega
  · have hSub : (apex.val + 2) % sides = apex.val + 2 - sides := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hSub] at hVal; omega

theorem cyclicPred_not_cyclicAdj_cyclicSucc {sides : ℕ} (hSides : 4 ≤ sides) (apex : Fin sides) :
    ¬ cyclicAdj sides (cyclicPred apex) (cyclicSucc apex) := by
  rintro (hEq | hEq)
  · have hEq' : cyclicSucc apex = apex := by rwa [cyclicSucc_cyclicPred] at hEq
    exact cyclicAdj_irrefl (by omega) apex (Or.inl hEq'.symm)
  · have hShift := congrArg cyclicSucc hEq
    rw [cyclicSucc_cyclicPred] at hShift
    have hVal := congrArg Fin.val hShift
    have hThree : (cyclicSucc (cyclicSucc (cyclicSucc apex))).val = (apex.val + 3) % sides := by
      unfold cyclicSucc
      rw [cyclicShift_add, cyclicShift_add, cyclicShift_val]
    rw [hThree] at hVal
    have hAp := apex.isLt
    by_cases hWrap : apex.val + 3 < sides
    · rw [Nat.mod_eq_of_lt hWrap] at hVal; omega
    · have hSub : (apex.val + 3) % sides = apex.val + 3 - sides := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hSub] at hVal; omega

/-- The ear chord cutting off `apex` in a convex `sides`-gon (`sides ≥ 4`), joining `cyclicPred apex`
and `cyclicSucc apex`. -/
def earChord (sides : ℕ) (hsides : 4 ≤ sides) (apex : Fin sides) : Chord sides :=
  mkChord (cyclicPred apex) (cyclicSucc apex)
    (cyclicPred_ne_cyclicSucc (by omega) apex)
    (cyclicPred_not_cyclicAdj_cyclicSucc hsides apex)

theorem earChord_endpoints (sides : ℕ) (hsides : 4 ≤ sides) (apex : Fin sides) :
    ({(earChord sides hsides apex).lo, (earChord sides hsides apex).hi} : Finset (Fin sides)) =
      {cyclicPred apex, cyclicSucc apex} :=
  mkChord_endpoints _ _ _ _

theorem rotateChord_earChord (sides : ℕ) (hsides : 4 ≤ sides) (shift : ℕ) (apex : Fin sides) :
    rotateChord sides shift (earChord sides hsides apex) =
      earChord sides hsides (rotateVertex sides shift apex) := by
  apply chord_eq_of_endpoints_eq
  have hImg :
      ({(rotateChord sides shift (earChord sides hsides apex)).lo,
        (rotateChord sides shift (earChord sides hsides apex)).hi} : Finset (Fin sides)) =
      ({(earChord sides hsides apex).lo, (earChord sides hsides apex).hi} : Finset (Fin sides)).image
        (rotateVertex sides shift) := by
    rw [rotateChord_apply, shiftChord_endpoints]
    simp [Finset.image_insert, Finset.image_singleton]
  rw [hImg, earChord_endpoints, earChord_endpoints]
  simp [Finset.image_insert, Finset.image_singleton, rotateVertex_apply,
    cyclicShift_cyclicPred, cyclicShift_cyclicSucc]

/-- Top vertex `sides - 1` of a convex `sides`-gon (`sides ≥ 4`). -/
def topApex (sides : ℕ) (hsides : 4 ≤ sides) : Fin sides :=
  ⟨sides - 1, by omega⟩

/-- Ear chord cutting off `topApex`, connecting `0` and `sides - 2`. -/
def topEar (sides : ℕ) (hsides : 4 ≤ sides) : Chord sides :=
  earChord sides hsides (topApex sides hsides)

theorem topEar_lo_val (sides : ℕ) (hsides : 4 ≤ sides) :
    (topEar sides hsides).lo.val = 0 := by
  have hPred : (cyclicPred (topApex sides hsides)).val = sides - 2 := by
    simp only [cyclicPred_val, topApex]
    rw [show sides - 1 + (sides - 1) = sides + (sides - 2) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hSucc : (cyclicSucc (topApex sides hsides)).val = 0 := by
    simp only [cyclicSucc_val, topApex, Nat.sub_add_cancel (by omega : 1 ≤ sides), Nat.mod_self]
  unfold topEar earChord mkChord
  rw [dif_neg (by omega)]
  exact hSucc

theorem topEar_hi_val (sides : ℕ) (hsides : 4 ≤ sides) :
    (topEar sides hsides).hi.val = sides - 2 := by
  have hPred : (cyclicPred (topApex sides hsides)).val = sides - 2 := by
    simp only [cyclicPred_val, topApex]
    rw [show sides - 1 + (sides - 1) = sides + (sides - 2) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hSucc : (cyclicSucc (topApex sides hsides)).val = 0 := by
    simp only [cyclicSucc_val, topApex, Nat.sub_add_cancel (by omega : 1 ≤ sides), Nat.mod_self]
  unfold topEar earChord mkChord
  rw [dif_neg (by omega)]
  exact hPred

theorem earChord_interior_vals {sides : ℕ} (hsides : 4 ≤ sides) (apex : Fin sides)
    (hLo : 1 ≤ apex.val) (hHi : apex.val + 1 < sides) :
    (earChord sides hsides apex).lo.val = apex.val - 1 ∧
      (earChord sides hsides apex).hi.val = apex.val + 1 := by
  have hPred : (cyclicPred apex).val = apex.val - 1 := by
    simp only [cyclicPred_val]
    rw [show apex.val + (sides - 1) = sides + (apex.val - 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hSucc : (cyclicSucc apex).val = apex.val + 1 := by
    simp only [cyclicSucc_val]
    exact Nat.mod_eq_of_lt hHi
  unfold earChord mkChord
  rw [dif_pos (by omega)]
  exact ⟨hPred, hSucc⟩

theorem earChord_injective {sides : ℕ} (hSides : 5 ≤ sides) :
    Function.Injective (earChord sides (by omega)) := by
  intro apexA apexB hEq
  -- Rotate `apexA` to `topApex`.
  set shift := sides - 1 - apexA.val
  have hRotA : rotateVertex sides shift apexA = topApex sides (by omega) := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
    rw [show apexA.val + (sides - 1 - apexA.val) = sides - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  set imgB := rotateVertex sides shift apexB
  have hRotEq : topEar sides (by omega) = earChord sides (by omega) imgB := by
    have hApp := congrArg (rotateChord sides shift) hEq
    rw [rotateChord_earChord, rotateChord_earChord, hRotA] at hApp
    exact hApp
  have hImgEq : imgB = topApex sides (by omega) := by
    have hEnd := congrArg (fun c : Chord sides => ({c.lo, c.hi} : Finset (Fin sides))) hRotEq
    unfold topEar at hEnd
    rw [earChord_endpoints, earChord_endpoints] at hEnd
    have hPredTop : cyclicPred (topApex sides (by omega)) = ⟨sides - 2, by omega⟩ := by
      apply Fin.ext
      simp only [cyclicPred_val, topApex]
      rw [show sides - 1 + (sides - 1) = sides + (sides - 2) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hSuccTop : cyclicSucc (topApex sides (by omega)) = ⟨0, by omega⟩ := by
      apply Fin.ext
      simp only [cyclicSucc_val, topApex, Nat.sub_add_cancel (by omega : 1 ≤ sides), Nat.mod_self]
    have hMemSucc : cyclicSucc imgB ∈ ({cyclicPred (topApex sides (by omega)),
        cyclicSucc (topApex sides (by omega))} : Finset (Fin sides)) := by
      rw [hEnd]; simp
    have hMemPred : cyclicPred imgB ∈ ({cyclicPred (topApex sides (by omega)),
        cyclicSucc (topApex sides (by omega))} : Finset (Fin sides)) := by
      rw [hEnd]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, hPredTop, hSuccTop] at hMemSucc hMemPred
    rcases hMemSucc with hS | hS
    · have hImgVal : imgB = ⟨sides - 3, by omega⟩ := by
        have hP := congrArg cyclicPred hS
        rw [cyclicPred_cyclicSucc] at hP
        rw [hP]
        apply Fin.ext
        simp only [cyclicPred_val]
        rw [show sides - 2 + (sides - 1) = sides + (sides - 3) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hPredImg : cyclicPred imgB = ⟨sides - 4, by omega⟩ := by
        rw [hImgVal]
        apply Fin.ext
        simp only [cyclicPred_val]
        rw [show sides - 3 + (sides - 1) = sides + (sides - 4) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hPredImg] at hMemPred
      rcases hMemPred with hE | hE
      · have hV := congrArg Fin.val hE; dsimp at hV; omega
      · have hV := congrArg Fin.val hE; dsimp at hV; omega
    · have hP := congrArg cyclicPred hS
      rw [cyclicPred_cyclicSucc] at hP
      rw [hP]
      apply Fin.ext
      simp only [cyclicPred_val, topApex, Nat.zero_add, Nat.mod_eq_of_lt (by omega : sides - 1 < sides)]
  exact (rotateVertex sides shift).injective (hRotA.trans hImgEq.symm)

theorem chordsCross_earChord_iff {sides : ℕ} (hSides : 5 ≤ sides) (apexA apexB : Fin sides) :
    ChordsCross (earChord sides (by omega) apexA) (earChord sides (by omega) apexB) ↔
      cyclicAdj sides apexA apexB := by
  set shift := sides - 1 - apexA.val
  have hRotA : rotateVertex sides shift apexA = topApex sides (by omega) := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
    rw [show apexA.val + (sides - 1 - apexA.val) = sides - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  rw [← chordsCross_rotateChord_iff sides shift, rotateChord_earChord, rotateChord_earChord,
    ← cyclicAdj_rotateVertex_iff sides shift, hRotA]
  set imgB := rotateVertex sides shift apexB
  change ChordsCross (topEar sides (by omega)) (earChord sides (by omega) imgB) ↔
    cyclicAdj sides (topApex sides (by omega)) imgB
  have hTopLo := topEar_lo_val sides (by omega)
  have hTopHi := topEar_hi_val sides (by omega)
  have hAdjIff : cyclicAdj sides (topApex sides (by omega)) imgB ↔
      imgB.val = 0 ∨ imgB.val = sides - 2 := by
    have hB := imgB.isLt
    by_cases hEqTop : imgB = topApex sides (by omega)
    · rw [hEqTop]
      constructor
      · intro h; exact absurd h (cyclicAdj_irrefl (by omega) _)
      · rintro (h | h) <;> (simp only [topApex] at h; omega)
    · have hLt : imgB.val < (topApex sides (by omega)).val := by
        have hNeVal : imgB.val ≠ sides - 1 := fun h => hEqTop (Fin.ext h)
        simp only [topApex]; omega
      rw [show cyclicAdj sides (topApex sides (by omega)) imgB ↔
          cyclicAdj sides imgB (topApex sides (by omega)) from ⟨cyclicAdj_symm, cyclicAdj_symm⟩,
        cyclicAdj_iff_val hLt]
      simp only [topApex]
      omega
  rw [hAdjIff]
  by_cases hOrigin : imgB.val = 0
  · have hPred : (cyclicPred imgB).val = sides - 1 := by
      simp only [cyclicPred_val, hOrigin, Nat.zero_add, Nat.mod_eq_of_lt (by omega : sides - 1 < sides)]
    have hSucc : (cyclicSucc imgB).val = 1 := by
      simp only [cyclicSucc_val, hOrigin, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < sides)]
    have hLo : (earChord sides (by omega) imgB).lo.val = 1 := by
      unfold earChord mkChord; rw [dif_neg (by omega)]; exact hSucc
    have hHi : (earChord sides (by omega) imgB).hi.val = sides - 1 := by
      unfold earChord mkChord; rw [dif_neg (by omega)]; exact hPred
    constructor
    · intro _; exact Or.inl hOrigin
    · intro _; unfold ChordsCross; left; omega
  · by_cases hPenult : imgB.val = sides - 2
    · have hPred : (cyclicPred imgB).val = sides - 3 := by
        simp only [cyclicPred_val, hPenult]
        rw [show sides - 2 + (sides - 1) = sides + (sides - 3) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hSucc : (cyclicSucc imgB).val = sides - 1 := by
        simp only [cyclicSucc_val, hPenult, show sides - 2 + 1 = sides - 1 by omega,
          Nat.mod_eq_of_lt (by omega : sides - 1 < sides)]
      have hLo : (earChord sides (by omega) imgB).lo.val = sides - 3 := by
        unfold earChord mkChord; rw [dif_pos (by omega)]; exact hPred
      have hHi : (earChord sides (by omega) imgB).hi.val = sides - 1 := by
        unfold earChord mkChord; rw [dif_pos (by omega)]; exact hSucc
      constructor
      · intro _; exact Or.inr hPenult
      · intro _; unfold ChordsCross; left; omega
    · by_cases hTop : imgB.val = sides - 1
      · have hEq : imgB = topApex sides (by omega) := Fin.ext hTop
        rw [hEq]
        constructor
        · intro hC; exact absurd hC (chordsCross_irrefl _)
        · rintro (h | h) <;> omega
      · have hB := imgB.isLt
        have hInt := earChord_interior_vals (by omega : 4 ≤ sides) imgB (by omega) (by omega)
        constructor
        · intro hC
          unfold ChordsCross at hC
          omega
        · rintro (h | h) <;> omega

/-- The finset of all ear chords of a convex `sides`-gon (`sides ≥ 4`). -/
def allEars (sides : ℕ) (hsides : 4 ≤ sides) : Finset (Chord sides) :=
  Finset.univ.image (earChord sides hsides)

theorem earChord_mem_allEars (sides : ℕ) (hsides : 4 ≤ sides) (apex : Fin sides) :
    earChord sides hsides apex ∈ allEars sides hsides :=
  Finset.mem_image.mpr ⟨apex, Finset.mem_univ _, rfl⟩

theorem rotateChord_mem_allEars_iff (sides : ℕ) (hsides : 4 ≤ sides) (shift : ℕ)
    (chord : Chord sides) :
    rotateChord sides shift chord ∈ allEars sides hsides ↔ chord ∈ allEars sides hsides := by
  simp only [allEars, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨apex, hEq⟩
    refine ⟨(rotateVertex sides shift).symm apex, ?_⟩
    apply (rotateChord sides shift).injective
    rw [rotateChord_earChord, Equiv.apply_symm_apply, hEq]
  · rintro ⟨apex, rfl⟩
    exact ⟨rotateVertex sides shift apex, (rotateChord_earChord sides hsides shift apex).symm⟩

theorem card_allEars {sides : ℕ} (hSides : 5 ≤ sides) :
    (allEars sides (by omega)).card = sides := by
  unfold allEars
  rw [Finset.card_image_of_injective _ (earChord_injective hSides), Finset.card_univ, Fintype.card_fin]

theorem card_allEars_quad : (allEars 4 (by omega)).card = 2 := by
  have hEq : allEars 4 (by omega) =
      {earChord 4 (by omega) ⟨0, by omega⟩, earChord 4 (by omega) ⟨1, by omega⟩} := by
    ext chord
    simp only [allEars, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨apex, rfl⟩
      have hFin : apex = ⟨0, by omega⟩ ∨ apex = ⟨1, by omega⟩ ∨
          apex = ⟨2, by omega⟩ ∨ apex = ⟨3, by omega⟩ := by
        rcases apex with ⟨val, hLt⟩
        match val, hLt with
        | 0, _ => exact Or.inl rfl
        | 1, _ => exact Or.inr (Or.inl rfl)
        | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
        | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
      rcases hFin with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · left; apply chord_eq_of_endpoints_eq
        rw [earChord_endpoints, earChord_endpoints]
        decide
      · right; apply chord_eq_of_endpoints_eq
        rw [earChord_endpoints, earChord_endpoints]
        decide
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
  rw [hEq, Finset.card_pair]
  intro hEqChord
  have hEnd := congrArg (fun c : Chord 4 => ({c.lo, c.hi} : Finset (Fin 4))) hEqChord
  rw [earChord_endpoints, earChord_endpoints] at hEnd
  revert hEnd
  decide

/-! ### Triangulations, ear-intersection, and ear stars -/

instance (sides : ℕ) : DecidableEq (Triangulation sides) :=
  inferInstanceAs (DecidableEq (Subtype _))

instance (sides : ℕ) : Fintype (Triangulation sides) :=
  inferInstanceAs (Fintype (Subtype _))

instance (sides : ℕ) : Membership (Chord sides) (Triangulation sides) :=
  ⟨fun tri chord => chord ∈ tri.val⟩

instance (sides : ℕ) (chord : Chord sides) (tri : Triangulation sides) :
    Decidable (chord ∈ tri) :=
  inferInstanceAs (Decidable (chord ∈ tri.val))

@[simp]
theorem mem_triangulation_iff {sides : ℕ} {chord : Chord sides} {tri : Triangulation sides} :
    chord ∈ tri ↔ chord ∈ tri.val := Iff.rfl

@[ext]
theorem Triangulation.ext {sides : ℕ} {triA triB : Triangulation sides}
    (hVal : triA.val = triB.val) : triA = triB :=
  Subtype.ext hVal

/-- Action of cyclic rotation on a triangulation. -/
def shiftTriangulation {sides : ℕ} (shift : ℕ) (tri : Triangulation sides) :
    Triangulation sides :=
  ⟨tri.val.image (rotateChord sides shift), by
    constructor
    · rw [Finset.card_image_of_injective _ (rotateChord sides shift).injective]
      exact tri.property.1
    · intro chordA hA chordB hB
      rcases Finset.mem_image.mp hA with ⟨origA, hOrigA, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨origB, hOrigB, rfl⟩
      rw [chordsCross_rotateChord_iff]
      exact tri.property.2 origA hOrigA origB hOrigB⟩

/-- Rotational symmetry equivalence on `Triangulation sides`. -/
def rotateTriangulation (sides shift : ℕ) : Triangulation sides ≃ Triangulation sides where
  toFun := shiftTriangulation shift
  invFun := shiftTriangulation (sides - shift % sides)
  left_inv tri := by
    apply Triangulation.ext
    ext chord
    simp only [shiftTriangulation, Finset.mem_image]
    constructor
    · rintro ⟨imgChord, ⟨orig, hOrig, rfl⟩, rfl⟩
      have hId := (rotateChord sides shift).left_inv orig
      change rotateChord sides (sides - shift % sides) (rotateChord sides shift orig) = orig at hId
      rwa [hId]
    · intro hMem
      refine ⟨rotateChord sides shift chord, ⟨chord, hMem, rfl⟩, ?_⟩
      exact (rotateChord sides shift).left_inv chord
  right_inv tri := by
    apply Triangulation.ext
    ext chord
    simp only [shiftTriangulation, Finset.mem_image]
    constructor
    · rintro ⟨imgChord, ⟨orig, hOrig, rfl⟩, rfl⟩
      have hId := (rotateChord sides shift).right_inv orig
      change rotateChord sides shift (rotateChord sides (sides - shift % sides) orig) = orig at hId
      rwa [hId]
    · intro hMem
      refine ⟨rotateChord sides (sides - shift % sides) chord, ⟨chord, hMem, rfl⟩, ?_⟩
      exact (rotateChord sides shift).right_inv chord

theorem mem_rotateTriangulation_iff (sides shift : ℕ) (chord : Chord sides)
    (tri : Triangulation sides) :
    rotateChord sides shift chord ∈ rotateTriangulation sides shift tri ↔ chord ∈ tri := by
  change rotateChord sides shift chord ∈ tri.val.image (rotateChord sides shift) ↔ chord ∈ tri.val
  rw [Finset.mem_image]
  constructor
  · rintro ⟨orig, hOrig, hEq⟩
    rwa [← (rotateChord sides shift).injective hEq]
  · intro hMem
    exact ⟨chord, hMem, rfl⟩

/-- A family of triangulations is ear-intersecting (parameterized via `allEars sides hsides`) if
every two triangulations in the family share at least one ear chord. -/
def IsEarIntersectingAt {sides : ℕ} (hsides : 4 ≤ sides)
    (fam : Finset (Triangulation sides)) : Prop :=
  ∀ triA ∈ fam, ∀ triB ∈ fam, ∃ ear ∈ allEars sides hsides, ear ∈ triA ∧ ear ∈ triB

/-- The star of triangulations containing a given chord. -/
def earStar (sides : ℕ) (chord : Chord sides) : Finset (Triangulation sides) :=
  Finset.univ.filter (fun tri => chord ∈ tri)

/-- `IsEar` coincides with membership in `allEars sides hsides` for every `sides ≥ 4`. -/
theorem isEar_iff_mem_allEars {sides : ℕ} (hsides : 4 ≤ sides) (chord : Chord sides) :
    IsEar chord ↔ chord ∈ allEars sides hsides := by
  constructor
  · rintro (hInt | hWrap)
    · have hHiLt : chord.hi.val < sides := chord.hi.isLt
      let apex : Fin sides := ⟨chord.lo.val + 1, by omega⟩
      have hVals :=
        earChord_interior_vals hsides apex (by dsimp [apex]; omega) (by dsimp [apex]; omega)
      have hEq : earChord sides hsides apex = chord := by
        apply Chord.ext <;> apply Fin.ext
        · exact hVals.1.trans (Nat.add_sub_cancel chord.lo.val 1)
        · rw [hVals.2]; dsimp [apex]; omega
      rw [← hEq]
      exact earChord_mem_allEars sides hsides apex
    · have hLoLe : chord.lo.val + 2 ≤ chord.hi.val := chord.lo_add_pair_le
      have hHiLt : chord.hi.val < sides := chord.hi.isLt
      by_cases hZero : chord.lo.val = 0
      · have hEq : topEar sides hsides = chord := by
          apply Chord.ext <;> apply Fin.ext
          · rw [topEar_lo_val]; omega
          · rw [topEar_hi_val]; omega
        rw [← hEq]
        exact earChord_mem_allEars sides hsides (topApex sides hsides)
      · have hOne : chord.lo.val = 1 := by omega
        have hHi : chord.hi.val = sides - 1 := by omega
        let apex0 : Fin sides := ⟨0, by omega⟩
        have hPred0 : (cyclicPred apex0).val = sides - 1 := by
          simp only [cyclicPred_val, apex0, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : sides - 1 < sides)]
        have hSucc0 : (cyclicSucc apex0).val = 1 := by
          simp only [cyclicSucc_val, apex0, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < sides)]
        have hEq : earChord sides hsides apex0 = chord := by
          apply Chord.ext <;> apply Fin.ext
          · unfold earChord mkChord
            rw [dif_neg (by omega : ¬ (cyclicPred apex0).val < (cyclicSucc apex0).val)]
            rw [hSucc0, hOne]
          · unfold earChord mkChord
            rw [dif_neg (by omega : ¬ (cyclicPred apex0).val < (cyclicSucc apex0).val)]
            rw [hPred0, hHi]
        rw [← hEq]
        exact earChord_mem_allEars sides hsides apex0
  · intro hMem
    rcases Finset.mem_image.mp hMem with ⟨apex, _, rfl⟩
    by_cases hZero : apex.val = 0
    · right
      have hPred : (cyclicPred apex).val = sides - 1 := by
        simp only [cyclicPred_val, hZero, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : sides - 1 < sides)]
      have hSucc : (cyclicSucc apex).val = 1 := by
        simp only [cyclicSucc_val, hZero, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < sides)]
      have hLo : (earChord sides hsides apex).lo.val = 1 := by
        unfold earChord mkChord
        rw [dif_neg (by omega : ¬ (cyclicPred apex).val < (cyclicSucc apex).val)]
        exact hSucc
      have hHi : (earChord sides hsides apex).hi.val = sides - 1 := by
        unfold earChord mkChord
        rw [dif_neg (by omega : ¬ (cyclicPred apex).val < (cyclicSucc apex).val)]
        exact hPred
      omega
    · by_cases hTop : apex.val + 1 = sides
      · right
        have hApexEq : apex = topApex sides hsides := Fin.ext (by dsimp [topApex]; omega)
        rw [hApexEq]
        have hLo := topEar_lo_val sides hsides
        have hHi := topEar_hi_val sides hsides
        change (topEar sides hsides).lo.val + sides = (topEar sides hsides).hi.val + 2
        omega
      · left
        have hApLt := apex.isLt
        have hVals := earChord_interior_vals hsides apex (by omega) (by omega)
        omega

/-- `IsEarIntersecting` coincides with `IsEarIntersectingAt hsides` for every `sides ≥ 4`. -/
theorem isEarIntersecting_iff_allEars {sides : ℕ} (hsides : 4 ≤ sides)
    (fam : Finset (Triangulation sides)) :
    IsEarIntersecting fam ↔ IsEarIntersectingAt hsides fam := by
  constructor
  · intro hInter triA hA triB hB
    obtain ⟨ear, hEar, hInA, hInB⟩ := hInter triA hA triB hB
    exact ⟨ear, (isEar_iff_mem_allEars hsides ear).mp hEar, hInA, hInB⟩
  · intro hInter triA hA triB hB
    obtain ⟨ear, hEar, hInA, hInB⟩ := hInter triA hA triB hB
    exact ⟨ear, (isEar_iff_mem_allEars hsides ear).mpr hEar, hInA, hInB⟩

/-- `IsEarStar ear fam` coincides with `fam = earStar sides ear`. -/
theorem isEarStar_iff_eq_earStar {sides : ℕ} (ear : Chord sides)
    (fam : Finset (Triangulation sides)) :
    IsEarStar ear fam ↔ fam = earStar sides ear := by
  constructor
  · intro hStar
    ext tri
    simp only [earStar, Finset.mem_filter, Finset.mem_univ, true_and, mem_triangulation_iff]
    exact hStar tri
  · rintro rfl tri
    simp only [earStar, Finset.mem_filter, Finset.mem_univ, true_and, mem_triangulation_iff]

theorem isEarIntersecting_earStar {sides : ℕ} (hsides : 4 ≤ sides) {ear : Chord sides}
    (hEar : ear ∈ allEars sides hsides) :
    IsEarIntersectingAt hsides (earStar sides ear) := by
  intro triA hA triB hB
  exact ⟨ear, hEar, (Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2⟩

theorem isEarIntersecting_rotate {sides : ℕ} (hsides : 4 ≤ sides) (shift : ℕ)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersectingAt hsides fam) :
    IsEarIntersectingAt hsides (fam.image (rotateTriangulation sides shift)) := by
  intro triA hA triB hB
  rcases Finset.mem_image.mp hA with ⟨origA, hOrigA, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨origB, hOrigB, rfl⟩
  obtain ⟨ear, hEar, hInA, hInB⟩ := hInter origA hOrigA origB hOrigB
  exact ⟨rotateChord sides shift ear,
    (rotateChord_mem_allEars_iff sides hsides shift ear).mpr hEar,
    (mem_rotateTriangulation_iff sides shift ear origA).mpr hInA,
    (mem_rotateTriangulation_iff sides shift ear origB).mpr hInB⟩

/-! ### Non-crossing cardinality bound, maximality, and apex decomposition -/

/-- Any pairwise non-crossing set of chords in a convex `sides`-gon (`sides ≥ 3`) has cardinality
at most `sides - 3`. -/
theorem card_noncrossing_le :
    ∀ sides : ℕ, 3 ≤ sides →
      ∀ chords : Finset (Chord sides),
        (∀ chordA ∈ chords, ∀ chordB ∈ chords, ¬ ChordsCross chordA chordB) →
        chords.card ≤ sides - 3 := by
  intro sides
  induction sides using Nat.strong_induction_on with
  | h sides ih =>
      intro hSides chords hNonCross
      by_cases hEmpty : chords = ∅
      · subst hEmpty; simp
      · obtain ⟨pivot, hPivot⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        set rest := chords.erase pivot
        set innerSize := pivot.hi.val - pivot.lo.val + 1
        set outerSize := sides - (pivot.hi.val - pivot.lo.val - 1)
        have hPivotLoLe : pivot.lo.val + 2 ≤ pivot.hi.val := pivot.lo_add_pair_le
        have hPivotHiLt : pivot.hi.val + 1 < pivot.lo.val + sides := pivot.hi_add_succ_lt
        have hPivotHiBound : pivot.hi.val < sides := pivot.hi.isLt
        have hInnerGe : 3 ≤ innerSize := by omega
        have hInnerLt : innerSize < sides := by omega
        have hOuterGe : 3 ≤ outerSize := by omega
        have hOuterLt : outerSize < sides := by omega
        set innerSet := rest.filter (fun c => pivot.lo.val ≤ c.lo.val ∧ c.hi.val ≤ pivot.hi.val)
        set outerSet := rest.filter (fun c => ¬ (pivot.lo.val ≤ c.lo.val ∧ c.hi.val ≤ pivot.hi.val))
        have hSplitCard : chords.card = 1 + innerSet.card + outerSet.card := by
          have hEraseCard : chords.card = rest.card + 1 :=
            (Finset.card_erase_add_one hPivot).symm
          have hDisj : Disjoint innerSet outerSet := by
            refine Finset.disjoint_left.mpr fun c hI hO =>
              (Finset.mem_filter.mp hO).2 (Finset.mem_filter.mp hI).2
          have hUnion : innerSet ∪ outerSet = rest := by
            ext c
            simp only [innerSet, outerSet, Finset.mem_union, Finset.mem_filter]
            tauto
          have hPart : rest.card = innerSet.card + outerSet.card := by
            rw [← Finset.card_union_of_disjoint hDisj, hUnion]
          omega
        -- Map `innerSet` injectively into a non-crossing chord set of `innerSize`-gon.
        let toInner : ∀ c : Chord sides, c ∈ innerSet → Chord innerSize := fun c hMem =>
          let hIn := (Finset.mem_filter.mp hMem).2
          let hNe : c ≠ pivot := (Finset.mem_erase.mp (Finset.mem_filter.mp hMem).1).1
          { lo := ⟨c.lo.val - pivot.lo.val, by
              have := chord_lo_lt_hi c; omega⟩
            hi := ⟨c.hi.val - pivot.lo.val, by omega⟩
            lo_add_pair_le := by
              have := c.lo_add_pair_le; dsimp only; omega
            hi_add_succ_lt := by
              have hNePair : ¬ (c.lo.val = pivot.lo.val ∧ c.hi.val = pivot.hi.val) := by
                rintro ⟨hL, hH⟩
                exact hNe (Chord.ext (Fin.ext hL) (Fin.ext hH))
              dsimp only; omega }
        have hInnerCardLe : innerSet.card ≤ innerSize - 3 := by
          let mapped : Finset (Chord innerSize) := innerSet.attach.image (fun x => toInner x.1 x.2)
          have hInj : Function.Injective (fun x : { c // c ∈ innerSet } => toInner x.1 x.2) := by
            intro x y hEq
            have hLo := congrArg (fun c : Chord innerSize => c.lo.val) hEq
            have hHi := congrArg (fun c : Chord innerSize => c.hi.val) hEq
            have hX := (Finset.mem_filter.mp x.2).2
            have hY := (Finset.mem_filter.mp y.2).2
            have hXLt := chord_lo_lt_hi x.1
            have hYLt := chord_lo_lt_hi y.1
            dsimp [toInner] at hLo hHi
            exact Subtype.ext (Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          have hCardEq : mapped.card = innerSet.card := by
            rw [Finset.card_image_of_injective _ hInj, Finset.card_attach]
          have hNonCrossIn : ∀ chordA ∈ mapped, ∀ chordB ∈ mapped, ¬ ChordsCross chordA chordB := by
            intro chordA hA chordB hB hCross
            rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
            rcases Finset.mem_image.mp hB with ⟨y, _, rfl⟩
            have hXIn : x.1 ∈ chords := Finset.mem_of_mem_erase (Finset.mem_filter.mp x.2).1
            have hYIn : y.1 ∈ chords := Finset.mem_of_mem_erase (Finset.mem_filter.mp y.2).1
            have hXB := (Finset.mem_filter.mp x.2).2
            have hYB := (Finset.mem_filter.mp y.2).2
            apply hNonCross x.1 hXIn y.1 hYIn
            unfold ChordsCross at hCross ⊢
            dsimp [toInner] at hCross
            omega
          rw [← hCardEq]
          exact ih innerSize hInnerLt hInnerGe mapped hNonCrossIn
        -- Map `outerSet` injectively into a non-crossing chord set of `outerSize`-gon
        -- by collapsing the interval `[pivot.lo, pivot.hi]` to `(pivot.lo, pivot.lo + 1)`.
        let collapseVal : ℕ → ℕ := fun v =>
          if v ≤ pivot.lo.val then v else v - (pivot.hi.val - pivot.lo.val - 1)
        have hOuterBounds : ∀ c ∈ outerSet,
            (c.lo.val ≤ pivot.lo.val ∨ pivot.hi.val ≤ c.lo.val) ∧
            (c.hi.val ≤ pivot.lo.val ∨ pivot.hi.val ≤ c.hi.val) ∧
            c ≠ pivot := by
          intro c hMem
          have hErase := (Finset.mem_filter.mp hMem).1
          have hNotIn := (Finset.mem_filter.mp hMem).2
          have hNe : c ≠ pivot := (Finset.mem_erase.mp hErase).1
          have hInChords : c ∈ chords := Finset.mem_of_mem_erase hErase
          have hNC := hNonCross pivot hPivot c hInChords
          unfold ChordsCross at hNC
          have hCLt := chord_lo_lt_hi c
          refine ⟨by omega, by omega, hNe⟩
        let toOuter : ∀ c : Chord sides, c ∈ outerSet → Chord outerSize := fun c hMem =>
          let hB := hOuterBounds c hMem
          let hLoOut := hB.1
          let hHiOut := hB.2.1
          let hNe := hB.2.2
          { lo := ⟨collapseVal c.lo.val, by
              have hCLo := c.lo.isLt; dsimp [collapseVal]; split_ifs <;> omega⟩
            hi := ⟨collapseVal c.hi.val, by
              have hCHi := c.hi.isLt; dsimp [collapseVal]; split_ifs <;> omega⟩
            lo_add_pair_le := by
              have hGap := c.lo_add_pair_le
              have hNePair : ¬ (c.lo.val = pivot.lo.val ∧ c.hi.val = pivot.hi.val) := by
                rintro ⟨hL, hH⟩; exact hNe (Chord.ext (Fin.ext hL) (Fin.ext hH))
              dsimp only [collapseVal]
              split_ifs <;> omega
            hi_add_succ_lt := by
              have hWrap := c.hi_add_succ_lt
              have hCHi := c.hi.isLt
              dsimp only [collapseVal]
              split_ifs <;> omega }
        have hOuterCardLe : outerSet.card ≤ outerSize - 3 := by
          let mapped : Finset (Chord outerSize) := outerSet.attach.image (fun x => toOuter x.1 x.2)
          have hInj : Function.Injective (fun x : { c // c ∈ outerSet } => toOuter x.1 x.2) := by
            intro x y hEq
            have hLo := congrArg (fun c : Chord outerSize => c.lo.val) hEq
            have hHi := congrArg (fun c : Chord outerSize => c.hi.val) hEq
            have hXB := hOuterBounds x.1 x.2
            have hYB := hOuterBounds y.1 y.2
            dsimp [toOuter, collapseVal] at hLo hHi
            have hLoEq : x.1.lo.val = y.1.lo.val := by
              split_ifs at hLo <;> omega
            have hHiEq : x.1.hi.val = y.1.hi.val := by
              split_ifs at hHi <;> omega
            exact Subtype.ext (Chord.ext (Fin.ext hLoEq) (Fin.ext hHiEq))
          have hCardEq : mapped.card = outerSet.card := by
            rw [Finset.card_image_of_injective _ hInj, Finset.card_attach]
          have hNonCrossOut : ∀ chordA ∈ mapped, ∀ chordB ∈ mapped, ¬ ChordsCross chordA chordB := by
            intro chordA hA chordB hB hCross
            rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
            rcases Finset.mem_image.mp hB with ⟨y, _, rfl⟩
            have hXIn : x.1 ∈ chords := Finset.mem_of_mem_erase (Finset.mem_filter.mp x.2).1
            have hYIn : y.1 ∈ chords := Finset.mem_of_mem_erase (Finset.mem_filter.mp y.2).1
            have hXB := hOuterBounds x.1 x.2
            have hYB := hOuterBounds y.1 y.2
            have hMono : ∀ u v : ℕ,
                (u ≤ pivot.lo.val ∨ pivot.hi.val ≤ u) →
                (v ≤ pivot.lo.val ∨ pivot.hi.val ≤ v) →
                collapseVal u < collapseVal v → u < v := by
              intro u v hU hV hLt
              dsimp [collapseVal] at hLt
              split_ifs at hLt <;> omega
            apply hNonCross x.1 hXIn y.1 hYIn
            unfold ChordsCross at hCross ⊢
            dsimp [toOuter] at hCross
            rcases hCross with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
            · left
              exact ⟨hMono _ _ hXB.1 hYB.1 hA, hMono _ _ hYB.1 hXB.2.1 hB,
                hMono _ _ hXB.2.1 hYB.2.1 hC⟩
            · right
              exact ⟨hMono _ _ hYB.1 hXB.1 hA, hMono _ _ hXB.1 hYB.2.1 hB,
                hMono _ _ hYB.2.1 hXB.2.1 hC⟩
          rw [← hCardEq]
          exact ih outerSize hOuterLt hOuterGe mapped hNonCrossOut
        omega

/-- Maximality of triangulations: any chord that crosses no chord of `tri` already lies in `tri`. -/
theorem triangulation_maximal {sides : ℕ} (hSides : 3 ≤ sides) (tri : Triangulation sides)
    (chord : Chord sides) (hNoCross : ∀ member ∈ tri.val, ¬ ChordsCross chord member) :
    chord ∈ tri := by
  by_contra hNotMem
  have hNonCross : ∀ chordA ∈ insert chord tri.val, ∀ chordB ∈ insert chord tri.val,
      ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB
    rcases Finset.mem_insert.mp hA with rfl | hAMem <;>
      rcases Finset.mem_insert.mp hB with rfl | hBMem
    · exact chordsCross_irrefl _
    · exact hNoCross chordB hBMem
    · exact fun h => hNoCross chordA hAMem (chordsCross_symm h)
    · exact tri.property.2 chordA hAMem chordB hBMem
  have hBound := card_noncrossing_le sides hSides (insert chord tri.val) hNonCross
  rw [Finset.card_insert_of_notMem hNotMem, tri.property.1] at hBound
  omega

/-! ### Apex-triangle decomposition and Catalan enumeration -/

/-- Embedding of chords from the left subpolygon `[0, split]` (`split + 1` vertices) into
`Chord (sub + 3)`. -/
def embedLeftChord (sub : ℕ) (apex : Fin (sub + 1))
    (chord : Chord (apex.val + 2)) : Chord (sub + 3) where
  lo := ⟨chord.lo.val, by have := chord.lo.isLt; have := apex.isLt; omega⟩
  hi := ⟨chord.hi.val, by have := chord.hi.isLt; have := apex.isLt; omega⟩
  lo_add_pair_le := chord.lo_add_pair_le
  hi_add_succ_lt := by have := chord.hi_add_succ_lt; have := apex.isLt; dsimp only; omega

/-- Embedding of chords from the right subpolygon `[split, sub + 2]` (`sub + 2 - apex.val` vertices)
into `Chord (sub + 3)`. -/
def embedRightChord (sub : ℕ) (apex : Fin (sub + 1))
    (chord : Chord (sub + 2 - apex.val)) : Chord (sub + 3) where
  lo := ⟨chord.lo.val + (apex.val + 1), by have := chord.lo.isLt; have := apex.isLt; omega⟩
  hi := ⟨chord.hi.val + (apex.val + 1), by have := chord.hi.isLt; have := apex.isLt; omega⟩
  lo_add_pair_le := by have := chord.lo_add_pair_le; dsimp only; omega
  hi_add_succ_lt := by have := chord.hi_add_succ_lt; have := apex.isLt; dsimp only; omega

theorem embedLeftChord_injective (sub : ℕ) (apex : Fin (sub + 1)) :
    Function.Injective (embedLeftChord sub apex) := by
  intro chordA chordB hEq
  have hLo := congrArg (fun c : Chord (sub + 3) => c.lo.val) hEq
  have hHi := congrArg (fun c : Chord (sub + 3) => c.hi.val) hEq
  exact Chord.ext (Fin.ext hLo) (Fin.ext hHi)

theorem embedRightChord_injective (sub : ℕ) (apex : Fin (sub + 1)) :
    Function.Injective (embedRightChord sub apex) := by
  intro chordA chordB hEq
  have hLo := congrArg (fun c : Chord (sub + 3) => c.lo.val) hEq
  have hHi := congrArg (fun c : Chord (sub + 3) => c.hi.val) hEq
  dsimp [embedRightChord] at hLo hHi
  exact Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem chordsCross_embedLeft_iff (sub : ℕ) (apex : Fin (sub + 1))
    (chordA chordB : Chord (apex.val + 2)) :
    ChordsCross (embedLeftChord sub apex chordA) (embedLeftChord sub apex chordB) ↔
      ChordsCross chordA chordB := Iff.rfl

theorem chordsCross_embedRight_iff (sub : ℕ) (apex : Fin (sub + 1))
    (chordA chordB : Chord (sub + 2 - apex.val)) :
    ChordsCross (embedRightChord sub apex chordA) (embedRightChord sub apex chordB) ↔
      ChordsCross chordA chordB := by
  unfold ChordsCross
  dsimp [embedRightChord]
  omega

/-- Optional separator chord `(0, apex.val + 1)` when `1 ≤ apex.val`. -/
def leftSepSet (sub : ℕ) (apex : Fin (sub + 1)) : Finset (Chord (sub + 3)) :=
  if hGe : 1 ≤ apex.val then
    {⟨⟨0, by omega⟩, ⟨apex.val + 1, by have := apex.isLt; omega⟩, by dsimp only; omega,
      by have := apex.isLt; dsimp only; omega⟩}
  else ∅

/-- Optional separator chord `(apex.val + 1, sub + 2)` when `apex.val + 1 ≤ sub`. -/
def rightSepSet (sub : ℕ) (apex : Fin (sub + 1)) : Finset (Chord (sub + 3)) :=
  if hLe : apex.val + 1 ≤ sub then
    {⟨⟨apex.val + 1, by omega⟩, ⟨sub + 2, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩}
  else ∅

/-- Assemble a triangulation of the `(sub + 3)`-gon from an apex `apex : Fin (sub + 1)` on base
edge `(0, sub + 2)` together with triangulations of the left and right subpolygons. -/
def assembleApexTriang (sub : ℕ) (apex : Fin (sub + 1))
    (leftTri : Triangulation (apex.val + 2)) (rightTri : Triangulation (sub + 2 - apex.val)) :
    Triangulation (sub + 3) := by
  let leftMapped := leftTri.val.map ⟨embedLeftChord sub apex, embedLeftChord_injective sub apex⟩
  let rightMapped := rightTri.val.map ⟨embedRightChord sub apex, embedRightChord_injective sub apex⟩
  let leftSep := leftSepSet sub apex
  let rightSep := rightSepSet sub apex
  have hLeftBound : ∀ c ∈ leftMapped,
      c.hi.val ≤ apex.val + 1 ∧ ¬ (c.lo.val = 0 ∧ c.hi.val = apex.val + 1) := by
    intro c hMem
    rcases Finset.mem_map.mp hMem with ⟨orig, _, rfl⟩
    have hHi := orig.hi.isLt
    have hWrap := orig.hi_add_succ_lt
    dsimp [embedLeftChord]
    omega
  have hRightBound : ∀ c ∈ rightMapped,
      apex.val + 1 ≤ c.lo.val ∧ ¬ (c.lo.val = apex.val + 1 ∧ c.hi.val = sub + 2) := by
    intro c hMem
    rcases Finset.mem_map.mp hMem with ⟨orig, _, rfl⟩
    have hWrap := orig.hi_add_succ_lt
    have hLo := orig.lo.isLt
    dsimp [embedRightChord]
    omega
  have hLeftSepProp : ∀ c ∈ leftSep, c.lo.val = 0 ∧ c.hi.val = apex.val + 1 := by
    intro c hMem
    unfold leftSep leftSepSet at hMem
    split_ifs at hMem with hGe
    · rw [Finset.mem_singleton] at hMem; subst hMem; exact ⟨rfl, rfl⟩
    · exact absurd hMem (Finset.notMem_empty _)
  have hRightSepProp : ∀ c ∈ rightSep, c.lo.val = apex.val + 1 ∧ c.hi.val = sub + 2 := by
    intro c hMem
    unfold rightSep rightSepSet at hMem
    split_ifs at hMem with hLe
    · rw [Finset.mem_singleton] at hMem; subst hMem; exact ⟨rfl, rfl⟩
    · exact absurd hMem (Finset.notMem_empty _)
  have hDisjLR : Disjoint leftMapped rightMapped := by
    refine Finset.disjoint_left.mpr fun c hL hR => ?_
    have := (hLeftBound c hL).1
    have := (hRightBound c hR).1
    have := chord_lo_lt_hi c
    omega
  have hDisjLS : Disjoint (leftMapped ∪ rightMapped) leftSep := by
    refine Finset.disjoint_left.mpr fun c hLR hS => ?_
    have hSp := hLeftSepProp c hS
    rcases Finset.mem_union.mp hLR with hL | hR
    · exact (hLeftBound c hL).2 hSp
    · have := (hRightBound c hR).1; omega
  have hDisjRS : Disjoint (leftMapped ∪ rightMapped ∪ leftSep) rightSep := by
    refine Finset.disjoint_left.mpr fun c hLRS hS => ?_
    have hSp := hRightSepProp c hS
    rcases Finset.mem_union.mp hLRS with hLR | hLS
    · rcases Finset.mem_union.mp hLR with hL | hR
      · have := (hLeftBound c hL).1; have := apex.isLt; omega
      · exact (hRightBound c hR).2 hSp
    · have := hLeftSepProp c hLS; omega
  refine ⟨leftMapped ∪ rightMapped ∪ leftSep ∪ rightSep, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hDisjRS, Finset.card_union_of_disjoint hDisjLS,
      Finset.card_union_of_disjoint hDisjLR]
    have hLCard : leftMapped.card = apex.val + 2 - 3 := by
      rw [Finset.card_map, leftTri.property.1]
    have hRCard : rightMapped.card = sub + 2 - apex.val - 3 := by
      rw [Finset.card_map, rightTri.property.1]
    have hLSCard : leftSep.card = if 1 ≤ apex.val then 1 else 0 := by
      unfold leftSep leftSepSet; split_ifs <;> simp
    have hRSCard : rightSep.card = if apex.val + 1 ≤ sub then 1 else 0 := by
      unfold rightSep rightSepSet; split_ifs <;> simp
    have hApLt := apex.isLt
    rw [hLCard, hRCard, hLSCard, hRSCard]
    split_ifs <;> omega
  · intro chordA hA chordB hB
    have hClassify : ∀ c ∈ leftMapped ∪ rightMapped ∪ leftSep ∪ rightSep,
        (c ∈ leftMapped ∧ c.hi.val ≤ apex.val + 1) ∨
        (c ∈ rightMapped ∧ apex.val + 1 ≤ c.lo.val) ∨
        (c.lo.val = 0 ∧ c.hi.val = apex.val + 1) ∨
        (c.lo.val = apex.val + 1 ∧ c.hi.val = sub + 2) := by
      intro c hMem
      rcases Finset.mem_union.mp hMem with hLRS | hRS
      · rcases Finset.mem_union.mp hLRS with hLR | hLS
        · rcases Finset.mem_union.mp hLR with hL | hR
          · exact Or.inl ⟨hL, (hLeftBound c hL).1⟩
          · exact Or.inr (Or.inl ⟨hR, (hRightBound c hR).1⟩)
        · exact Or.inr (Or.inr (Or.inl (hLeftSepProp c hLS)))
      · exact Or.inr (Or.inr (Or.inr (hRightSepProp c hRS)))
    have hAHiLt := chordA.hi.isLt
    have hBHiLt := chordB.hi.isLt
    rcases hClassify chordA hA with ⟨hAL, hALHi⟩ | ⟨hAR, hARLo⟩ | ⟨hALo, hAHi⟩ | ⟨hALo, hAHi⟩ <;>
      rcases hClassify chordB hB with ⟨hBL, hBLHi⟩ | ⟨hBR, hBRLo⟩ | ⟨hBLo, hBHi⟩ | ⟨hBLo, hBHi⟩
    · rcases Finset.mem_map.mp hAL with ⟨origA, hOrigA, rfl⟩
      rcases Finset.mem_map.mp hBL with ⟨origB, hOrigB, rfl⟩
      dsimp only [Function.Embedding.coeFn_mk]
      rw [chordsCross_embedLeft_iff]
      exact leftTri.property.2 origA hOrigA origB hOrigB
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · rcases Finset.mem_map.mp hAR with ⟨origA, hOrigA, rfl⟩
      rcases Finset.mem_map.mp hBR with ⟨origB, hOrigB, rfl⟩
      dsimp only [Function.Embedding.coeFn_mk]
      rw [chordsCross_embedRight_iff]
      exact rightTri.property.2 origA hOrigA origB hOrigB
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega
    · unfold ChordsCross; omega

/-- Extract the apex vertex `apex : Fin (sub + 1)` of the triangle on base edge `(0, sub + 2)` in
any triangulation of the `(sub + 3)`-gon. -/
def apexOfTriang (sub : ℕ) (tri : Triangulation (sub + 3)) : Fin (sub + 1) :=
  let incOrigin := tri.val.filter (fun c => c.lo.val = 0)
  if hNonempty : incOrigin.Nonempty then
    let maxHi := (incOrigin.image (fun c => c.hi.val)).max' (hNonempty.image _)
    ⟨maxHi - 1, by
      have hMem := Finset.max'_mem (incOrigin.image (fun c => c.hi.val)) (hNonempty.image _)
      rcases Finset.mem_image.mp hMem with ⟨c, hC, hEq⟩
      have hAtOrigin := (Finset.mem_filter.mp hC).2
      have hWrap := c.hi_add_succ_lt
      omega⟩
  else
    ⟨0, Nat.succ_pos sub⟩

theorem apexOfTriang_props (sub : ℕ) (tri : Triangulation (sub + 3)) :
    let apex := apexOfTriang sub tri
    leftSepSet sub apex ⊆ tri.val ∧
    rightSepSet sub apex ⊆ tri.val ∧
    ∀ chord ∈ tri.val, chord.hi.val ≤ apex.val + 1 ∨ apex.val + 1 ≤ chord.lo.val := by
  set incOrigin := tri.val.filter (fun c => c.lo.val = 0)
  by_cases hNonempty : incOrigin.Nonempty
  · set maxHi := (incOrigin.image (fun c => c.hi.val)).max' (hNonempty.image _)
    have hMaxMem : maxHi ∈ incOrigin.image (fun c => c.hi.val) := Finset.max'_mem _ _
    rcases Finset.mem_image.mp hMaxMem with ⟨topChord, hTopMem, hTopHi⟩
    have hTopIn : topChord ∈ tri.val := (Finset.mem_filter.mp hTopMem).1
    have hTopLo : topChord.lo.val = 0 := (Finset.mem_filter.mp hTopMem).2
    have hTopGap := topChord.lo_add_pair_le
    have hTopWrap := topChord.hi_add_succ_lt
    have hApexVal : (apexOfTriang sub tri).val = maxHi - 1 := by
      unfold apexOfTriang
      rw [dif_pos hNonempty]
    have hApexSucc : (apexOfTriang sub tri).val + 1 = maxHi := by omega
    have hMaxLe : ∀ chord ∈ tri.val, chord.lo.val = 0 → chord.hi.val ≤ maxHi := fun chord hIn hLo =>
      Finset.le_max' (incOrigin.image (fun c => c.hi.val)) chord.hi.val
        (Finset.mem_image.mpr ⟨chord, Finset.mem_filter.mpr ⟨hIn, hLo⟩, rfl⟩)
    have hLeftSub : leftSepSet sub (apexOfTriang sub tri) ⊆ tri.val := by
      intro c hMem
      unfold leftSepSet at hMem
      rw [dif_pos (by omega)] at hMem
      rw [Finset.mem_singleton] at hMem
      have hEqTop : c = topChord := by
        subst hMem
        exact Chord.ext (Fin.ext hTopLo.symm) (Fin.ext (by dsimp only; omega))
      rwa [hEqTop]
    have hRightSub : rightSepSet sub (apexOfTriang sub tri) ⊆ tri.val := by
      intro c hMem
      unfold rightSepSet at hMem
      split_ifs at hMem with hLe
      · rw [Finset.mem_singleton] at hMem
        subst hMem
        refine triangulation_maximal (by omega) tri _ ?_
        intro member hMemTri hCross
        unfold ChordsCross at hCross
        have hMemHi := member.hi.isLt
        rcases hCross with ⟨_, _, hGt⟩ | ⟨hLoLt, hBetween, hHiLt⟩
        · dsimp only at hGt; omega
        · dsimp only at hLoLt hBetween hHiLt
          by_cases hMemOrigin : member.lo.val = 0
          · have := hMaxLe member hMemTri hMemOrigin; omega
          · apply tri.property.2 topChord hTopIn member hMemTri
            unfold ChordsCross
            left
            omega
      · exact absurd hMem (Finset.notMem_empty _)
    have hSide : ∀ chord ∈ tri.val,
        chord.hi.val ≤ (apexOfTriang sub tri).val + 1 ∨
          (apexOfTriang sub tri).val + 1 ≤ chord.lo.val := by
      intro chord hIn
      by_contra hNot
      have hLoLt : chord.lo.val < maxHi := by omega
      have hHiGt : maxHi < chord.hi.val := by omega
      by_cases hAtOrigin : chord.lo.val = 0
      · have := hMaxLe chord hIn hAtOrigin; omega
      · apply tri.property.2 topChord hTopIn chord hIn
        unfold ChordsCross
        left
        omega
    exact ⟨hLeftSub, hRightSub, hSide⟩
  · have hApexVal : (apexOfTriang sub tri).val = 0 := by
      unfold apexOfTriang
      rw [dif_neg hNonempty]
    have hNoOrigin : ∀ chord ∈ tri.val, chord.lo.val ≠ 0 := by
      intro chord hIn hAtOrigin
      exact hNonempty ⟨chord, Finset.mem_filter.mpr ⟨hIn, hAtOrigin⟩⟩
    have hLeftSub : leftSepSet sub (apexOfTriang sub tri) ⊆ tri.val := by
      unfold leftSepSet
      rw [dif_neg (by omega)]
      exact Finset.empty_subset _
    have hRightSub : rightSepSet sub (apexOfTriang sub tri) ⊆ tri.val := by
      intro c hMem
      unfold rightSepSet at hMem
      split_ifs at hMem with hLe
      · rw [Finset.mem_singleton] at hMem
        subst hMem
        refine triangulation_maximal (by omega) tri _ ?_
        intro member hMemTri hCross
        unfold ChordsCross at hCross
        dsimp only at hCross
        have hMemHi := member.hi.isLt
        have hNZ := hNoOrigin member hMemTri
        omega
      · exact absurd hMem (Finset.notMem_empty _)
    have hSide : ∀ chord ∈ tri.val,
        chord.hi.val ≤ (apexOfTriang sub tri).val + 1 ∨
          (apexOfTriang sub tri).val + 1 ≤ chord.lo.val := by
      intro chord hIn
      have hNZ := hNoOrigin chord hIn
      right
      omega
    exact ⟨hLeftSub, hRightSub, hSide⟩

/-- Decompose a triangulation of the `(sub + 3)`-gon along the triangle on base edge `(0, sub + 2)`. -/
def decomposeApexTriang (sub : ℕ) (tri : Triangulation (sub + 3)) :
    Σ apex : Fin (sub + 1), Triangulation (apex.val + 2) × Triangulation (sub + 2 - apex.val) := by
  let apex := apexOfTriang sub tri
  have hProps := apexOfTriang_props sub tri
  have hLeftSub : leftSepSet sub apex ⊆ tri.val := hProps.1
  have hRightSub : rightSepSet sub apex ⊆ tri.val := hProps.2.1
  have hSide : ∀ chord ∈ tri.val, chord.hi.val ≤ apex.val + 1 ∨ apex.val + 1 ≤ chord.lo.val :=
    hProps.2.2
  let leftRaw := tri.val.filter (fun c => c.hi.val ≤ apex.val + 1 ∧ ¬ (c.lo.val = 0 ∧ c.hi.val = apex.val + 1))
  let rightRaw := tri.val.filter (fun c => apex.val + 1 ≤ c.lo.val ∧ ¬ (c.lo.val = apex.val + 1 ∧ c.hi.val = sub + 2))
  let leftChords : Finset (Chord (apex.val + 2)) :=
    leftRaw.attach.image fun x =>
      { lo := ⟨x.1.lo.val, by
          have := (Finset.mem_filter.mp x.2).2.1; have := chord_lo_lt_hi x.1; omega⟩
        hi := ⟨x.1.hi.val, by
          have := (Finset.mem_filter.mp x.2).2.1; omega⟩
        lo_add_pair_le := x.1.lo_add_pair_le
        hi_add_succ_lt := by
          have := (Finset.mem_filter.mp x.2).2; dsimp only; omega }
  let rightChords : Finset (Chord (sub + 2 - apex.val)) :=
    rightRaw.attach.image fun x =>
      { lo := ⟨x.1.lo.val - (apex.val + 1), by
          have := (Finset.mem_filter.mp x.2).2.1; have := chord_lo_lt_hi x.1
          have := x.1.hi.isLt; omega⟩
        hi := ⟨x.1.hi.val - (apex.val + 1), by
          have := (Finset.mem_filter.mp x.2).2.1; have := x.1.hi.isLt; omega⟩
        lo_add_pair_le := by
          have := (Finset.mem_filter.mp x.2).2.1; have := x.1.lo_add_pair_le; dsimp only; omega
        hi_add_succ_lt := by
          have := (Finset.mem_filter.mp x.2).2; have := x.1.hi.isLt
          have := chord_lo_lt_hi x.1; dsimp only; omega }
  have hLeftCardEq : leftChords.card = leftRaw.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro x y hEq
    have hLo := congrArg (fun c : Chord (apex.val + 2) => c.lo.val) hEq
    have hHi := congrArg (fun c : Chord (apex.val + 2) => c.hi.val) hEq
    exact Subtype.ext (Chord.ext (Fin.ext hLo) (Fin.ext hHi))
  have hRightCardEq : rightChords.card = rightRaw.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro x y hEq
    have hLo := congrArg (fun c : Chord (sub + 2 - apex.val) => c.lo.val) hEq
    have hHi := congrArg (fun c : Chord (sub + 2 - apex.val) => c.hi.val) hEq
    have hX := (Finset.mem_filter.mp x.2).2.1
    have hY := (Finset.mem_filter.mp y.2).2.1
    have hXLt := chord_lo_lt_hi x.1
    have hYLt := chord_lo_lt_hi y.1
    dsimp only at hLo hHi
    exact Subtype.ext (Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hLeftNC : ∀ chordA ∈ leftChords, ∀ chordB ∈ leftChords, ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB hCross
    rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨y, _, rfl⟩
    apply tri.property.2 x.1 (Finset.mem_filter.mp x.2).1 y.1 (Finset.mem_filter.mp y.2).1
    exact hCross
  have hRightNC : ∀ chordA ∈ rightChords, ∀ chordB ∈ rightChords, ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB hCross
    rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨y, _, rfl⟩
    have hX := (Finset.mem_filter.mp x.2).2.1
    have hY := (Finset.mem_filter.mp y.2).2.1
    apply tri.property.2 x.1 (Finset.mem_filter.mp x.2).1 y.1 (Finset.mem_filter.mp y.2).1
    unfold ChordsCross at hCross ⊢
    dsimp at hCross
    omega
  have hLeftLe : leftChords.card ≤ apex.val + 2 - 3 := by
    by_cases hGe : 3 ≤ apex.val + 2
    · exact card_noncrossing_le (apex.val + 2) hGe leftChords hLeftNC
    · have hEq : leftChords = ∅ := by
        ext c; simp only [Finset.notMem_empty, iff_false]
        intro _; have := c.lo_add_pair_le; have := c.hi.isLt; omega
      rw [hEq, Finset.card_empty]; omega
  have hRightLe : rightChords.card ≤ sub + 2 - apex.val - 3 := by
    by_cases hGe : 3 ≤ sub + 2 - apex.val
    · exact card_noncrossing_le (sub + 2 - apex.val) hGe rightChords hRightNC
    · have hEq : rightChords = ∅ := by
        ext c; simp only [Finset.notMem_empty, iff_false]
        intro _; have := c.lo_add_pair_le; have := c.hi.isLt; omega
      rw [hEq, Finset.card_empty]; omega
  have hPartUnion : leftRaw ∪ rightRaw ∪ leftSepSet sub apex ∪ rightSepSet sub apex = tri.val := by
    ext c
    simp only [Finset.mem_union]
    constructor
    · rintro (((hL | hR) | hLS) | hRS)
      · exact (Finset.mem_filter.mp hL).1
      · exact (Finset.mem_filter.mp hR).1
      · exact hLeftSub hLS
      · exact hRightSub hRS
    · intro hIn
      rcases hSide c hIn with hHiLe | hLoGe
      · by_cases hSep : c.lo.val = 0 ∧ c.hi.val = apex.val + 1
        · left; right
          have hGap := c.lo_add_pair_le
          unfold leftSepSet
          rw [dif_pos (by omega), Finset.mem_singleton]
          exact Chord.ext (Fin.ext hSep.1) (Fin.ext hSep.2)
        · left; left; left
          exact Finset.mem_filter.mpr ⟨hIn, hHiLe, hSep⟩
      · by_cases hSep : c.lo.val = apex.val + 1 ∧ c.hi.val = sub + 2
        · right
          have hGap := c.lo_add_pair_le
          unfold rightSepSet
          rw [dif_pos (by omega), Finset.mem_singleton]
          exact Chord.ext (Fin.ext hSep.1) (Fin.ext hSep.2)
        · left; left; right
          exact Finset.mem_filter.mpr ⟨hIn, hLoGe, hSep⟩
  have hDisjLR : Disjoint leftRaw rightRaw := by
    refine Finset.disjoint_left.mpr fun c hL hR => ?_
    have := (Finset.mem_filter.mp hL).2.1
    have := (Finset.mem_filter.mp hR).2.1
    have := chord_lo_lt_hi c
    omega
  have hDisjLS : Disjoint (leftRaw ∪ rightRaw) (leftSepSet sub apex) := by
    refine Finset.disjoint_left.mpr fun c hLR hS => ?_
    unfold leftSepSet at hS
    split_ifs at hS with hGe
    · rw [Finset.mem_singleton] at hS; subst hS
      rcases Finset.mem_union.mp hLR with hL | hR
      · exact (Finset.mem_filter.mp hL).2.2 ⟨rfl, rfl⟩
      · have hRGe := (Finset.mem_filter.mp hR).2.1; dsimp only at hRGe; omega
    · exact Finset.notMem_empty _ hS
  have hDisjRS : Disjoint (leftRaw ∪ rightRaw ∪ leftSepSet sub apex) (rightSepSet sub apex) := by
    refine Finset.disjoint_left.mpr fun c hLRS hS => ?_
    unfold rightSepSet at hS
    split_ifs at hS with hLe
    · rw [Finset.mem_singleton] at hS; subst hS
      rcases Finset.mem_union.mp hLRS with hLR | hLS
      · rcases Finset.mem_union.mp hLR with hL | hR
        · have hLLe := (Finset.mem_filter.mp hL).2.1; dsimp only at hLLe; have := apex.isLt; omega
        · exact (Finset.mem_filter.mp hR).2.2 ⟨rfl, rfl⟩
      · unfold leftSepSet at hLS
        split_ifs at hLS with hGe
        · rw [Finset.mem_singleton] at hLS
          have hLo := congrArg (fun x : Chord (sub + 3) => x.lo.val) hLS
          dsimp at hLo; omega
        · exact Finset.notMem_empty _ hLS
    · exact Finset.notMem_empty _ hS
  have hTotalCard :
      leftChords.card + rightChords.card +
        (leftSepSet sub apex).card + (rightSepSet sub apex).card = sub := by
    have hTriCard : tri.val.card = sub := by simpa using tri.property.1
    rw [← hPartUnion, Finset.card_union_of_disjoint hDisjRS,
      Finset.card_union_of_disjoint hDisjLS, Finset.card_union_of_disjoint hDisjLR] at hTriCard
    omega
  have hLSCard : (leftSepSet sub apex).card = if 1 ≤ apex.val then 1 else 0 := by
    unfold leftSepSet; split_ifs <;> simp
  have hRSCard : (rightSepSet sub apex).card = if apex.val + 1 ≤ sub then 1 else 0 := by
    unfold rightSepSet; split_ifs <;> simp
  have hApLt := apex.isLt
  have hLeftCardExact : leftChords.card = apex.val + 2 - 3 := by
    rw [hLSCard, hRSCard] at hTotalCard
    split_ifs at hTotalCard <;> omega
  have hRightCardExact : rightChords.card = sub + 2 - apex.val - 3 := by
    rw [hLSCard, hRSCard] at hTotalCard
    split_ifs at hTotalCard <;> omega
  exact ⟨apex, ⟨leftChords, hLeftCardExact, hLeftNC⟩, ⟨rightChords, hRightCardExact, hRightNC⟩⟩

theorem assembleApexTriang_left_inv (sub : ℕ) (tri : Triangulation (sub + 3)) :
    assembleApexTriang sub (decomposeApexTriang sub tri).1
      (decomposeApexTriang sub tri).2.1 (decomposeApexTriang sub tri).2.2 = tri := by
  apply Triangulation.ext
  set apex := apexOfTriang sub tri
  have hProps := apexOfTriang_props sub tri
  ext c
  simp only [assembleApexTriang, decomposeApexTriang, Finset.mem_union, Finset.mem_map,
    Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro (((⟨orig, ⟨origTri, ⟨hIn, hHi, hNotSep⟩, rfl⟩, rfl⟩ |
      ⟨orig, ⟨origTri, ⟨hIn, hLo, hNotSep⟩, rfl⟩, rfl⟩) | hLS) | hRS)
    · have hEq :
          embedLeftChord sub apex
            { lo := ⟨origTri.lo.val, by have := chord_lo_lt_hi origTri; omega⟩
              hi := ⟨origTri.hi.val, by omega⟩
              lo_add_pair_le := origTri.lo_add_pair_le
              hi_add_succ_lt := by dsimp only; omega } = origTri := by
        apply Chord.ext <;> apply Fin.ext <;> rfl
      rwa [hEq]
    · have hEq :
          embedRightChord sub apex
            { lo := ⟨origTri.lo.val - (apex.val + 1), by
                have := chord_lo_lt_hi origTri; have := origTri.hi.isLt; omega⟩
              hi := ⟨origTri.hi.val - (apex.val + 1), by
                have := origTri.hi.isLt; omega⟩
              lo_add_pair_le := by have := origTri.lo_add_pair_le; dsimp only; omega
              hi_add_succ_lt := by
                have := origTri.hi.isLt; have := chord_lo_lt_hi origTri; dsimp only; omega } =
            origTri := by
        have := chord_lo_lt_hi origTri
        apply Chord.ext <;> apply Fin.ext <;> dsimp [embedRightChord] <;> omega
      rwa [hEq]
    · exact hProps.1 hLS
    · exact hProps.2.1 hRS
  · intro hIn
    rcases hProps.2.2 c hIn with hHiLe | hLoGe
    · by_cases hSep : c.lo.val = 0 ∧ c.hi.val = apex.val + 1
      · left; right
        have hGap := c.lo_add_pair_le
        unfold leftSepSet
        rw [dif_pos (by omega), Finset.mem_singleton]
        exact Chord.ext (Fin.ext hSep.1) (Fin.ext hSep.2)
      · left; left; left
        refine ⟨_, ⟨c, ⟨hIn, hHiLe, hSep⟩, rfl⟩, ?_⟩
        apply Chord.ext <;> apply Fin.ext <;> rfl
    · by_cases hSep : c.lo.val = apex.val + 1 ∧ c.hi.val = sub + 2
      · right
        have hGap := c.lo_add_pair_le
        unfold rightSepSet
        rw [dif_pos (by omega), Finset.mem_singleton]
        exact Chord.ext (Fin.ext hSep.1) (Fin.ext hSep.2)
      · left; left; right
        have hCLt := chord_lo_lt_hi c
        refine ⟨_, ⟨c, ⟨hIn, hLoGe, hSep⟩, rfl⟩, ?_⟩
        apply Chord.ext <;> apply Fin.ext <;> dsimp [embedRightChord] <;> omega

theorem assembleApexTriang_inj (sub : ℕ) (apex : Fin (sub + 1))
    {leftTriA leftTriB : Triangulation (apex.val + 2)}
    {rightTriA rightTriB : Triangulation (sub + 2 - apex.val)}
    (hEq : assembleApexTriang sub apex leftTriA rightTriA =
      assembleApexTriang sub apex leftTriB rightTriB) :
    leftTriA = leftTriB ∧ rightTriA = rightTriB := by
  have hLeftMem : ∀ (leftTri : Triangulation (apex.val + 2))
      (rightTri : Triangulation (sub + 2 - apex.val)) (c : Chord (apex.val + 2)),
      embedLeftChord sub apex c ∈ (assembleApexTriang sub apex leftTri rightTri).val ↔ c ∈ leftTri.val := by
    intro leftTri rightTri c
    simp only [assembleApexTriang, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (((⟨orig, hOrig, hCEq⟩ | ⟨orig, _, hCEq⟩) | hLS) | hRS)
      · rwa [← embedLeftChord_injective sub apex hCEq]
      · have hLo := congrArg (fun d : Chord (sub + 3) => d.lo.val) hCEq
        dsimp [embedLeftChord, embedRightChord] at hLo
        have := c.lo.isLt; have := chord_lo_lt_hi c; have := c.hi.isLt; omega
      · unfold leftSepSet at hLS; split_ifs at hLS
        · rw [Finset.mem_singleton] at hLS
          have hLo := congrArg (fun d : Chord (sub + 3) => d.lo.val) hLS
          have hHi := congrArg (fun d : Chord (sub + 3) => d.hi.val) hLS
          dsimp [embedLeftChord] at hLo hHi
          have := c.hi_add_succ_lt; omega
        · exact absurd hLS (Finset.notMem_empty _)
      · unfold rightSepSet at hRS; split_ifs at hRS
        · rw [Finset.mem_singleton] at hRS
          have hHi := congrArg (fun d : Chord (sub + 3) => d.hi.val) hRS
          dsimp [embedLeftChord] at hHi
          have := c.hi.isLt; have := apex.isLt; omega
        · exact absurd hRS (Finset.notMem_empty _)
    · intro hIn
      exact Or.inl (Or.inl (Or.inl ⟨c, hIn, rfl⟩))
  have hRightMem : ∀ (leftTri : Triangulation (apex.val + 2))
      (rightTri : Triangulation (sub + 2 - apex.val)) (c : Chord (sub + 2 - apex.val)),
      embedRightChord sub apex c ∈ (assembleApexTriang sub apex leftTri rightTri).val ↔
        c ∈ rightTri.val := by
    intro leftTri rightTri c
    simp only [assembleApexTriang, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (((⟨orig, _, hCEq⟩ | ⟨orig, hOrig, hCEq⟩) | hLS) | hRS)
      · have hHi := congrArg (fun d : Chord (sub + 3) => d.hi.val) hCEq
        dsimp [embedLeftChord, embedRightChord] at hHi
        have := orig.hi.isLt; have := chord_lo_lt_hi c; omega
      · rwa [← embedRightChord_injective sub apex hCEq]
      · unfold leftSepSet at hLS; split_ifs at hLS
        · rw [Finset.mem_singleton] at hLS
          have hLo := congrArg (fun d : Chord (sub + 3) => d.lo.val) hLS
          dsimp [embedRightChord] at hLo; omega
        · exact absurd hLS (Finset.notMem_empty _)
      · unfold rightSepSet at hRS; split_ifs at hRS
        · rw [Finset.mem_singleton] at hRS
          have hLo := congrArg (fun d : Chord (sub + 3) => d.lo.val) hRS
          have hHi := congrArg (fun d : Chord (sub + 3) => d.hi.val) hRS
          dsimp [embedRightChord] at hLo hHi
          have := c.hi_add_succ_lt; omega
        · exact absurd hRS (Finset.notMem_empty _)
    · intro hIn
      exact Or.inl (Or.inl (Or.inr ⟨c, hIn, rfl⟩))
  constructor
  · apply Triangulation.ext
    ext c
    rw [← hLeftMem leftTriA rightTriA c, ← hLeftMem leftTriB rightTriB c, hEq]
  · apply Triangulation.ext
    ext c
    rw [← hRightMem leftTriA rightTriA c, ← hRightMem leftTriB rightTriB c, hEq]

/-- Apex-triangle decomposition equivalence: triangulations of a `(sub + 3)`-gon biject with
choices of the apex vertex on base edge `(0, sub + 2)` together with left and right
sub-triangulations. -/
def apexDecompEquiv (sub : ℕ) :
    Triangulation (sub + 3) ≃
      Σ apex : Fin (sub + 1),
        Triangulation (apex.val + 2) × Triangulation (sub + 2 - apex.val) where
  toFun := decomposeApexTriang sub
  invFun packed := assembleApexTriang sub packed.1 packed.2.1 packed.2.2
  left_inv := assembleApexTriang_left_inv sub
  right_inv packed := by
    rcases packed with ⟨apex, leftTri, rightTri⟩
    have hApexRec : apexOfTriang sub (assembleApexTriang sub apex leftTri rightTri) = apex := by
      unfold apexOfTriang
      dsimp only
      set incOrigin := (assembleApexTriang sub apex leftTri rightTri).val.filter (fun c => c.lo.val = 0)
      by_cases hGe : 1 ≤ apex.val
      · set sepChord : Chord (sub + 3) :=
          ⟨⟨0, by omega⟩, ⟨apex.val + 1, by have := apex.isLt; omega⟩, by dsimp only; omega,
            by have := apex.isLt; dsimp only; omega⟩
        have hSepIn : sepChord ∈ incOrigin := by
          refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          simp only [assembleApexTriang, Finset.mem_union]
          left; right
          unfold leftSepSet
          rw [dif_pos hGe, Finset.mem_singleton]
        have hNonempty : incOrigin.Nonempty := ⟨sepChord, hSepIn⟩
        have hMaxEq :
            (incOrigin.image (fun c => c.hi.val)).max' (hNonempty.image _) = apex.val + 1 := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun val hVal => ?_
            rcases Finset.mem_image.mp hVal with ⟨c, hC, rfl⟩
            rcases Finset.mem_filter.mp hC with ⟨hIn, hLo⟩
            simp only [assembleApexTriang, Finset.mem_union, Finset.mem_map,
              Function.Embedding.coeFn_mk] at hIn
            rcases hIn with ((⟨orig, _, rfl⟩ | ⟨orig, _, rfl⟩) | hLS) | hRS
            · have := orig.hi.isLt; dsimp [embedLeftChord]; omega
            · dsimp [embedRightChord] at hLo; omega
            · unfold leftSepSet at hLS; rw [dif_pos hGe, Finset.mem_singleton] at hLS
              subst hLS; exact le_rfl
            · unfold rightSepSet at hRS; split_ifs at hRS
              · rw [Finset.mem_singleton] at hRS; subst hRS; dsimp at hLo; omega
              · exact absurd hRS (Finset.notMem_empty _)
          · exact Finset.le_max' (incOrigin.image (fun c => c.hi.val)) (apex.val + 1)
              (Finset.mem_image.mpr ⟨sepChord, hSepIn, rfl⟩)
        rw [dif_pos hNonempty]
        apply Fin.ext
        dsimp only
        rw [hMaxEq]
        omega
      · have hApOrigin : apex.val = 0 := by omega
        have hNotNonempty : ¬ incOrigin.Nonempty := by
          rintro ⟨c, hC⟩
          rcases Finset.mem_filter.mp hC with ⟨hIn, hLo⟩
          simp only [assembleApexTriang, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk] at hIn
          rcases hIn with ((⟨orig, _, rfl⟩ | ⟨orig, _, rfl⟩) | hLS) | hRS
          · have := orig.lo_add_pair_le; have := orig.hi.isLt; omega
          · dsimp [embedRightChord] at hLo; omega
          · unfold leftSepSet at hLS; rw [dif_neg hGe] at hLS; exact Finset.notMem_empty _ hLS
          · unfold rightSepSet at hRS; split_ifs at hRS
            · rw [Finset.mem_singleton] at hRS; subst hRS; dsimp at hLo; omega
            · exact Finset.notMem_empty _ hRS
        rw [dif_neg hNotNonempty]
        exact Fin.ext hApOrigin.symm
    rcases hDec : decomposeApexTriang sub (assembleApexTriang sub apex leftTri rightTri) with
      ⟨apexOut, leftOut, rightOut⟩
    have hEqAp : apexOut = apex := by
      have hFst := congrArg Sigma.fst hDec
      dsimp [decomposeApexTriang] at hFst
      exact hFst.symm.trans hApexRec
    subst hEqAp
    have hAssemEq :
        assembleApexTriang sub apexOut leftOut rightOut =
          assembleApexTriang sub apexOut leftTri rightTri := by
      have hL := assembleApexTriang_left_inv sub (assembleApexTriang sub apexOut leftTri rightTri)
      rw [hDec] at hL
      exact hL
    obtain ⟨hLEq, hREq⟩ := assembleApexTriang_inj sub apexOut hAssemEq
    rw [hLEq, hREq]

/-- Exact Catalan count of triangulations of a convex `sides`-gon (`sides ≥ 2`). -/
theorem card_triangulation_eq :
    ∀ sides : ℕ, 2 ≤ sides → Fintype.card (Triangulation sides) = polyTriangCount sides := by
  intro sides
  induction sides using Nat.strong_induction_on with
  | h sides ih =>
      intro hSides
      by_cases hBase : sides = 2
      · subst hBase
        have hUnique : Unique (Triangulation 2) :=
          { default := ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
            uniq := fun tri => by
              apply Triangulation.ext
              exact Finset.card_eq_zero.mp tri.property.1 }
        rw [Fintype.card_unique]
        simp [polyTriangCount, catalan_zero]
      · obtain ⟨sub, rfl⟩ : ∃ sub, sides = sub + 3 := ⟨sides - 3, by omega⟩
        rw [Fintype.card_congr (apexDecompEquiv sub), Fintype.card_sigma]
        simp only [Fintype.card_prod]
        have hTerm : ∀ apex : Fin (sub + 1),
            Fintype.card (Triangulation (apex.val + 2)) *
              Fintype.card (Triangulation (sub + 2 - apex.val)) =
            catalan apex.val * catalan (sub - apex.val) := by
          intro apex
          have hApLt := apex.isLt
          rw [ih (apex.val + 2) (by omega) (by omega),
            ih (sub + 2 - apex.val) (by omega) (by omega)]
          unfold polyTriangCount
          rw [show apex.val + 2 - 2 = apex.val by omega,
            show sub + 2 - apex.val - 2 = sub - apex.val by omega]
        simp only [hTerm]
        unfold polyTriangCount
        rw [show sub + 3 - 2 = sub + 1 by omega, catalan_succ]

/-! ### Ear-cutting bijection and ear-star count -/

/-- Embedding of chords of a `(sides - 1)`-gon into a `sides`-gon (`sides ≥ 4`) by preserving
vertex indices `{0, ..., sides - 2}` and leaving `topApex = sides - 1` untouched. -/
def embedBelowTop (sides : ℕ) (hsides : 4 ≤ sides) (chord : Chord (sides - 1)) :
    Chord sides where
  lo := ⟨chord.lo.val, by have := chord.lo.isLt; omega⟩
  hi := ⟨chord.hi.val, by have := chord.hi.isLt; omega⟩
  lo_add_pair_le := chord.lo_add_pair_le
  hi_add_succ_lt := by have := chord.hi_add_succ_lt; dsimp only; omega

theorem embedBelowTop_injective (sides : ℕ) (hsides : 4 ≤ sides) :
    Function.Injective (embedBelowTop sides hsides) := by
  intro chordA chordB hEq
  have hLo := congrArg (fun c : Chord sides => c.lo.val) hEq
  have hHi := congrArg (fun c : Chord sides => c.hi.val) hEq
  exact Chord.ext (Fin.ext hLo) (Fin.ext hHi)

theorem chordsCross_embedBelowTop_iff (sides : ℕ) (hsides : 4 ≤ sides)
    (chordA chordB : Chord (sides - 1)) :
    ChordsCross (embedBelowTop sides hsides chordA) (embedBelowTop sides hsides chordB) ↔
      ChordsCross chordA chordB := Iff.rfl

theorem embedBelowTop_ne_topEar (sides : ℕ) (hsides : 4 ≤ sides)
    (chord : Chord (sides - 1)) :
    embedBelowTop sides hsides chord ≠ topEar sides hsides := by
  intro hEq
  have hLo := congrArg (fun c : Chord sides => c.lo.val) hEq
  have hHi := congrArg (fun c : Chord sides => c.hi.val) hEq
  rw [topEar_lo_val] at hLo
  rw [topEar_hi_val] at hHi
  dsimp [embedBelowTop] at hLo hHi
  have := chord.hi_add_succ_lt
  omega

theorem embedBelowTop_not_cross_topEar (sides : ℕ) (hsides : 4 ≤ sides)
    (chord : Chord (sides - 1)) :
    ¬ ChordsCross (topEar sides hsides) (embedBelowTop sides hsides chord) := by
  unfold ChordsCross
  rw [topEar_lo_val, topEar_hi_val]
  dsimp [embedBelowTop]
  have := chord.hi.isLt
  omega

theorem mem_tri_with_topEar_bounds {sides : ℕ} (hsides : 4 ≤ sides)
    {tri : Triangulation sides} (hTop : topEar sides hsides ∈ tri)
    {chord : Chord sides} (hIn : chord ∈ tri.val) (hNe : chord ≠ topEar sides hsides) :
    chord.hi.val < sides - 1 ∧ chord.hi.val + 1 < chord.lo.val + (sides - 1) := by
  have hNC := tri.property.2 (topEar sides hsides) hTop chord hIn
  unfold ChordsCross at hNC
  rw [topEar_lo_val, topEar_hi_val] at hNC
  have hGap := chord.lo_add_pair_le
  have hWrap := chord.hi_add_succ_lt
  have hHiLt := chord.hi.isLt
  have hNePair : ¬ (chord.lo.val = 0 ∧ chord.hi.val = sides - 2) := by
    rintro ⟨hL, hH⟩
    apply hNe
    exact Chord.ext (Fin.ext (by rw [topEar_lo_val]; exact hL))
      (Fin.ext (by rw [topEar_hi_val]; exact hH))
  omega

/-- Ear-cutting equivalence at the canonical top apex `sides - 1`. -/
def topEarCutEquiv (sides : ℕ) (hsides : 4 ≤ sides) :
    { tri : Triangulation sides // topEar sides hsides ∈ tri } ≃ Triangulation (sides - 1) where
  toFun packed := by
    let stripped := packed.1.val.erase (topEar sides hsides)
    let subChords : Finset (Chord (sides - 1)) :=
      stripped.attach.image fun x =>
        let hMem := Finset.mem_erase.mp x.2
        let hB := mem_tri_with_topEar_bounds hsides packed.2 hMem.2 hMem.1
        { lo := ⟨x.1.lo.val, by have := chord_lo_lt_hi x.1; omega⟩
          hi := ⟨x.1.hi.val, hB.1⟩
          lo_add_pair_le := x.1.lo_add_pair_le
          hi_add_succ_lt := hB.2 }
    refine ⟨subChords, ?_, ?_⟩
    · have hInj : Function.Injective (fun x : { c // c ∈ stripped } =>
          ({ lo := ⟨x.1.lo.val, by
                have hM := Finset.mem_erase.mp x.2
                have hB := mem_tri_with_topEar_bounds hsides packed.2 hM.2 hM.1
                have := chord_lo_lt_hi x.1; omega⟩
             hi := ⟨x.1.hi.val, (mem_tri_with_topEar_bounds hsides packed.2
                (Finset.mem_erase.mp x.2).2 (Finset.mem_erase.mp x.2).1).1⟩
             lo_add_pair_le := x.1.lo_add_pair_le
             hi_add_succ_lt := (mem_tri_with_topEar_bounds hsides packed.2
                (Finset.mem_erase.mp x.2).2 (Finset.mem_erase.mp x.2).1).2 } : Chord (sides - 1))) := by
        intro x y hEq
        have hLo := congrArg (fun c : Chord (sides - 1) => c.lo.val) hEq
        have hHi := congrArg (fun c : Chord (sides - 1) => c.hi.val) hEq
        exact Subtype.ext (Chord.ext (Fin.ext hLo) (Fin.ext hHi))
      rw [Finset.card_image_of_injective _ hInj, Finset.card_attach,
        Finset.card_erase_of_mem packed.2, packed.1.property.1]
      omega
    · intro chordA hA chordB hB hCross
      rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨y, _, rfl⟩
      exact packed.1.property.2 x.1 (Finset.mem_of_mem_erase x.2)
        y.1 (Finset.mem_of_mem_erase y.2) hCross
  invFun subTri := by
    let lifted := subTri.val.map ⟨embedBelowTop sides hsides, embedBelowTop_injective sides hsides⟩
    have hNotMem : topEar sides hsides ∉ lifted := by
      simp only [lifted, Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨c, _, hEq⟩
      exact embedBelowTop_ne_topEar sides hsides c hEq
    refine ⟨⟨insert (topEar sides hsides) lifted, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · rw [Finset.card_insert_of_notMem hNotMem, Finset.card_map, subTri.property.1]
      omega
    · intro chordA hA chordB hB
      rcases Finset.mem_insert.mp hA with rfl | hAMem <;>
        rcases Finset.mem_insert.mp hB with rfl | hBMem
      · exact chordsCross_irrefl _
      · rcases Finset.mem_map.mp hBMem with ⟨origB, _, rfl⟩
        exact embedBelowTop_not_cross_topEar sides hsides origB
      · rcases Finset.mem_map.mp hAMem with ⟨origA, _, rfl⟩
        exact fun h => embedBelowTop_not_cross_topEar sides hsides origA (chordsCross_symm h)
      · rcases Finset.mem_map.mp hAMem with ⟨origA, hOrigA, rfl⟩
        rcases Finset.mem_map.mp hBMem with ⟨origB, hOrigB, rfl⟩
        dsimp only [Function.Embedding.coeFn_mk]
        rw [chordsCross_embedBelowTop_iff]
        exact subTri.property.2 origA hOrigA origB hOrigB
  left_inv packed := by
    apply Subtype.ext
    apply Triangulation.ext
    ext c
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_erase, Function.Embedding.coeFn_mk]
    constructor
    · rintro (rfl | ⟨orig, ⟨origTop, ⟨hNe, hIn⟩, rfl⟩, rfl⟩)
      · exact packed.2
      · have hEq :
            embedBelowTop sides hsides
              { lo := ⟨origTop.lo.val, by
                  have hB := mem_tri_with_topEar_bounds hsides packed.2 hIn hNe
                  have := chord_lo_lt_hi origTop; omega⟩
                hi := ⟨origTop.hi.val, (mem_tri_with_topEar_bounds hsides packed.2 hIn hNe).1⟩
                lo_add_pair_le := origTop.lo_add_pair_le
                hi_add_succ_lt := (mem_tri_with_topEar_bounds hsides packed.2 hIn hNe).2 } =
              origTop := by
          apply Chord.ext <;> apply Fin.ext <;> rfl
        rwa [hEq]
    · intro hIn
      by_cases hEq : c = topEar sides hsides
      · exact Or.inl hEq
      · right
        refine ⟨_, ⟨c, ⟨hEq, hIn⟩, rfl⟩, ?_⟩
        apply Chord.ext <;> apply Fin.ext <;> rfl
  right_inv subTri := by
    apply Triangulation.ext
    ext c
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨d, ⟨hNe, rfl | ⟨orig, hOrig, rfl⟩⟩, hEq⟩
      · exact absurd rfl hNe
      · have hOrigEq : orig = c := by
          rw [← hEq]; apply Chord.ext <;> apply Fin.ext <;> rfl
        rwa [← hOrigEq]
    · intro hIn
      refine ⟨embedBelowTop sides hsides c,
        ⟨embedBelowTop_ne_topEar sides hsides c, Or.inr ⟨c, hIn, rfl⟩⟩, ?_⟩
      apply Chord.ext <;> apply Fin.ext <;> rfl

theorem mem_topEarCutEquiv_iff {sides : ℕ} (hsides : 4 ≤ sides)
    (packed : { tri : Triangulation sides // topEar sides hsides ∈ tri })
    (chord : Chord (sides - 1)) :
    chord ∈ topEarCutEquiv sides hsides packed ↔
      embedBelowTop sides hsides chord ∈ packed.1 := by
  have hInv :
      embedBelowTop sides hsides chord ∈ packed.1 ↔
        embedBelowTop sides hsides chord ∈
          ((topEarCutEquiv sides hsides).symm (topEarCutEquiv sides hsides packed)).1 := by
    rw [Equiv.symm_apply_apply]
  rw [hInv]
  change chord ∈ (topEarCutEquiv sides hsides packed).val ↔
    embedBelowTop sides hsides chord ∈
      insert (topEar sides hsides)
        ((topEarCutEquiv sides hsides packed).val.map
          ⟨embedBelowTop sides hsides, embedBelowTop_injective sides hsides⟩)
  rw [Finset.mem_insert, Finset.mem_map]
  constructor
  · intro hIn
    exact Or.inr ⟨chord, hIn, rfl⟩
  · rintro (hEq | ⟨orig, hOrig, hEq⟩)
    · exact absurd hEq (embedBelowTop_ne_topEar sides hsides chord)
    · dsimp only [Function.Embedding.coeFn_mk] at hEq
      rwa [← embedBelowTop_injective sides hsides hEq]

/-- Ear-cutting bijection for an arbitrary apex vertex `apex : Fin sides` (`sides ≥ 4`). -/
def earCutEquiv (sides : ℕ) (hsides : 4 ≤ sides) (apex : Fin sides) :
    { tri : Triangulation sides // earChord sides hsides apex ∈ tri } ≃
      Triangulation (sides - 1) :=
  let shift := sides - 1 - apex.val
  have hRotApex : rotateVertex sides shift apex = topApex sides hsides := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
    rw [show apex.val + (sides - 1 - apex.val) = sides - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hRotEar : rotateChord sides shift (earChord sides hsides apex) = topEar sides hsides := by
    rw [rotateChord_earChord, hRotApex]; rfl
  let rotSub : { tri : Triangulation sides // earChord sides hsides apex ∈ tri } ≃
      { tri : Triangulation sides // topEar sides hsides ∈ tri } :=
    { toFun := fun packed =>
        ⟨rotateTriangulation sides shift packed.1, by
          rw [← hRotEar, mem_rotateTriangulation_iff]; exact packed.2⟩
      invFun := fun packed =>
        ⟨(rotateTriangulation sides shift).symm packed.1, by
          rw [← mem_rotateTriangulation_iff sides shift, Equiv.apply_symm_apply, hRotEar]
          exact packed.2⟩
      left_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).left_inv packed.1)
      right_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).right_inv packed.1) }
  rotSub.trans (topEarCutEquiv sides hsides)

/-- Every ear star in a convex `sides`-gon (`sides ≥ 4`) has cardinality `T_{sides - 1}`. -/
theorem card_earStar {sides : ℕ} (hsides : 4 ≤ sides) {ear : Chord sides}
    (hEar : ear ∈ allEars sides hsides) :
    (earStar sides ear).card = polyTriangCount (sides - 1) := by
  rcases Finset.mem_image.mp hEar with ⟨apex, _, rfl⟩
  have hCardSub :
      (earStar sides (earChord sides hsides apex)).card =
        Fintype.card { tri : Triangulation sides // earChord sides hsides apex ∈ tri } := by
    unfold earStar
    rw [Fintype.card_subtype]
  rw [hCardSub, Fintype.card_congr (earCutEquiv sides hsides apex),
    card_triangulation_eq (sides - 1) (by omega)]

/-! ### Existence of ears and non-crossing ear cardinality bounds -/

/-- Every triangulation of a `sides`-gon (`sides ≥ 4`) has an ear whose apex lies strictly in
`{1, ..., sides - 2}` (avoiding both endpoints of base edge `(0, sides - 1)`). -/
theorem exists_interior_ear :
    ∀ sides : ℕ, ∀ hsides : 4 ≤ sides,
      ∀ tri : Triangulation sides,
        ∃ apex : Fin sides, 1 ≤ apex.val ∧ apex.val + 1 < sides ∧
          earChord sides hsides apex ∈ tri := by
  intro sides
  induction sides using Nat.strong_induction_on with
  | h sides ih =>
      intro hsides tri
      by_cases hQuad : sides = 4
      · subst hQuad
        have hCard : tri.val.card = 1 := tri.property.1
        obtain ⟨c, hIn⟩ := Finset.card_pos.mp (by omega : 0 < tri.val.card)
        have hLo := c.lo_add_pair_le
        have hWrap := c.hi_add_succ_lt
        have hHiLt := c.hi.isLt
        by_cases hAtOrigin : c.lo.val = 0
        · refine ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
          have hInt := earChord_interior_vals hsides ⟨1, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega)
          dsimp only at hInt
          have hEq : earChord 4 hsides ⟨1, by omega⟩ = c :=
            Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rwa [hEq]
        · refine ⟨⟨2, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
          have hInt := earChord_interior_vals hsides ⟨2, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega)
          dsimp only at hInt
          have hEq : earChord 4 hsides ⟨2, by omega⟩ = c :=
            Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rwa [hEq]
      · obtain ⟨sub, rfl⟩ : ∃ sub, sides = sub + 3 := ⟨sides - 3, by omega⟩
        have hSubGe : 2 ≤ sub := by omega
        set dec := apexDecompEquiv sub tri
        set apex := dec.1
        set leftTri := dec.2.1
        set rightTri := dec.2.2
        have hRec : assembleApexTriang sub apex leftTri rightTri = tri :=
          (apexDecompEquiv sub).left_inv tri
        by_cases hApOrigin : apex.val = 0
        · -- Right subpolygon has `sub + 2 ≥ 4` vertices; apply IH to `rightTri`.
          have hRightGe : 4 ≤ sub + 2 - apex.val := by omega
          obtain ⟨subAp, hSubLo, hSubHi, hSubEar⟩ :=
            ih (sub + 2 - apex.val) (by omega) hRightGe rightTri
          have hSubInt := earChord_interior_vals hRightGe subAp hSubLo hSubHi
          refine ⟨⟨subAp.val + (apex.val + 1), by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
          have hFullInt := earChord_interior_vals hsides
            ⟨subAp.val + (apex.val + 1), by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          dsimp only at hFullInt
          have hLiftEq :
              earChord (sub + 3) hsides ⟨subAp.val + (apex.val + 1), by omega⟩ =
                embedRightChord sub apex (earChord (sub + 2 - apex.val) hRightGe subAp) := by
            apply Chord.ext <;> apply Fin.ext <;> dsimp only [embedRightChord] <;> omega
          rw [hLiftEq, ← hRec, mem_triangulation_iff]
          simp only [assembleApexTriang, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          left; left; right
          exact ⟨earChord (sub + 2 - apex.val) hRightGe subAp, hSubEar, rfl⟩
        · by_cases hApUnit : apex.val = 1
          · -- Separator `(0, 2)` is itself `earChord 1`.
            refine ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
            have hFullInt := earChord_interior_vals hsides
              ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            dsimp only at hFullInt
            rw [← hRec, mem_triangulation_iff]
            simp only [assembleApexTriang, Finset.mem_union]
            left; right
            unfold leftSepSet
            rw [dif_pos (by omega), Finset.mem_singleton]
            apply Chord.ext <;> apply Fin.ext <;> dsimp only <;> omega
          · -- Left subpolygon has `apex.val + 2 ≥ 4` vertices; apply IH to `leftTri`.
            have hLeftGe : 4 ≤ apex.val + 2 := by omega
            have hApLt := apex.isLt
            obtain ⟨subAp, hSubLo, hSubHi, hSubEar⟩ :=
              ih (apex.val + 2) (by omega) hLeftGe leftTri
            have hSubInt := earChord_interior_vals hLeftGe subAp hSubLo hSubHi
            refine ⟨⟨subAp.val, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
            have hFullInt := earChord_interior_vals hsides
              ⟨subAp.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            dsimp only at hFullInt
            have hLiftEq :
                earChord (sub + 3) hsides ⟨subAp.val, by omega⟩ =
                  embedLeftChord sub apex (earChord (apex.val + 2) hLeftGe subAp) := by
              apply Chord.ext <;> apply Fin.ext <;> dsimp only [embedLeftChord] <;> omega
            rw [hLiftEq, ← hRec, mem_triangulation_iff]
            simp only [assembleApexTriang, Finset.mem_union, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            left; left; left
            exact ⟨earChord (apex.val + 2) hLeftGe subAp, hSubEar, rfl⟩

/-- Every triangulation of a convex `sides`-gon (`sides ≥ 4`) contains at least one ear chord. -/
theorem exists_ear_mem {sides : ℕ} (hsides : 4 ≤ sides) (tri : Triangulation sides) :
    ∃ apex : Fin sides, earChord sides hsides apex ∈ tri := by
  obtain ⟨apex, _, _, hMem⟩ := exists_interior_ear sides hsides tri
  exact ⟨apex, hMem⟩

theorem card_ears_pos {sides : ℕ} (hsides : 4 ≤ sides) (tri : Triangulation sides) :
    1 ≤ ((allEars sides hsides).filter (· ∈ tri)).card := by
  obtain ⟨apex, hMem⟩ := exists_ear_mem hsides tri
  exact Finset.card_pos.mpr ⟨earChord sides hsides apex,
    Finset.mem_filter.mpr ⟨earChord_mem_allEars sides hsides apex, hMem⟩⟩

/-- Every triangulation of a convex `sides`-gon (`sides ≥ 5`) contains at least two distinct ear
chords. -/
theorem pair_le_card_ears {sides : ℕ} (hSides : 5 ≤ sides) (tri : Triangulation sides) :
    2 ≤ ((allEars sides (by omega)).filter (· ∈ tri)).card := by
  obtain ⟨apexA, hInA⟩ := exists_ear_mem (by omega : 4 ≤ sides) tri
  set shift := sides - 1 - apexA.val
  have hRotApex : rotateVertex sides shift apexA = topApex sides (by omega) := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
    rw [show apexA.val + (sides - 1 - apexA.val) = sides - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  set rotTri := rotateTriangulation sides shift tri
  have hTopIn : topEar sides (by omega) ∈ rotTri := by
    change earChord sides (by omega) (topApex sides (by omega)) ∈ rotTri
    rw [← hRotApex, ← rotateChord_earChord, mem_rotateTriangulation_iff]
    exact hInA
  set cutTri := topEarCutEquiv sides (by omega) ⟨rotTri, hTopIn⟩
  obtain ⟨subAp, hSubLo, hSubHi, hSubEar⟩ :=
    exists_interior_ear (sides - 1) (by omega) cutTri
  have hSubInt := earChord_interior_vals (by omega : 4 ≤ sides - 1) subAp hSubLo hSubHi
  set liftAp : Fin sides := ⟨subAp.val, by omega⟩
  have hFullInt := earChord_interior_vals (by omega : 4 ≤ sides) liftAp
    (by dsimp only [liftAp]; omega) (by dsimp only [liftAp]; omega)
  dsimp only [liftAp] at hFullInt
  have hLiftEq : earChord sides (by omega) liftAp =
      embedBelowTop sides (by omega) (earChord (sides - 1) (by omega) subAp) := by
    apply Chord.ext <;> apply Fin.ext <;> dsimp only [embedBelowTop, liftAp] <;> omega
  have hLiftInRot : earChord sides (by omega) liftAp ∈ rotTri := by
    rw [hLiftEq, ← mem_topEarCutEquiv_iff (by omega) ⟨rotTri, hTopIn⟩]
    exact hSubEar
  set apexB := (rotateVertex sides shift).symm liftAp
  have hInB : earChord sides (by omega) apexB ∈ tri := by
    rw [← mem_rotateTriangulation_iff sides shift, rotateChord_earChord, Equiv.apply_symm_apply]
    exact hLiftInRot
  have hNeEar : earChord sides (by omega) apexA ≠ earChord sides (by omega) apexB := by
    intro hEq
    have hApEq := earChord_injective hSides hEq
    have hRotEq := congrArg (rotateVertex sides shift) hApEq
    rw [hRotApex, Equiv.apply_symm_apply] at hRotEq
    have hVal := congrArg Fin.val hRotEq
    dsimp [topApex, liftAp] at hVal
    omega
  have hPairSub :
      ({earChord sides (by omega) apexA, earChord sides (by omega) apexB} : Finset (Chord sides)) ⊆
        (allEars sides (by omega)).filter (· ∈ tri) := by
    intro c hMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨earChord_mem_allEars _ _ _, hInA⟩
    · exact Finset.mem_filter.mpr ⟨earChord_mem_allEars _ _ _, hInB⟩
  calc
    2 = ({earChord sides (by omega) apexA,
          earChord sides (by omega) apexB} : Finset (Chord sides)).card :=
        (Finset.card_pair hNeEar).symm
    _ ≤ ((allEars sides (by omega)).filter (· ∈ tri)).card := Finset.card_le_card hPairSub

/-- Any pairwise non-crossing subset of ears in a convex `sides`-gon (`sides ≥ 5`) has size at
most `sides / 2` (expressed without division as `2 * earSet.card ≤ sides`). -/
theorem card_noncrossing_ears_le_half {sides : ℕ} (hSides : 5 ≤ sides)
    {earSet : Finset (Chord sides)} (hSub : earSet ⊆ allEars sides (by omega))
    (hNonCross : ∀ chordA ∈ earSet, ∀ chordB ∈ earSet, ¬ ChordsCross chordA chordB) :
    2 * earSet.card ≤ sides := by
  set apices := Finset.univ.filter (fun apex : Fin sides => earChord sides (by omega) apex ∈ earSet)
  have hCardEq : apices.card = earSet.card := by
    have hImg : apices.image (earChord sides (by omega)) = earSet := by
      ext c
      simp only [apices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨apex, hIn, rfl⟩; exact hIn
      · intro hIn
        rcases Finset.mem_image.mp (hSub hIn) with ⟨apex, _, rfl⟩
        exact ⟨apex, hIn, rfl⟩
    rw [← hImg, Finset.card_image_of_injective _ (earChord_injective hSides)]
  have hDisj : Disjoint apices (apices.image cyclicSucc) := by
    refine Finset.disjoint_left.mpr fun apex hIn hImg => ?_
    rcases Finset.mem_image.mp hImg with ⟨predAp, hPredIn, hEq⟩
    have hCross : ChordsCross (earChord sides (by omega) predAp) (earChord sides (by omega) apex) :=
      (chordsCross_earChord_iff hSides predAp apex).mpr (Or.inl hEq.symm)
    exact hNonCross _ (Finset.mem_filter.mp hPredIn).2 _ (Finset.mem_filter.mp hIn).2 hCross
  have hUnionLe : (apices ∪ apices.image cyclicSucc).card ≤ sides := by
    calc
      (apices ∪ apices.image cyclicSucc).card ≤ (Finset.univ : Finset (Fin sides)).card :=
        Finset.card_le_univ _
      _ = sides := by rw [Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hDisj,
    Finset.card_image_of_injective _ (cyclicSucc_injective sides), hCardEq] at hUnionLe
  omega

/-! ### Exact counts for non-crossing ear sets and cube fibers -/

/-- Exact count of triangulations containing a fixed pairwise non-crossing set of ears:
`|{tri | earSet ⊆ tri}| = polyTriangCount (sides - earSet.card)` for all `sides ≥ 4`. -/
theorem card_triangulations_superset_noncrossing :
    ∀ sides : ℕ, ∀ hsides : 4 ≤ sides,
      ∀ earSet : Finset (Chord sides),
        earSet ⊆ allEars sides hsides →
        (∀ chordA ∈ earSet, ∀ chordB ∈ earSet, ¬ ChordsCross chordA chordB) →
        (Finset.univ.filter (fun tri : Triangulation sides => earSet ⊆ tri.val)).card =
          polyTriangCount (sides - earSet.card) := by
  intro sides
  induction sides using Nat.strong_induction_on with
  | h sides ih =>
      intro hsides earSet hSub hNonCross
      by_cases hEmpty : earSet = ∅
      · subst hEmpty
        simp only [Finset.empty_subset, Finset.filter_true, Finset.card_univ,
          Finset.card_empty, Nat.sub_zero]
        exact card_triangulation_eq sides (by omega)
      · obtain ⟨pivotEar, hPivotIn⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        set rest := earSet.erase pivotEar
        by_cases hQuad : sides = 4
        · subst hQuad
          have hRestEmpty : rest = ∅ := by
            by_contra hNotEmpty
            obtain ⟨otherEar, hOther⟩ := Finset.nonempty_iff_ne_empty.mpr hNotEmpty
            rcases Finset.mem_erase.mp hOther with ⟨hNe, hOtherIn⟩
            -- In a 4-gon, any two distinct ears cross.
            have hA := hSub hPivotIn
            have hB := hSub hOtherIn
            have hNC := hNonCross pivotEar hPivotIn otherEar hOtherIn
            have hPairChoice : ∀ c ∈ allEars 4 (by omega),
                (c.lo.val = 0 ∧ c.hi.val = 2) ∨ (c.lo.val = 1 ∧ c.hi.val = 3) := by
              intro c _
              have hGap := c.lo_add_pair_le
              have hWrap := c.hi_add_succ_lt
              have hHi := c.hi.isLt
              omega
            rcases hPairChoice pivotEar hA with ⟨hPL, hPH⟩ | ⟨hPL, hPH⟩ <;>
              rcases hPairChoice otherEar hB with ⟨hOL, hOH⟩ | ⟨hOL, hOH⟩
            · exact hNe (Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
            · exact hNC (Or.inl (by omega))
            · exact hNC (Or.inr (by omega))
            · exact hNe (Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          have hSingle : earSet = {pivotEar} := by
            have hEraseEmpty : earSet.erase pivotEar = ∅ := hRestEmpty
            rw [← Finset.insert_erase hPivotIn, hEraseEmpty]
            rfl
          rw [hSingle, Finset.card_singleton]
          have hStarEq :
              Finset.univ.filter (fun tri : Triangulation 4 => ({pivotEar} : Finset (Chord 4)) ⊆ tri.val) =
                earStar 4 pivotEar := by
            ext tri; simp [earStar]
          rw [hStarEq]
          exact card_earStar (by omega) (hSub hPivotIn)
        · have hFive : 5 ≤ sides := by omega
          rcases Finset.mem_image.mp (hSub hPivotIn) with ⟨pivotAp, _, rfl⟩
          set shift := sides - 1 - pivotAp.val
          have hRotApex : rotateVertex sides shift pivotAp = topApex sides hsides := by
            apply Fin.ext
            simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
            rw [show pivotAp.val + (sides - 1 - pivotAp.val) = sides - 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
          have hRotPivot :
              rotateChord sides shift (earChord sides hsides pivotAp) = topEar sides hsides := by
            rw [rotateChord_earChord, hRotApex]; rfl
          set rotRest := rest.image (rotateChord sides shift)
          have hRotCard :
              (Finset.univ.filter (fun tri : Triangulation sides => earSet ⊆ tri.val)).card =
              (Finset.univ.filter (fun tri : Triangulation sides =>
                topEar sides hsides ∈ tri ∧ rotRest ⊆ tri.val)).card := by
            refine Finset.card_bij (fun tri _ => rotateTriangulation sides shift tri) ?_ ?_ ?_
            · intro tri hMem
              have hSubTri := (Finset.mem_filter.mp hMem).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · rw [← hRotPivot, mem_rotateTriangulation_iff]
                exact hSubTri hPivotIn
              · intro c hC
                rcases Finset.mem_image.mp hC with ⟨orig, hOrig, rfl⟩
                exact (mem_rotateTriangulation_iff sides shift orig tri).mpr
                  (hSubTri (Finset.mem_of_mem_erase hOrig))
            · intro triA _ triB _ hEq
              exact (rotateTriangulation sides shift).injective hEq
            · intro tri hMem
              rcases (Finset.mem_filter.mp hMem).2 with ⟨hTopIn, hRestIn⟩
              refine ⟨(rotateTriangulation sides shift).symm tri,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                (rotateTriangulation sides shift).apply_symm_apply tri⟩
              intro c hC
              rw [← mem_triangulation_iff]
              by_cases hEq : c = earChord sides hsides pivotAp
              · subst hEq
                rw [← mem_rotateTriangulation_iff sides shift, Equiv.apply_symm_apply, hRotPivot]
                exact hTopIn
              · rw [← mem_rotateTriangulation_iff sides shift, Equiv.apply_symm_apply]
                exact hRestIn (Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hEq, hC⟩, rfl⟩)
          -- Every chord in `rotRest` is an interior ear of `(sides - 1)`-gon embedded via `embedBelowTop`.
          have hRotRestInterior : ∀ c ∈ rotRest,
              ∃ subAp : Fin (sides - 1),
                1 ≤ subAp.val ∧ subAp.val + 1 < sides - 1 ∧
                c = embedBelowTop sides hsides (earChord (sides - 1) (by omega) subAp) := by
            intro c hC
            rcases Finset.mem_image.mp hC with ⟨orig, hOrig, rfl⟩
            rcases Finset.mem_erase.mp hOrig with ⟨hNe, hOrigIn⟩
            have hOrigEar : orig ∈ allEars sides hsides := hSub hOrigIn
            have hRotEar : rotateChord sides shift orig ∈ allEars sides hsides :=
              (rotateChord_mem_allEars_iff sides hsides shift orig).mpr hOrigEar
            rcases Finset.mem_image.mp hRotEar with ⟨rotAp, _, hEqRot⟩
            have hNeTop : rotAp ≠ topApex sides hsides := by
              intro hEqAp
              apply hNe
              apply (rotateChord sides shift).injective
              rw [hRotPivot, ← hEqRot, hEqAp]; rfl
            have hNotCross : ¬ ChordsCross (topEar sides hsides) (earChord sides hsides rotAp) := by
              rw [hEqRot, ← hRotPivot, chordsCross_rotateChord_iff]
              exact hNonCross _ hPivotIn _ hOrigIn
            have hNotAdj : ¬ cyclicAdj sides (topApex sides hsides) rotAp := by
              intro hAdj
              exact hNotCross ((chordsCross_earChord_iff hFive _ _).mpr hAdj)
            have hApLt : rotAp.val < sides - 1 := by
              have hLt := rotAp.isLt
              have hNeVal : rotAp.val ≠ sides - 1 := fun h => hNeTop (Fin.ext h)
              omega
            have hNotOrigin : rotAp.val ≠ 0 := by
              intro hAtOrigin
              apply hNotAdj
              left
              apply Fin.ext
              simp only [cyclicSucc_val, topApex, Nat.sub_add_cancel (by omega : 1 ≤ sides),
                Nat.mod_self, hAtOrigin]
            have hNotPenult : rotAp.val ≠ sides - 2 := by
              intro hP
              apply hNotAdj
              right
              apply Fin.ext
              simp only [cyclicSucc_val, topApex, hP, show sides - 2 + 1 = sides - 1 by omega,
                Nat.mod_eq_of_lt (by omega : sides - 1 < sides)]
            refine ⟨⟨rotAp.val, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
            have hIntFull := earChord_interior_vals hsides rotAp (by omega) (by omega)
            have hIntSub := earChord_interior_vals (by omega : 4 ≤ sides - 1)
              ⟨rotAp.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            dsimp only at hIntSub
            rw [← hEqRot]
            apply Chord.ext <;> apply Fin.ext <;> dsimp only [embedBelowTop] <;> omega
          set subRest : Finset (Chord (sides - 1)) :=
            rotRest.preimage (embedBelowTop sides hsides)
              (embedBelowTop_injective sides hsides).injOn
          have hSubRestImg : subRest.image (embedBelowTop sides hsides) = rotRest := by
            ext c
            simp only [subRest, Finset.mem_image, Finset.mem_preimage]
            constructor
            · rintro ⟨orig, hIn, rfl⟩; exact hIn
            · intro hC
              obtain ⟨subAp, _, _, hEq⟩ := hRotRestInterior c hC
              refine ⟨earChord (sides - 1) (by omega) subAp, ?_, hEq.symm⟩
              rwa [← hEq]
          have hSubRestCard : subRest.card = rest.card := by
            have hA : subRest.card = rotRest.card := by
              rw [← hSubRestImg, Finset.card_image_of_injective _ (embedBelowTop_injective sides hsides)]
            have hB : rotRest.card = rest.card :=
              Finset.card_image_of_injective _ (rotateChord sides shift).injective
            omega
          have hSubRestEars : subRest ⊆ allEars (sides - 1) (by omega) := by
            intro c hC
            have hEmbedIn : embedBelowTop sides hsides c ∈ rotRest := Finset.mem_preimage.mp hC
            obtain ⟨subAp, _, _, hEq⟩ := hRotRestInterior _ hEmbedIn
            have hCEq : c = earChord (sides - 1) (by omega) subAp :=
              embedBelowTop_injective sides hsides hEq
            rw [hCEq]
            exact earChord_mem_allEars _ _ _
          have hSubRestNC : ∀ chordA ∈ subRest, ∀ chordB ∈ subRest, ¬ ChordsCross chordA chordB := by
            intro chordA hA chordB hB
            rw [← chordsCross_embedBelowTop_iff sides hsides]
            have hAIn : embedBelowTop sides hsides chordA ∈ rotRest := Finset.mem_preimage.mp hA
            have hBIn : embedBelowTop sides hsides chordB ∈ rotRest := Finset.mem_preimage.mp hB
            rcases Finset.mem_image.mp hAIn with ⟨origA, hOrigA, hEqA⟩
            rcases Finset.mem_image.mp hBIn with ⟨origB, hOrigB, hEqB⟩
            rw [← hEqA, ← hEqB, chordsCross_rotateChord_iff]
            exact hNonCross origA (Finset.mem_of_mem_erase hOrigA)
              origB (Finset.mem_of_mem_erase hOrigB)
          have hCutCard :
              (Finset.univ.filter (fun tri : Triangulation sides =>
                topEar sides hsides ∈ tri ∧ rotRest ⊆ tri.val)).card =
              (Finset.univ.filter (fun tri : Triangulation (sides - 1) =>
                subRest ⊆ tri.val)).card := by
            refine Finset.card_bij
              (fun tri hMem => topEarCutEquiv sides hsides ⟨tri, (Finset.mem_filter.mp hMem).2.1⟩)
              ?_ ?_ ?_
            · intro tri hMem
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              intro c hC
              rw [← mem_triangulation_iff, mem_topEarCutEquiv_iff]
              exact (Finset.mem_filter.mp hMem).2.2 (Finset.mem_preimage.mp hC)
            · intro triA hA triB hB hEq
              exact congrArg Subtype.val ((topEarCutEquiv sides hsides).injective hEq)
            · intro subTri hMem
              set lifted := (topEarCutEquiv sides hsides).symm subTri
              refine ⟨lifted.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lifted.2, ?_⟩,
                (topEarCutEquiv sides hsides).apply_symm_apply subTri⟩
              intro c hC
              rw [← hSubRestImg] at hC
              rcases Finset.mem_image.mp hC with ⟨orig, hOrig, rfl⟩
              have hInSub : orig ∈ subTri := (Finset.mem_filter.mp hMem).2 hOrig
              rw [← (topEarCutEquiv sides hsides).apply_symm_apply subTri,
                mem_topEarCutEquiv_iff] at hInSub
              exact hInSub
          have hEarCard : earSet.card = rest.card + 1 :=
            (Finset.card_erase_add_one hPivotIn).symm
          rw [hRotCard, hCutCard, ih (sides - 1) (by omega) (by omega) subRest hSubRestEars hSubRestNC,
            hSubRestCard, hEarCard]
          congr 1
          omega

/-- Any pairwise non-crossing subset of ears in a convex `sides`-gon (`sides ≥ 4`) extends to a
full triangulation. -/
theorem ear_extension_exists {sides : ℕ} (hsides : 4 ≤ sides) {earSet : Finset (Chord sides)}
    (hSub : earSet ⊆ allEars sides hsides)
    (hNonCross : ∀ chordA ∈ earSet, ∀ chordB ∈ earSet, ¬ ChordsCross chordA chordB) :
    ∃ tri : Triangulation sides, earSet ⊆ tri.val := by
  have hPos : 0 < (Finset.univ.filter (fun tri : Triangulation sides => earSet ⊆ tri.val)).card := by
    rw [card_triangulations_superset_noncrossing sides hsides earSet hSub hNonCross]
    exact polyTriangCount_pos _
  obtain ⟨tri, hMem⟩ := Finset.card_pos.mp hPos
  exact ⟨tri, (Finset.mem_filter.mp hMem).2⟩

/-- Exact ear-avoidance count for disjoint required and forbidden subsets of a pairwise non-crossing
ear set. -/
theorem card_triangulations_mustHave_mustAvoid {sides : ℕ} (hsides : 4 ≤ sides)
    (mustAvoid : Finset (Chord sides)) :
    ∀ mustHave : Finset (Chord sides),
      Disjoint mustHave mustAvoid →
      mustHave ∪ mustAvoid ⊆ allEars sides hsides →
      (∀ chordA ∈ mustHave ∪ mustAvoid, ∀ chordB ∈ mustHave ∪ mustAvoid, ¬ ChordsCross chordA chordB) →
      mustHave.card + mustAvoid.card + 2 ≤ sides →
      (Finset.univ.filter (fun tri : Triangulation sides =>
        mustHave ⊆ tri.val ∧ Disjoint mustAvoid tri.val)).card =
      earAvoidWeight (sides - mustHave.card - mustAvoid.card - 2) mustAvoid.card := by
  induction mustAvoid using Finset.induction_on with
  | empty =>
      intro mustHave _ hSub hNC _
      simp only [Finset.disjoint_empty_left, and_true, Finset.card_empty, Nat.sub_zero,
        earAvoidWeight_base]
      rw [Finset.union_empty] at hSub hNC
      rw [card_triangulations_superset_noncrossing sides hsides mustHave hSub hNC]
      rfl
  | @insert ear rest hNotMem ih =>
      intro mustHave hDisj hSub hNC hBound
      have hEarNotHave : ear ∉ mustHave :=
        Finset.disjoint_right.mp hDisj (Finset.mem_insert_self ear rest)
      have hDisjRest : Disjoint mustHave rest :=
        hDisj.mono_right (Finset.subset_insert ear rest)
      have hDisjIns : Disjoint (insert ear mustHave) rest :=
        Finset.disjoint_insert_left.mpr ⟨hNotMem, hDisjRest⟩
      have hSubRest : mustHave ∪ rest ⊆ allEars sides hsides :=
        (Finset.union_subset_union_right (Finset.subset_insert ear rest)).trans hSub
      have hUnionEq : insert ear mustHave ∪ rest = mustHave ∪ insert ear rest := by
        ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hNCRest : ∀ chordA ∈ mustHave ∪ rest, ∀ chordB ∈ mustHave ∪ rest,
          ¬ ChordsCross chordA chordB := fun chordA hA chordB hB =>
        hNC chordA (Finset.union_subset_union_right (Finset.subset_insert ear rest) hA)
          chordB (Finset.union_subset_union_right (Finset.subset_insert ear rest) hB)
      have hNCIns : ∀ chordA ∈ insert ear mustHave ∪ rest, ∀ chordB ∈ insert ear mustHave ∪ rest,
          ¬ ChordsCross chordA chordB := by
        rw [hUnionEq]; exact hNC
      have hCardInsAvoid : (insert ear rest).card = rest.card + 1 :=
        Finset.card_insert_of_notMem hNotMem
      have hCardInsHave : (insert ear mustHave).card = mustHave.card + 1 :=
        Finset.card_insert_of_notMem hEarNotHave
      set allRest := Finset.univ.filter (fun tri : Triangulation sides =>
        mustHave ⊆ tri.val ∧ Disjoint rest tri.val)
      set withEar := Finset.univ.filter (fun tri : Triangulation sides =>
        insert ear mustHave ⊆ tri.val ∧ Disjoint rest tri.val)
      set withoutEar := Finset.univ.filter (fun tri : Triangulation sides =>
        mustHave ⊆ tri.val ∧ Disjoint (insert ear rest) tri.val)
      have hPartDisj : Disjoint withoutEar withEar := by
        refine Finset.disjoint_left.mpr fun tri hWo hW => ?_
        have hNo := Finset.disjoint_left.mp (Finset.mem_filter.mp hWo).2.2 (Finset.mem_insert_self ear rest)
        have hYes := (Finset.mem_filter.mp hW).2.1 (Finset.mem_insert_self ear mustHave)
        exact hNo hYes
      have hPartUnion : withoutEar ∪ withEar = allRest := by
        ext tri
        simp only [withoutEar, withEar, allRest, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.insert_subset_iff, Finset.disjoint_insert_left]
        tauto
      have hAddCard : withoutEar.card + withEar.card = allRest.card := by
        rw [← Finset.card_union_of_disjoint hPartDisj, hPartUnion]
      have hAllRestEq := ih mustHave hDisjRest hSubRest hNCRest (by omega)
      have hWithEarEq := ih (insert ear mustHave) hDisjIns (by rwa [hUnionEq]) hNCIns (by omega)
      rw [hCardInsAvoid]
      rw [hCardInsHave] at hWithEarEq
      have hSlackEq :
          sides - mustHave.card - rest.card - 2 =
            (sides - mustHave.card - (rest.card + 1) - 2) + 1 := by omega
      have hSlackEqIns :
          sides - (mustHave.card + 1) - rest.card - 2 =
            sides - mustHave.card - (rest.card + 1) - 2 := by omega
      rw [hSlackEq] at hAllRestEq
      rw [hSlackEqIns] at hWithEarEq
      have hSubEq : withoutEar.card = allRest.card - withEar.card := by omega
      rw [hSubEq, hAllRestEq, hWithEarEq, ← earAvoidWeight_succ]

/-- Exact fiber cardinality `cubeWeight sides baseEars.card sub.card` on a non-crossing ear cube. -/
theorem card_triangulations_inter_eq_noncrossing {sides : ℕ} (hSides : 5 ≤ sides)
    {baseEars sub : Finset (Chord sides)}
    (hBase : baseEars ⊆ allEars sides (by omega))
    (hNonCross : ∀ chordA ∈ baseEars, ∀ chordB ∈ baseEars, ¬ ChordsCross chordA chordB)
    (hSub : sub ⊆ baseEars) :
    (Finset.univ.filter (fun tri : Triangulation sides =>
      baseEars.filter (· ∈ tri) = sub)).card =
    cubeWeight sides baseEars.card sub.card := by
  have hFilterEq :
      Finset.univ.filter (fun tri : Triangulation sides => baseEars.filter (· ∈ tri) = sub) =
      Finset.univ.filter (fun tri : Triangulation sides =>
        sub ⊆ tri.val ∧ Disjoint (baseEars \ sub) tri.val) := by
    ext tri
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left,
      Finset.mem_sdiff, mem_triangulation_iff]
    constructor
    · intro hEq
      refine ⟨fun c hC => ?_, fun c hDiff hIn => ?_⟩
      · have hM : c ∈ baseEars.filter (· ∈ tri.val) := by rwa [hEq]
        exact (Finset.mem_filter.mp hM).2
      · have hM : c ∈ baseEars.filter (· ∈ tri.val) := Finset.mem_filter.mpr ⟨hDiff.1, hIn⟩
        rw [hEq] at hM
        exact hDiff.2 hM
    · rintro ⟨hHave, hAvoid⟩
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hInBase, hInTri⟩
        by_contra hNotSub
        exact hAvoid ⟨hInBase, hNotSub⟩ hInTri
      · intro hInSub
        exact ⟨hSub hInSub, hHave hInSub⟩
  have hHalf := card_noncrossing_ears_le_half hSides hBase hNonCross
  have hUnion : sub ∪ (baseEars \ sub) = baseEars := Finset.union_sdiff_of_subset hSub
  have hSdiffCard : (baseEars \ sub).card = baseEars.card - sub.card :=
    Finset.card_sdiff_of_subset hSub
  have hSubLe : sub.card ≤ baseEars.card := Finset.card_le_card hSub
  rw [hFilterEq,
    card_triangulations_mustHave_mustAvoid (by omega) (baseEars \ sub) sub
      Finset.disjoint_sdiff (by rwa [hUnion]) (by rwa [hUnion]) (by omega)]
  unfold cubeWeight
  rw [hSdiffCard]
  congr 1
  omega

/-- Exact fiber cardinality `withEarWeight sides baseEars.card sub.card` conditioned on containing
an external ear non-crossing with `baseEars`. -/
theorem card_triangulations_withEar_inter_eq {sides : ℕ} (hSides : 5 ≤ sides)
    {baseEars sub : Finset (Chord sides)} {extEar : Chord sides}
    (hBase : baseEars ⊆ allEars sides (by omega))
    (hNonCross : ∀ chordA ∈ baseEars, ∀ chordB ∈ baseEars, ¬ ChordsCross chordA chordB)
    (hExt : extEar ∈ allEars sides (by omega))
    (hExtNot : extEar ∉ baseEars)
    (hExtNC : ∀ ear ∈ baseEars, ¬ ChordsCross extEar ear)
    (hSub : sub ⊆ baseEars) :
    (Finset.univ.filter (fun tri : Triangulation sides =>
      extEar ∈ tri ∧ baseEars.filter (· ∈ tri) = sub)).card =
    withEarWeight sides baseEars.card sub.card := by
  have hFilterEq :
      Finset.univ.filter (fun tri : Triangulation sides =>
        extEar ∈ tri ∧ baseEars.filter (· ∈ tri) = sub) =
      Finset.univ.filter (fun tri : Triangulation sides =>
        insert extEar sub ⊆ tri.val ∧ Disjoint (baseEars \ sub) tri.val) := by
    ext tri
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff,
      Finset.disjoint_left, Finset.mem_sdiff, mem_triangulation_iff]
    constructor
    · rintro ⟨hExtIn, hEq⟩
      refine ⟨⟨hExtIn, fun c hC => ?_⟩, fun c hDiff hIn => ?_⟩
      · have hM : c ∈ baseEars.filter (· ∈ tri.val) := by rwa [hEq]
        exact (Finset.mem_filter.mp hM).2
      · have hM : c ∈ baseEars.filter (· ∈ tri.val) := Finset.mem_filter.mpr ⟨hDiff.1, hIn⟩
        rw [hEq] at hM
        exact hDiff.2 hM
    · rintro ⟨⟨hExtIn, hHave⟩, hAvoid⟩
      refine ⟨hExtIn, ?_⟩
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hInBase, hInTri⟩
        by_contra hNotSub
        exact hAvoid ⟨hInBase, hNotSub⟩ hInTri
      · intro hInSub
        exact ⟨hSub hInSub, hHave hInSub⟩
  have hExtNotSub : extEar ∉ sub := fun h => hExtNot (hSub h)
  have hExtNotDiff : extEar ∉ baseEars \ sub := fun h => hExtNot (Finset.mem_sdiff.mp h).1
  have hUnion : insert extEar sub ∪ (baseEars \ sub) = insert extEar baseEars := by
    rw [Finset.insert_union, Finset.union_sdiff_of_subset hSub]
  have hInsEars : insert extEar baseEars ⊆ allEars sides (by omega) :=
    Finset.insert_subset hExt hBase
  have hInsNC : ∀ chordA ∈ insert extEar baseEars, ∀ chordB ∈ insert extEar baseEars,
      ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB
    rcases Finset.mem_insert.mp hA with rfl | hAMem <;>
      rcases Finset.mem_insert.mp hB with rfl | hBMem
    · exact chordsCross_irrefl _
    · exact hExtNC chordB hBMem
    · exact fun h => hExtNC chordA hAMem (chordsCross_symm h)
    · exact hNonCross chordA hAMem chordB hBMem
  have hHalf := card_noncrossing_ears_le_half hSides hInsEars hInsNC
  rw [Finset.card_insert_of_notMem hExtNot] at hHalf
  have hDisj : Disjoint (insert extEar sub) (baseEars \ sub) :=
    Finset.disjoint_insert_left.mpr ⟨hExtNotDiff, Finset.disjoint_sdiff⟩
  have hSdiffCard : (baseEars \ sub).card = baseEars.card - sub.card :=
    Finset.card_sdiff_of_subset hSub
  have hInsSubCard : (insert extEar sub).card = sub.card + 1 :=
    Finset.card_insert_of_notMem hExtNotSub
  have hSubLe : sub.card ≤ baseEars.card := Finset.card_le_card hSub
  rw [hFilterEq,
    card_triangulations_mustHave_mustAvoid (by omega) (baseEars \ sub) (insert extEar sub)
      hDisj (by rwa [hUnion]) (by rwa [hUnion]) (by omega)]
  unfold withEarWeight cubeWeight
  rw [hSdiffCard, hInsSubCard]
  congr 1
  omega

/-- Exact fiber cardinality `avoidEarWeight sides baseEars.card sub.card` conditioned on avoiding
an external ear non-crossing with `baseEars`. -/
theorem card_triangulations_avoidEar_inter_eq {sides : ℕ} (hSides : 5 ≤ sides)
    {baseEars sub : Finset (Chord sides)} {extEar : Chord sides}
    (hBase : baseEars ⊆ allEars sides (by omega))
    (hNonCross : ∀ chordA ∈ baseEars, ∀ chordB ∈ baseEars, ¬ ChordsCross chordA chordB)
    (hExt : extEar ∈ allEars sides (by omega))
    (hExtNot : extEar ∉ baseEars)
    (hExtNC : ∀ ear ∈ baseEars, ¬ ChordsCross extEar ear)
    (hSub : sub ⊆ baseEars) :
    (Finset.univ.filter (fun tri : Triangulation sides =>
      extEar ∉ tri ∧ baseEars.filter (· ∈ tri) = sub)).card =
    avoidEarWeight sides baseEars.card sub.card := by
  set allFib := Finset.univ.filter (fun tri : Triangulation sides =>
    baseEars.filter (· ∈ tri) = sub)
  set withFib := Finset.univ.filter (fun tri : Triangulation sides =>
    extEar ∈ tri ∧ baseEars.filter (· ∈ tri) = sub)
  set avoidFib := Finset.univ.filter (fun tri : Triangulation sides =>
    extEar ∉ tri ∧ baseEars.filter (· ∈ tri) = sub)
  have hDisj : Disjoint avoidFib withFib := by
    refine Finset.disjoint_left.mpr fun tri hA hW =>
      (Finset.mem_filter.mp hA).2.1 (Finset.mem_filter.mp hW).2.1
  have hUnion : avoidFib ∪ withFib = allFib := by
    ext tri
    simp only [avoidFib, withFib, allFib, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hSum : avoidFib.card + withFib.card = allFib.card := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion]
  have hAllEq : allFib.card = cubeWeight sides baseEars.card sub.card :=
    card_triangulations_inter_eq_noncrossing hSides hBase hNonCross hSub
  have hWithEq : withFib.card = withEarWeight sides baseEars.card sub.card :=
    card_triangulations_withEar_inter_eq hSides hBase hNonCross hExt hExtNot hExtNC hSub
  unfold avoidEarWeight
  change avoidFib.card = cubeWeight sides baseEars.card sub.card - withEarWeight sides baseEars.card sub.card
  omega

/-! ### Adjacent ear-swap bijection (`earSwapEquiv`) -/

/-- Canonical adjacent ear-swap at `(sides - 2, sides - 1)`: cuts off `sides - 1`, rotates the
`(sides - 1)`-gon by `+1`, re-inserts `sides - 1`, and rotates the `sides`-gon back by `-1`.
This sends vertex `sides - 2 ↦ sides - 1`, inserts the ear at `sides - 2`, and fixes every vertex
`< sides - 2`. -/
def topEarSwapEquiv (sides : ℕ) (hSides : 5 ≤ sides) :
    { tri : Triangulation sides // topEar sides (by omega) ∈ tri } ≃
      { tri : Triangulation sides // earChord sides (by omega) ⟨sides - 2, by omega⟩ ∈ tri } :=
  have hShiftEar :
      rotateChord sides (sides - 1) (topEar sides (by omega)) =
        earChord sides (by omega) ⟨sides - 2, by omega⟩ := by
    change rotateChord sides (sides - 1) (earChord sides (by omega) (topApex sides (by omega))) = _
    rw [rotateChord_earChord]
    congr 1
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex]
    rw [show sides - 1 + (sides - 1) = sides + (sides - 2) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  let rotBack :
      { tri : Triangulation sides // topEar sides (by omega) ∈ tri } ≃
        { tri : Triangulation sides // earChord sides (by omega) ⟨sides - 2, by omega⟩ ∈ tri } :=
    { toFun := fun packed =>
        ⟨rotateTriangulation sides (sides - 1) packed.1, by
          rw [← hShiftEar, mem_rotateTriangulation_iff]; exact packed.2⟩
      invFun := fun packed =>
        ⟨(rotateTriangulation sides (sides - 1)).symm packed.1, by
          rw [← mem_rotateTriangulation_iff sides (sides - 1), Equiv.apply_symm_apply, hShiftEar]
          exact packed.2⟩
      left_inv := fun packed => Subtype.ext ((rotateTriangulation sides (sides - 1)).left_inv packed.1)
      right_inv := fun packed => Subtype.ext ((rotateTriangulation sides (sides - 1)).right_inv packed.1) }
  ((topEarCutEquiv sides (by omega)).trans (rotateTriangulation (sides - 1) 1)).trans
    ((topEarCutEquiv sides (by omega)).symm.trans rotBack)

theorem mem_topEarSwapEquiv_of_hi_lt {sides : ℕ} (hSides : 5 ≤ sides)
    (packed : { tri : Triangulation sides // topEar sides (by omega) ∈ tri })
    (chord : Chord sides) (hHiLt : chord.hi.val < sides - 2) :
    chord ∈ (topEarSwapEquiv sides hSides packed).1 ↔ chord ∈ packed.1 := by
  have hLoLt : chord.lo.val < chord.hi.val := chord_lo_lt_hi chord
  let subChord : Chord (sides - 1) :=
    { lo := ⟨chord.lo.val, by omega⟩
      hi := ⟨chord.hi.val, by omega⟩
      lo_add_pair_le := chord.lo_add_pair_le
      hi_add_succ_lt := by dsimp only; omega }
  have hEmbedSub : embedBelowTop sides (by omega) subChord = chord := by
    apply Chord.ext <;> apply Fin.ext <;> rfl
  let rotSub : Chord (sides - 1) := rotateChord (sides - 1) 1 subChord
  have hRotSubVals : rotSub.lo.val = chord.lo.val + 1 ∧ rotSub.hi.val = chord.hi.val + 1 := by
    have hV := shiftChord_succ_vals subChord
    rcases hV with ⟨_, hL, hH⟩ | ⟨hTop, _, _⟩
    · exact ⟨hL, hH⟩
    · dsimp [subChord] at hTop; omega
  have hBackEq :
      rotateChord sides (sides - 1) (embedBelowTop sides (by omega) rotSub) = chord := by
    apply chord_eq_of_endpoints_eq
    rw [rotateChord_apply, shiftChord_endpoints]
    have hLoBack : rotateVertex sides (sides - 1) (embedBelowTop sides (by omega) rotSub).lo = chord.lo := by
      apply Fin.ext
      simp only [rotateVertex_apply, cyclicShift_val, embedBelowTop, hRotSubVals.1]
      rw [show chord.lo.val + 1 + (sides - 1) = sides + chord.lo.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hHiBack : rotateVertex sides (sides - 1) (embedBelowTop sides (by omega) rotSub).hi = chord.hi := by
      apply Fin.ext
      simp only [rotateVertex_apply, cyclicShift_val, embedBelowTop, hRotSubVals.2]
      rw [show chord.hi.val + 1 + (sides - 1) = sides + chord.hi.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hLoBack, hHiBack]
  -- Trace membership through the 4 equivalences composing `topEarSwapEquiv`.
  change chord ∈ rotateTriangulation sides (sides - 1)
    ((topEarCutEquiv sides (by omega)).symm
      (rotateTriangulation (sides - 1) 1 (topEarCutEquiv sides (by omega) packed))).1 ↔
    chord ∈ packed.1
  calc
    chord ∈ rotateTriangulation sides (sides - 1)
        ((topEarCutEquiv sides (by omega)).symm
          (rotateTriangulation (sides - 1) 1 (topEarCutEquiv sides (by omega) packed))).1
        ↔ rotateChord sides (sides - 1) (embedBelowTop sides (by omega) rotSub) ∈
            rotateTriangulation sides (sides - 1)
              ((topEarCutEquiv sides (by omega)).symm
                (rotateTriangulation (sides - 1) 1 (topEarCutEquiv sides (by omega) packed))).1 := by
          rw [hBackEq]
    _ ↔ embedBelowTop sides (by omega) rotSub ∈
          ((topEarCutEquiv sides (by omega)).symm
            (rotateTriangulation (sides - 1) 1 (topEarCutEquiv sides (by omega) packed))).1 :=
          mem_rotateTriangulation_iff sides (sides - 1) _ _
    _ ↔ rotSub ∈ rotateTriangulation (sides - 1) 1 (topEarCutEquiv sides (by omega) packed) := by
          rw [← mem_topEarCutEquiv_iff (by omega), Equiv.apply_symm_apply]
    _ ↔ subChord ∈ topEarCutEquiv sides (by omega) packed :=
          mem_rotateTriangulation_iff (sides - 1) 1 subChord _
    _ ↔ embedBelowTop sides (by omega) subChord ∈ packed.1 :=
          mem_topEarCutEquiv_iff (by omega) packed subChord
    _ ↔ chord ∈ packed.1 := by rw [hEmbedSub]

/-- Adjacent ear-swap bijection exchanging triangulations containing `earChord (cyclicSucc apex)`
with triangulations containing `earChord apex` (`sides ≥ 5`). -/
def earSwapEquiv (sides : ℕ) (hSides : 5 ≤ sides) (apex : Fin sides) :
    { tri : Triangulation sides // earChord sides (by omega) (cyclicSucc apex) ∈ tri } ≃
      { tri : Triangulation sides // earChord sides (by omega) apex ∈ tri } :=
  let shift := sides - 1 - (cyclicSucc apex).val
  have hRotSucc : rotateVertex sides shift (cyclicSucc apex) = topApex sides (by omega) := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
    rw [show (cyclicSucc apex).val + (sides - 1 - (cyclicSucc apex).val) = sides - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hRotApex : rotateVertex sides shift apex = ⟨sides - 2, by omega⟩ := by
    have hPred := congrArg cyclicPred hRotSucc
    rw [rotateVertex_apply, ← cyclicShift_cyclicPred, cyclicPred_cyclicSucc] at hPred
    rw [rotateVertex_apply, hPred]
    apply Fin.ext
    simp only [cyclicPred_val, topApex]
    rw [show sides - 1 + (sides - 1) = sides + (sides - 2) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hRotRightEar :
      rotateChord sides shift (earChord sides (by omega) (cyclicSucc apex)) =
        topEar sides (by omega) := by
    rw [rotateChord_earChord, hRotSucc]; rfl
  have hRotLeftEar :
      rotateChord sides shift (earChord sides (by omega) apex) =
        earChord sides (by omega) ⟨sides - 2, by omega⟩ := by
    rw [rotateChord_earChord, hRotApex]
  let conjIn :
      { tri : Triangulation sides // earChord sides (by omega) (cyclicSucc apex) ∈ tri } ≃
        { tri : Triangulation sides // topEar sides (by omega) ∈ tri } :=
    { toFun := fun packed =>
        ⟨rotateTriangulation sides shift packed.1, by
          rw [← hRotRightEar, mem_rotateTriangulation_iff]; exact packed.2⟩
      invFun := fun packed =>
        ⟨(rotateTriangulation sides shift).symm packed.1, by
          rw [← mem_rotateTriangulation_iff sides shift, Equiv.apply_symm_apply, hRotRightEar]
          exact packed.2⟩
      left_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).left_inv packed.1)
      right_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).right_inv packed.1) }
  let conjOut :
      { tri : Triangulation sides // earChord sides (by omega) ⟨sides - 2, by omega⟩ ∈ tri } ≃
        { tri : Triangulation sides // earChord sides (by omega) apex ∈ tri } :=
    { toFun := fun packed =>
        ⟨(rotateTriangulation sides shift).symm packed.1, by
          rw [← mem_rotateTriangulation_iff sides shift, Equiv.apply_symm_apply, hRotLeftEar]
          exact packed.2⟩
      invFun := fun packed =>
        ⟨rotateTriangulation sides shift packed.1, by
          rw [← hRotLeftEar, mem_rotateTriangulation_iff]; exact packed.2⟩
      left_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).right_inv packed.1)
      right_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).left_inv packed.1) }
  (conjIn.trans (topEarSwapEquiv sides hSides)).trans conjOut

/-- `earSwapEquiv` preserves membership of every chord whose endpoints avoid `{apex, cyclicSucc apex}`. -/
theorem mem_earSwapEquiv_chord_iff {sides : ℕ} (hSides : 5 ≤ sides) (apex : Fin sides)
    (packed : { tri : Triangulation sides // earChord sides (by omega) (cyclicSucc apex) ∈ tri })
    (chord : Chord sides)
    (hLoNeA : chord.lo ≠ apex) (hLoNeB : chord.lo ≠ cyclicSucc apex)
    (hHiNeA : chord.hi ≠ apex) (hHiNeB : chord.hi ≠ cyclicSucc apex) :
    chord ∈ (earSwapEquiv sides hSides apex packed).1 ↔ chord ∈ packed.1 := by
  set shift := sides - 1 - (cyclicSucc apex).val
  have hRotSucc : rotateVertex sides shift (cyclicSucc apex) = topApex sides (by omega) := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
    rw [show (cyclicSucc apex).val + (sides - 1 - (cyclicSucc apex).val) = sides - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hRotApex : rotateVertex sides shift apex = ⟨sides - 2, by omega⟩ := by
    have hPred := congrArg cyclicPred hRotSucc
    rw [rotateVertex_apply, ← cyclicShift_cyclicPred, cyclicPred_cyclicSucc] at hPred
    rw [rotateVertex_apply, hPred]
    apply Fin.ext
    simp only [cyclicPred_val, topApex]
    rw [show sides - 1 + (sides - 1) = sides + (sides - 2) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  set rotC := rotateChord sides shift chord
  have hRotCHiLt : rotC.hi.val < sides - 2 := by
    have hEnd := shiftChord_endpoints shift chord
    have hHiMem : rotC.hi ∈ ({rotateVertex sides shift chord.lo,
        rotateVertex sides shift chord.hi} : Finset (Fin sides)) := by
      rw [← hEnd]; simp [rotC]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hHiMem
    have hNeA : rotC.hi ≠ ⟨sides - 2, by omega⟩ := by
      rw [← hRotApex]
      rcases hHiMem with hE | hE
      · rw [hE]; exact fun h => hLoNeA ((rotateVertex sides shift).injective h)
      · rw [hE]; exact fun h => hHiNeA ((rotateVertex sides shift).injective h)
    have hNeB : rotC.hi ≠ topApex sides (by omega) := by
      rw [← hRotSucc]
      rcases hHiMem with hE | hE
      · rw [hE]; exact fun h => hLoNeB ((rotateVertex sides shift).injective h)
      · rw [hE]; exact fun h => hHiNeB ((rotateVertex sides shift).injective h)
    have hLt := rotC.hi.isLt
    have hNeValA : rotC.hi.val ≠ sides - 2 := fun h => hNeA (Fin.ext h)
    have hNeValB : rotC.hi.val ≠ sides - 1 := fun h => hNeB (Fin.ext h)
    omega
  rw [← mem_rotateTriangulation_iff sides shift chord (earSwapEquiv sides hSides apex packed).1,
    ← mem_rotateTriangulation_iff sides shift chord packed.1]
  have hUnfold :
      rotateTriangulation sides shift (earSwapEquiv sides hSides apex packed).1 =
        (topEarSwapEquiv sides hSides
          ⟨rotateTriangulation sides shift packed.1, by
            have hRotRightEar :
                rotateChord sides shift (earChord sides (by omega) (cyclicSucc apex)) =
                  topEar sides (by omega) := by
              rw [rotateChord_earChord, hRotSucc]; rfl
            rw [← hRotRightEar, mem_rotateTriangulation_iff]; exact packed.2⟩).1 := by
    exact (rotateTriangulation sides shift).apply_symm_apply _
  rw [hUnfold]
  exact mem_topEarSwapEquiv_of_hi_lt hSides _ rotC hRotCHiLt

/-- `earSwapEquiv` preserves membership of every ear `earChord otherApex` whose apex lies outside
the 4-vertex neighborhood `{cyclicPred apex, apex, cyclicSucc apex, cyclicSucc (cyclicSucc apex)}`. -/
theorem mem_earSwapEquiv_iff {sides : ℕ} (hSides : 5 ≤ sides) (apex otherApex : Fin sides)
    (packed : { tri : Triangulation sides // earChord sides (by omega) (cyclicSucc apex) ∈ tri })
    (hNePred : otherApex ≠ cyclicPred apex)
    (hNeApex : otherApex ≠ apex)
    (hNeSucc : otherApex ≠ cyclicSucc apex)
    (hNeSuccSucc : otherApex ≠ cyclicSucc (cyclicSucc apex)) :
    earChord sides (by omega) otherApex ∈ (earSwapEquiv sides hSides apex packed).1 ↔
      earChord sides (by omega) otherApex ∈ packed.1 := by
  have hEnd := earChord_endpoints sides (by omega) otherApex
  have hAvoid : ∀ v : Fin sides, v ∈ ({(earChord sides (by omega) otherApex).lo,
      (earChord sides (by omega) otherApex).hi} : Finset (Fin sides)) →
      v ≠ apex ∧ v ≠ cyclicSucc apex := by
    intro v hMem
    rw [hEnd] at hMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with rfl | rfl
    · refine ⟨fun h => hNeSucc (by rw [← h, cyclicSucc_cyclicPred]),
        fun h => hNeSuccSucc (by rw [← h, cyclicSucc_cyclicPred])⟩
    · refine ⟨fun h => hNePred (by rw [← h, cyclicPred_cyclicSucc]),
        fun h => hNeApex (cyclicSucc_injective sides h)⟩
  have hLo := hAvoid _ (Finset.mem_insert_self _ _)
  have hHi := hAvoid _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact mem_earSwapEquiv_chord_iff hSides apex packed (earChord sides (by omega) otherApex)
    hLo.1 hLo.2 hHi.1 hHi.2

/-! ### Exact counts of triangulations with `half` ears in a `(2 * half)`-gon -/

/-- Exact count of triangulations of an even convex `(2 * half)`-gon (`half ≥ 3`) containing at
least `half` ear chords: there are exactly `2 * polyTriangCount half` such triangulations (all
even-indexed ears or all odd-indexed ears). -/
theorem card_triangulations_half_ears {half : ℕ} (hHalf : 3 ≤ half) :
    (Finset.univ.filter (fun tri : Triangulation (2 * half) =>
      half ≤ ((allEars (2 * half) (by omega)).filter (· ∈ tri)).card)).card =
    2 * polyTriangCount half := by
  have hSides : 5 ≤ 2 * half := by omega
  set evenApices : Finset (Fin (2 * half)) := Finset.univ.filter (fun v => Even v.val)
  set oddApices : Finset (Fin (2 * half)) := Finset.univ.filter (fun v => ¬ Even v.val)
  set evenEars : Finset (Chord (2 * half)) := evenApices.image (earChord (2 * half) (by omega))
  set oddEars : Finset (Chord (2 * half)) := oddApices.image (earChord (2 * half) (by omega))
  have hEvenSucc : ∀ v : Fin (2 * half), Even (cyclicSucc v).val ↔ ¬ Even v.val := by
    intro v
    have hV := v.isLt
    simp only [cyclicSucc_val]
    by_cases hWrap : v.val + 1 < 2 * half
    · rw [Nat.mod_eq_of_lt hWrap, Nat.even_add_one]
    · have hTop : v.val + 1 = 2 * half := by omega
      rw [hTop, Nat.mod_self]
      have hOdd : ¬ Even v.val := by
        rintro ⟨k, hk⟩; omega
      simp [hOdd]
  have hEvenCard : evenApices.card = half := by
    have hBi : evenApices.card = (Finset.range half).card := by
      refine Finset.card_bij (fun v _ => v.val / 2) ?_ ?_ ?_
      · intro v hV; exact Finset.mem_range.mpr (by have := v.isLt; omega)
      · intro vA hA vB hB hEq
        rcases (Finset.mem_filter.mp hA).2 with ⟨kA, hkA⟩
        rcases (Finset.mem_filter.mp hB).2 with ⟨kB, hkB⟩
        exact Fin.ext (by omega)
      · intro idx hIdx
        have hLt := Finset.mem_range.mp hIdx
        refine ⟨⟨2 * idx, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨idx, by dsimp only; omega⟩⟩, by dsimp only; omega⟩
    rw [hBi, Finset.card_range]
  have hOddCard : oddApices.card = half := by
    have hDisj : Disjoint evenApices oddApices := by
      refine Finset.disjoint_left.mpr fun v hE hO =>
        (Finset.mem_filter.mp hO).2 (Finset.mem_filter.mp hE).2
    have hUnion : evenApices ∪ oddApices = Finset.univ := by
      ext v; simp only [evenApices, oddApices, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    have hSum : evenApices.card + oddApices.card = 2 * half := by
      rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_univ, Fintype.card_fin]
    omega
  have hEvenEarsCard : evenEars.card = half := by
    rw [Finset.card_image_of_injective _ (earChord_injective hSides), hEvenCard]
  have hOddEarsCard : oddEars.card = half := by
    rw [Finset.card_image_of_injective _ (earChord_injective hSides), hOddCard]
  have hEvenSub : evenEars ⊆ allEars (2 * half) (by omega) := by
    intro c hC; rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩; exact earChord_mem_allEars _ _ _
  have hOddSub : oddEars ⊆ allEars (2 * half) (by omega) := by
    intro c hC; rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩; exact earChord_mem_allEars _ _ _
  have hEvenNC : ∀ chordA ∈ evenEars, ∀ chordB ∈ evenEars, ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB hCross
    rcases Finset.mem_image.mp hA with ⟨vA, hVA, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨vB, hVB, rfl⟩
    have hAdj := (chordsCross_earChord_iff hSides vA vB).mp hCross
    have hEA := (Finset.mem_filter.mp hVA).2
    have hEB := (Finset.mem_filter.mp hVB).2
    rcases hAdj with rfl | rfl
    · exact (hEvenSucc vA).mp hEB hEA
    · exact (hEvenSucc vB).mp hEA hEB
  have hOddNC : ∀ chordA ∈ oddEars, ∀ chordB ∈ oddEars, ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB hCross
    rcases Finset.mem_image.mp hA with ⟨vA, hVA, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨vB, hVB, rfl⟩
    have hAdj := (chordsCross_earChord_iff hSides vA vB).mp hCross
    have hOA := (Finset.mem_filter.mp hVA).2
    have hOB := (Finset.mem_filter.mp hVB).2
    rcases hAdj with rfl | rfl
    · exact hOA ((hEvenSucc vA).not.mp hOB |> not_not.mp)
    · exact hOB ((hEvenSucc vB).not.mp hOA |> not_not.mp)
  set target := Finset.univ.filter (fun tri : Triangulation (2 * half) =>
    half ≤ ((allEars (2 * half) (by omega)).filter (· ∈ tri)).card)
  set evenTri := Finset.univ.filter (fun tri : Triangulation (2 * half) => evenEars ⊆ tri.val)
  set oddTri := Finset.univ.filter (fun tri : Triangulation (2 * half) => oddEars ⊆ tri.val)
  have hDisjTri : Disjoint evenTri oddTri := by
    refine Finset.disjoint_left.mpr fun tri hE hO => ?_
    have hInOrigin : earChord (2 * half) (by omega) ⟨0, by omega⟩ ∈ tri.val :=
      (Finset.mem_filter.mp hE).2 (Finset.mem_image.mpr
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩, rfl⟩)
    have hInUnit : earChord (2 * half) (by omega) ⟨1, by omega⟩ ∈ tri.val :=
      (Finset.mem_filter.mp hO).2 (Finset.mem_image.mpr
        ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rintro ⟨k, hk⟩; dsimp only at hk; omega⟩, rfl⟩)
    apply tri.property.2 _ hInOrigin _ hInUnit
    rw [chordsCross_earChord_iff hSides]
    left
    apply Fin.ext
    simp [cyclicSucc_val, Nat.mod_eq_of_lt (by omega : 1 < 2 * half)]
  have hUnionEq : target = evenTri ∪ oddTri := by
    ext tri
    simp only [target, evenTri, oddTri, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hGe
      set earSet := (allEars (2 * half) (by omega)).filter (· ∈ tri)
      have hSubAll : earSet ⊆ allEars (2 * half) (by omega) := Finset.filter_subset _ _
      have hEarNC : ∀ chordA ∈ earSet, ∀ chordB ∈ earSet, ¬ ChordsCross chordA chordB :=
        fun chordA hA chordB hB =>
          tri.property.2 chordA (Finset.mem_filter.mp hA).2 chordB (Finset.mem_filter.mp hB).2
      have hLe := card_noncrossing_ears_le_half hSides hSubAll hEarNC
      have hExact : earSet.card = half := by omega
      set apices := Finset.univ.filter (fun v : Fin (2 * half) => earChord (2 * half) (by omega) v ∈ earSet)
      have hApCard : apices.card = half := by
        have hImg : apices.image (earChord (2 * half) (by omega)) = earSet := by
          ext c
          simp only [apices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, hIn, rfl⟩; exact hIn
          · intro hIn
            rcases Finset.mem_image.mp (hSubAll hIn) with ⟨v, _, rfl⟩
            exact ⟨v, hIn, rfl⟩
        rw [← hImg, Finset.card_image_of_injective _ (earChord_injective hSides)] at hExact
        exact hExact
      have hDisjAp : Disjoint apices (apices.image cyclicSucc) := by
        refine Finset.disjoint_left.mpr fun v hIn hImg => ?_
        rcases Finset.mem_image.mp hImg with ⟨predAp, hPredIn, hEq⟩
        exact hEarNC _ (Finset.mem_filter.mp hPredIn).2 _ (Finset.mem_filter.mp hIn).2
          ((chordsCross_earChord_iff hSides predAp v).mpr (Or.inl hEq.symm))
      have hCover : apices ∪ apices.image cyclicSucc = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hDisjAp,
          Finset.card_image_of_injective _ (cyclicSucc_injective (2 * half)), hApCard,
          Fintype.card_fin]
        omega
      have hFlip : ∀ v : Fin (2 * half), cyclicSucc v ∈ apices ↔ v ∉ apices := by
        intro v
        constructor
        · intro hSucc hV
          exact Finset.disjoint_left.mp hDisjAp hSucc (Finset.mem_image.mpr ⟨v, hV, rfl⟩)
        · intro hNotV
          have hInCov : cyclicSucc v ∈ apices ∪ apices.image cyclicSucc := by
            rw [hCover]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hInCov with hIn | hImg
          · exact hIn
          · rcases Finset.mem_image.mp hImg with ⟨u, hU, hEq⟩
            exact absurd (cyclicSucc_injective (2 * half) hEq ▸ hU) hNotV
      have hParity : ∀ k : ℕ, ∀ hLt : k < 2 * half,
          (⟨k, hLt⟩ : Fin (2 * half)) ∈ apices ↔
            (Even k ↔ (⟨0, by omega⟩ : Fin (2 * half)) ∈ apices) := by
        intro k
        induction k with
        | zero =>
            intro _; simp
        | succ k ih =>
            intro hLt
            have hSuccEq : cyclicSucc (⟨k, by omega⟩ : Fin (2 * half)) = ⟨k + 1, hLt⟩ := by
              apply Fin.ext
              simp only [cyclicSucc_val, Nat.mod_eq_of_lt hLt]
            rw [← hSuccEq, hFlip, ih (by omega), Nat.even_add_one]
            tauto
      by_cases hOrigin : (⟨0, by omega⟩ : Fin (2 * half)) ∈ apices
      · left
        intro c hC
        rcases Finset.mem_image.mp hC with ⟨v, hV, rfl⟩
        have hEvenV := (Finset.mem_filter.mp hV).2
        have hInAp : v ∈ apices := by
          have hP := hParity v.val v.isLt
          exact hP.mpr (by simp [hEvenV, hOrigin])
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hInAp).2).2
      · right
        intro c hC
        rcases Finset.mem_image.mp hC with ⟨v, hV, rfl⟩
        have hOddV := (Finset.mem_filter.mp hV).2
        have hInAp : v ∈ apices := by
          have hP := hParity v.val v.isLt
          exact hP.mpr (by simp [hOddV, hOrigin])
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hInAp).2).2
    · rintro (hSubE | hSubO)
      · have hInc : evenEars ⊆ (allEars (2 * half) (by omega)).filter (· ∈ tri) := fun c hC =>
          Finset.mem_filter.mpr ⟨hEvenSub hC, hSubE hC⟩
        simpa [hEvenEarsCard] using Finset.card_le_card hInc
      · have hInc : oddEars ⊆ (allEars (2 * half) (by omega)).filter (· ∈ tri) := fun c hC =>
          Finset.mem_filter.mpr ⟨hOddSub hC, hSubO hC⟩
        simpa [hOddEarsCard] using Finset.card_le_card hInc
  rw [hUnionEq, Finset.card_union_of_disjoint hDisjTri]
  rw [card_triangulations_superset_noncrossing (2 * half) (by omega) evenEars hEvenSub hEvenNC,
    card_triangulations_superset_noncrossing (2 * half) (by omega) oddEars hOddSub hOddNC,
    hEvenEarsCard, hOddEarsCard, show 2 * half - half = half by omega]
  omega

/-- Exact count of hexagon triangulations with at least 3 ears: `2`. -/
theorem card_triangulations_hexagon_triple_ears :
    (Finset.univ.filter (fun tri : Triangulation 6 =>
      3 ≤ ((allEars 6 (by omega)).filter (· ∈ tri)).card)).card = 2 := by
  have h := card_triangulations_half_ears (half := 3) le_rfl
  simpa [polyTriangCount, catalan_one] using h

/-- Exact count of octagon triangulations with at least 4 ears: `4`. -/
theorem card_triangulations_octagon_quad_ears :
    (Finset.univ.filter (fun tri : Triangulation 8 =>
      4 ≤ ((allEars 8 (by omega)).filter (· ∈ tri)).card)).card = 4 := by
  have h := card_triangulations_half_ears (half := 4) (by omega)
  have hCat : catalan 2 = 2 := by
    rw [catalan_succ, Fin.sum_univ_two]
    simp [catalan_zero, catalan_one]
  simpa [polyTriangCount, hCat] using h

end EarIntersectingTriangulations
