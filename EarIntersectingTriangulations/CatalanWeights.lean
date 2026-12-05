module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Catalan Triangulation Counts and Ear-Avoidance Weights

This module defines the convex-polygon triangulation counts `polyTriangCount`, the iterated
forward-difference weights `earAvoidWeight` counting triangulations that avoid fixed non-crossing
ears, and the induced level weights `cubeWeight`, `withEarWeight`, and `avoidEarWeight` on a
non-crossing ear cube.

## Main results

* `earAvoidWeight_int_eq_alternating_sum`: signed inclusion-exclusion formula for `earAvoidWeight`.
* `earAvoidWeight_recurrence`: exact three-term discrete recurrence for `earAvoidWeight`.
* `earAvoidWeight_pos`, `earAvoidWeight_slack_succ_ge`, `earAvoidWeight_slack_succ_le`:
  positivity and exact ratio envelopes proved by simultaneous induction on the avoidance count.
* `seven_mul_earAvoidWeight_le_three_mul`: discrete ratio bound `7 * w(s, a) ≤ 3 * w(s, a + 1)`
  for `s ≥ 1` and `s + a ≥ 7`.
* `avoidEarWeight_eq_withEarWeight_pred`: exact level shift identity `w_A(r) = w_H(r - 1)`.
* Binomial sum identities for `cubeWeight`, `withEarWeight`, and `avoidEarWeight`.
* Asymptotic Catalan inequalities for all `sides ≥ 15` (and `3 * T_{n-2} ≤ T_{n-1}` for `n ≥ 8`).
-/

set_option autoImplicit false

@[expose] public section

namespace EarIntersectingTriangulations

open Finset

/-- Number of triangulations of a convex `sides`-gon: `T_sides = C_{sides - 2}`. -/
def polyTriangCount (sides : ℕ) : ℕ :=
  catalan (sides - 2)

/-- Number of triangulations of a polygon with slack parameter `slack` avoiding `avoid` fixed
non-crossing ears, defined via iterated forward differences of Catalan numbers. -/
def earAvoidWeight (slack : ℕ) : ℕ → ℕ
  | 0 => catalan slack
  | avoid + 1 => earAvoidWeight (slack + 1) avoid - earAvoidWeight slack avoid

/-- Integer-valued iterated forward differences of Catalan numbers, avoiding `ℕ` truncation during
algebraic derivations. -/
def earAvoidWeightInt (slack : ℕ) : ℕ → ℤ
  | 0 => (catalan slack : ℤ)
  | avoid + 1 => earAvoidWeightInt (slack + 1) avoid - earAvoidWeightInt slack avoid

@[simp]
theorem earAvoidWeight_base (slack : ℕ) : earAvoidWeight slack 0 = catalan slack := rfl

theorem earAvoidWeight_succ (slack avoid : ℕ) :
    earAvoidWeight slack (avoid + 1) =
      earAvoidWeight (slack + 1) avoid - earAvoidWeight slack avoid := rfl

@[simp]
theorem earAvoidWeightInt_base (slack : ℕ) :
    earAvoidWeightInt slack 0 = (catalan slack : ℤ) := rfl

theorem earAvoidWeightInt_succ (slack avoid : ℕ) :
    earAvoidWeightInt slack (avoid + 1) =
      earAvoidWeightInt (slack + 1) avoid - earAvoidWeightInt slack avoid := rfl

/-- Standard Catalan two-term recurrence: `(idx + 2) * C_{idx + 1} = (4 * idx + 2) * C_idx`. -/
theorem catalan_recurrence (idx : ℕ) :
    (idx + 2) * catalan (idx + 1) = (4 * idx + 2) * catalan idx := by
  have hScaled :
      (idx + 1) * ((idx + 2) * catalan (idx + 1)) =
        (idx + 1) * ((4 * idx + 2) * catalan idx) := by
    calc
      (idx + 1) * ((idx + 2) * catalan (idx + 1))
          = (idx + 1) * Nat.centralBinom (idx + 1) := by
              rw [succ_mul_catalan_eq_centralBinom (idx + 1)]
      _ = 2 * (2 * idx + 1) * Nat.centralBinom idx := Nat.succ_mul_centralBinom_succ idx
      _ = 2 * (2 * idx + 1) * ((idx + 1) * catalan idx) := by
              rw [succ_mul_catalan_eq_centralBinom idx]
      _ = (idx + 1) * ((4 * idx + 2) * catalan idx) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos idx) hScaled

theorem catalan_pos (idx : ℕ) : 0 < catalan idx := by
  have hCentral : 0 < Nat.centralBinom idx := Nat.centralBinom_pos idx
  have hEq := succ_mul_catalan_eq_centralBinom idx
  by_contra hNotPos
  have hEmpty : catalan idx = 0 := Nat.eq_zero_of_not_pos hNotPos
  rw [hEmpty, mul_zero] at hEq
  omega

/-- Signed inclusion-exclusion identity for `earAvoidWeightInt`. -/
theorem earAvoidWeightInt_eq_alternating_sum (slack avoid : ℕ) :
    earAvoidWeightInt slack avoid =
      ∑ idx ∈ Finset.range (avoid + 1),
        (-1 : ℤ) ^ idx * (Nat.choose avoid idx : ℤ) *
          (catalan (slack + avoid - idx) : ℤ) := by
  induction avoid generalizing slack with
  | zero =>
      simp
  | succ avoid ih =>
      rw [earAvoidWeightInt_succ, ih (slack + 1), ih slack]
      rw [Finset.sum_range_succ' (fun idx =>
        (-1 : ℤ) ^ idx * (Nat.choose (avoid + 1) idx : ℤ) *
          (catalan (slack + (avoid + 1) - idx) : ℤ))]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
      have hShift :
          ∑ idx ∈ Finset.range (avoid + 1),
            (-1 : ℤ) ^ (idx + 1) * (Nat.choose (avoid + 1) (idx + 1) : ℤ) *
              (catalan (slack + (avoid + 1) - (idx + 1)) : ℤ) =
          ∑ idx ∈ Finset.range (avoid + 1),
            (-1 : ℤ) ^ (idx + 1) * (Nat.choose avoid idx : ℤ) *
              (catalan (slack + avoid - idx) : ℤ) +
          ∑ idx ∈ Finset.range (avoid + 1),
            (-1 : ℤ) ^ (idx + 1) * (Nat.choose avoid (idx + 1) : ℤ) *
              (catalan (slack + avoid - idx) : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hSub : slack + (avoid + 1) - (idx + 1) = slack + avoid - idx := by omega
        rw [hSub, Nat.choose_succ_succ]
        push_cast
        ring
      rw [hShift]
      have hTail :
          (catalan (slack + (avoid + 1)) : ℤ) +
            ∑ idx ∈ Finset.range (avoid + 1),
              (-1 : ℤ) ^ (idx + 1) * (Nat.choose avoid (idx + 1) : ℤ) *
                (catalan (slack + avoid - idx) : ℤ) =
          ∑ idx ∈ Finset.range (avoid + 1),
            (-1 : ℤ) ^ idx * (Nat.choose avoid idx : ℤ) *
              (catalan (slack + 1 + avoid - idx) : ℤ) := by
        rw [Finset.sum_range_succ (fun idx =>
          (-1 : ℤ) ^ (idx + 1) * (Nat.choose avoid (idx + 1) : ℤ) *
            (catalan (slack + avoid - idx) : ℤ))]
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self avoid), Nat.cast_zero, mul_zero, zero_mul,
          add_zero]
        rw [Finset.sum_range_succ' (fun idx =>
          (-1 : ℤ) ^ idx * (Nat.choose avoid idx : ℤ) *
            (catalan (slack + 1 + avoid - idx) : ℤ))]
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
        rw [show slack + (avoid + 1) = slack + 1 + avoid by omega, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hSub : slack + 1 + avoid - (idx + 1) = slack + avoid - idx := by omega
        rw [hSub]
      have hNeg :
          ∑ idx ∈ Finset.range (avoid + 1),
            (-1 : ℤ) ^ (idx + 1) * (Nat.choose avoid idx : ℤ) *
              (catalan (slack + avoid - idx) : ℤ) =
          -(∑ idx ∈ Finset.range (avoid + 1),
            (-1 : ℤ) ^ idx * (Nat.choose avoid idx : ℤ) *
              (catalan (slack + avoid - idx) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [pow_succ]
        ring
      linarith

/-- Exact three-term discrete recurrence for `earAvoidWeightInt` (successor form). -/
theorem earAvoidWeightInt_recurrence_succ (slack avoid : ℕ) :
    ((slack + avoid + 3 : ℕ) : ℤ) * earAvoidWeightInt (slack + 1) (avoid + 1) =
      ((4 * slack + 2 : ℕ) : ℤ) * earAvoidWeightInt slack (avoid + 1) +
        ((3 * (avoid + 1) : ℕ) : ℤ) * earAvoidWeightInt (slack + 1) avoid := by
  induction avoid generalizing slack with
  | zero =>
      have hBase :
          ((slack + 2 : ℕ) : ℤ) * (catalan (slack + 1) : ℤ) =
            ((4 * slack + 2 : ℕ) : ℤ) * (catalan slack : ℤ) := by
        exact_mod_cast catalan_recurrence slack
      have hSucc :
          ((slack + 3 : ℕ) : ℤ) * (catalan (slack + 2) : ℤ) =
            ((4 * (slack + 1) + 2 : ℕ) : ℤ) * (catalan (slack + 1) : ℤ) := by
        exact_mod_cast catalan_recurrence (slack + 1)
      simp only [earAvoidWeightInt_succ, earAvoidWeightInt_base]
      push_cast at hBase hSucc ⊢
      linarith
  | succ avoid ih =>
      have hLo := ih slack
      have hHi := ih (slack + 1)
      have hDefA := earAvoidWeightInt_succ slack (avoid + 1)
      have hDefB := earAvoidWeightInt_succ (slack + 1) (avoid + 1)
      have hDefC := earAvoidWeightInt_succ (slack + 1) avoid
      push_cast at hLo hHi ⊢
      nlinarith

/-- Simultaneous positivity and ratio envelope for `earAvoidWeightInt` whenever `slack ≥ 1`. -/
theorem earAvoidWeightInt_envelope (avoid : ℕ) :
    ∀ slack : ℕ, 1 ≤ slack →
      0 < earAvoidWeightInt slack avoid ∧
      ((4 * slack + 4 * avoid + 2 : ℕ) : ℤ) * earAvoidWeightInt slack avoid ≤
        ((slack + avoid + 2 : ℕ) : ℤ) * earAvoidWeightInt (slack + 1) avoid ∧
      earAvoidWeightInt (slack + 1) avoid ≤ 4 * earAvoidWeightInt slack avoid := by
  induction avoid with
  | zero =>
      intro slack hSlack
      have hRec :
          ((slack + 2 : ℕ) : ℤ) * (catalan (slack + 1) : ℤ) =
            ((4 * slack + 2 : ℕ) : ℤ) * (catalan slack : ℤ) := by
        exact_mod_cast catalan_recurrence slack
      have hPos : (0 : ℤ) < (catalan slack : ℤ) := by exact_mod_cast catalan_pos slack
      simp only [earAvoidWeightInt_base, Nat.mul_zero, Nat.add_zero]
      refine ⟨hPos, ?_, ?_⟩
      · linarith
      · push_cast at hRec ⊢
        nlinarith
  | succ avoid ih =>
      intro slack hSlack
      obtain ⟨hPosLo, hGeLo, hLeLo⟩ := ih slack hSlack
      have hDiffDef := earAvoidWeightInt_succ slack avoid
      have hRec := earAvoidWeightInt_recurrence_succ slack avoid
      have hRatioLo :
          ((3 * (slack + avoid) : ℕ) : ℤ) * earAvoidWeightInt slack avoid ≤
            ((slack + avoid + 2 : ℕ) : ℤ) * earAvoidWeightInt slack (avoid + 1) := by
        push_cast at hGeLo ⊢
        nlinarith
      have hPos : 0 < earAvoidWeightInt slack (avoid + 1) := by
        have hProdPos :
            0 < ((slack + avoid + 2 : ℕ) : ℤ) * earAvoidWeightInt slack (avoid + 1) := by
          push_cast at hRatioLo ⊢
          nlinarith
        have hDenPos : (0 : ℤ) < ((slack + avoid + 2 : ℕ) : ℤ) := by positivity
        nlinarith
      have hGe :
          ((4 * slack + 4 * (avoid + 1) + 2 : ℕ) : ℤ) * earAvoidWeightInt slack (avoid + 1) ≤
            ((slack + (avoid + 1) + 2 : ℕ) : ℤ) * earAvoidWeightInt (slack + 1) (avoid + 1) := by
        push_cast at hRec hLeLo ⊢
        nlinarith
      have hLe :
          earAvoidWeightInt (slack + 1) (avoid + 1) ≤ 4 * earAvoidWeightInt slack (avoid + 1) := by
        have hMul :
            ((slack + avoid + 3 : ℕ) : ℤ) * earAvoidWeightInt (slack + 1) (avoid + 1) ≤
              ((slack + avoid + 3 : ℕ) : ℤ) * (4 * earAvoidWeightInt slack (avoid + 1)) := by
          have hPoly :
              ((3 * (avoid + 1) : ℕ) : ℤ) * ((slack + avoid + 2 : ℕ) : ℤ) ≤
                ((avoid + 7 : ℕ) : ℤ) * ((3 * (slack + avoid) : ℕ) : ℤ) := by
            push_cast
            nlinarith
          have hGap :
              ((3 * (avoid + 1) : ℕ) : ℤ) * earAvoidWeightInt slack avoid ≤
                ((avoid + 7 : ℕ) : ℤ) * earAvoidWeightInt slack (avoid + 1) := by
            have hScaled :
                ((slack + avoid + 2 : ℕ) : ℤ) *
                    (((3 * (avoid + 1) : ℕ) : ℤ) * earAvoidWeightInt slack avoid) ≤
                  ((slack + avoid + 2 : ℕ) : ℤ) *
                    (((avoid + 7 : ℕ) : ℤ) * earAvoidWeightInt slack (avoid + 1)) := by
              nlinarith
            have hDenPos : (0 : ℤ) < ((slack + avoid + 2 : ℕ) : ℤ) := by positivity
            nlinarith
          push_cast at hRec hGap ⊢
          nlinarith
        have hDenPos : (0 : ℤ) < ((slack + avoid + 3 : ℕ) : ℤ) := by positivity
        nlinarith
      exact ⟨hPos, hGe, hLe⟩

/-- Non-negativity and monotonicity in `slack` of `earAvoidWeightInt`, including `slack = 0`. -/
theorem earAvoidWeightInt_nonneg_and_le_succ (slack avoid : ℕ) :
    0 ≤ earAvoidWeightInt slack avoid ∧
      earAvoidWeightInt slack avoid ≤ earAvoidWeightInt (slack + 1) avoid := by
  cases slack with
  | zero =>
      cases avoid with
      | zero =>
          simp [catalan_zero, catalan_one]
      | succ avoid =>
          have hRec := earAvoidWeightInt_recurrence_succ 0 avoid
          obtain ⟨hPos, hGe, hLe⟩ := earAvoidWeightInt_envelope avoid 1 le_rfl
          have hDiffDef := earAvoidWeightInt_succ 1 avoid
          push_cast at hRec hGe hLe ⊢
          constructor <;> nlinarith
  | succ slack =>
      obtain ⟨hPos, hGe, _⟩ := earAvoidWeightInt_envelope avoid (slack + 1) (Nat.succ_pos slack)
      constructor
      · exact hPos.le
      · push_cast at hGe ⊢
        nlinarith

/-- The `ℕ`-valued `earAvoidWeight` casts faithfully to `earAvoidWeightInt` for all `slack, avoid`. -/
theorem earAvoidWeight_cast_int (slack avoid : ℕ) :
    (earAvoidWeight slack avoid : ℤ) = earAvoidWeightInt slack avoid := by
  induction avoid generalizing slack with
  | zero => rfl
  | succ avoid ih =>
      have hLeInt := (earAvoidWeightInt_nonneg_and_le_succ slack avoid).2
      have hLeNat : earAvoidWeight slack avoid ≤ earAvoidWeight (slack + 1) avoid := by
        have hCast : (earAvoidWeight slack avoid : ℤ) ≤ (earAvoidWeight (slack + 1) avoid : ℤ) := by
          rw [ih slack, ih (slack + 1)]
          exact hLeInt
        exact_mod_cast hCast
      rw [earAvoidWeight_succ, earAvoidWeightInt_succ, Int.ofNat_sub hLeNat, ih (slack + 1),
        ih slack]

theorem earAvoidWeight_le_succ_slack (slack avoid : ℕ) :
    earAvoidWeight slack avoid ≤ earAvoidWeight (slack + 1) avoid := by
  have hInt := (earAvoidWeightInt_nonneg_and_le_succ slack avoid).2
  rw [← earAvoidWeight_cast_int slack avoid, ← earAvoidWeight_cast_int (slack + 1) avoid] at hInt
  exact_mod_cast hInt

theorem earAvoidWeight_succ_add_self (slack avoid : ℕ) :
    earAvoidWeight slack (avoid + 1) + earAvoidWeight slack avoid =
      earAvoidWeight (slack + 1) avoid :=
  Nat.sub_add_cancel (earAvoidWeight_le_succ_slack slack avoid)

/-- Signed inclusion-exclusion identity for `earAvoidWeight` over `ℤ`. -/
theorem earAvoidWeight_eq_alternating_sum (slack avoid : ℕ) :
    (earAvoidWeight slack avoid : ℤ) =
      ∑ idx ∈ Finset.range (avoid + 1),
        (-1 : ℤ) ^ idx * (Nat.choose avoid idx : ℤ) *
          (catalan (slack + avoid - idx) : ℤ) := by
  rw [earAvoidWeight_cast_int, earAvoidWeightInt_eq_alternating_sum]

/-- Exact three-term discrete recurrence for `earAvoidWeight` in `ℕ`. -/
theorem earAvoidWeight_recurrence {slack avoid : ℕ} (hAvoid : 1 ≤ avoid) :
    (slack + avoid + 2) * earAvoidWeight (slack + 1) avoid =
      (4 * slack + 2) * earAvoidWeight slack avoid +
        3 * avoid * earAvoidWeight (slack + 1) (avoid - 1) := by
  obtain ⟨pred, rfl⟩ := Nat.exists_eq_add_of_le' hAvoid
  have hInt := earAvoidWeightInt_recurrence_succ slack pred
  rw [← earAvoidWeight_cast_int, ← earAvoidWeight_cast_int, ← earAvoidWeight_cast_int] at hInt
  have hNat :
      (slack + pred + 3) * earAvoidWeight (slack + 1) (pred + 1) =
        (4 * slack + 2) * earAvoidWeight slack (pred + 1) +
          3 * (pred + 1) * earAvoidWeight (slack + 1) pred := by
    exact_mod_cast hInt
  simpa [Nat.add_assoc, Nat.add_sub_cancel] using hNat

theorem earAvoidWeight_pos {slack : ℕ} (hSlack : 1 ≤ slack) (avoid : ℕ) :
    0 < earAvoidWeight slack avoid := by
  have hInt := (earAvoidWeightInt_envelope avoid slack hSlack).1
  rw [← earAvoidWeight_cast_int] at hInt
  exact_mod_cast hInt

theorem earAvoidWeight_slack_succ_ge {slack : ℕ} (hSlack : 1 ≤ slack) (avoid : ℕ) :
    (4 * slack + 4 * avoid + 2) * earAvoidWeight slack avoid ≤
      (slack + avoid + 2) * earAvoidWeight (slack + 1) avoid := by
  have hInt := (earAvoidWeightInt_envelope avoid slack hSlack).2.1
  rw [← earAvoidWeight_cast_int, ← earAvoidWeight_cast_int] at hInt
  exact_mod_cast hInt

theorem earAvoidWeight_slack_succ_le {slack : ℕ} (hSlack : 1 ≤ slack) (avoid : ℕ) :
    earAvoidWeight (slack + 1) avoid ≤ 4 * earAvoidWeight slack avoid := by
  have hInt := (earAvoidWeightInt_envelope avoid slack hSlack).2.2
  rw [← earAvoidWeight_cast_int, ← earAvoidWeight_cast_int] at hInt
  exact_mod_cast hInt

theorem earAvoidWeight_avoid_succ_ge {slack : ℕ} (hSlack : 1 ≤ slack) (avoid : ℕ) :
    3 * (slack + avoid) * earAvoidWeight slack avoid ≤
      (slack + avoid + 2) * earAvoidWeight slack (avoid + 1) := by
  have hGe := earAvoidWeight_slack_succ_ge hSlack avoid
  have hAdd := earAvoidWeight_succ_add_self slack avoid
  have hExpand :
      (slack + avoid + 2) * earAvoidWeight (slack + 1) avoid =
        (slack + avoid + 2) * earAvoidWeight slack (avoid + 1) +
          (slack + avoid + 2) * earAvoidWeight slack avoid := by
    rw [← hAdd, Nat.mul_add]
  nlinarith

theorem earAvoidWeight_le_avoid_succ {slack : ℕ} (hSlack : 1 ≤ slack) (avoid : ℕ) :
    earAvoidWeight slack avoid ≤ earAvoidWeight slack (avoid + 1) := by
  have hGe := earAvoidWeight_avoid_succ_ge hSlack avoid
  have hMul :
      (slack + avoid + 2) * earAvoidWeight slack avoid ≤
        (slack + avoid + 2) * earAvoidWeight slack (avoid + 1) := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hMul (by omega)

theorem earAvoidWeight_lt_avoid_succ {slack avoid : ℕ} (hSlack : 1 ≤ slack)
    (hSum : 2 ≤ slack + avoid) :
    earAvoidWeight slack avoid < earAvoidWeight slack (avoid + 1) := by
  have hGe := earAvoidWeight_avoid_succ_ge hSlack avoid
  have hPos := earAvoidWeight_pos hSlack avoid
  have hMul :
      (slack + avoid + 2) * earAvoidWeight slack avoid <
        (slack + avoid + 2) * earAvoidWeight slack (avoid + 1) := by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left hMul

theorem earAvoidWeight_mono_avoid {slack : ℕ} (hSlack : 1 ≤ slack) {lo hi : ℕ} (hLe : lo ≤ hi) :
    earAvoidWeight slack lo ≤ earAvoidWeight slack hi := by
  induction hLe with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (earAvoidWeight_le_avoid_succ hSlack _)

theorem earAvoidWeight_strict_mono_avoid {slack lo hi : ℕ} (hSlack : 1 ≤ slack) (hLt : lo < hi)
    (hSum : 2 ≤ slack + lo) :
    earAvoidWeight slack lo < earAvoidWeight slack hi := by
  have hSuccLt : earAvoidWeight slack lo < earAvoidWeight slack (lo + 1) :=
    earAvoidWeight_lt_avoid_succ hSlack hSum
  exact lt_of_lt_of_le hSuccLt (earAvoidWeight_mono_avoid hSlack hLt)

/-- Discrete weight-ratio bound: `7 * w(slack, avoid) ≤ 3 * w(slack, avoid + 1)` whenever
`slack ≥ 1` and `slack + avoid ≥ 7`. -/
theorem seven_mul_earAvoidWeight_le_three_mul {slack avoid : ℕ} (hSlack : 1 ≤ slack)
    (hSum : 7 ≤ slack + avoid) :
    7 * earAvoidWeight slack avoid ≤ 3 * earAvoidWeight slack (avoid + 1) := by
  have hGe := earAvoidWeight_avoid_succ_ge hSlack avoid
  have hScaled :
      (slack + avoid + 2) * (7 * earAvoidWeight slack avoid) ≤
        (slack + avoid + 2) * (3 * earAvoidWeight slack (avoid + 1)) := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hScaled (by omega)

/-- Binomial inversion identity for `earAvoidWeight`. -/
theorem sum_choose_mul_earAvoidWeight (slack dim : ℕ) :
    ∑ level ∈ Finset.range (dim + 1),
      Nat.choose dim level * earAvoidWeight slack (dim - level) =
    catalan (slack + dim) := by
  induction dim generalizing slack with
  | zero =>
      simp
  | succ dim ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
      have hSplit :
          ∑ level ∈ Finset.range (dim + 1),
            Nat.choose (dim + 1) (level + 1) * earAvoidWeight slack (dim + 1 - (level + 1)) =
          ∑ level ∈ Finset.range (dim + 1),
            Nat.choose dim level * earAvoidWeight slack (dim - level) +
          ∑ level ∈ Finset.range (dim + 1),
            Nat.choose dim (level + 1) * earAvoidWeight slack (dim - level) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun level _ => ?_
        rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.add_mul]
      rw [hSplit]
      have hShift :
          ∑ level ∈ Finset.range (dim + 1),
            Nat.choose dim (level + 1) * earAvoidWeight slack (dim - level) +
            earAvoidWeight slack (dim + 1) =
          ∑ level ∈ Finset.range (dim + 1),
            Nat.choose dim level * earAvoidWeight slack (dim + 1 - level) := by
        rw [Finset.sum_range_succ (fun level =>
          Nat.choose dim (level + 1) * earAvoidWeight slack (dim - level))]
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self dim), zero_mul, add_zero]
        rw [Finset.sum_range_succ' (fun level =>
          Nat.choose dim level * earAvoidWeight slack (dim + 1 - level))]
        simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
      have hCombine :
          ∑ level ∈ Finset.range (dim + 1),
            Nat.choose dim level * earAvoidWeight slack (dim + 1 - level) +
          ∑ level ∈ Finset.range (dim + 1),
            Nat.choose dim level * earAvoidWeight slack (dim - level) =
          ∑ level ∈ Finset.range (dim + 1),
            Nat.choose dim level * earAvoidWeight (slack + 1) (dim - level) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun level hMem => ?_
        have hLe : level ≤ dim := Nat.lt_succ_iff.mp (Finset.mem_range.mp hMem)
        have hSub : dim + 1 - level = (dim - level) + 1 := by omega
        rw [hSub, ← Nat.mul_add, earAvoidWeight_succ_add_self]
      calc
        ∑ level ∈ Finset.range (dim + 1),
            Nat.choose dim level * earAvoidWeight slack (dim - level) +
          ∑ level ∈ Finset.range (dim + 1),
            Nat.choose dim (level + 1) * earAvoidWeight slack (dim - level) +
          earAvoidWeight slack (dim + 1)
            = ∑ level ∈ Finset.range (dim + 1),
                Nat.choose dim level * earAvoidWeight slack (dim + 1 - level) +
              ∑ level ∈ Finset.range (dim + 1),
                Nat.choose dim level * earAvoidWeight slack (dim - level) := by
                linarith
        _ = ∑ level ∈ Finset.range (dim + 1),
              Nat.choose dim level * earAvoidWeight (slack + 1) (dim - level) := hCombine
        _ = catalan (slack + 1 + dim) := ih (slack + 1)
        _ = catalan (slack + (dim + 1)) := by rw [show slack + 1 + dim = slack + (dim + 1) by omega]

/-! ### Level weights on a non-crossing ear cube -/

/-- Fiber weight of an ear subset of size `level` in a `dim`-dimensional non-crossing ear cube
inside a convex `sides`-gon. -/
def cubeWeight (sides dim level : ℕ) : ℕ :=
  earAvoidWeight (sides - dim - 2) (dim - level)

/-- Fiber weight of an ear subset of size `level` conditioned on containing an external ear
non-crossing with the cube. -/
def withEarWeight (sides dim level : ℕ) : ℕ :=
  cubeWeight (sides - 1) dim level

/-- Fiber weight of an ear subset of size `level` conditioned on avoiding an external ear
non-crossing with the cube. -/
def avoidEarWeight (sides dim level : ℕ) : ℕ :=
  cubeWeight sides dim level - cubeWeight (sides - 1) dim level

theorem withEarWeight_eq_earAvoidWeight (sides dim level : ℕ) :
    withEarWeight sides dim level = earAvoidWeight (sides - 1 - dim - 2) (dim - level) := rfl

theorem withEarWeight_le_cubeWeight {sides dim level : ℕ} (hSides : dim + 3 ≤ sides) :
    withEarWeight sides dim level ≤ cubeWeight sides dim level := by
  unfold withEarWeight cubeWeight
  have hSlack : sides - dim - 2 = (sides - 1 - dim - 2) + 1 := by omega
  rw [hSlack]
  exact earAvoidWeight_le_succ_slack (sides - 1 - dim - 2) (dim - level)

/-- Exact shift identity: `avoidEarWeight sides dim level = withEarWeight sides dim (level - 1)`. -/
theorem avoidEarWeight_eq_withEarWeight_pred {sides dim level : ℕ} (hPos : 1 ≤ level)
    (hLe : level ≤ dim) (hSides : dim + 3 ≤ sides) :
    avoidEarWeight sides dim level = withEarWeight sides dim (level - 1) := by
  unfold avoidEarWeight withEarWeight cubeWeight
  have hSlack : sides - dim - 2 = (sides - 1 - dim - 2) + 1 := by omega
  have hAvoid : dim - (level - 1) = (dim - level) + 1 := by omega
  rw [hSlack, hAvoid, earAvoidWeight_succ]

theorem withEarWeight_pos {sides dim level : ℕ} (hSides : dim + 4 ≤ sides) :
    0 < withEarWeight sides dim level := by
  unfold withEarWeight cubeWeight
  exact earAvoidWeight_pos (by omega) (dim - level)

theorem withEarWeight_antitone {sides dim lo hi : ℕ} (hLe : lo ≤ hi) (hSides : dim + 4 ≤ sides) :
    withEarWeight sides dim hi ≤ withEarWeight sides dim lo := by
  unfold withEarWeight cubeWeight
  exact earAvoidWeight_mono_avoid (by omega) (by omega)

theorem withEarWeight_strict_antitone {sides dim lo hi : ℕ} (hLt : lo < hi) (hHi : hi ≤ dim)
    (hSides : dim + 4 ≤ sides) (hLoSlack : lo + 6 ≤ sides) :
    withEarWeight sides dim hi < withEarWeight sides dim lo := by
  have hTailLe : withEarWeight sides dim hi ≤ withEarWeight sides dim (lo + 1) :=
    withEarWeight_antitone hLt hSides
  have hSuccLt : withEarWeight sides dim (lo + 1) < withEarWeight sides dim lo := by
    unfold withEarWeight cubeWeight
    have hAvoid : dim - lo = (dim - (lo + 1)) + 1 := by omega
    rw [hAvoid]
    exact earAvoidWeight_lt_avoid_succ (by omega) (by omega)
  exact lt_of_le_of_lt hTailLe hSuccLt

theorem avoidEarWeight_antitone {sides dim lo hi : ℕ} (hLoPos : 1 ≤ lo) (hLe : lo ≤ hi)
    (hHi : hi ≤ dim) (hSides : dim + 4 ≤ sides) :
    avoidEarWeight sides dim hi ≤ avoidEarWeight sides dim lo := by
  rw [avoidEarWeight_eq_withEarWeight_pred (by omega) hHi (by omega),
    avoidEarWeight_eq_withEarWeight_pred hLoPos (by omega) (by omega)]
  exact withEarWeight_antitone (by omega) hSides

theorem seven_mul_withEarWeight_succ_le_three_mul {sides dim level : ℕ} (hSides : dim + 4 ≤ sides)
    (hLevel : level + 1 ≤ dim) (hTight : level + 11 ≤ sides) :
    7 * withEarWeight sides dim (level + 1) ≤ 3 * withEarWeight sides dim level := by
  unfold withEarWeight cubeWeight
  have hAvoid : dim - level = (dim - (level + 1)) + 1 := by omega
  rw [hAvoid]
  exact seven_mul_earAvoidWeight_le_three_mul (by omega) (by omega)

/-! ### Binomial sum identities for cube and ear weights -/

theorem sum_choose_mul_cubeWeight {sides dim : ℕ} (hSides : dim + 2 ≤ sides) :
    ∑ level ∈ Finset.range (dim + 1), Nat.choose dim level * cubeWeight sides dim level =
      polyTriangCount sides := by
  unfold cubeWeight polyTriangCount
  rw [sum_choose_mul_earAvoidWeight]
  congr 1
  omega

theorem sum_choose_mul_withEarWeight {sides dim : ℕ} (hSides : dim + 3 ≤ sides) :
    ∑ level ∈ Finset.range (dim + 1), Nat.choose dim level * withEarWeight sides dim level =
      polyTriangCount (sides - 1) := by
  simpa [withEarWeight] using sum_choose_mul_cubeWeight (sides := sides - 1) (dim := dim) (by omega)

theorem sum_Icc_choose_mul_cubeWeight {sides dim : ℕ} (hDim : 1 ≤ dim) (hSides : dim + 2 ≤ sides) :
    ∑ level ∈ Finset.Icc 1 dim,
      Nat.choose (dim - 1) (level - 1) * cubeWeight sides dim level =
    polyTriangCount (sides - 1) := by
  have hReindex :
      ∑ level ∈ Finset.Icc 1 dim,
        Nat.choose (dim - 1) (level - 1) * cubeWeight sides dim level =
      ∑ idx ∈ Finset.range dim,
        Nat.choose (dim - 1) idx * earAvoidWeight (sides - dim - 2) ((dim - 1) - idx) := by
    refine Finset.sum_nbij (fun level => level - 1) ?_ ?_ ?_ ?_
    · intro level hMem
      rw [Finset.mem_Icc] at hMem
      rw [Finset.mem_range]
      omega
    · intro left hLeft right hRight hEq
      have hLeftMem := Finset.mem_Icc.mp (Finset.mem_coe.mp hLeft)
      have hRightMem := Finset.mem_Icc.mp (Finset.mem_coe.mp hRight)
      dsimp only at hEq
      omega
    · intro idx hIdx
      have hIdxMem := Finset.mem_range.mp (Finset.mem_coe.mp hIdx)
      refine ⟨idx + 1, ?_, by dsimp only; omega⟩
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · intro level hMem
      rw [Finset.mem_Icc] at hMem
      unfold cubeWeight
      congr 2
      omega
  rw [hReindex]
  have hRange : dim = (dim - 1) + 1 := by omega
  calc
    ∑ idx ∈ Finset.range dim,
        Nat.choose (dim - 1) idx * earAvoidWeight (sides - dim - 2) ((dim - 1) - idx)
        = ∑ idx ∈ Finset.range ((dim - 1) + 1),
            Nat.choose (dim - 1) idx * earAvoidWeight (sides - dim - 2) ((dim - 1) - idx) := by
          rw [← hRange]
    _ = catalan ((sides - dim - 2) + (dim - 1)) := sum_choose_mul_earAvoidWeight _ _
    _ = polyTriangCount (sides - 1) := by
          unfold polyTriangCount
          congr 1
          omega

theorem sum_Icc_choose_mul_withEarWeight {sides dim : ℕ} (hDim : 1 ≤ dim)
    (hSides : dim + 3 ≤ sides) :
    ∑ level ∈ Finset.Icc 1 dim,
      Nat.choose (dim - 1) (level - 1) * withEarWeight sides dim level =
    polyTriangCount (sides - 2) := by
  have hBase := sum_Icc_choose_mul_cubeWeight (sides := sides - 1) (dim := dim) hDim (by omega)
  simpa [withEarWeight, show sides - 1 - 1 = sides - 2 by omega] using hBase

theorem sum_Icc_choose_mul_avoidEarWeight {sides dim : ℕ} (hDim : 1 ≤ dim)
    (hSides : dim + 3 ≤ sides) :
    ∑ level ∈ Finset.Icc 1 dim,
      Nat.choose (dim - 1) (level - 1) * avoidEarWeight sides dim level =
    polyTriangCount (sides - 1) - polyTriangCount (sides - 2) := by
  have hAdd :
      ∑ level ∈ Finset.Icc 1 dim,
        Nat.choose (dim - 1) (level - 1) * avoidEarWeight sides dim level +
      ∑ level ∈ Finset.Icc 1 dim,
        Nat.choose (dim - 1) (level - 1) * withEarWeight sides dim level =
      ∑ level ∈ Finset.Icc 1 dim,
        Nat.choose (dim - 1) (level - 1) * cubeWeight sides dim level := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun level _ => ?_
    rw [← Nat.mul_add]
    have hLe := withEarWeight_le_cubeWeight (level := level) hSides
    unfold avoidEarWeight
    unfold withEarWeight at hLe ⊢
    rw [Nat.sub_add_cancel hLe]
  rw [sum_Icc_choose_mul_withEarWeight hDim hSides,
    sum_Icc_choose_mul_cubeWeight hDim (by omega)] at hAdd
  omega

theorem sum_range_pred_choose_mul_withEarWeight {sides dim : ℕ} (hDim : 1 ≤ dim)
    (hSides : dim + 3 ≤ sides) :
    ∑ level ∈ Finset.range dim,
      Nat.choose (dim - 1) level * withEarWeight sides dim level =
    polyTriangCount (sides - 1) - polyTriangCount (sides - 2) := by
  have hAdd :
      ∑ level ∈ Finset.range dim,
        Nat.choose (dim - 1) level * withEarWeight sides dim level +
      ∑ level ∈ Finset.range dim,
        Nat.choose (dim - 1) level * earAvoidWeight (sides - 1 - dim - 2) ((dim - 1) - level) =
      ∑ level ∈ Finset.range dim,
        Nat.choose (dim - 1) level * earAvoidWeight (sides - dim - 2) ((dim - 1) - level) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun level hMem => ?_
    have hLt : level < dim := Finset.mem_range.mp hMem
    rw [← Nat.mul_add]
    unfold withEarWeight cubeWeight
    have hAvoid : dim - level = ((dim - 1) - level) + 1 := by omega
    have hSlack : sides - dim - 2 = (sides - 1 - dim - 2) + 1 := by omega
    rw [hAvoid, hSlack, earAvoidWeight_succ_add_self]
  have hRange : dim = (dim - 1) + 1 := by omega
  have hRight :
      ∑ level ∈ Finset.range dim,
        Nat.choose (dim - 1) level * earAvoidWeight (sides - dim - 2) ((dim - 1) - level) =
      polyTriangCount (sides - 1) := by
    calc
      ∑ level ∈ Finset.range dim,
          Nat.choose (dim - 1) level * earAvoidWeight (sides - dim - 2) ((dim - 1) - level)
          = ∑ level ∈ Finset.range ((dim - 1) + 1),
              Nat.choose (dim - 1) level * earAvoidWeight (sides - dim - 2) ((dim - 1) - level) := by
            rw [← hRange]
      _ = catalan ((sides - dim - 2) + (dim - 1)) := sum_choose_mul_earAvoidWeight _ _
      _ = polyTriangCount (sides - 1) := by
            unfold polyTriangCount
            congr 1
            omega
  have hSubTerm :
      ∑ level ∈ Finset.range dim,
        Nat.choose (dim - 1) level *
          earAvoidWeight (sides - 1 - dim - 2) ((dim - 1) - level) =
      polyTriangCount (sides - 2) := by
    calc
      ∑ level ∈ Finset.range dim,
          Nat.choose (dim - 1) level *
            earAvoidWeight (sides - 1 - dim - 2) ((dim - 1) - level)
          = ∑ level ∈ Finset.range ((dim - 1) + 1),
              Nat.choose (dim - 1) level *
                earAvoidWeight (sides - 1 - dim - 2) ((dim - 1) - level) := by
            rw [← hRange]
      _ = catalan ((sides - 1 - dim - 2) + (dim - 1)) := sum_choose_mul_earAvoidWeight _ _
      _ = polyTriangCount (sides - 2) := by
            unfold polyTriangCount
            congr 1
            omega
  rw [hSubTerm, hRight] at hAdd
  omega

theorem sum_range_pred_pred_choose_mul_withEarWeight {sides dim : ℕ} (hDim : 2 ≤ dim)
    (hSides : dim + 3 ≤ sides) :
    ∑ level ∈ Finset.range (dim - 1),
      Nat.choose (dim - 2) level * withEarWeight sides dim level =
    polyTriangCount (sides - 1) - 2 * polyTriangCount (sides - 2) +
      polyTriangCount (sides - 3) := by
  have hIntEq :
      (∑ level ∈ Finset.range (dim - 1),
        (Nat.choose (dim - 2) level : ℤ) * (withEarWeight sides dim level : ℤ)) =
      (polyTriangCount (sides - 1) : ℤ) - 2 * (polyTriangCount (sides - 2) : ℤ) +
        (polyTriangCount (sides - 3) : ℤ) := by
    have hTerm :
        ∀ level ∈ Finset.range (dim - 1),
          (withEarWeight sides dim level : ℤ) =
            earAvoidWeightInt (sides - 1 - dim - 2 + 2) ((dim - 2) - level) -
              2 * earAvoidWeightInt (sides - 1 - dim - 2 + 1) ((dim - 2) - level) +
              earAvoidWeightInt (sides - 1 - dim - 2) ((dim - 2) - level) := by
      intro level hMem
      have hLt : level < dim - 1 := Finset.mem_range.mp hMem
      unfold withEarWeight cubeWeight
      rw [earAvoidWeight_cast_int]
      have hAvoid : dim - level = ((dim - 2) - level) + 2 := by omega
      rw [hAvoid, earAvoidWeightInt_succ, earAvoidWeightInt_succ, earAvoidWeightInt_succ]
      ring
    calc
      ∑ level ∈ Finset.range (dim - 1),
          (Nat.choose (dim - 2) level : ℤ) * (withEarWeight sides dim level : ℤ)
          = ∑ level ∈ Finset.range (dim - 1),
              (Nat.choose (dim - 2) level : ℤ) *
                (earAvoidWeightInt (sides - 1 - dim - 2 + 2) ((dim - 2) - level) -
                  2 * earAvoidWeightInt (sides - 1 - dim - 2 + 1) ((dim - 2) - level) +
                  earAvoidWeightInt (sides - 1 - dim - 2) ((dim - 2) - level)) := by
              refine Finset.sum_congr rfl fun level hMem => by rw [hTerm level hMem]
      _ = (∑ level ∈ Finset.range (dim - 1),
              (Nat.choose (dim - 2) level : ℤ) *
                (earAvoidWeight (sides - 1 - dim - 2 + 2) ((dim - 2) - level) : ℤ)) -
            2 * (∑ level ∈ Finset.range (dim - 1),
              (Nat.choose (dim - 2) level : ℤ) *
                (earAvoidWeight (sides - 1 - dim - 2 + 1) ((dim - 2) - level) : ℤ)) +
            (∑ level ∈ Finset.range (dim - 1),
              (Nat.choose (dim - 2) level : ℤ) *
                (earAvoidWeight (sides - 1 - dim - 2) ((dim - 2) - level) : ℤ)) := by
              simp only [← earAvoidWeight_cast_int, mul_add, mul_sub, Finset.sum_add_distrib,
                Finset.sum_sub_distrib, Finset.mul_sum]
              congr 2
              refine Finset.sum_congr rfl fun level _ => by ring
      _ = (polyTriangCount (sides - 1) : ℤ) - 2 * (polyTriangCount (sides - 2) : ℤ) +
            (polyTriangCount (sides - 3) : ℤ) := by
              have hRange : dim - 1 = (dim - 2) + 1 := by omega
              have hSumA :
                  ∑ level ∈ Finset.range (dim - 1),
                    Nat.choose (dim - 2) level *
                      earAvoidWeight (sides - 1 - dim - 2 + 2) ((dim - 2) - level) =
                  polyTriangCount (sides - 1) := by
                rw [hRange, sum_choose_mul_earAvoidWeight]
                unfold polyTriangCount
                congr 1
                omega
              have hSumB :
                  ∑ level ∈ Finset.range (dim - 1),
                    Nat.choose (dim - 2) level *
                      earAvoidWeight (sides - 1 - dim - 2 + 1) ((dim - 2) - level) =
                  polyTriangCount (sides - 2) := by
                rw [hRange, sum_choose_mul_earAvoidWeight]
                unfold polyTriangCount
                congr 1
                omega
              have hSumC :
                  ∑ level ∈ Finset.range (dim - 1),
                    Nat.choose (dim - 2) level *
                      earAvoidWeight (sides - 1 - dim - 2) ((dim - 2) - level) =
                  polyTriangCount (sides - 3) := by
                rw [hRange, sum_choose_mul_earAvoidWeight]
                unfold polyTriangCount
                congr 1
                omega
              have hCastA :
                  (∑ level ∈ Finset.range (dim - 1),
                    (Nat.choose (dim - 2) level : ℤ) *
                      (earAvoidWeight (sides - 1 - dim - 2 + 2) ((dim - 2) - level) : ℤ)) =
                  (polyTriangCount (sides - 1) : ℤ) := by exact_mod_cast hSumA
              have hCastB :
                  (∑ level ∈ Finset.range (dim - 1),
                    (Nat.choose (dim - 2) level : ℤ) *
                      (earAvoidWeight (sides - 1 - dim - 2 + 1) ((dim - 2) - level) : ℤ)) =
                  (polyTriangCount (sides - 2) : ℤ) := by exact_mod_cast hSumB
              have hCastC :
                  (∑ level ∈ Finset.range (dim - 1),
                    (Nat.choose (dim - 2) level : ℤ) *
                      (earAvoidWeight (sides - 1 - dim - 2) ((dim - 2) - level) : ℤ)) =
                  (polyTriangCount (sides - 3) : ℤ) := by exact_mod_cast hSumC
              rw [hCastA, hCastB, hCastC]
  have hDoubleLe : 2 * polyTriangCount (sides - 2) ≤ polyTriangCount (sides - 1) := by
    have hRec := catalan_recurrence (sides - 4)
    have hIdxPos : 1 ≤ sides - 4 := by omega
    have hEqA : sides - 4 + 1 = sides - 3 := by omega
    rw [hEqA] at hRec
    unfold polyTriangCount
    have hEqB : sides - 1 - 2 = sides - 3 := by omega
    have hEqC : sides - 2 - 2 = sides - 4 := by omega
    rw [hEqB, hEqC]
    have hMul : (sides - 4 + 2) * (2 * catalan (sides - 4)) ≤
        (sides - 4 + 2) * catalan (sides - 3) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left hMul (by omega)
  have hLhsCast :
      ((∑ level ∈ Finset.range (dim - 1),
        Nat.choose (dim - 2) level * withEarWeight sides dim level : ℕ) : ℤ) =
      ((polyTriangCount (sides - 1) - 2 * polyTriangCount (sides - 2) +
        polyTriangCount (sides - 3) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub hDoubleLe, Nat.cast_mul, Nat.cast_ofNat]
    simpa [Nat.cast_sum, Nat.cast_mul] using hIntEq
  exact_mod_cast hLhsCast

/-! ### Catalan inequalities for convex polygons -/

theorem polyTriangCount_pos (sides : ℕ) : 0 < polyTriangCount sides :=
  catalan_pos (sides - 2)

theorem polyTriangCount_lt_four_mul_pred {sides : ℕ} (hSides : 3 ≤ sides) :
    polyTriangCount sides < 4 * polyTriangCount (sides - 1) := by
  have hRec := catalan_recurrence (sides - 3)
  have hSucc : sides - 3 + 1 = sides - 2 := by omega
  rw [hSucc] at hRec
  unfold polyTriangCount
  have hSub : sides - 1 - 2 = sides - 3 := by omega
  rw [hSub]
  have hPos := catalan_pos (sides - 3)
  have hMul : (sides - 3 + 2) * catalan (sides - 2) <
      (sides - 3 + 2) * (4 * catalan (sides - 3)) := by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left hMul

theorem three_mul_polyTriangCount_le_succ {sides : ℕ} (hSides : 8 ≤ sides) :
    3 * polyTriangCount (sides - 2) ≤ polyTriangCount (sides - 1) := by
  have hRec := catalan_recurrence (sides - 4)
  have hIdxGe : 4 ≤ sides - 4 := by omega
  have hSucc : sides - 4 + 1 = sides - 3 := by omega
  rw [hSucc] at hRec
  unfold polyTriangCount
  have hSubA : sides - 1 - 2 = sides - 3 := by omega
  have hSubB : sides - 2 - 2 = sides - 4 := by omega
  rw [hSubA, hSubB]
  have hMul : (sides - 4 + 2) * (3 * catalan (sides - 4)) ≤
      (sides - 4 + 2) * catalan (sides - 3) := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hMul (by omega)

/-- Helper expressing linear inequalities among `T_{sides - 1}`, `T_{sides - 2}`, `T_{sides - 3}`
as a quadratic inequality in `idx = sides - 5`. -/
theorem polyTriangCount_linear_lt_of_quad {sides coeffA coeffB coeffC : ℕ}
    (hSides : 5 ≤ sides)
    (hQuad :
      coeffA * (sides - 5 + 3) * (4 * (sides - 5) + 2) +
        coeffB * (sides - 5 + 2) * (sides - 5 + 3) <
      coeffC * (4 * (sides - 5) + 6) * (4 * (sides - 5) + 2)) :
    coeffA * polyTriangCount (sides - 2) + coeffB * polyTriangCount (sides - 3) <
      coeffC * polyTriangCount (sides - 1) := by
  set idx := sides - 5
  have hRecLo := catalan_recurrence idx
  have hRecHi := catalan_recurrence (idx + 1)
  have hEqA : sides - 3 - 2 = idx := by omega
  have hEqB : sides - 2 - 2 = idx + 1 := by omega
  have hEqC : sides - 1 - 2 = idx + 2 := by omega
  unfold polyTriangCount
  rw [hEqA, hEqB, hEqC]
  have hPos := catalan_pos idx
  have hProdA :
      (idx + 2) * (idx + 3) * catalan (idx + 1) =
        (idx + 3) * (4 * idx + 2) * catalan idx := by
    calc
      (idx + 2) * (idx + 3) * catalan (idx + 1)
          = (idx + 3) * ((idx + 2) * catalan (idx + 1)) := by ring
      _ = (idx + 3) * ((4 * idx + 2) * catalan idx) := by rw [hRecLo]
      _ = (idx + 3) * (4 * idx + 2) * catalan idx := by ring
  have hProdC :
      (idx + 2) * (idx + 3) * catalan (idx + 2) =
        (4 * idx + 6) * (4 * idx + 2) * catalan idx := by
    calc
      (idx + 2) * (idx + 3) * catalan (idx + 2)
          = (idx + 2) * ((idx + 1 + 2) * catalan (idx + 1 + 1)) := by ring
      _ = (idx + 2) * ((4 * (idx + 1) + 2) * catalan (idx + 1)) := by rw [hRecHi]
      _ = (4 * idx + 6) * ((idx + 2) * catalan (idx + 1)) := by ring
      _ = (4 * idx + 6) * ((4 * idx + 2) * catalan idx) := by rw [hRecLo]
      _ = (4 * idx + 6) * (4 * idx + 2) * catalan idx := by ring
  have hScaled :
      (idx + 2) * (idx + 3) * (coeffA * catalan (idx + 1) + coeffB * catalan idx) <
        (idx + 2) * (idx + 3) * (coeffC * catalan (idx + 2)) := by
    calc
      (idx + 2) * (idx + 3) * (coeffA * catalan (idx + 1) + coeffB * catalan idx)
          = coeffA * ((idx + 2) * (idx + 3) * catalan (idx + 1)) +
              coeffB * (idx + 2) * (idx + 3) * catalan idx := by ring
      _ = (coeffA * (idx + 3) * (4 * idx + 2) + coeffB * (idx + 2) * (idx + 3)) *
            catalan idx := by rw [hProdA]; ring
      _ < (coeffC * (4 * idx + 6) * (4 * idx + 2)) * catalan idx :=
            Nat.mul_lt_mul_of_pos_right hQuad hPos
      _ = coeffC * ((idx + 2) * (idx + 3) * catalan (idx + 2)) := by rw [hProdC]; ring
      _ = (idx + 2) * (idx + 3) * (coeffC * catalan (idx + 2)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hScaled

theorem polyTriangCount_borg_lo_ineq {sides : ℕ} (hSides : 15 ≤ sides) :
    7 * polyTriangCount (sides - 2) + 12 * polyTriangCount (sides - 3) <
      3 * polyTriangCount (sides - 1) := by
  refine polyTriangCount_linear_lt_of_quad (by omega) ?_
  have hIdx : 10 ≤ sides - 5 := by omega
  nlinarith

theorem polyTriangCount_borg_hi_ineq {sides : ℕ} (hSides : 15 ≤ sides) :
    456 * polyTriangCount (sides - 2) + 325 * polyTriangCount (sides - 3) <
      156 * polyTriangCount (sides - 1) := by
  refine polyTriangCount_linear_lt_of_quad (by omega) ?_
  have hIdx : 10 ≤ sides - 5 := by omega
  nlinarith

theorem polyTriangCount_shifted_ineq {sides : ℕ} (hSides : 15 ≤ sides) :
    12 * polyTriangCount (sides - 2) + 7 * polyTriangCount (sides - 3) <
      4 * polyTriangCount (sides - 1) := by
  refine polyTriangCount_linear_lt_of_quad (by omega) ?_
  have hIdx : 10 ≤ sides - 5 := by omega
  nlinarith

theorem polyTriangCount_frankl_ineq {sides : ℕ} (hSides : 15 ≤ sides) :
    8 * polyTriangCount (sides - 2) + 3 * polyTriangCount (sides - 3) <
      3 * polyTriangCount (sides - 1) := by
  refine polyTriangCount_linear_lt_of_quad (by omega) ?_
  have hIdx : 10 ≤ sides - 5 := by omega
  nlinarith

theorem polyTriangCount_star_gap_ineq {sides : ℕ} (hSides : 15 ≤ sides) :
    3 * polyTriangCount (sides - 2) + polyTriangCount (sides - 3) <
      polyTriangCount (sides - 1) := by
  have hQuad :
      3 * (sides - 5 + 3) * (4 * (sides - 5) + 2) +
        1 * (sides - 5 + 2) * (sides - 5 + 3) <
      1 * (4 * (sides - 5) + 6) * (4 * (sides - 5) + 2) := by
    have hIdx : 10 ≤ sides - 5 := by omega
    nlinarith
  have hLin := polyTriangCount_linear_lt_of_quad (sides := sides) (coeffA := 3) (coeffB := 1)
    (coeffC := 1) (by omega) hQuad
  simpa using hLin

end EarIntersectingTriangulations
