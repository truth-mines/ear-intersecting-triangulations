module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Left-Shifting, Borg's Cross-Intersection Theorem, and Frankl Reflection

This module develops abstract extremal set-family tools on `Finset (Fin dim)`:

* Standard left-shift compression `leftShift lo hi` (`lo < hi`), preserving level cardinalities,
  level-uniform weights, cross-intersection, self-intersection, and membership in left-shifted
  ambient families, while strictly decreasing `totalCoordSum` whenever it acts non-trivially,
  together with exact single-operation weighted degree bounds.
* **Borg's Cross-Intersection Theorem** (`borg_hereditary_compressed`, Borg 2015, Theorem 2.1):
  for compressed hereditary families `ambientA, ambientB ⊆ 2^{Fin dim}` (`dim ≥ 1`) and
  cross-intersecting subfamilies `famA ⊆ ambientA`, `famB ⊆ ambientB`,
  `famA.card * famB.card ≤ (ambientA.filter (0 ∈ ·)).card * (ambientB.filter (0 ∈ ·)).card`.
* **Weighted Borg Product Bound** (`weighted_borg_product_bound`) via Abel summation for antitone
  level weights.
* **Frankl Reflection Injection** (`frankl_reflection_level_le`, `frankl_reflection_weighted`):
  for any left-shifted intersecting family, every level has at least as many sets containing `0`
  as sets avoiding `0`.
* **Left-Shift Degree Dichotomy** (`leftShift_degree_or_total_lt`): repeated single left-shifts
  either witness an intersecting family with some coordinate weighted degree in `[thresh, 2*thresh)`
  or bound total weight strictly below `2 * thresh`.
-/

set_option autoImplicit false

@[expose] public section

namespace EarIntersectingTriangulations

open Finset

/-! ### Basic definitions and left-shift invariants -/

/-- Two set families on `Fin dim` are cross-intersecting if every set from the left family meets
every set from the right family. -/
def CrossIntersecting {dim : ℕ} (famA famB : Finset (Finset (Fin dim))) : Prop :=
  ∀ setA ∈ famA, ∀ setB ∈ famB, (setA ∩ setB).Nonempty

/-- A set family on `Fin dim` is intersecting if every pair of members (including a member with
itself, forcing `∅ ∉ fam`) has nonempty intersection. -/
def SetIntersecting {dim : ℕ} (fam : Finset (Finset (Fin dim))) : Prop :=
  ∀ setA ∈ fam, ∀ setB ∈ fam, (setA ∩ setB).Nonempty

/-- A set family is hereditary (a down-set / simplicial complex) if it is closed under taking
subsets. -/
def IsHereditary {dim : ℕ} (fam : Finset (Finset (Fin dim))) : Prop :=
  ∀ setA ∈ fam, ∀ sub ⊆ setA, sub ∈ fam

/-- Coordinate shift replacing `hi` by `lo` inside a single set when `hi ∈ setA` and `lo ∉ setA`. -/
def shiftSet {dim : ℕ} (lo hi : Fin dim) (setA : Finset (Fin dim)) : Finset (Fin dim) :=
  if hi ∈ setA ∧ lo ∉ setA then insert lo (setA.erase hi) else setA

/-- Family-level shift map moving `setA` to `shiftSet lo hi setA` when the image is not already in
`fam`. -/
def shiftMember {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim)))
    (setA : Finset (Fin dim)) : Finset (Fin dim) :=
  if shiftSet lo hi setA ∈ fam then setA else shiftSet lo hi setA

/-- Standard left-shift compression `S_{lo, hi}(fam)`. -/
def leftShift {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim))) :
    Finset (Finset (Fin dim)) :=
  fam.image (shiftMember lo hi fam)

/-- A family is left-shifted (compressed) if every left-shift `lo < hi` leaves it fixed. -/
def IsLeftShifted {dim : ℕ} (fam : Finset (Finset (Fin dim))) : Prop :=
  ∀ lo hi : Fin dim, lo < hi → leftShift lo hi fam = fam

/-- Total level-uniform weight of a set family. -/
def weightedSum {dim : ℕ} (weight : ℕ → ℕ) (fam : Finset (Finset (Fin dim))) : ℕ :=
  ∑ setA ∈ fam, weight setA.card

/-- Weighted degree of a coordinate in a set family. -/
def weightedDeg {dim : ℕ} (weight : ℕ → ℕ) (fam : Finset (Finset (Fin dim)))
    (coord : Fin dim) : ℕ :=
  weightedSum weight (fam.filter (coord ∈ ·))

/-- Sum of all coordinate values across all sets in a family (termination potential for shifting). -/
def totalCoordSum {dim : ℕ} (fam : Finset (Finset (Fin dim))) : ℕ :=
  ∑ setA ∈ fam, ∑ coord ∈ setA, coord.val

theorem crossIntersecting_symm {dim : ℕ} {famA famB : Finset (Finset (Fin dim))}
    (hCross : CrossIntersecting famA famB) : CrossIntersecting famB famA := by
  intro setB hB setA hA
  simpa [Finset.inter_comm] using hCross setA hA setB hB

theorem crossIntersecting_mono {dim : ℕ} {famA famB supA supB : Finset (Finset (Fin dim))}
    (hSubA : famA ⊆ supA) (hSubB : famB ⊆ supB) (hCross : CrossIntersecting supA supB) :
    CrossIntersecting famA famB :=
  fun setA hA setB hB => hCross setA (hSubA hA) setB (hSubB hB)

theorem not_empty_mem_of_crossIntersecting {dim : ℕ} {famA famB : Finset (Finset (Fin dim))}
    (hCross : CrossIntersecting famA famB) (hNonemptyB : famB.Nonempty) :
    ∅ ∉ famA := by
  intro hEmpty
  obtain ⟨setB, hB⟩ := hNonemptyB
  have hMeet := hCross ∅ hEmpty setB hB
  simp at hMeet

theorem not_empty_mem_of_setIntersecting {dim : ℕ} {fam : Finset (Finset (Fin dim))}
    (hInter : SetIntersecting fam) : ∅ ∉ fam := by
  intro hEmpty
  have hMeet := hInter ∅ hEmpty ∅ hEmpty
  simp at hMeet

theorem shiftSet_card {dim : ℕ} (lo hi : Fin dim) (setA : Finset (Fin dim)) :
    (shiftSet lo hi setA).card = setA.card := by
  unfold shiftSet
  split_ifs with hCond
  · rcases hCond with ⟨hHi, hLo⟩
    have hLoNotErase : lo ∉ setA.erase hi := fun hMem => hLo (Finset.mem_of_mem_erase hMem)
    rw [Finset.card_insert_of_notMem hLoNotErase, Finset.card_erase_add_one hHi]
  · rfl

theorem shiftMember_card {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim)))
    (setA : Finset (Fin dim)) :
    (shiftMember lo hi fam setA).card = setA.card := by
  unfold shiftMember
  split_ifs
  · rfl
  · exact shiftSet_card lo hi setA

theorem shiftSet_recover {dim : ℕ} {lo hi : Fin dim} {setA : Finset (Fin dim)}
    (hHi : hi ∈ setA) (hLo : lo ∉ setA) :
    insert hi ((shiftSet lo hi setA).erase lo) = setA := by
  have hNe : lo ≠ hi := fun hEq => hLo (hEq ▸ hHi)
  unfold shiftSet
  rw [if_pos ⟨hHi, hLo⟩]
  have hLoNotErase : lo ∉ setA.erase hi := fun hMem => hLo (Finset.mem_of_mem_erase hMem)
  rw [Finset.erase_insert hLoNotErase, Finset.insert_erase hHi]

theorem shiftMember_injOn {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim))) :
    Set.InjOn (shiftMember lo hi fam) (fam : Set (Finset (Fin dim))) := by
  intro setA hA setB hB hEq
  have hAMem : setA ∈ fam := Finset.mem_coe.mp hA
  have hBMem : setB ∈ fam := Finset.mem_coe.mp hB
  unfold shiftMember at hEq
  split_ifs at hEq with hInA hInB hInB
  · exact hEq
  · exact absurd (hEq ▸ hAMem) hInB
  · exact absurd (hEq.symm ▸ hBMem) hInA
  · have hCondA : hi ∈ setA ∧ lo ∉ setA := by
      by_contra hNot
      have hFix : shiftSet lo hi setA = setA := by unfold shiftSet; rw [if_neg hNot]
      exact hInA (hFix.symm ▸ hAMem)
    have hCondB : hi ∈ setB ∧ lo ∉ setB := by
      by_contra hNot
      have hFix : shiftSet lo hi setB = setB := by unfold shiftSet; rw [if_neg hNot]
      exact hInB (hFix.symm ▸ hBMem)
    have hRecA := shiftSet_recover hCondA.1 hCondA.2
    have hRecB := shiftSet_recover hCondB.1 hCondB.2
    rw [← hRecA, ← hRecB, hEq]

theorem card_leftShift {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim))) :
    (leftShift lo hi fam).card = fam.card :=
  Finset.card_image_of_injOn (shiftMember_injOn lo hi fam)

theorem card_filter_card_leftShift {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim)))
    (level : ℕ) :
    ((leftShift lo hi fam).filter (fun setA => setA.card = level)).card =
      (fam.filter (fun setA => setA.card = level)).card := by
  have hImg :
      (leftShift lo hi fam).filter (fun setA => setA.card = level) =
        (fam.filter (fun setA => setA.card = level)).image (shiftMember lo hi fam) := by
    ext setB
    simp only [Finset.mem_filter, leftShift, Finset.mem_image]
    constructor
    · rintro ⟨⟨setA, hA, rfl⟩, hCard⟩
      exact ⟨setA, ⟨hA, by simpa [shiftMember_card] using hCard⟩, rfl⟩
    · rintro ⟨setA, ⟨hA, hCard⟩, rfl⟩
      exact ⟨⟨setA, hA, rfl⟩, by simpa [shiftMember_card] using hCard⟩
  rw [hImg]
  refine Finset.card_image_of_injOn ?_
  intro setA hA setB hB hEq
  exact shiftMember_injOn lo hi fam (Finset.mem_coe.mpr (Finset.mem_filter.mp hA).1)
    (Finset.mem_coe.mpr (Finset.mem_filter.mp hB).1) hEq

theorem weightedSum_leftShift {dim : ℕ} (weight : ℕ → ℕ) (lo hi : Fin dim)
    (fam : Finset (Finset (Fin dim))) :
    weightedSum weight (leftShift lo hi fam) = weightedSum weight fam := by
  unfold weightedSum leftShift
  rw [Finset.sum_image (shiftMember_injOn lo hi fam)]
  refine Finset.sum_congr rfl fun setA _ => ?_
  rw [shiftMember_card]

theorem isLeftShifted_iff {dim : ℕ} (fam : Finset (Finset (Fin dim))) :
    IsLeftShifted fam ↔ ∀ lo hi : Fin dim, lo < hi → ∀ setA ∈ fam, shiftSet lo hi setA ∈ fam := by
  constructor
  · intro hShift lo hi hLt setA hA
    by_contra hNotMem
    have hMoved : shiftMember lo hi fam setA = shiftSet lo hi setA := by
      unfold shiftMember
      rw [if_neg hNotMem]
    have hInShift : shiftSet lo hi setA ∈ leftShift lo hi fam :=
      Finset.mem_image.mpr ⟨setA, hA, hMoved⟩
    rw [hShift lo hi hLt] at hInShift
    exact hNotMem hInShift
  · intro hClosed lo hi hLt
    unfold leftShift
    have hId : ∀ setA ∈ fam, shiftMember lo hi fam setA = setA := by
      intro setA hA
      unfold shiftMember
      rw [if_pos (hClosed lo hi hLt setA hA)]
    ext setB
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨setA, hA, rfl⟩
      rwa [hId setA hA]
    · intro hB
      exact ⟨setB, hB, hId setB hB⟩

theorem leftShift_subset_of_isLeftShifted {dim : ℕ} {lo hi : Fin dim} (hLt : lo < hi)
    {fam ambient : Finset (Finset (Fin dim))} (hSub : fam ⊆ ambient)
    (hAmb : IsLeftShifted ambient) :
    leftShift lo hi fam ⊆ ambient := by
  intro setB hB
  rcases Finset.mem_image.mp hB with ⟨setA, hA, rfl⟩
  unfold shiftMember
  split_ifs
  · exact hSub hA
  · exact (isLeftShifted_iff ambient).mp hAmb lo hi hLt setA (hSub hA)

theorem mem_leftShift_iff_original_and_shifted {dim : ℕ} {lo hi : Fin dim}
    {fam : Finset (Finset (Fin dim))} {setB : Finset (Fin dim)}
    (hMemB : setB ∈ fam) (hShiftMem : setB ∈ leftShift lo hi fam) :
    shiftSet lo hi setB ∈ fam := by
  by_contra hNot
  rcases Finset.mem_image.mp hShiftMem with ⟨setA, hA, hEq⟩
  unfold shiftMember at hEq
  split_ifs at hEq with hInA
  · subst hEq
    exact hNot hInA
  · have hCondA : hi ∈ setA ∧ lo ∉ setA := by
      by_contra hNo
      have hFix : shiftSet lo hi setA = setA := by unfold shiftSet; rw [if_neg hNo]
      exact hInA (hFix.symm ▸ hA)
    have hLoInB : lo ∈ setB := by
      rw [← hEq]
      unfold shiftSet
      rw [if_pos hCondA]
      exact Finset.mem_insert_self lo _
    have hFixB : shiftSet lo hi setB = setB := by
      unfold shiftSet
      rw [if_neg (fun hC => hC.2 hLoInB)]
    exact hNot (hFixB.symm ▸ hMemB)

/-- Simultaneous left-shift preserves cross-intersection (Borg 2015, Lemma 2.1). -/
theorem crossIntersecting_leftShift {dim : ℕ} (lo hi : Fin dim)
    {famA famB : Finset (Finset (Fin dim))} (hCross : CrossIntersecting famA famB) :
    CrossIntersecting (leftShift lo hi famA) (leftShift lo hi famB) := by
  have hHalf :
      ∀ (sideA sideB : Finset (Finset (Fin dim))),
        CrossIntersecting sideA sideB →
        ∀ setA ∈ leftShift lo hi sideA, ∀ setB ∈ leftShift lo hi sideB,
          setA ∉ sideA → (setA ∩ setB).Nonempty := by
    intro sideA sideB hCr setA hAShift setB hBShift hANot
    rcases Finset.mem_image.mp hAShift with ⟨origA, hOrigA, hEqA⟩
    have hMovedA : shiftSet lo hi origA ∉ sideA ∧ setA = shiftSet lo hi origA := by
      unfold shiftMember at hEqA
      split_ifs at hEqA with hIn
      · exact absurd (hEqA ▸ hOrigA) hANot
      · exact ⟨hIn, hEqA.symm⟩
    have hCondA : hi ∈ origA ∧ lo ∉ origA := by
      by_contra hNo
      have hFix : shiftSet lo hi origA = origA := by unfold shiftSet; rw [if_neg hNo]
      exact hMovedA.1 (hFix.symm ▸ hOrigA)
    have hNe : lo ≠ hi := fun hEq => hCondA.2 (hEq ▸ hCondA.1)
    have hSetAEq : setA = insert lo (origA.erase hi) := by
      rw [hMovedA.2]
      unfold shiftSet
      rw [if_pos hCondA]
    by_contra hDisj
    rw [Finset.not_nonempty_iff_eq_empty] at hDisj
    have hLoNotB : lo ∉ setB := by
      intro hLoB
      have hLoA : lo ∈ setA := hSetAEq ▸ Finset.mem_insert_self lo _
      have hInInter : lo ∈ setA ∩ setB := Finset.mem_inter.mpr ⟨hLoA, hLoB⟩
      rw [hDisj] at hInInter
      exact Finset.notMem_empty lo hInInter
    have hBInSide : setB ∈ sideB := by
      rcases Finset.mem_image.mp hBShift with ⟨origB, hOrigB, hEqB⟩
      unfold shiftMember at hEqB
      split_ifs at hEqB with hInB
      · exact hEqB ▸ hOrigB
      · have hCondB : hi ∈ origB ∧ lo ∉ origB := by
          by_contra hNo
          have hFix : shiftSet lo hi origB = origB := by unfold shiftSet; rw [if_neg hNo]
          exact hInB (hFix.symm ▸ hOrigB)
        have hLoInB : lo ∈ setB := by
          rw [← hEqB]
          unfold shiftSet
          rw [if_pos hCondB]
          exact Finset.mem_insert_self lo _
        exact absurd hLoInB hLoNotB
    have hShiftBIn : shiftSet lo hi setB ∈ sideB :=
      mem_leftShift_iff_original_and_shifted hBInSide hBShift
    obtain ⟨witness, hWit⟩ := hCr origA hOrigA setB hBInSide
    rcases Finset.mem_inter.mp hWit with ⟨hWitA, hWitB⟩
    have hWitEqHi : witness = hi := by
      by_contra hNeHi
      have hWitInSetA : witness ∈ setA := by
        rw [hSetAEq]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hNeHi, hWitA⟩)
      have hInInter : witness ∈ setA ∩ setB := Finset.mem_inter.mpr ⟨hWitInSetA, hWitB⟩
      rw [hDisj] at hInInter
      exact Finset.notMem_empty witness hInInter
    have hHiInB : hi ∈ setB := hWitEqHi ▸ hWitB
    have hShiftBEq : shiftSet lo hi setB = insert lo (setB.erase hi) := by
      unfold shiftSet
      rw [if_pos ⟨hHiInB, hLoNotB⟩]
    obtain ⟨clash, hClash⟩ := hCr origA hOrigA (shiftSet lo hi setB) hShiftBIn
    rcases Finset.mem_inter.mp hClash with ⟨hClashA, hClashB⟩
    rw [hShiftBEq] at hClashB
    rcases Finset.mem_insert.mp hClashB with rfl | hClashErase
    · exact hCondA.2 hClashA
    · rcases Finset.mem_erase.mp hClashErase with ⟨hClashNeHi, hClashInB⟩
      have hClashInSetA : clash ∈ setA := by
        rw [hSetAEq]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hClashNeHi, hClashA⟩)
      have hInInter : clash ∈ setA ∩ setB := Finset.mem_inter.mpr ⟨hClashInSetA, hClashInB⟩
      rw [hDisj] at hInInter
      exact Finset.notMem_empty clash hInInter
  intro setA hA setB hB
  by_cases hAIn : setA ∈ famA
  · by_cases hBIn : setB ∈ famB
    · exact hCross setA hAIn setB hBIn
    · simpa [Finset.inter_comm] using
        hHalf famB famA (crossIntersecting_symm hCross) setB hB setA hA hBIn
  · exact hHalf famA famB hCross setA hA setB hB hAIn

theorem setIntersecting_leftShift {dim : ℕ} (lo hi : Fin dim) {fam : Finset (Finset (Fin dim))}
    (hInter : SetIntersecting fam) : SetIntersecting (leftShift lo hi fam) :=
  crossIntersecting_leftShift lo hi hInter

theorem coordSum_shiftSet_le {dim : ℕ} {lo hi : Fin dim} (hLt : lo < hi)
    (setA : Finset (Fin dim)) :
    (∑ coord ∈ shiftSet lo hi setA, coord.val) ≤ ∑ coord ∈ setA, coord.val := by
  unfold shiftSet
  split_ifs with hCond
  · rcases hCond with ⟨hHi, hLo⟩
    have hLoNotErase : lo ∉ setA.erase hi := fun hMem => hLo (Finset.mem_of_mem_erase hMem)
    rw [Finset.sum_insert hLoNotErase]
    have hErase : ∑ coord ∈ setA, coord.val = hi.val + ∑ coord ∈ setA.erase hi, coord.val :=
      (Finset.add_sum_erase setA (fun coord : Fin dim => coord.val) hHi).symm
    have hValLt : lo.val < hi.val := hLt
    omega
  · exact le_rfl

theorem coordSum_shiftSet_lt {dim : ℕ} {lo hi : Fin dim} (hLt : lo < hi)
    {setA : Finset (Fin dim)} (hHi : hi ∈ setA) (hLo : lo ∉ setA) :
    (∑ coord ∈ shiftSet lo hi setA, coord.val) < ∑ coord ∈ setA, coord.val := by
  unfold shiftSet
  rw [if_pos ⟨hHi, hLo⟩]
  have hLoNotErase : lo ∉ setA.erase hi := fun hMem => hLo (Finset.mem_of_mem_erase hMem)
  rw [Finset.sum_insert hLoNotErase]
  have hErase : ∑ coord ∈ setA, coord.val = hi.val + ∑ coord ∈ setA.erase hi, coord.val :=
    (Finset.add_sum_erase setA (fun coord : Fin dim => coord.val) hHi).symm
  have hValLt : lo.val < hi.val := hLt
  omega

theorem totalCoordSum_leftShift_le {dim : ℕ} {lo hi : Fin dim} (hLt : lo < hi)
    (fam : Finset (Finset (Fin dim))) :
    totalCoordSum (leftShift lo hi fam) ≤ totalCoordSum fam := by
  unfold totalCoordSum leftShift
  rw [Finset.sum_image (shiftMember_injOn lo hi fam)]
  refine Finset.sum_le_sum fun setA _ => ?_
  unfold shiftMember
  split_ifs
  · exact le_rfl
  · exact coordSum_shiftSet_le hLt setA

theorem totalCoordSum_leftShift_lt {dim : ℕ} {lo hi : Fin dim} (hLt : lo < hi)
    {fam : Finset (Finset (Fin dim))} (hNe : leftShift lo hi fam ≠ fam) :
    totalCoordSum (leftShift lo hi fam) < totalCoordSum fam := by
  have hExists : ∃ setA ∈ fam, shiftSet lo hi setA ∉ fam := by
    by_contra hAll
    push Not at hAll
    apply hNe
    unfold leftShift
    have hId : ∀ setA ∈ fam, shiftMember lo hi fam setA = setA := fun setA hA => by
      unfold shiftMember
      rw [if_pos (hAll setA hA)]
    ext setB
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨setA, hA, rfl⟩; rwa [hId setA hA]
    · intro hB; exact ⟨setB, hB, hId setB hB⟩
  obtain ⟨mover, hMover, hNotIn⟩ := hExists
  have hCond : hi ∈ mover ∧ lo ∉ mover := by
    by_contra hNo
    have hFix : shiftSet lo hi mover = mover := by unfold shiftSet; rw [if_neg hNo]
    exact hNotIn (hFix.symm ▸ hMover)
  unfold totalCoordSum leftShift
  rw [Finset.sum_image (shiftMember_injOn lo hi fam)]
  refine Finset.sum_lt_sum ?_ ⟨mover, hMover, ?_⟩
  · intro setA _
    unfold shiftMember
    split_ifs
    · exact le_rfl
    · exact coordSum_shiftSet_le hLt setA
  · unfold shiftMember
    rw [if_neg hNotIn]
    exact coordSum_shiftSet_lt hLt hCond.1 hCond.2

/-- Simultaneous left-shifting terminates at compressed cross-intersecting families inside the same
compressed ambient families. -/
theorem exists_isLeftShifted_pair_of_crossIntersecting {dim : ℕ}
    {famA famB ambientA ambientB : Finset (Finset (Fin dim))}
    (hSubA : famA ⊆ ambientA) (hSubB : famB ⊆ ambientB)
    (hAmbA : IsLeftShifted ambientA) (hAmbB : IsLeftShifted ambientB)
    (hCross : CrossIntersecting famA famB) :
    ∃ shiftedA shiftedB : Finset (Finset (Fin dim)),
      shiftedA ⊆ ambientA ∧ shiftedB ⊆ ambientB ∧
      IsLeftShifted shiftedA ∧ IsLeftShifted shiftedB ∧
      CrossIntersecting shiftedA shiftedB ∧
      shiftedA.card = famA.card ∧ shiftedB.card = famB.card := by
  have hInd :
      ∀ potential : ℕ,
        ∀ workA workB : Finset (Finset (Fin dim)),
          totalCoordSum workA + totalCoordSum workB = potential →
          workA ⊆ ambientA → workB ⊆ ambientB → CrossIntersecting workA workB →
          ∃ shiftedA shiftedB : Finset (Finset (Fin dim)),
            shiftedA ⊆ ambientA ∧ shiftedB ⊆ ambientB ∧
            IsLeftShifted shiftedA ∧ IsLeftShifted shiftedB ∧
            CrossIntersecting shiftedA shiftedB ∧
            shiftedA.card = workA.card ∧ shiftedB.card = workB.card := by
    intro potential
    induction potential using Nat.strong_induction_on with
    | h potential ih =>
        intro sideA sideB hPot hSA hSB hCr
        by_cases hDone : IsLeftShifted sideA ∧ IsLeftShifted sideB
        · exact ⟨sideA, sideB, hSA, hSB, hDone.1, hDone.2, hCr, rfl, rfl⟩
        · have hExPair :
              ∃ lo hi : Fin dim, lo < hi ∧
                (leftShift lo hi sideA ≠ sideA ∨ leftShift lo hi sideB ≠ sideB) := by
            by_contra hNone
            push Not at hNone
            exact hDone ⟨fun lo hi hLt => (hNone lo hi hLt).1,
              fun lo hi hLt => (hNone lo hi hLt).2⟩
          obtain ⟨lo, hi, hLt, hMoved⟩ := hExPair
          have hDec :
              totalCoordSum (leftShift lo hi sideA) + totalCoordSum (leftShift lo hi sideB) <
                potential := by
            rw [← hPot]
            rcases hMoved with hNeA | hNeB
            · exact Nat.add_lt_add_of_lt_of_le (totalCoordSum_leftShift_lt hLt hNeA)
                (totalCoordSum_leftShift_le hLt sideB)
            · exact Nat.add_lt_add_of_le_of_lt (totalCoordSum_leftShift_le hLt sideA)
                (totalCoordSum_leftShift_lt hLt hNeB)
          obtain ⟨shA, shB, hSubShA, hSubShB, hLsA, hLsB, hCrSh, hCardA, hCardB⟩ :=
            ih _ hDec (leftShift lo hi sideA) (leftShift lo hi sideB) rfl
              (leftShift_subset_of_isLeftShifted hLt hSA hAmbA)
              (leftShift_subset_of_isLeftShifted hLt hSB hAmbB)
              (crossIntersecting_leftShift lo hi hCr)
          rw [card_leftShift] at hCardA hCardB
          exact ⟨shA, shB, hSubShA, hSubShB, hLsA, hLsB, hCrSh, hCardA, hCardB⟩
  exact hInd (totalCoordSum famA + totalCoordSum famB) famA famB rfl hSubA hSubB hCross

/-! ### Single left-shift weighted degree bounds -/

theorem weightedDeg_leftShift_other {dim : ℕ} (weight : ℕ → ℕ) {lo hi coord : Fin dim}
    (hNeLo : coord ≠ lo) (hNeHi : coord ≠ hi) (fam : Finset (Finset (Fin dim))) :
    weightedDeg weight (leftShift lo hi fam) coord = weightedDeg weight fam coord := by
  have hMemEquiv : ∀ setA : Finset (Fin dim), coord ∈ shiftMember lo hi fam setA ↔ coord ∈ setA := by
    intro setA
    unfold shiftMember
    by_cases hIn : shiftSet lo hi setA ∈ fam
    · rw [if_pos hIn]
    · rw [if_neg hIn]
      unfold shiftSet
      by_cases hCond : hi ∈ setA ∧ lo ∉ setA
      · rw [if_pos hCond]
        simp [Finset.mem_insert, Finset.mem_erase, hNeLo, hNeHi]
      · rw [if_neg hCond]
  have hFilterEq :
      (leftShift lo hi fam).filter (coord ∈ ·) =
        (fam.filter (coord ∈ ·)).image (shiftMember lo hi fam) := by
    ext setB
    simp only [Finset.mem_filter, leftShift, Finset.mem_image]
    constructor
    · rintro ⟨⟨setA, hA, rfl⟩, hCoord⟩
      exact ⟨setA, ⟨hA, (hMemEquiv setA).mp hCoord⟩, rfl⟩
    · rintro ⟨setA, ⟨hA, hCoord⟩, rfl⟩
      exact ⟨⟨setA, hA, rfl⟩, (hMemEquiv setA).mpr hCoord⟩
  unfold weightedDeg weightedSum
  rw [hFilterEq, Finset.sum_image]
  · refine Finset.sum_congr rfl fun setA _ => by rw [shiftMember_card]
  · intro setA hA setB hB hEq
    exact shiftMember_injOn lo hi fam (Finset.mem_coe.mpr (Finset.mem_filter.mp hA).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hB).1) hEq

theorem weightedDeg_leftShift_hi_le {dim : ℕ} (weight : ℕ → ℕ) {lo hi : Fin dim} (hLt : lo < hi)
    (fam : Finset (Finset (Fin dim))) :
    weightedDeg weight (leftShift lo hi fam) hi ≤ weightedDeg weight fam hi := by
  have hNe : hi ≠ lo := ne_of_gt hLt
  have hImp : ∀ setA : Finset (Fin dim), hi ∈ shiftMember lo hi fam setA → hi ∈ setA := by
    intro setA hHi
    unfold shiftMember at hHi
    by_cases hIn : shiftSet lo hi setA ∈ fam
    · rwa [if_pos hIn] at hHi
    · rw [if_neg hIn] at hHi
      unfold shiftSet at hHi
      by_cases hCond : hi ∈ setA ∧ lo ∉ setA
      · rw [if_pos hCond] at hHi
        rcases Finset.mem_insert.mp hHi with hEq | hErase
        · exact absurd hEq hNe
        · exact (Finset.mem_erase.mp hErase).1 rfl |>.elim
      · rwa [if_neg hCond] at hHi
  have hSub :
      (leftShift lo hi fam).filter (hi ∈ ·) ⊆
        (fam.filter (hi ∈ ·)).image (shiftMember lo hi fam) := by
    intro setB hB
    rcases Finset.mem_filter.mp hB with ⟨hShift, hHiB⟩
    rcases Finset.mem_image.mp hShift with ⟨setA, hA, rfl⟩
    exact Finset.mem_image.mpr ⟨setA, Finset.mem_filter.mpr ⟨hA, hImp setA hHiB⟩, rfl⟩
  unfold weightedDeg weightedSum
  calc
    ∑ setB ∈ (leftShift lo hi fam).filter (hi ∈ ·), weight setB.card
        ≤ ∑ setB ∈ (fam.filter (hi ∈ ·)).image (shiftMember lo hi fam), weight setB.card :=
          Finset.sum_le_sum_of_subset hSub
    _ = ∑ setA ∈ fam.filter (hi ∈ ·), weight (shiftMember lo hi fam setA).card := by
          refine Finset.sum_image ?_
          intro setA hA setB hB hEq
          exact shiftMember_injOn lo hi fam (Finset.mem_coe.mpr (Finset.mem_filter.mp hA).1)
            (Finset.mem_coe.mpr (Finset.mem_filter.mp hB).1) hEq
    _ = ∑ setA ∈ fam.filter (hi ∈ ·), weight setA.card := by
          refine Finset.sum_congr rfl fun setA _ => by rw [shiftMember_card]

theorem weightedDeg_leftShift_lo_le {dim : ℕ} (weight : ℕ → ℕ) (lo hi : Fin dim)
    (fam : Finset (Finset (Fin dim))) :
    weightedDeg weight (leftShift lo hi fam) lo ≤
      weightedDeg weight fam lo + weightedDeg weight fam hi := by
  have hImp : ∀ setA : Finset (Fin dim),
      lo ∈ shiftMember lo hi fam setA → lo ∈ setA ∨ hi ∈ setA := by
    intro setA hLo
    unfold shiftMember at hLo
    by_cases hIn : shiftSet lo hi setA ∈ fam
    · rw [if_pos hIn] at hLo
      exact Or.inl hLo
    · rw [if_neg hIn] at hLo
      unfold shiftSet at hLo
      by_cases hCond : hi ∈ setA ∧ lo ∉ setA
      · exact Or.inr hCond.1
      · rw [if_neg hCond] at hLo
        exact Or.inl hLo
  have hSub :
      (leftShift lo hi fam).filter (lo ∈ ·) ⊆
        (fam.filter (fun setA => lo ∈ setA ∨ hi ∈ setA)).image (shiftMember lo hi fam) := by
    intro setB hB
    rcases Finset.mem_filter.mp hB with ⟨hShift, hLoB⟩
    rcases Finset.mem_image.mp hShift with ⟨setA, hA, rfl⟩
    exact Finset.mem_image.mpr ⟨setA, Finset.mem_filter.mpr ⟨hA, hImp setA hLoB⟩, rfl⟩
  have hUnion :
      fam.filter (fun setA => lo ∈ setA ∨ hi ∈ setA) =
        fam.filter (lo ∈ ·) ∪ fam.filter (hi ∈ ·) := by
    ext setA
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  unfold weightedDeg weightedSum
  calc
    ∑ setB ∈ (leftShift lo hi fam).filter (lo ∈ ·), weight setB.card
        ≤ ∑ setB ∈ (fam.filter (fun setA => lo ∈ setA ∨ hi ∈ setA)).image (shiftMember lo hi fam),
            weight setB.card :=
          Finset.sum_le_sum_of_subset hSub
    _ = ∑ setA ∈ fam.filter (fun setA => lo ∈ setA ∨ hi ∈ setA),
          weight (shiftMember lo hi fam setA).card := by
          refine Finset.sum_image ?_
          intro setA hA setB hB hEq
          exact shiftMember_injOn lo hi fam (Finset.mem_coe.mpr (Finset.mem_filter.mp hA).1)
            (Finset.mem_coe.mpr (Finset.mem_filter.mp hB).1) hEq
    _ = ∑ setA ∈ fam.filter (lo ∈ ·) ∪ fam.filter (hi ∈ ·), weight setA.card := by
          rw [hUnion]
          refine Finset.sum_congr rfl fun setA _ => by rw [shiftMember_card]
    _ ≤ ∑ setA ∈ fam.filter (lo ∈ ·), weight setA.card +
          ∑ setA ∈ fam.filter (hi ∈ ·), weight setA.card := by
          have hUI := Finset.sum_union_inter (s₁ := fam.filter (lo ∈ ·)) (s₂ := fam.filter (hi ∈ ·))
            (f := fun setA => weight setA.card)
          omega

/-! ### Borg's Cross-Intersection Theorem (Borg 2015, Theorem 2.1) -/

/-- Projection of a subset of `Fin (subDim + 1)` onto `Fin subDim` by dropping the top coordinate. -/
noncomputable def dropTop {subDim : ℕ} (setA : Finset (Fin (subDim + 1))) :
    Finset (Fin subDim) :=
  setA.preimage Fin.castSucc (Fin.castSucc_injective subDim).injOn

/-- Embedding of a subset of `Fin subDim` into `Fin (subDim + 1)` avoiding the top coordinate. -/
def liftSet {subDim : ℕ} (setA : Finset (Fin subDim)) : Finset (Fin (subDim + 1)) :=
  setA.map ⟨Fin.castSucc, Fin.castSucc_injective subDim⟩

/-- Sets in `fam` avoiding the top coordinate, viewed in `Fin subDim`. -/
noncomputable def sliceWithout {subDim : ℕ} (fam : Finset (Finset (Fin (subDim + 1)))) :
    Finset (Finset (Fin subDim)) :=
  (fam.filter (fun setA => Fin.last subDim ∉ setA)).image dropTop

/-- Sets in `fam` containing the top coordinate, with the top coordinate removed. -/
noncomputable def sliceWith {subDim : ℕ} (fam : Finset (Finset (Fin (subDim + 1)))) :
    Finset (Finset (Fin subDim)) :=
  (fam.filter (fun setA => Fin.last subDim ∈ setA)).image dropTop

theorem top_notMem_liftSet {subDim : ℕ} (setA : Finset (Fin subDim)) :
    Fin.last subDim ∉ liftSet setA := by
  simp only [liftSet, Finset.mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨coord, _, hEq⟩
  exact Fin.castSucc_ne_last coord hEq

theorem dropTop_liftSet {subDim : ℕ} (setA : Finset (Fin subDim)) :
    dropTop (liftSet setA) = setA := by
  ext coord
  simp [dropTop, liftSet]

theorem dropTop_insert_top_liftSet {subDim : ℕ} (setA : Finset (Fin subDim)) :
    dropTop (insert (Fin.last subDim) (liftSet setA)) = setA := by
  ext coord
  simp [dropTop, liftSet, Fin.castSucc_ne_last]

theorem liftSet_dropTop_of_notMem {subDim : ℕ} {setA : Finset (Fin (subDim + 1))}
    (hNot : Fin.last subDim ∉ setA) :
    liftSet (dropTop setA) = setA := by
  ext coord
  simp only [liftSet, dropTop, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨sub, hSub, rfl⟩; exact hSub
  · refine Fin.lastCases (fun hMem => absurd hMem hNot) (fun sub hMem => ⟨sub, hMem, rfl⟩) coord

theorem insert_top_liftSet_dropTop_of_mem {subDim : ℕ} {setA : Finset (Fin (subDim + 1))}
    (hMemTop : Fin.last subDim ∈ setA) :
    insert (Fin.last subDim) (liftSet (dropTop setA)) = setA := by
  ext coord
  simp only [Finset.mem_insert, liftSet, dropTop, Finset.mem_map, Finset.mem_preimage,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro (rfl | ⟨sub, hSub, rfl⟩)
    · exact hMemTop
    · exact hSub
  · refine Fin.lastCases (fun _ => Or.inl rfl) (fun sub hMem => Or.inr ⟨sub, hMem, rfl⟩) coord

theorem mem_sliceWithout {subDim : ℕ} (fam : Finset (Finset (Fin (subDim + 1))))
    (setA : Finset (Fin subDim)) :
    setA ∈ sliceWithout fam ↔ liftSet setA ∈ fam := by
  simp only [sliceWithout, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨full, ⟨hFull, hNot⟩, rfl⟩
    rwa [liftSet_dropTop_of_notMem hNot]
  · intro hMem
    exact ⟨liftSet setA, ⟨hMem, top_notMem_liftSet setA⟩, dropTop_liftSet setA⟩

theorem mem_sliceWith {subDim : ℕ} (fam : Finset (Finset (Fin (subDim + 1))))
    (setA : Finset (Fin subDim)) :
    setA ∈ sliceWith fam ↔ insert (Fin.last subDim) (liftSet setA) ∈ fam := by
  simp only [sliceWith, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨full, ⟨hFull, hTop⟩, rfl⟩
    rwa [insert_top_liftSet_dropTop_of_mem hTop]
  · intro hMem
    exact ⟨insert (Fin.last subDim) (liftSet setA),
      ⟨hMem, Finset.mem_insert_self _ _⟩, dropTop_insert_top_liftSet setA⟩

theorem card_eq_sliceWithout_add_sliceWith {subDim : ℕ}
    (fam : Finset (Finset (Fin (subDim + 1)))) :
    fam.card = (sliceWithout fam).card + (sliceWith fam).card := by
  have hDisj :
      Disjoint (fam.filter (fun setA => Fin.last subDim ∉ setA))
        (fam.filter (fun setA => Fin.last subDim ∈ setA)) := by
    refine Finset.disjoint_left.mpr fun setA hL hR =>
      (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hUnion :
      fam.filter (fun setA => Fin.last subDim ∉ setA) ∪
        fam.filter (fun setA => Fin.last subDim ∈ setA) = fam := by
    ext setA
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hPart :
      fam.card =
        (fam.filter (fun setA => Fin.last subDim ∉ setA)).card +
          (fam.filter (fun setA => Fin.last subDim ∈ setA)).card := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion]
  have hCardWithout :
      (sliceWithout fam).card = (fam.filter (fun setA => Fin.last subDim ∉ setA)).card := by
    unfold sliceWithout
    refine Finset.card_image_of_injOn ?_
    intro setA hA setB hB hEq
    have hNotA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hNotB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    rw [← liftSet_dropTop_of_notMem hNotA, ← liftSet_dropTop_of_notMem hNotB, hEq]
  have hCardWith :
      (sliceWith fam).card = (fam.filter (fun setA => Fin.last subDim ∈ setA)).card := by
    unfold sliceWith
    refine Finset.card_image_of_injOn ?_
    intro setA hA setB hB hEq
    have hTopA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hTopB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    rw [← insert_top_liftSet_dropTop_of_mem hTopA, ← insert_top_liftSet_dropTop_of_mem hTopB, hEq]
  rw [hPart, hCardWithout, hCardWith]

theorem card_star_eq_sliceWithout_add_sliceWith {subDim : ℕ} (hPos : 0 < subDim)
    (fam : Finset (Finset (Fin (subDim + 1)))) :
    (fam.filter (⟨0, Nat.lt_succ_of_lt hPos⟩ ∈ ·)).card =
      ((sliceWithout fam).filter (⟨0, hPos⟩ ∈ ·)).card +
        ((sliceWith fam).filter (⟨0, hPos⟩ ∈ ·)).card := by
  have hOriginLift :
      ∀ setA : Finset (Fin subDim),
        (⟨0, Nat.lt_succ_of_lt hPos⟩ : Fin (subDim + 1)) ∈ liftSet setA ↔
          (⟨0, hPos⟩ : Fin subDim) ∈ setA := by
    intro setA
    simp only [liftSet, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨coord, hCoord, hEq⟩
      have hVal : coord.val = 0 := congrArg Fin.val hEq
      have hCEq : coord = ⟨0, hPos⟩ := Fin.ext hVal
      exact hCEq ▸ hCoord
    · intro hMem
      exact ⟨⟨0, hPos⟩, hMem, rfl⟩
  have hOriginNeTop :
      (⟨0, Nat.lt_succ_of_lt hPos⟩ : Fin (subDim + 1)) ≠ Fin.last subDim := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp only [Fin.val_last] at hVal
    omega
  have hStarWithout :
      sliceWithout (fam.filter (⟨0, Nat.lt_succ_of_lt hPos⟩ ∈ ·)) =
        (sliceWithout fam).filter (⟨0, hPos⟩ ∈ ·) := by
    ext setA
    simp only [mem_sliceWithout, Finset.mem_filter, hOriginLift]
  have hStarWith :
      sliceWith (fam.filter (⟨0, Nat.lt_succ_of_lt hPos⟩ ∈ ·)) =
        (sliceWith fam).filter (⟨0, hPos⟩ ∈ ·) := by
    ext setA
    simp only [mem_sliceWith, Finset.mem_filter, Finset.mem_insert, hOriginNeTop, false_or,
      hOriginLift]
  rw [card_eq_sliceWithout_add_sliceWith, hStarWithout, hStarWith]

theorem isHereditary_sliceWithout {subDim : ℕ} {fam : Finset (Finset (Fin (subDim + 1)))}
    (hHer : IsHereditary fam) : IsHereditary (sliceWithout fam) := by
  intro setA hA sub hSub
  rw [mem_sliceWithout] at hA ⊢
  refine hHer (liftSet setA) hA (liftSet sub) ?_
  intro coord hMem
  rcases Finset.mem_map.mp hMem with ⟨idx, hIdx, rfl⟩
  exact Finset.mem_map.mpr ⟨idx, hSub hIdx, rfl⟩

theorem isHereditary_sliceWith {subDim : ℕ} {fam : Finset (Finset (Fin (subDim + 1)))}
    (hHer : IsHereditary fam) : IsHereditary (sliceWith fam) := by
  intro setA hA sub hSub
  rw [mem_sliceWith] at hA ⊢
  refine hHer (insert (Fin.last subDim) (liftSet setA)) hA
    (insert (Fin.last subDim) (liftSet sub)) ?_
  intro coord hMem
  rcases Finset.mem_insert.mp hMem with rfl | hLift
  · exact Finset.mem_insert_self _ _
  · rcases Finset.mem_map.mp hLift with ⟨idx, hIdx, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨idx, hSub hIdx, rfl⟩)

theorem isLeftShifted_sliceWithout {subDim : ℕ} {fam : Finset (Finset (Fin (subDim + 1)))}
    (hShift : IsLeftShifted fam) : IsLeftShifted (sliceWithout fam) := by
  rw [isLeftShifted_iff] at hShift ⊢
  intro lo hi hLt setA hA
  rw [mem_sliceWithout] at hA ⊢
  have hClosed := hShift (Fin.castSucc lo) (Fin.castSucc hi) (Fin.castSucc_lt_castSucc_iff.mpr hLt)
    (liftSet setA) hA
  have hEq : shiftSet (Fin.castSucc lo) (Fin.castSucc hi) (liftSet setA) =
      liftSet (shiftSet lo hi setA) := by
    unfold shiftSet liftSet
    have hMemHi : Fin.castSucc hi ∈ setA.map ⟨Fin.castSucc, Fin.castSucc_injective subDim⟩ ↔
        hi ∈ setA := by simp
    have hMemLo : Fin.castSucc lo ∈ setA.map ⟨Fin.castSucc, Fin.castSucc_injective subDim⟩ ↔
        lo ∈ setA := by simp
    by_cases hCond : hi ∈ setA ∧ lo ∉ setA
    · rw [if_pos ⟨hMemHi.mpr hCond.1, fun h => hCond.2 (hMemLo.mp h)⟩, if_pos hCond]
      ext coord
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨hNe, idx, hIdx, rfl⟩)
        · exact ⟨lo, Or.inl rfl, rfl⟩
        · exact ⟨idx, Or.inr ⟨fun hE => hNe (congrArg Fin.castSucc hE), hIdx⟩, rfl⟩
      · rintro ⟨idx, rfl | ⟨hNe, hIdx⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun hE => hNe (Fin.castSucc_injective subDim hE), idx, hIdx, rfl⟩
    · rw [if_neg (fun h => hCond ⟨hMemHi.mp h.1, fun hL => h.2 (hMemLo.mpr hL)⟩), if_neg hCond]
  rwa [← hEq]

theorem isLeftShifted_sliceWith {subDim : ℕ} {fam : Finset (Finset (Fin (subDim + 1)))}
    (hShift : IsLeftShifted fam) : IsLeftShifted (sliceWith fam) := by
  rw [isLeftShifted_iff] at hShift ⊢
  intro lo hi hLt setA hA
  rw [mem_sliceWith] at hA ⊢
  have hClosed := hShift (Fin.castSucc lo) (Fin.castSucc hi) (Fin.castSucc_lt_castSucc_iff.mpr hLt)
    (insert (Fin.last subDim) (liftSet setA)) hA
  have hEq : shiftSet (Fin.castSucc lo) (Fin.castSucc hi)
      (insert (Fin.last subDim) (liftSet setA)) =
      insert (Fin.last subDim) (liftSet (shiftSet lo hi setA)) := by
    unfold shiftSet liftSet
    have hMemHi : Fin.castSucc hi ∈
        insert (Fin.last subDim) (setA.map ⟨Fin.castSucc, Fin.castSucc_injective subDim⟩) ↔
        hi ∈ setA := by simp [Fin.castSucc_ne_last]
    have hMemLo : Fin.castSucc lo ∈
        insert (Fin.last subDim) (setA.map ⟨Fin.castSucc, Fin.castSucc_injective subDim⟩) ↔
        lo ∈ setA := by simp [Fin.castSucc_ne_last]
    by_cases hCond : hi ∈ setA ∧ lo ∉ setA
    · rw [if_pos ⟨hMemHi.mpr hCond.1, fun h => hCond.2 (hMemLo.mp h)⟩, if_pos hCond]
      ext coord
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨hNe, rfl | ⟨idx, hIdx, rfl⟩⟩)
        · exact Or.inr ⟨lo, Or.inl rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨idx, Or.inr ⟨fun hE => hNe (congrArg Fin.castSucc hE), hIdx⟩, rfl⟩
      · rintro (rfl | ⟨idx, rfl | ⟨hNe, hIdx⟩, rfl⟩)
        · exact Or.inr ⟨(Fin.castSucc_ne_last hi).symm, Or.inl rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun hE => hNe (Fin.castSucc_injective subDim hE), Or.inr ⟨idx, hIdx, rfl⟩⟩
    · rw [if_neg (fun h => hCond ⟨hMemHi.mp h.1, fun hL => h.2 (hMemLo.mpr hL)⟩), if_neg hCond]
  rwa [← hEq]

theorem sliceWithout_subset {subDim : ℕ} {fam ambient : Finset (Finset (Fin (subDim + 1)))}
    (hSub : fam ⊆ ambient) : sliceWithout fam ⊆ sliceWithout ambient := by
  intro setA hA
  rw [mem_sliceWithout] at hA ⊢
  exact hSub hA

theorem sliceWith_subset {subDim : ℕ} {fam ambient : Finset (Finset (Fin (subDim + 1)))}
    (hSub : fam ⊆ ambient) : sliceWith fam ⊆ sliceWith ambient := by
  intro setA hA
  rw [mem_sliceWith] at hA ⊢
  exact hSub hA

/-- Borg's hereditary base lemma (Borg 2015, Lemma 3.1): if `baseSet` is an inclusion-maximal
member of a hereditary family `fam` that avoids `coord`, then strictly fewer than half the sets
of `fam` contain `coord`. -/
theorem double_star_lt_card_of_maximal_missing {dim : ℕ} {fam : Finset (Finset (Fin dim))}
    {baseSet : Finset (Fin dim)} {coord : Fin dim}
    (hHer : IsHereditary fam) (hBase : baseSet ∈ fam) (hMiss : coord ∉ baseSet)
    (hMax : ∀ sup ∈ fam, baseSet ⊆ sup → sup = baseSet) :
    2 * (fam.filter (coord ∈ ·)).card < fam.card := by
  set star := fam.filter (coord ∈ ·)
  set avoid := fam.filter (coord ∉ ·)
  have hDisj : Disjoint star avoid :=
    Finset.disjoint_left.mpr fun setA hS hA => (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hS).2
  have hUnion : star ∪ avoid = fam := by
    ext setA
    simp only [star, avoid, Finset.mem_union, Finset.mem_filter]
    tauto
  have hPart : fam.card = star.card + avoid.card := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion]
  have hImgSub : star.image (fun setA => setA.erase coord) ⊆ avoid := by
    intro setB hB
    rcases Finset.mem_image.mp hB with ⟨setA, hA, rfl⟩
    rcases Finset.mem_filter.mp hA with ⟨hAFam, _⟩
    exact Finset.mem_filter.mpr ⟨hHer setA hAFam _ (Finset.erase_subset coord setA),
      Finset.notMem_erase coord setA⟩
  have hNotInImg : baseSet ∉ star.image (fun setA => setA.erase coord) := by
    intro hIn
    rcases Finset.mem_image.mp hIn with ⟨setA, hA, hEq⟩
    rcases Finset.mem_filter.mp hA with ⟨hAFam, hCoordA⟩
    have hSub : baseSet ⊆ setA := hEq ▸ Finset.erase_subset coord setA
    have hEqBase : setA = baseSet := hMax setA hAFam hSub
    exact hMiss (hEqBase ▸ hCoordA)
  have hStrictSub : star.image (fun setA => setA.erase coord) ⊂ avoid :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hImgSub, fun hEq =>
      hNotInImg (hEq ▸ Finset.mem_filter.mpr ⟨hBase, hMiss⟩)⟩
  have hCardImg : (star.image (fun setA => setA.erase coord)).card = star.card := by
    refine Finset.card_image_of_injOn ?_
    intro setA hA setB hB hEq
    dsimp only at hEq
    have hCoordA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hCoordB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    have hIns : insert coord (setA.erase coord) = insert coord (setB.erase coord) := by rw [hEq]
    rwa [Finset.insert_erase hCoordA, Finset.insert_erase hCoordB] at hIns
  have hLt : star.card < avoid.card := by
    rw [← hCardImg]
    exact Finset.card_lt_card hStrictSub
  omega

/-- Helper for Borg's base-dichotomy: if a compressed hereditary family has equal slice-star sizes
with `0 < starWithout = starWith`, then it must contain `Finset.univ`. -/
theorem univ_mem_of_star_slices_eq {subDim : ℕ} (hPos : 0 < subDim)
    {ambient : Finset (Finset (Fin (subDim + 1)))}
    (hHer : IsHereditary ambient) (hShift : IsLeftShifted ambient)
    (hStarPos : 0 < ((sliceWith ambient).filter (⟨0, hPos⟩ ∈ ·)).card)
    (hStarEq :
      ((sliceWithout ambient).filter (⟨0, hPos⟩ ∈ ·)).card =
        ((sliceWith ambient).filter (⟨0, hPos⟩ ∈ ·)).card) :
    Finset.univ ∈ ambient := by
  by_contra hNotUniv
  set origin : Fin (subDim + 1) := ⟨0, Nat.lt_succ_of_lt hPos⟩
  set topCoord : Fin (subDim + 1) := Fin.last subDim
  have hOriginNeTop : origin ≠ topCoord := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp only [origin, topCoord, Fin.val_last] at hVal
    omega
  set topStar := ambient.filter (fun setA => origin ∈ setA ∧ topCoord ∈ setA)
  have hTopStarCard : topStar.card = ((sliceWith ambient).filter (⟨0, hPos⟩ ∈ ·)).card := by
    have hImg : (sliceWith ambient).filter (⟨0, hPos⟩ ∈ ·) = topStar.image dropTop := by
      ext setA
      simp only [Finset.mem_filter, mem_sliceWith, Finset.mem_image, topStar]
      constructor
      · rintro ⟨hMem, hOrigSub⟩
        refine ⟨insert topCoord (liftSet setA), ⟨hMem, ?_, Finset.mem_insert_self _ _⟩,
          dropTop_insert_top_liftSet setA⟩
        refine Finset.mem_insert_of_mem ?_
        exact Finset.mem_map.mpr ⟨⟨0, hPos⟩, hOrigSub, rfl⟩
      · rintro ⟨full, ⟨hFull, hOrigFull, hTopFull⟩, rfl⟩
        refine ⟨by rwa [insert_top_liftSet_dropTop_of_mem hTopFull], ?_⟩
        exact Finset.mem_preimage.mpr hOrigFull
    rw [hImg]
    refine (Finset.card_image_of_injOn ?_).symm
    intro setA hA setB hB hEq
    have hTopA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2.2
    have hTopB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2.2
    rw [← insert_top_liftSet_dropTop_of_mem hTopA, ← insert_top_liftSet_dropTop_of_mem hTopB, hEq]
  have hTopStarNonempty : topStar.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨maxTop, hMaxTopMem, hMaxTopCard⟩ := Finset.exists_max_image topStar Finset.card hTopStarNonempty
  have hMaxTopAmb : maxTop ∈ ambient := (Finset.mem_filter.mp hMaxTopMem).1
  have hMaxTopOrig : origin ∈ maxTop := (Finset.mem_filter.mp hMaxTopMem).2.1
  have hMaxTopHasTop : topCoord ∈ maxTop := (Finset.mem_filter.mp hMaxTopMem).2.2
  have hMissExists : ∃ miss : Fin (subDim + 1), miss ∉ maxTop := by
    by_contra hAll
    push Not at hAll
    have hEqUniv : maxTop = Finset.univ := Finset.eq_univ_iff_forall.mpr hAll
    exact hNotUniv (hEqUniv ▸ hMaxTopAmb)
  obtain ⟨miss, hMissNot⟩ := hMissExists
  have hMissLtTop : miss < topCoord := by
    have hNe : miss ≠ topCoord := fun hEq => hMissNot (hEq ▸ hMaxTopHasTop)
    exact lt_of_le_of_ne (Fin.le_last miss) hNe
  set shiftedTop := shiftSet miss topCoord maxTop
  have hShiftedEq : shiftedTop = insert miss (maxTop.erase topCoord) := by
    unfold shiftedTop shiftSet
    rw [if_pos ⟨hMaxTopHasTop, hMissNot⟩]
  have hShiftedAmb : shiftedTop ∈ ambient :=
    (isLeftShifted_iff ambient).mp hShift miss topCoord hMissLtTop maxTop hMaxTopAmb
  have hShiftedOrig : origin ∈ shiftedTop := by
    rw [hShiftedEq]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hOriginNeTop, hMaxTopOrig⟩)
  set supCands := ambient.filter (shiftedTop ⊆ ·)
  have hSupNonempty : supCands.Nonempty := ⟨shiftedTop, Finset.mem_filter.mpr ⟨hShiftedAmb, le_rfl⟩⟩
  obtain ⟨maxOut, hMaxOutMem, hMaxOutCard⟩ := Finset.exists_max_image supCands Finset.card hSupNonempty
  have hMaxOutAmb : maxOut ∈ ambient := (Finset.mem_filter.mp hMaxOutMem).1
  have hMaxOutSup : shiftedTop ⊆ maxOut := (Finset.mem_filter.mp hMaxOutMem).2
  have hTopNotOut : topCoord ∉ maxOut := by
    intro hTopInOut
    have hSubMaxTop : maxTop ⊆ maxOut := by
      intro coord hCoord
      by_cases hIsTop : coord = topCoord
      · exact hIsTop ▸ hTopInOut
      · exact hMaxOutSup (hShiftedEq ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hIsTop, hCoord⟩))
    have hMissInOut : miss ∈ maxOut := hMaxOutSup (hShiftedEq ▸ Finset.mem_insert_self _ _)
    have hOutInTopStar : maxOut ∈ topStar :=
      Finset.mem_filter.mpr ⟨hMaxOutAmb, hMaxOutSup hShiftedOrig, hTopInOut⟩
    have hCardLe : maxOut.card ≤ maxTop.card := hMaxTopCard maxOut hOutInTopStar
    have hStrictCard : maxTop.card < maxOut.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSubMaxTop, fun hEq =>
        hMissNot (hEq ▸ hMissInOut)⟩)
    omega
  set starAmb := ambient.filter (origin ∈ ·)
  set linkAmb := starAmb.image (fun setA => setA.erase origin)
  have hLinkHer : IsHereditary linkAmb := by
    intro setA hA sub hSub
    rcases Finset.mem_image.mp hA with ⟨full, hFull, rfl⟩
    rcases Finset.mem_filter.mp hFull with ⟨hFullAmb, hOrigFull⟩
    have hInsSub : insert origin sub ⊆ full := by
      intro coord hCoord
      rcases Finset.mem_insert.mp hCoord with rfl | hSubMem
      · exact hOrigFull
      · exact Finset.mem_of_mem_erase (hSub hSubMem)
    have hOrigNotSub : origin ∉ sub := fun hIn =>
      Finset.notMem_erase origin full (hSub hIn)
    exact Finset.mem_image.mpr ⟨insert origin sub,
      Finset.mem_filter.mpr ⟨hHer full hFullAmb _ hInsSub, Finset.mem_insert_self _ _⟩,
      Finset.erase_insert hOrigNotSub⟩
  have hBaseLink : maxOut.erase origin ∈ linkAmb :=
    Finset.mem_image.mpr ⟨maxOut, Finset.mem_filter.mpr ⟨hMaxOutAmb, hMaxOutSup hShiftedOrig⟩, rfl⟩
  have hTopNotBase : topCoord ∉ maxOut.erase origin := fun hIn =>
    hTopNotOut (Finset.mem_of_mem_erase hIn)
  have hBaseMax : ∀ sup ∈ linkAmb, maxOut.erase origin ⊆ sup → sup = maxOut.erase origin := by
    intro sup hSup hSub
    rcases Finset.mem_image.mp hSup with ⟨full, hFull, rfl⟩
    rcases Finset.mem_filter.mp hFull with ⟨hFullAmb, hOrigFull⟩
    have hMaxOutSubFull : maxOut ⊆ full := by
      intro coord hCoord
      by_cases hIsOrig : coord = origin
      · exact hIsOrig ▸ hOrigFull
      · exact Finset.mem_of_mem_erase (hSub (Finset.mem_erase.mpr ⟨hIsOrig, hCoord⟩))
    have hFullInCands : full ∈ supCands :=
      Finset.mem_filter.mpr ⟨hFullAmb, hMaxOutSup.trans hMaxOutSubFull⟩
    have hCardLe : full.card ≤ maxOut.card := hMaxOutCard full hFullInCands
    have hEqFull : full = maxOut := (Finset.eq_of_subset_of_card_le hMaxOutSubFull hCardLe).symm
    rw [hEqFull]
  have hStrictHalf :=
    double_star_lt_card_of_maximal_missing hLinkHer hBaseLink hTopNotBase hBaseMax
  have hLinkCard : linkAmb.card = starAmb.card := by
    refine Finset.card_image_of_injOn ?_
    intro setA hA setB hB hEq
    dsimp only at hEq
    have hOrigA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hOrigB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    have hIns : insert origin (setA.erase origin) = insert origin (setB.erase origin) := by rw [hEq]
    rwa [Finset.insert_erase hOrigA, Finset.insert_erase hOrigB] at hIns
  have hLinkTopCard : (linkAmb.filter (topCoord ∈ ·)).card = topStar.card := by
    have hEqImg : linkAmb.filter (topCoord ∈ ·) = topStar.image (fun setA => setA.erase origin) := by
      ext setB
      simp only [Finset.mem_filter, linkAmb, starAmb, topStar, Finset.mem_image]
      constructor
      · rintro ⟨⟨full, ⟨hFull, hOrig⟩, rfl⟩, hTopErase⟩
        exact ⟨full, ⟨hFull, hOrig, Finset.mem_of_mem_erase hTopErase⟩, rfl⟩
      · rintro ⟨full, ⟨hFull, hOrig, hTop⟩, rfl⟩
        exact ⟨⟨full, ⟨hFull, hOrig⟩, rfl⟩, Finset.mem_erase.mpr ⟨hOriginNeTop.symm, hTop⟩⟩
    rw [hEqImg]
    refine Finset.card_image_of_injOn ?_
    intro setA hA setB hB hEq
    dsimp only at hEq
    have hOrigA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2.1
    have hOrigB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2.1
    have hIns : insert origin (setA.erase origin) = insert origin (setB.erase origin) := by rw [hEq]
    rwa [Finset.insert_erase hOrigA, Finset.insert_erase hOrigB] at hIns
  have hStarCard : starAmb.card =
      ((sliceWithout ambient).filter (⟨0, hPos⟩ ∈ ·)).card +
        ((sliceWith ambient).filter (⟨0, hPos⟩ ∈ ·)).card :=
    card_star_eq_sliceWithout_add_sliceWith hPos ambient
  omega

/-- Helper showing that a nonempty compressed hereditary family containing a nonempty set has a
nonempty `sliceWithout` star at coordinate `0`. -/
theorem sliceWithout_star_pos_of_nonempty_member {subDim : ℕ} (hPos : 0 < subDim)
    {ambient : Finset (Finset (Fin (subDim + 1)))}
    (hHer : IsHereditary ambient) (hShift : IsLeftShifted ambient)
    (hExNonempty : ∃ setA ∈ ambient, setA.Nonempty) :
    0 < ((sliceWithout ambient).filter (⟨0, hPos⟩ ∈ ·)).card := by
  obtain ⟨setA, hA, coord, hCoord⟩ := hExNonempty
  set origin : Fin (subDim + 1) := ⟨0, Nat.lt_succ_of_lt hPos⟩
  have hSingle : ({coord} : Finset (Fin (subDim + 1))) ∈ ambient :=
    hHer setA hA {coord} (Finset.singleton_subset_iff.mpr hCoord)
  have hOriginSingle : ({origin} : Finset (Fin (subDim + 1))) ∈ ambient := by
    by_cases hEq : coord = origin
    · exact hEq ▸ hSingle
    · have hLt : origin < coord := lt_of_le_of_ne (Fin.zero_le coord) (Ne.symm hEq)
      have hSh := (isLeftShifted_iff ambient).mp hShift origin coord hLt {coord} hSingle
      have hShEq : shiftSet origin coord ({coord} : Finset (Fin (subDim + 1))) = {origin} := by
        unfold shiftSet
        rw [if_pos ⟨Finset.mem_singleton_self coord, fun h => hEq (Finset.mem_singleton.mp h).symm⟩]
        simp
      rwa [hShEq] at hSh
  have hInWithout : ({⟨0, hPos⟩} : Finset (Fin subDim)) ∈
      (sliceWithout ambient).filter (⟨0, hPos⟩ ∈ ·) := by
    refine Finset.mem_filter.mpr ⟨?_, Finset.mem_singleton_self _⟩
    rw [mem_sliceWithout]
    simpa [liftSet, origin] using hOriginSingle
  exact Finset.card_pos.mpr ⟨{⟨0, hPos⟩}, hInWithout⟩

/-- Pure integer-arithmetic core of the odd-defect branch in Borg's proof (Borg 2015, eqs. 6.1–9). -/
theorem borg_odd_algebra
    {cardA cardB aOut aIn bOut bIn gOut gIn hOut hIn : ℕ}
    (hBOutPos : 1 ≤ bOut) (hBInPos : 1 ≤ bIn)
    (hSumA : cardA = aOut + aIn + 1) (hSumB : cardB + 1 = bOut + bIn)
    (hP_OO : aOut * bOut ≤ gOut * hOut)
    (hP_OI : aOut * bIn ≤ gOut * hIn)
    (hP_IO : aIn * bOut ≤ gIn * hOut)
    (hP_II : aIn * bIn ≤ gIn * hIn)
    (hQ_OO : (aOut + 1) * (bOut - 1) ≤ gOut * hOut)
    (hQ_OI : (aOut + 1) * (bIn - 1) ≤ gOut * hIn)
    (hQ_IO : (aIn + 1) * (bOut - 1) ≤ gIn * hOut)
    (hQ_II : (aIn + 1) * (bIn - 1) ≤ gIn * hIn) :
    cardA * cardB ≤ (gOut + gIn) * (hOut + hIn) ∨
      (aOut = aIn ∧ bOut = bIn ∧
        aOut * bOut = gOut * hOut ∧ aOut * bIn = gOut * hIn ∧
        aIn * bOut = gIn * hOut ∧ aIn * bIn = gIn * hIn) := by
  have hP_OOz : (aOut : ℤ) * bOut ≤ (gOut : ℤ) * hOut := by exact_mod_cast hP_OO
  have hP_OIz : (aOut : ℤ) * bIn ≤ (gOut : ℤ) * hIn := by exact_mod_cast hP_OI
  have hP_IOz : (aIn : ℤ) * bOut ≤ (gIn : ℤ) * hOut := by exact_mod_cast hP_IO
  have hP_IIz : (aIn : ℤ) * bIn ≤ (gIn : ℤ) * hIn := by exact_mod_cast hP_II
  have hQ_OOz : ((aOut : ℤ) + 1) * ((bOut : ℤ) - 1) ≤ (gOut : ℤ) * hOut := by
    have hC : (((aOut + 1) * (bOut - 1) : ℕ) : ℤ) ≤ ((gOut * hOut : ℕ) : ℤ) := by
      exact_mod_cast hQ_OO
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hBOutPos, Nat.cast_one,
      Nat.cast_mul] at hC
    exact hC
  have hQ_OIz : ((aOut : ℤ) + 1) * ((bIn : ℤ) - 1) ≤ (gOut : ℤ) * hIn := by
    have hC : (((aOut + 1) * (bIn - 1) : ℕ) : ℤ) ≤ ((gOut * hIn : ℕ) : ℤ) := by
      exact_mod_cast hQ_OI
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hBInPos, Nat.cast_one,
      Nat.cast_mul] at hC
    exact hC
  have hQ_IOz : ((aIn : ℤ) + 1) * ((bOut : ℤ) - 1) ≤ (gIn : ℤ) * hOut := by
    have hC : (((aIn + 1) * (bOut - 1) : ℕ) : ℤ) ≤ ((gIn * hOut : ℕ) : ℤ) := by
      exact_mod_cast hQ_IO
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hBOutPos, Nat.cast_one,
      Nat.cast_mul] at hC
    exact hC
  have hQ_IIz : ((aIn : ℤ) + 1) * ((bIn : ℤ) - 1) ≤ (gIn : ℤ) * hIn := by
    have hC : (((aIn + 1) * (bIn - 1) : ℕ) : ℤ) ≤ ((gIn * hIn : ℕ) : ℤ) := by
      exact_mod_cast hQ_II
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hBInPos, Nat.cast_one,
      Nat.cast_mul] at hC
    exact hC
  have hSumAz : (cardA : ℤ) = (aOut : ℤ) + aIn + 1 := by exact_mod_cast hSumA
  have hSumBz : (cardB : ℤ) = (bOut : ℤ) + bIn - 1 := by
    have hC : (cardB : ℤ) + 1 = (bOut : ℤ) + bIn := by exact_mod_cast hSumB
    linarith
  have hTarget :
      ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) =
        (gOut : ℤ) * hOut + gOut * hIn + gIn * hOut + gIn * hIn := by ring
  by_cases hGt : cardB < cardA
  · left
    have hGtz : (cardB : ℤ) + 1 ≤ cardA := by exact_mod_cast hGt
    have hId :
        (cardA : ℤ) * cardB =
          (aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn +
            ((cardB : ℤ) + 1 - cardA) := by
      rw [hSumAz, hSumBz]; ring
    have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
      rw [hTarget]; linarith
    exact_mod_cast hZ
  · by_cases hLt : cardA < cardB
    · left
      have hLtz : (cardA : ℤ) + 1 ≤ cardB := by exact_mod_cast hLt
      have hId :
          (cardA : ℤ) * cardB =
            ((aOut : ℤ) + 1) * ((bOut : ℤ) - 1) + ((aOut : ℤ) + 1) * ((bIn : ℤ) - 1) +
              ((aIn : ℤ) + 1) * ((bOut : ℤ) - 1) + ((aIn : ℤ) + 1) * ((bIn : ℤ) - 1) +
              ((cardA : ℤ) + 1 - cardB) := by
        rw [hSumAz, hSumBz]; ring
      have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
        rw [hTarget]; linarith
      exact_mod_cast hZ
    · have hEqCard : cardA = cardB := by omega
      have hEqCardz : (cardA : ℤ) = cardB := by exact_mod_cast hEqCard
      have hDiffAB : (bOut : ℤ) + bIn - 2 = (aOut : ℤ) + aIn := by linarith
      have hProdP :
          (cardA : ℤ) * cardB - 1 =
            (aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn := by
        calc
          (cardA : ℤ) * cardB - 1 = ((cardA : ℤ) - 1) * ((cardB : ℤ) + 1) := by
            rw [hEqCardz]; ring
          _ = ((aOut : ℤ) + aIn) * ((bOut : ℤ) + bIn) := by
            rw [hSumAz, hSumBz]; ring
          _ = (aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn := by ring
      by_cases hANe : aOut ≠ aIn
      · left
        rcases lt_or_gt_of_ne hANe with hALt | hAGt
        · have hALtz : (aOut : ℤ) + 1 ≤ aIn := by exact_mod_cast hALt
          have hId :
              ((aOut : ℤ) + 1) * ((bOut : ℤ) - 1) + ((aOut : ℤ) + 1) * ((bIn : ℤ) - 1) +
                (aIn : ℤ) * bOut + (aIn : ℤ) * bIn =
              ((aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn) +
                ((bOut : ℤ) + bIn - 2) - 2 * aOut := by ring
          have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
            rw [hTarget]; linarith
          exact_mod_cast hZ
        · have hAGtz : (aIn : ℤ) + 1 ≤ aOut := by exact_mod_cast hAGt
          have hId :
              (aOut : ℤ) * bOut + (aOut : ℤ) * bIn +
                ((aIn : ℤ) + 1) * ((bOut : ℤ) - 1) + ((aIn : ℤ) + 1) * ((bIn : ℤ) - 1) =
              ((aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn) +
                ((bOut : ℤ) + bIn - 2) - 2 * aIn := by ring
          have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
            rw [hTarget]; linarith
          exact_mod_cast hZ
      · by_cases hBNe : bOut ≠ bIn
        · left
          rcases lt_or_gt_of_ne hBNe with hBLt | hBGt
          · have hBLtz : (bOut : ℤ) + 1 ≤ bIn := by exact_mod_cast hBLt
            have hId :
                (aOut : ℤ) * bOut + ((aOut : ℤ) + 1) * ((bIn : ℤ) - 1) +
                  (aIn : ℤ) * bOut + ((aIn : ℤ) + 1) * ((bIn : ℤ) - 1) =
                ((aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn) +
                  (2 * bIn - ((aOut : ℤ) + aIn) - 2) := by ring
            have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
              rw [hTarget]; linarith
            exact_mod_cast hZ
          · have hBGtz : (bIn : ℤ) + 1 ≤ bOut := by exact_mod_cast hBGt
            have hId :
                ((aOut : ℤ) + 1) * ((bOut : ℤ) - 1) + (aOut : ℤ) * bIn +
                  ((aIn : ℤ) + 1) * ((bOut : ℤ) - 1) + (aIn : ℤ) * bIn =
                ((aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn) +
                  (2 * bOut - ((aOut : ℤ) + aIn) - 2) := by ring
            have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
              rw [hTarget]; linarith
            exact_mod_cast hZ
        · have hAEq : aOut = aIn := by omega
          have hBEq : bOut = bIn := by omega
          by_cases hStrict :
              aOut * bOut + aOut * bIn + aIn * bOut + aIn * bIn <
                gOut * hOut + gOut * hIn + gIn * hOut + gIn * hIn
          · left
            have hSz :
                (aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn + 1 ≤
                  gOut * hOut + gOut * hIn + gIn * hOut + gIn * hIn := by
              exact_mod_cast hStrict
            have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
              rw [hTarget]; linarith
            exact_mod_cast hZ
          · right
            refine ⟨hAEq, hBEq, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mul_le_sq_of_add_le_double {left right half : ℕ}
    (hAdd : left + right ≤ 2 * half) : left * right ≤ half * half := by
  have hFour : 4 * (left * right) ≤ (left + right) * (left + right) := by
    have hZ : (4 : ℤ) * (left * right) ≤ ((left : ℤ) + right) * ((left : ℤ) + right) := by
      have hSq : (0 : ℤ) ≤ ((left : ℤ) - right) * ((left : ℤ) - right) := mul_self_nonneg _
      linarith
    exact_mod_cast hZ
  have hSqLe : (left + right) * (left + right) ≤ (2 * half) * (2 * half) :=
    Nat.mul_le_mul hAdd hAdd
  have hScaled : 4 * (left * right) ≤ 4 * (half * half) := by
    calc
      4 * (left * right) ≤ (left + right) * (left + right) := hFour
      _ ≤ (2 * half) * (2 * half) := hSqLe
      _ = 4 * (half * half) := by ring
  exact Nat.le_of_mul_le_mul_left hScaled (by omega)

/-- **Borg's Cross-Intersection Theorem** (Borg 2015, Theorem 2.1): for compressed hereditary
families `ambientA, ambientB ⊆ 2^{Fin dim}` (`dim ≥ 1`) and cross-intersecting `famA ⊆ ambientA`,
`famB ⊆ ambientB`, the product `famA.card * famB.card` is bounded by the product of their stars
at coordinate `0`. -/
theorem borg_hereditary_compressed :
    ∀ {dim : ℕ} (hDim : 1 ≤ dim)
      {ambientA ambientB famA famB : Finset (Finset (Fin dim))},
      IsHereditary ambientA → IsLeftShifted ambientA →
      IsHereditary ambientB → IsLeftShifted ambientB →
      famA ⊆ ambientA → famB ⊆ ambientB →
      CrossIntersecting famA famB →
      famA.card * famB.card ≤
        (ambientA.filter (⟨0, hDim⟩ ∈ ·)).card * (ambientB.filter (⟨0, hDim⟩ ∈ ·)).card := by
  intro dim
  induction dim with
  | zero =>
      intro hDim
      omega
  | succ subDim ih =>
      intro hDim ambientA ambientB famA famB hHerA hShiftA hHerB hShiftB hSubA hSubB hCross
      by_cases hSubEmpty : subDim = 0
      · subst hSubEmpty
        by_cases hEmptyA : famA = ∅
        · simp [hEmptyA]
        · by_cases hEmptyB : famB = ∅
          · simp [hEmptyB]
          · have hNoEmptyA : ∅ ∉ famA :=
              not_empty_mem_of_crossIntersecting hCross (Finset.nonempty_iff_ne_empty.mpr hEmptyB)
            have hNoEmptyB : ∅ ∉ famB :=
              not_empty_mem_of_crossIntersecting (crossIntersecting_symm hCross)
                (Finset.nonempty_iff_ne_empty.mpr hEmptyA)
            have hSubStarA : famA ⊆ ambientA.filter (⟨0, hDim⟩ ∈ ·) := by
              intro setA hA
              refine Finset.mem_filter.mpr ⟨hSubA hA, ?_⟩
              obtain ⟨coord, hCoord⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hE => hNoEmptyA (hE ▸ hA))
              have hEq : coord = ⟨0, hDim⟩ := Fin.eq_zero coord
              exact hEq ▸ hCoord
            have hSubStarB : famB ⊆ ambientB.filter (⟨0, hDim⟩ ∈ ·) := by
              intro setB hB
              refine Finset.mem_filter.mpr ⟨hSubB hB, ?_⟩
              obtain ⟨coord, hCoord⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hE => hNoEmptyB (hE ▸ hB))
              have hEq : coord = ⟨0, hDim⟩ := Fin.eq_zero coord
              exact hEq ▸ hCoord
            exact Nat.mul_le_mul (Finset.card_le_card hSubStarA) (Finset.card_le_card hSubStarB)
      · have hSubPos : 0 < subDim := Nat.pos_of_ne_zero hSubEmpty
        have hSubGe : 1 ≤ subDim := hSubPos
        -- Reduce to left-shifted `famA` and `famB`.
        obtain ⟨shA, shB, hShSubA, hShSubB, hLsA, hLsB, hShCross, hCardShA, hCardShB⟩ :=
          exists_isLeftShifted_pair_of_crossIntersecting hSubA hSubB hShiftA hShiftB hCross
        rw [← hCardShA, ← hCardShB]
        clear hSubA hSubB hCross hCardShA hCardShB famA famB
        -- Handle degenerate empty/singleton ambient cases.
        by_cases hDegen : shA = ∅ ∨ shB = ∅
        · rcases hDegen with rfl | rfl <;> simp
        push Not at hDegen
        have hNonemptyA : shA.Nonempty := hDegen.1
        have hNonemptyB : shB.Nonempty := hDegen.2
        have hAmbANonemptySet : ∃ setA ∈ ambientA, setA.Nonempty := by
          obtain ⟨setA, hA⟩ := hNonemptyA
          have hNotE : setA ≠ ∅ := fun hE =>
            not_empty_mem_of_crossIntersecting hShCross hNonemptyB (hE ▸ hA)
          exact ⟨setA, hShSubA hA, Finset.nonempty_iff_ne_empty.mpr hNotE⟩
        have hAmbBNonemptySet : ∃ setB ∈ ambientB, setB.Nonempty := by
          obtain ⟨setB, hB⟩ := hNonemptyB
          have hNotE : setB ≠ ∅ := fun hE =>
            not_empty_mem_of_crossIntersecting (crossIntersecting_symm hShCross) hNonemptyA (hE ▸ hB)
          exact ⟨setB, hShSubB hB, Finset.nonempty_iff_ne_empty.mpr hNotE⟩
        -- Slice all four families on `Fin.last subDim`.
        set ambAOut := sliceWithout ambientA
        set ambAIn := sliceWith ambientA
        set ambBOut := sliceWithout ambientB
        set ambBIn := sliceWith ambientB
        set famAOut := sliceWithout shA
        set famAIn := sliceWith shA
        set famBOut := sliceWithout shB
        set famBIn := sliceWith shB
        have hHerAOut := isHereditary_sliceWithout hHerA
        have hHerAIn := isHereditary_sliceWith hHerA
        have hHerBOut := isHereditary_sliceWithout hHerB
        have hHerBIn := isHereditary_sliceWith hHerB
        have hLsAmbAOut := isLeftShifted_sliceWithout hShiftA
        have hLsAmbAIn := isLeftShifted_sliceWith hShiftA
        have hLsAmbBOut := isLeftShifted_sliceWithout hShiftB
        have hLsAmbBIn := isLeftShifted_sliceWith hShiftB
        have hSubAOut : famAOut ⊆ ambAOut := sliceWithout_subset hShSubA
        have hSubAIn : famAIn ⊆ ambAIn := sliceWith_subset hShSubA
        have hSubBOut : famBOut ⊆ ambBOut := sliceWithout_subset hShSubB
        have hSubBIn : famBIn ⊆ ambBIn := sliceWith_subset hShSubB
        have hCardA : shA.card = famAOut.card + famAIn.card :=
          card_eq_sliceWithout_add_sliceWith shA
        have hCardB : shB.card = famBOut.card + famBIn.card :=
          card_eq_sliceWithout_add_sliceWith shB
        set gOut := (ambAOut.filter (⟨0, hSubPos⟩ ∈ ·)).card
        set gIn := (ambAIn.filter (⟨0, hSubPos⟩ ∈ ·)).card
        set hOut := (ambBOut.filter (⟨0, hSubPos⟩ ∈ ·)).card
        set hIn := (ambBIn.filter (⟨0, hSubPos⟩ ∈ ·)).card
        have hStarA : (ambientA.filter (⟨0, hDim⟩ ∈ ·)).card = gOut + gIn :=
          card_star_eq_sliceWithout_add_sliceWith hSubPos ambientA
        have hStarB : (ambientB.filter (⟨0, hDim⟩ ∈ ·)).card = hOut + hIn :=
          card_star_eq_sliceWithout_add_sliceWith hSubPos ambientB
        -- Three slice pairs are automatically cross-intersecting.
        have hCrossOutOut : CrossIntersecting famAOut famBOut := by
          intro setA hA setB hB
          rw [mem_sliceWithout] at hA hB
          obtain ⟨coord, hCoord⟩ := hShCross _ hA _ hB
          rcases Finset.mem_inter.mp hCoord with ⟨hCA, hCB⟩
          rcases Finset.mem_map.mp hCA with ⟨idx, hIdxA, rfl⟩
          have hIdxB : idx ∈ setB := by
            rcases Finset.mem_map.mp hCB with ⟨idxB, hIdxB, hEq⟩
            exact (Fin.castSucc_injective subDim hEq) ▸ hIdxB
          exact ⟨idx, Finset.mem_inter.mpr ⟨hIdxA, hIdxB⟩⟩
        have hCrossOutIn : CrossIntersecting famAOut famBIn := by
          intro setA hA setB hB
          rw [mem_sliceWithout] at hA
          rw [mem_sliceWith] at hB
          obtain ⟨coord, hCoord⟩ := hShCross _ hA _ hB
          rcases Finset.mem_inter.mp hCoord with ⟨hCA, hCB⟩
          rcases Finset.mem_map.mp hCA with ⟨idx, hIdxA, rfl⟩
          rcases Finset.mem_insert.mp hCB with hEqTop | hLiftB
          · exact absurd hEqTop (Fin.castSucc_ne_last idx)
          · rcases Finset.mem_map.mp hLiftB with ⟨idxB, hIdxB, hEq⟩
            exact ⟨idx, Finset.mem_inter.mpr ⟨hIdxA, (Fin.castSucc_injective subDim hEq) ▸ hIdxB⟩⟩
        have hCrossInOut : CrossIntersecting famAIn famBOut := by
          intro setA hA setB hB
          rw [mem_sliceWith] at hA
          rw [mem_sliceWithout] at hB
          obtain ⟨coord, hCoord⟩ := hShCross _ hA _ hB
          rcases Finset.mem_inter.mp hCoord with ⟨hCA, hCB⟩
          rcases Finset.mem_map.mp hCB with ⟨idx, hIdxB, rfl⟩
          rcases Finset.mem_insert.mp hCA with hEqTop | hLiftA
          · exact absurd hEqTop (Fin.castSucc_ne_last idx)
          · rcases Finset.mem_map.mp hLiftA with ⟨idxA, hIdxA, hEq⟩
            exact ⟨idx, Finset.mem_inter.mpr ⟨(Fin.castSucc_injective subDim hEq) ▸ hIdxA, hIdxB⟩⟩
        -- Easy branch: `famAIn` and `famBIn` are also cross-intersecting.
        by_cases hCrossInIn : CrossIntersecting famAIn famBIn
        · have hBndOO := ih hSubGe hHerAOut hLsAmbAOut hHerBOut hLsAmbBOut hSubAOut hSubBOut hCrossOutOut
          have hBndOI := ih hSubGe hHerAOut hLsAmbAOut hHerBIn hLsAmbBIn hSubAOut hSubBIn hCrossOutIn
          have hBndIO := ih hSubGe hHerAIn hLsAmbAIn hHerBOut hLsAmbBOut hSubAIn hSubBOut hCrossInOut
          have hBndII := ih hSubGe hHerAIn hLsAmbAIn hHerBIn hLsAmbBIn hSubAIn hSubBIn hCrossInIn
          rw [hCardA, hCardB, hStarA, hStarB]
          nlinarith
        -- Hard branch: collect the uniquely paired complementary disjoint sets in `famAIn` / `famBIn`.
        · set badA := famAIn.filter (fun setA => ∃ setB ∈ famBIn, Disjoint setA setB)
          have hDisjUnique :
              ∀ setA ∈ famAIn, ∀ setB ∈ famBIn, Disjoint setA setB → setB = setAᶜ := by
            intro setA hA setB hB hDisj
            by_contra hNeCompl
            have hSubCompl : setB ⊆ setAᶜ := fun coord hInB =>
              Finset.mem_compl.mpr fun hInA => Finset.disjoint_left.mp hDisj hInA hInB
            have hExMiss : ∃ miss : Fin subDim, miss ∈ setAᶜ ∧ miss ∉ setB := by
              by_contra hAll
              push Not at hAll
              exact hNeCompl (Finset.Subset.antisymm hSubCompl hAll)
            obtain ⟨miss, hMissCompl, hMissNotB⟩ := hExMiss
            have hMissNotA : miss ∉ setA := Finset.mem_compl.mp hMissCompl
            rw [mem_sliceWith] at hA hB
            have hShiftB :
                shiftSet (Fin.castSucc miss) (Fin.last subDim)
                  (insert (Fin.last subDim) (liftSet setB)) ∈ shB :=
              (isLeftShifted_iff shB).mp hLsB (Fin.castSucc miss) (Fin.last subDim)
                (Fin.castSucc_lt_last miss) _ hB
            have hNotCastB : Fin.castSucc miss ∉ insert (Fin.last subDim) (liftSet setB) := by
              simp [liftSet, Fin.castSucc_ne_last, hMissNotB]
            have hShiftBEq :
                shiftSet (Fin.castSucc miss) (Fin.last subDim)
                  (insert (Fin.last subDim) (liftSet setB)) =
                insert (Fin.castSucc miss) (liftSet setB) := by
              unfold shiftSet
              rw [if_pos ⟨Finset.mem_insert_self _ _, hNotCastB⟩,
                Finset.erase_insert (top_notMem_liftSet setB)]
            rw [hShiftBEq] at hShiftB
            obtain ⟨clash, hClash⟩ := hShCross _ hA _ hShiftB
            rcases Finset.mem_inter.mp hClash with ⟨hClashA, hClashB⟩
            rcases Finset.mem_insert.mp hClashB with rfl | hClashLiftB
            · rcases Finset.mem_insert.mp hClashA with hEqTop | hClashLiftA
              · exact Fin.castSucc_ne_last miss hEqTop
              · rcases Finset.mem_map.mp hClashLiftA with ⟨idx, hIdxA, hEq⟩
                exact hMissNotA ((Fin.castSucc_injective subDim hEq) ▸ hIdxA)
            · rcases Finset.mem_map.mp hClashLiftB with ⟨idx, hIdxB, rfl⟩
              rcases Finset.mem_insert.mp hClashA with hEqTop | hClashLiftA
              · exact Fin.castSucc_ne_last idx hEqTop
              · rcases Finset.mem_map.mp hClashLiftA with ⟨idxA, hIdxA, hEq⟩
                have hIdxA' : idx ∈ setA := (Fin.castSucc_injective subDim hEq) ▸ hIdxA
                exact Finset.disjoint_left.mp hDisj hIdxA' hIdxB
          have hComplInBIn : ∀ setA ∈ badA, setAᶜ ∈ famBIn := by
            intro setA hA
            rcases Finset.mem_filter.mp hA with ⟨hAIn, setB, hBIn, hDisj⟩
            rwa [← hDisjUnique setA hAIn setB hBIn hDisj]
          have hBadANotOut : ∀ setA ∈ badA, setA ∉ famAOut := by
            intro setA hA hInOut
            have hComplB : setAᶜ ∈ famBIn := hComplInBIn setA hA
            obtain ⟨idx, hIdx⟩ := hCrossOutIn setA hInOut setAᶜ hComplB
            rcases Finset.mem_inter.mp hIdx with ⟨hInA, hInC⟩
            exact Finset.mem_compl.mp hInC hInA
          have hBadBNotOut : ∀ setA ∈ badA, setAᶜ ∉ famBOut := by
            intro setA hA hInOut
            have hAIn : setA ∈ famAIn := (Finset.mem_filter.mp hA).1
            obtain ⟨idx, hIdx⟩ := hCrossInOut setA hAIn setAᶜ hInOut
            rcases Finset.mem_inter.mp hIdx with ⟨hInA, hInC⟩
            exact Finset.mem_compl.mp hInC hInA
          have hBadAInAmbOut : ∀ setA ∈ badA, setA ∈ ambAOut := by
            intro setA hA
            have hAIn : setA ∈ famAIn := (Finset.mem_filter.mp hA).1
            rw [mem_sliceWithout]
            have hAmbIn : insert (Fin.last subDim) (liftSet setA) ∈ ambientA :=
              hShSubA ((mem_sliceWith shA setA).mp hAIn)
            exact hHerA _ hAmbIn (liftSet setA) (Finset.subset_insert _ _)
          have hBadBInAmbOut : ∀ setA ∈ badA, setAᶜ ∈ ambBOut := by
            intro setA hA
            have hBIn : setAᶜ ∈ famBIn := hComplInBIn setA hA
            rw [mem_sliceWithout]
            have hAmbIn : insert (Fin.last subDim) (liftSet setAᶜ) ∈ ambientB :=
              hShSubB ((mem_sliceWith shB setAᶜ).mp hBIn)
            exact hHerB _ hAmbIn (liftSet setAᶜ) (Finset.subset_insert _ _)
          -- Helper: for any partition `badA = leftHalf ∪ rightHalf`, the altered families satisfy
          -- the four cross-intersection bounds from the induction hypothesis.
          have hAlterBound :
              ∀ leftHalf : Finset (Finset (Fin subDim)), leftHalf ⊆ badA →
                let rightHalf := badA \ leftHalf
                let altAOut := famAOut ∪ leftHalf
                let altAIn := famAIn \ rightHalf
                let altBOut := famBOut ∪ rightHalf.image compl
                let altBIn := famBIn \ leftHalf.image compl
                altAOut.card = famAOut.card + leftHalf.card ∧
                altAIn.card = famAIn.card - rightHalf.card ∧
                altBOut.card = famBOut.card + rightHalf.card ∧
                altBIn.card = famBIn.card - leftHalf.card ∧
                altAOut.card * altBOut.card ≤ gOut * hOut ∧
                altAOut.card * altBIn.card ≤ gOut * hIn ∧
                altAIn.card * altBOut.card ≤ gIn * hOut ∧
                altAIn.card * altBIn.card ≤ gIn * hIn := by
            intro leftHalf hLeftSub
            set rightHalf := badA \ leftHalf
            set altAOut := famAOut ∪ leftHalf
            set altAIn := famAIn \ rightHalf
            set altBOut := famBOut ∪ rightHalf.image compl
            set altBIn := famBIn \ leftHalf.image compl
            have hDisjAOutLeft : Disjoint famAOut leftHalf :=
              Finset.disjoint_right.mpr fun setA hL => hBadANotOut setA (hLeftSub hL)
            have hRightSubBad : rightHalf ⊆ badA := Finset.sdiff_subset
            have hRightSubAIn : rightHalf ⊆ famAIn :=
              hRightSubBad.trans (Finset.filter_subset _ _)
            have hDisjBOutRight : Disjoint famBOut (rightHalf.image compl) := by
              refine Finset.disjoint_right.mpr ?_
              intro setB hImg
              rcases Finset.mem_image.mp hImg with ⟨setA, hARight, rfl⟩
              exact hBadBNotOut setA (hRightSubBad hARight)
            have hLeftImgSubBIn : leftHalf.image compl ⊆ famBIn := by
              intro setB hImg
              rcases Finset.mem_image.mp hImg with ⟨setA, hALeft, rfl⟩
              exact hComplInBIn setA (hLeftSub hALeft)
            have hComplInj : Function.Injective (compl : Finset (Fin subDim) → Finset (Fin subDim)) :=
              compl_injective
            have hCardRightImg : (rightHalf.image compl).card = rightHalf.card :=
              Finset.card_image_of_injective rightHalf hComplInj
            have hCardLeftImg : (leftHalf.image compl).card = leftHalf.card :=
              Finset.card_image_of_injective leftHalf hComplInj
            have hCAltAOut : altAOut.card = famAOut.card + leftHalf.card :=
              Finset.card_union_of_disjoint hDisjAOutLeft
            have hCAltAIn : altAIn.card = famAIn.card - rightHalf.card :=
              Finset.card_sdiff_of_subset hRightSubAIn
            have hCAltBOut : altBOut.card = famBOut.card + rightHalf.card := by
              rw [Finset.card_union_of_disjoint hDisjBOutRight, hCardRightImg]
            have hCAltBIn : altBIn.card = famBIn.card - leftHalf.card := by
              rw [Finset.card_sdiff_of_subset hLeftImgSubBIn, hCardLeftImg]
            have hSubAltAOut : altAOut ⊆ ambAOut :=
              Finset.union_subset hSubAOut (fun setA hL => hBadAInAmbOut setA (hLeftSub hL))
            have hSubAltAIn : altAIn ⊆ ambAIn := Finset.sdiff_subset.trans hSubAIn
            have hSubAltBOut : altBOut ⊆ ambBOut := by
              refine Finset.union_subset hSubBOut ?_
              intro setB hImg
              rcases Finset.mem_image.mp hImg with ⟨setA, hR, rfl⟩
              exact hBadBInAmbOut setA (hRightSubBad hR)
            have hSubAltBIn : altBIn ⊆ ambBIn := Finset.sdiff_subset.trans hSubBIn
            have hPairMeet :
                ∀ setA ∈ famAIn, ∀ setB ∈ famBIn,
                  (setA ∈ leftHalf → setB ∉ leftHalf.image compl) →
                  (setA ∉ rightHalf → setB ∈ rightHalf.image compl → False) →
                  True := fun _ _ _ _ _ _ => trivial
            have hMeetInIn :
                ∀ setA ∈ famAIn, ∀ setB ∈ famBIn, setB ≠ setAᶜ → (setA ∩ setB).Nonempty := by
              intro setA hA setB hB hNe
              by_contra hEmpty
              have hDisj : Disjoint setA setB :=
                Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
              exact hNe (hDisjUnique setA hA setB hB hDisj)
            have hCrOO : CrossIntersecting altAOut altBOut := by
              intro setA hA setB hB
              rcases Finset.mem_union.mp hA with hAO | hAL
              · rcases Finset.mem_union.mp hB with hBO | hBR
                · exact hCrossOutOut setA hAO setB hBO
                · rcases Finset.mem_image.mp hBR with ⟨setR, hR, rfl⟩
                  exact hCrossOutIn setA hAO setRᶜ (hComplInBIn setR (hRightSubBad hR))
              · have hAIn : setA ∈ famAIn := (Finset.mem_filter.mp (hLeftSub hAL)).1
                rcases Finset.mem_union.mp hB with hBO | hBR
                · exact hCrossInOut setA hAIn setB hBO
                · rcases Finset.mem_image.mp hBR with ⟨setR, hR, rfl⟩
                  have hNe : setRᶜ ≠ setAᶜ := by
                    intro hEq
                    have hEqSet : setR = setA := compl_injective hEq
                    exact (Finset.mem_sdiff.mp hR).2 (hEqSet ▸ hAL)
                  exact hMeetInIn setA hAIn setRᶜ (hComplInBIn setR (hRightSubBad hR)) hNe
            have hCrOI : CrossIntersecting altAOut altBIn := by
              intro setA hA setB hB
              rcases Finset.mem_sdiff.mp hB with ⟨hBIn, hBNotLeft⟩
              rcases Finset.mem_union.mp hA with hAO | hAL
              · exact hCrossOutIn setA hAO setB hBIn
              · have hAIn : setA ∈ famAIn := (Finset.mem_filter.mp (hLeftSub hAL)).1
                have hNe : setB ≠ setAᶜ := fun hEq =>
                  hBNotLeft (Finset.mem_image.mpr ⟨setA, hAL, hEq.symm⟩)
                exact hMeetInIn setA hAIn setB hBIn hNe
            have hCrIO : CrossIntersecting altAIn altBOut := by
              intro setA hA setB hB
              rcases Finset.mem_sdiff.mp hA with ⟨hAIn, hANotRight⟩
              rcases Finset.mem_union.mp hB with hBO | hBR
              · exact hCrossInOut setA hAIn setB hBO
              · rcases Finset.mem_image.mp hBR with ⟨setR, hR, rfl⟩
                have hNe : setRᶜ ≠ setAᶜ := by
                  intro hEq
                  have hEqSet : setR = setA := compl_injective hEq
                  exact hANotRight (hEqSet ▸ hR)
                exact hMeetInIn setA hAIn setRᶜ (hComplInBIn setR (hRightSubBad hR)) hNe
            have hCrII : CrossIntersecting altAIn altBIn := by
              intro setA hA setB hB
              rcases Finset.mem_sdiff.mp hA with ⟨hAIn, hANotRight⟩
              rcases Finset.mem_sdiff.mp hB with ⟨hBIn, hBNotLeft⟩
              have hNe : setB ≠ setAᶜ := by
                intro hEq
                have hBad : setA ∈ badA :=
                  Finset.mem_filter.mpr ⟨hAIn, setB, hBIn, hEq ▸ disjoint_compl_right⟩
                by_cases hInL : setA ∈ leftHalf
                · exact hBNotLeft (Finset.mem_image.mpr ⟨setA, hInL, hEq.symm⟩)
                · exact hANotRight (Finset.mem_sdiff.mpr ⟨hBad, hInL⟩)
              exact hMeetInIn setA hAIn setB hBIn hNe
            exact ⟨hCAltAOut, hCAltAIn, hCAltBOut, hCAltBIn,
              ih hSubGe hHerAOut hLsAmbAOut hHerBOut hLsAmbBOut hSubAltAOut hSubAltBOut hCrOO,
              ih hSubGe hHerAOut hLsAmbAOut hHerBIn hLsAmbBIn hSubAltAOut hSubAltBIn hCrOI,
              ih hSubGe hHerAIn hLsAmbAIn hHerBOut hLsAmbBOut hSubAltAIn hSubAltBOut hCrIO,
              ih hSubGe hHerAIn hLsAmbAIn hHerBIn hLsAmbBIn hSubAltAIn hSubAltBIn hCrII⟩
          have hBadSubAIn : badA ⊆ famAIn := Finset.filter_subset _ _
          have hBadImgSubBIn : badA.image compl ⊆ famBIn := by
            intro setB hImg
            rcases Finset.mem_image.mp hImg with ⟨setA, hA, rfl⟩
            exact hComplInBIn setA hA
          have hBadLeAIn : badA.card ≤ famAIn.card := Finset.card_le_card hBadSubAIn
          have hBadLeBIn : badA.card ≤ famBIn.card := by
            have hImgCard : (badA.image compl).card = badA.card :=
              Finset.card_image_of_injective badA compl_injective
            rw [← hImgCard]
            exact Finset.card_le_card hBadImgSubBIn
          set halfSize := badA.card / 2
          obtain ⟨leftHalf, hLeftSub, hLeftCard⟩ :=
            Finset.exists_subset_card_eq (Nat.div_le_self badA.card 2)
          have hRightCard : (badA \ leftHalf).card = badA.card - halfSize := by
            rw [Finset.card_sdiff_of_subset hLeftSub, hLeftCard]
          obtain ⟨hCAOut, hCAIn, hCBOut, hCBIn, hP_OO, hP_OI, hP_IO, hP_II⟩ :=
            hAlterBound leftHalf hLeftSub
          set aOut := (famAOut ∪ leftHalf).card
          set aIn := (famAIn \ (badA \ leftHalf)).card
          set bOut := (famBOut ∪ (badA \ leftHalf).image compl).card
          set bIn := (famBIn \ leftHalf.image compl).card
          by_cases hEven : 2 * halfSize = badA.card
          · have hSumA : shA.card = aOut + aIn := by omega
            have hSumB : shB.card = bOut + bIn := by omega
            rw [hSumA, hSumB, hStarA, hStarB]
            nlinarith
          · have hOdd : badA.card = 2 * halfSize + 1 := by omega
            have hRightNonempty : (badA \ leftHalf).Nonempty :=
              Finset.card_pos.mp (by omega)
            obtain ⟨pivot, hPivotMem⟩ := hRightNonempty
            set leftPlus := insert pivot leftHalf
            have hPivotNotLeft : pivot ∉ leftHalf := (Finset.mem_sdiff.mp hPivotMem).2
            have hLeftPlusSub : leftPlus ⊆ badA :=
              Finset.insert_subset (Finset.mem_sdiff.mp hPivotMem).1 hLeftSub
            have hLeftPlusCard : leftPlus.card = halfSize + 1 := by
              rw [Finset.card_insert_of_notMem hPivotNotLeft, hLeftCard]
            have hRightMinusCard : (badA \ leftPlus).card = halfSize := by
              rw [Finset.card_sdiff_of_subset hLeftPlusSub, hLeftPlusCard]
              omega
            obtain ⟨hCAOutP, hCAInP, hCBOutP, hCBInP, hQ_OO, hQ_OI, hQ_IO, hQ_II⟩ :=
              hAlterBound leftPlus hLeftPlusSub
            have hRelAOut : (famAOut ∪ leftPlus).card = aOut + 1 := by omega
            have hRelAIn : (famAIn \ (badA \ leftPlus)).card = aIn + 1 := by omega
            have hBOutPos : 1 ≤ bOut := by omega
            have hBInPos : 1 ≤ bIn := by omega
            have hRelBOut : (famBOut ∪ (badA \ leftPlus).image compl).card = bOut - 1 := by omega
            have hRelBIn : (famBIn \ leftPlus.image compl).card = bIn - 1 := by omega
            rw [hRelAOut, hRelBOut] at hQ_OO
            rw [hRelAOut, hRelBIn] at hQ_OI
            rw [hRelAIn, hRelBOut] at hQ_IO
            rw [hRelAIn, hRelBIn] at hQ_II
            have hSumA : shA.card = aOut + aIn + 1 := by omega
            have hSumB : shB.card + 1 = bOut + bIn := by omega
            rw [hStarA, hStarB]
            rcases borg_odd_algebra hBOutPos hBInPos hSumA hSumB
                hP_OO hP_OI hP_IO hP_II hQ_OO hQ_OI hQ_IO hQ_II with hBound | hTight
            · exact hBound
            · rcases hTight with ⟨hAEq, hBEq, hTightOO, hTightOI, hTightIO, _⟩
              have hGOutPos : 0 < gOut :=
                sliceWithout_star_pos_of_nonempty_member hSubPos hHerA hShiftA hAmbANonemptySet
              have hHOutPos : 0 < hOut :=
                sliceWithout_star_pos_of_nonempty_member hSubPos hHerB hShiftB hAmbBNonemptySet
              have hGEq : gOut = gIn := by
                have hProd : gOut * hOut = gIn * hOut := by
                  rw [← hTightOO, ← hTightIO, hAEq]
                exact Nat.eq_of_mul_eq_mul_right hHOutPos hProd
              have hHEq : hOut = hIn := by
                have hProd : gOut * hOut = gOut * hIn := by
                  rw [← hTightOO, ← hTightOI, hBEq]
                exact Nat.eq_of_mul_eq_mul_left hGOutPos hProd
              have hGInPos : 0 < gIn := hGEq ▸ hGOutPos
              have hHInPos : 0 < hIn := hHEq ▸ hHOutPos
              have hUnivA : Finset.univ ∈ ambientA :=
                univ_mem_of_star_slices_eq hSubPos hHerA hShiftA hGInPos hGEq
              have hUnivB : Finset.univ ∈ ambientB :=
                univ_mem_of_star_slices_eq hSubPos hHerB hShiftB hHInPos hHEq
              have hAmbAUniv : ambientA = Finset.univ :=
                Finset.eq_univ_iff_forall.mpr fun setA =>
                  hHerA Finset.univ hUnivA setA (Finset.subset_univ setA)
              have hAmbBUniv : ambientB = Finset.univ :=
                Finset.eq_univ_iff_forall.mpr fun setB =>
                  hHerB Finset.univ hUnivB setB (Finset.subset_univ setB)
              have hDisjCompl : Disjoint shA (shB.image compl) := by
                refine Finset.disjoint_right.mpr ?_
                intro setA hImg hA
                rcases Finset.mem_image.mp hImg with ⟨setB, hB, rfl⟩
                obtain ⟨coord, hCoord⟩ := hShCross setBᶜ hA setB hB
                rcases Finset.mem_inter.mp hCoord with ⟨hC, hInB⟩
                exact Finset.mem_compl.mp hC hInB
              have hSumLePow : shA.card + shB.card ≤ 2 ^ (subDim + 1) := by
                have hImgCard : (shB.image compl).card = shB.card :=
                  Finset.card_image_of_injective shB compl_injective
                calc
                  shA.card + shB.card = (shA ∪ shB.image compl).card := by
                    rw [Finset.card_union_of_disjoint hDisjCompl, hImgCard]
                  _ ≤ (Finset.univ : Finset (Finset (Fin (subDim + 1)))).card :=
                    Finset.card_le_univ _
                  _ = 2 ^ (subDim + 1) := by
                    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
              have hStarUniv :
                  ((Finset.univ : Finset (Finset (Fin (subDim + 1)))).filter
                    (⟨0, hDim⟩ ∈ ·)).card = 2 ^ subDim := by
                have hBi :
                    ((Finset.univ : Finset (Finset (Fin (subDim + 1)))).filter
                      (⟨0, hDim⟩ ∈ ·)).card =
                    (Finset.univ.erase (⟨0, hDim⟩ : Fin (subDim + 1))).powerset.card := by
                  refine Finset.card_bij (fun setA _ => setA.erase ⟨0, hDim⟩) ?_ ?_ ?_
                  · intro setA _
                    rw [Finset.mem_powerset]
                    exact Finset.erase_subset_erase ⟨0, hDim⟩ (Finset.subset_univ setA)
                  · intro setA hA setB hB hEq
                    have hInA := (Finset.mem_filter.mp hA).2
                    have hInB := (Finset.mem_filter.mp hB).2
                    have hIns : insert (⟨0, hDim⟩ : Fin (subDim + 1)) (setA.erase ⟨0, hDim⟩) =
                        insert (⟨0, hDim⟩ : Fin (subDim + 1)) (setB.erase ⟨0, hDim⟩) := by
                      rw [hEq]
                    rwa [Finset.insert_erase hInA, Finset.insert_erase hInB] at hIns
                  · intro sub hSub
                    refine ⟨insert ⟨0, hDim⟩ sub,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
                      ?_⟩
                    have hNot : (⟨0, hDim⟩ : Fin (subDim + 1)) ∉ sub := by
                      intro hIn
                      exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hSub hIn)).1 rfl
                    exact Finset.erase_insert hNot
                rw [hBi, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin]
                simp
              have hGStarVal : gOut + gIn = 2 ^ subDim := by
                rw [← hStarA, hAmbAUniv, hStarUniv]
              have hHStarVal : hOut + hIn = 2 ^ subDim := by
                rw [← hStarB, hAmbBUniv, hStarUniv]
              have hPowSucc : 2 ^ (subDim + 1) = 2 * 2 ^ subDim := by ring
              rw [hPowSucc] at hSumLePow
              rw [hGStarVal, hHStarVal]
              exact mul_le_sq_of_add_le_double hSumLePow

/-! ### Bounded-size Borg specialization and Abel summation -/

/-- Family of all subsets of `Fin dim` of cardinality at most `bound`. -/
def boundedFamily (dim bound : ℕ) : Finset (Finset (Fin dim)) :=
  Finset.univ.filter (fun setA => setA.card ≤ bound)

theorem isHereditary_boundedFamily (dim bound : ℕ) : IsHereditary (boundedFamily dim bound) := by
  intro setA hA sub hSub
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.card_le_card hSub).trans (Finset.mem_filter.mp hA).2⟩

theorem isLeftShifted_boundedFamily (dim bound : ℕ) : IsLeftShifted (boundedFamily dim bound) := by
  rw [isLeftShifted_iff]
  intro lo hi _ setA hA
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [shiftSet_card]
    exact (Finset.mem_filter.mp hA).2⟩

theorem card_star_level {dim : ℕ} (hDim : 1 ≤ dim) {level : ℕ} (hLevel : 1 ≤ level) :
    ((Finset.univ : Finset (Finset (Fin dim))).filter
      (fun setA => ⟨0, hDim⟩ ∈ setA ∧ setA.card = level)).card =
    Nat.choose (dim - 1) (level - 1) := by
  set origin : Fin dim := ⟨0, hDim⟩
  have hBij :
      ((Finset.univ : Finset (Finset (Fin dim))).filter
        (fun setA => origin ∈ setA ∧ setA.card = level)).card =
      ((Finset.univ.erase origin).powersetCard (level - 1)).card := by
    refine Finset.card_bij (fun setA _ => setA.erase origin) ?_ ?_ ?_
    · intro setA hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨hOrig, hCard⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase origin (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem hOrig, hCard]
    · intro setA hA setB hB hEq
      have hOrigA := (Finset.mem_filter.mp hA).2.1
      have hOrigB := (Finset.mem_filter.mp hB).2.1
      have hIns : insert origin (setA.erase origin) = insert origin (setB.erase origin) := by rw [hEq]
      rwa [Finset.insert_erase hOrigA, Finset.insert_erase hOrigB] at hIns
    · intro sub hSub
      rcases Finset.mem_powersetCard.mp hSub with ⟨hSubErase, hCardSub⟩
      have hOrigNot : origin ∉ sub := fun hIn => (Finset.mem_erase.mp (hSubErase hIn)).1 rfl
      refine ⟨insert origin sub, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_self _ _, ?_⟩, Finset.erase_insert hOrigNot⟩
      rw [Finset.card_insert_of_notMem hOrigNot, hCardSub]
      omega
  rw [hBij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ origin),
    Finset.card_univ, Fintype.card_fin]

theorem card_star_boundedFamily {dim bound : ℕ} (hDim : 1 ≤ dim) :
    ((boundedFamily dim bound).filter (⟨0, hDim⟩ ∈ ·)).card =
      ∑ level ∈ Finset.Icc 1 bound, Nat.choose (dim - 1) (level - 1) := by
  have hPartition :
      (boundedFamily dim bound).filter (⟨0, hDim⟩ ∈ ·) =
        (Finset.Icc 1 bound).biUnion (fun level =>
          (Finset.univ : Finset (Finset (Fin dim))).filter
            (fun setA => ⟨0, hDim⟩ ∈ setA ∧ setA.card = level)) := by
    ext setA
    simp only [Finset.mem_filter, boundedFamily, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hLe, hOrig⟩
      have hPos : 1 ≤ setA.card := Finset.card_pos.mpr ⟨⟨0, hDim⟩, hOrig⟩
      exact ⟨setA.card, ⟨hPos, hLe⟩, hOrig, rfl⟩
    · rintro ⟨level, ⟨_, hLe⟩, hOrig, rfl⟩
      exact ⟨hLe, hOrig⟩
  rw [hPartition, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun level hMem => ?_
    exact card_star_level hDim (Finset.mem_Icc.mp hMem).1
  · intro levelA _ levelB _ hNe
    refine Finset.disjoint_left.mpr ?_
    intro setA hA hB
    exact hNe ((Finset.mem_filter.mp hA).2.2.symm.trans (Finset.mem_filter.mp hB).2.2)

/-- Borg's bounded-cardinality cross-intersection theorem (Borg 2015, Theorem 1.1). -/
theorem borg_bounded_card {dim boundA boundB : ℕ} (hDim : 1 ≤ dim)
    {famA famB : Finset (Finset (Fin dim))}
    (hBoundA : ∀ setA ∈ famA, setA.card ≤ boundA)
    (hBoundB : ∀ setB ∈ famB, setB.card ≤ boundB)
    (hCross : CrossIntersecting famA famB) :
    famA.card * famB.card ≤
      (∑ level ∈ Finset.Icc 1 boundA, Nat.choose (dim - 1) (level - 1)) *
        (∑ level ∈ Finset.Icc 1 boundB, Nat.choose (dim - 1) (level - 1)) := by
  have hSubA : famA ⊆ boundedFamily dim boundA := fun setA hA =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBoundA setA hA⟩
  have hSubB : famB ⊆ boundedFamily dim boundB := fun setB hB =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBoundB setB hB⟩
  have hBound := borg_hereditary_compressed hDim
    (isHereditary_boundedFamily dim boundA) (isLeftShifted_boundedFamily dim boundA)
    (isHereditary_boundedFamily dim boundB) (isLeftShifted_boundedFamily dim boundB)
    hSubA hSubB hCross
  rwa [card_star_boundedFamily hDim, card_star_boundedFamily hDim] at hBound

/-- Backward difference weights for Abel summation on `{1, ..., dim}`. -/
def weightDiff (weight : ℕ → ℕ) (dim bound : ℕ) : ℕ :=
  if bound = dim then weight dim else weight bound - weight (bound + 1)

theorem sum_Icc_weightDiff {weight : ℕ → ℕ} {dim level : ℕ}
    (hAnti : ∀ lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ dim → weight hi ≤ weight lo)
    (hPos : 1 ≤ level) (hLe : level ≤ dim) :
    ∑ bound ∈ Finset.Icc level dim, weightDiff weight dim bound = weight level := by
  have hInd :
      ∀ gap : ℕ, level + gap = dim →
        ∑ bound ∈ Finset.Icc level dim, weightDiff weight dim bound = weight level := by
    intro gap
    induction gap generalizing level with
    | zero =>
        intro hEq
        have hEqDim : level = dim := by omega
        subst hEqDim
        simp [weightDiff]
    | succ gap ih =>
        intro hEq
        have hLt : level < dim := by omega
        have hSplit :
            Finset.Icc level dim = insert level (Finset.Icc (level + 1) dim) := by
          ext idx
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hNotMem : level ∉ Finset.Icc (level + 1) dim := by
          simp only [Finset.mem_Icc]
          omega
        rw [hSplit, Finset.sum_insert hNotMem,
          ih (by omega) (by omega) (by omega)]
        unfold weightDiff
        rw [if_neg (ne_of_lt hLt)]
        exact Nat.sub_add_cancel (hAnti level (level + 1) hPos (Nat.le_succ level) (by omega))
  exact hInd (dim - level) (by omega)

/-- Abel summation identity expressing a level-weighted sum over a family without `∅` as a
non-negative combination of bounded-cardinality counts. -/
theorem weightedSum_eq_abel_sum {dim : ℕ} {weight : ℕ → ℕ}
    (hAnti : ∀ lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ dim → weight hi ≤ weight lo)
    {fam : Finset (Finset (Fin dim))} (hNoEmpty : ∅ ∉ fam) :
    weightedSum weight fam =
      ∑ bound ∈ Finset.Icc 1 dim,
        weightDiff weight dim bound * (fam.filter (fun setA => setA.card ≤ bound)).card := by
  unfold weightedSum
  calc
    ∑ setA ∈ fam, weight setA.card
        = ∑ setA ∈ fam, ∑ bound ∈ Finset.Icc setA.card dim, weightDiff weight dim bound := by
          refine Finset.sum_congr rfl fun setA hA => ?_
          have hPos : 1 ≤ setA.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun hE => hNoEmpty (hE ▸ hA)))
          have hLe : setA.card ≤ dim := by
            simpa [Fintype.card_fin] using Finset.card_le_univ setA
          exact (sum_Icc_weightDiff hAnti hPos hLe).symm
    _ = ∑ setA ∈ fam, ∑ bound ∈ Finset.Icc 1 dim,
          if setA.card ≤ bound then weightDiff weight dim bound else 0 := by
          refine Finset.sum_congr rfl fun setA hA => ?_
          have hPos : 1 ≤ setA.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun hE => hNoEmpty (hE ▸ hA)))
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext bound
          simp only [Finset.mem_Icc, Finset.mem_filter]
          omega
    _ = ∑ bound ∈ Finset.Icc 1 dim, ∑ setA ∈ fam,
          if setA.card ≤ bound then weightDiff weight dim bound else 0 :=
          Finset.sum_comm
    _ = ∑ bound ∈ Finset.Icc 1 dim,
          weightDiff weight dim bound * (fam.filter (fun setA => setA.card ≤ bound)).card := by
          refine Finset.sum_congr rfl fun bound _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]

theorem weightedSum_star_eq_sum_choose {dim : ℕ} (hDim : 1 ≤ dim) (weight : ℕ → ℕ) :
    weightedSum weight ((Finset.univ : Finset (Finset (Fin dim))).filter (⟨0, hDim⟩ ∈ ·)) =
      ∑ level ∈ Finset.Icc 1 dim, Nat.choose (dim - 1) (level - 1) * weight level := by
  set star := (Finset.univ : Finset (Finset (Fin dim))).filter (⟨0, hDim⟩ ∈ ·)
  have hPart :
      star = (Finset.Icc 1 dim).biUnion (fun level =>
        (Finset.univ : Finset (Finset (Fin dim))).filter
          (fun setA => ⟨0, hDim⟩ ∈ setA ∧ setA.card = level)) := by
    ext setA
    simp only [star, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · intro hOrig
      have hPos : 1 ≤ setA.card := Finset.card_pos.mpr ⟨⟨0, hDim⟩, hOrig⟩
      have hLe : setA.card ≤ dim := by simpa [Fintype.card_fin] using Finset.card_le_univ setA
      exact ⟨setA.card, ⟨hPos, hLe⟩, hOrig, rfl⟩
    · rintro ⟨_, _, hOrig, _⟩
      exact hOrig
  unfold weightedSum
  rw [hPart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun level hMem => ?_
    have hConst :
        ∑ setA ∈ (Finset.univ : Finset (Finset (Fin dim))).filter
            (fun setA => ⟨0, hDim⟩ ∈ setA ∧ setA.card = level), weight setA.card =
        ∑ _setA ∈ (Finset.univ : Finset (Finset (Fin dim))).filter
            (fun setA => ⟨0, hDim⟩ ∈ setA ∧ setA.card = level), weight level :=
      Finset.sum_congr rfl fun setA hA => by rw [(Finset.mem_filter.mp hA).2.2]
    rw [hConst, Finset.sum_const_nat (fun _ _ => rfl), card_star_level hDim (Finset.mem_Icc.mp hMem).1]
  · intro levelA _ levelB _ hNe
    refine Finset.disjoint_left.mpr ?_
    intro setA hA hB
    exact hNe ((Finset.mem_filter.mp hA).2.2.symm.trans (Finset.mem_filter.mp hB).2.2)

/-- **Weighted Borg Product Bound**: for any antitone non-negative level weights `weightA, weightB`
on `{1, ..., dim}` and cross-intersecting families `famA, famB ⊆ 2^{Fin dim}`, the product of their
weighted sums is bounded by the product of the full-star weighted sums. -/
theorem weighted_borg_product_bound {dim : ℕ} (hDim : 1 ≤ dim) {weightA weightB : ℕ → ℕ}
    (hAntiA : ∀ lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ dim → weightA hi ≤ weightA lo)
    (hAntiB : ∀ lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ dim → weightB hi ≤ weightB lo)
    {famA famB : Finset (Finset (Fin dim))} (hCross : CrossIntersecting famA famB) :
    weightedSum weightA famA * weightedSum weightB famB ≤
      (∑ level ∈ Finset.Icc 1 dim, Nat.choose (dim - 1) (level - 1) * weightA level) *
        (∑ level ∈ Finset.Icc 1 dim, Nat.choose (dim - 1) (level - 1) * weightB level) := by
  by_cases hEmptyA : famA = ∅
  · simp [hEmptyA, weightedSum]
  by_cases hEmptyB : famB = ∅
  · simp [hEmptyB, weightedSum]
  have hNoEmptyA : ∅ ∉ famA :=
    not_empty_mem_of_crossIntersecting hCross (Finset.nonempty_iff_ne_empty.mpr hEmptyB)
  have hNoEmptyB : ∅ ∉ famB :=
    not_empty_mem_of_crossIntersecting (crossIntersecting_symm hCross)
      (Finset.nonempty_iff_ne_empty.mpr hEmptyA)
  set star := (Finset.univ : Finset (Finset (Fin dim))).filter (⟨0, hDim⟩ ∈ ·)
  have hNoEmptyStar : ∅ ∉ star := by simp [star]
  have hStarFilter : ∀ bound : ℕ,
      star.filter (fun setA => setA.card ≤ bound) =
        (boundedFamily dim bound).filter (⟨0, hDim⟩ ∈ ·) := by
    intro bound
    ext setA
    simp only [star, boundedFamily, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [weightedSum_eq_abel_sum hAntiA hNoEmptyA, weightedSum_eq_abel_sum hAntiB hNoEmptyB,
    ← weightedSum_star_eq_sum_choose hDim weightA, ← weightedSum_star_eq_sum_choose hDim weightB,
    weightedSum_eq_abel_sum hAntiA hNoEmptyStar, weightedSum_eq_abel_sum hAntiB hNoEmptyStar]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun boundA _ => Finset.sum_le_sum fun boundB _ => ?_
  have hBorg := borg_bounded_card hDim
    (famA := famA.filter (fun setA => setA.card ≤ boundA))
    (famB := famB.filter (fun setB => setB.card ≤ boundB))
    (fun setA hA => (Finset.mem_filter.mp hA).2)
    (fun setB hB => (Finset.mem_filter.mp hB).2)
    (crossIntersecting_mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hCross)
  rw [← card_star_boundedFamily hDim, ← card_star_boundedFamily hDim,
    ← hStarFilter boundA, ← hStarFilter boundB] at hBorg
  calc
    weightDiff weightA dim boundA * (famA.filter (fun setA => setA.card ≤ boundA)).card *
        (weightDiff weightB dim boundB * (famB.filter (fun setB => setB.card ≤ boundB)).card)
        = (weightDiff weightA dim boundA * weightDiff weightB dim boundB) *
            ((famA.filter (fun setA => setA.card ≤ boundA)).card *
              (famB.filter (fun setB => setB.card ≤ boundB)).card) := by ring
    _ ≤ (weightDiff weightA dim boundA * weightDiff weightB dim boundB) *
          ((star.filter (fun setA => setA.card ≤ boundA)).card *
            (star.filter (fun setB => setB.card ≤ boundB)).card) :=
          Nat.mul_le_mul_left _ hBorg
    _ = weightDiff weightA dim boundA * (star.filter (fun setA => setA.card ≤ boundA)).card *
          (weightDiff weightB dim boundB * (star.filter (fun setB => setB.card ≤ boundB)).card) := by
          ring

/-! ### Frankl Reflection Injection and Left-Shift Dichotomy -/

/-- Number of elements of `setA` strictly below index `len`. -/
def prefixCount {dim : ℕ} (setA : Finset (Fin dim)) (len : ℕ) : ℕ :=
  (setA.filter (fun coord => coord.val < len)).card

theorem prefixCount_succ {dim : ℕ} (setA : Finset (Fin dim)) {len : ℕ} (hLt : len < dim) :
    prefixCount setA (len + 1) =
      prefixCount setA len + if (⟨len, hLt⟩ : Fin dim) ∈ setA then 1 else 0 := by
  unfold prefixCount
  by_cases hMem : (⟨len, hLt⟩ : Fin dim) ∈ setA
  · rw [if_pos hMem]
    have hEq :
        setA.filter (fun coord => coord.val < len + 1) =
          insert ⟨len, hLt⟩ (setA.filter (fun coord => coord.val < len)) := by
      ext coord
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hC, hCLt⟩
        by_cases hCEq : coord.val = len
        · exact Or.inl (Fin.ext hCEq)
        · exact Or.inr ⟨hC, by omega⟩
      · rintro (rfl | ⟨hC, hCLt⟩)
        · exact ⟨hMem, Nat.lt_succ_self len⟩
        · exact ⟨hC, Nat.lt_succ_of_lt hCLt⟩
    have hNot : (⟨len, hLt⟩ : Fin dim) ∉ setA.filter (fun coord => coord.val < len) := by
      simp
    rw [hEq, Finset.card_insert_of_notMem hNot, add_comm]
  · rw [if_neg hMem, add_zero]
    congr 1
    ext coord
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hC, hCLt⟩
      refine ⟨hC, ?_⟩
      by_contra hGe
      have hEq : coord = ⟨len, hLt⟩ := Fin.ext (by show coord.val = len; omega)
      exact hMem (hEq ▸ hC)
    · rintro ⟨hC, hCLt⟩
      exact ⟨hC, Nat.lt_succ_of_lt hCLt⟩

/-- Prefix dominance lemma for left-shifted families: if `setA ∈ fam`, `setB.card = setA.card`,
and every prefix of `setB` has at least as many elements as the same prefix of `setA`, then
`setB ∈ fam`. -/
theorem mem_of_isLeftShifted_of_prefixCount_le {dim : ℕ} {fam : Finset (Finset (Fin dim))}
    (hShift : IsLeftShifted fam) {setA setB : Finset (Fin dim)}
    (hA : setA ∈ fam) (hCard : setB.card = setA.card)
    (hDom : ∀ len ≤ dim, prefixCount setA len ≤ prefixCount setB len) :
    setB ∈ fam := by
  have hInd :
      ∀ diffCard : ℕ,
        ∀ workSet : Finset (Fin dim),
          (workSet \ setB).card = diffCard →
          workSet ∈ fam → setB.card = workSet.card →
          (∀ len ≤ dim, prefixCount workSet len ≤ prefixCount setB len) →
          setB ∈ fam := by
    intro diffCard
    induction diffCard with
    | zero =>
        intro workSet hDiffEmpty hWork hC _
        have hSub : workSet ⊆ setB :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hDiffEmpty)
        have hEq : workSet = setB := Finset.eq_of_subset_of_card_le hSub hC.le
        exact hEq ▸ hWork
    | succ diffCard ih =>
        intro workSet hDiffSucc hWork hC hD
        have hDiffNonempty : (workSet \ setB).Nonempty := Finset.card_pos.mp (by omega)
        set hi := (workSet \ setB).min' hDiffNonempty
        have hHiMem : hi ∈ workSet \ setB := Finset.min'_mem _ hDiffNonempty
        have hHiInWork : hi ∈ workSet := (Finset.mem_sdiff.mp hHiMem).1
        have hHiNotB : hi ∉ setB := (Finset.mem_sdiff.mp hHiMem).2
        have hHiMin : ∀ coord ∈ workSet \ setB, hi ≤ coord := fun coord hM => Finset.min'_le _ coord hM
        -- There must exist `lo ∈ setB \ workSet` with `lo < hi`.
        set leftCands := (setB \ workSet).filter (· < hi)
        have hLeftNonempty : leftCands.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          have hPrefixSub :
              setB.filter (fun coord => coord.val < hi.val + 1) ⊆
                workSet.filter (fun coord => coord.val < hi.val + 1) := by
            intro coord hCoord
            rcases Finset.mem_filter.mp hCoord with ⟨hCB, hCLt⟩
            refine Finset.mem_filter.mpr ⟨?_, hCLt⟩
            by_contra hNotWork
            have hNeHi : coord ≠ hi := fun hEq => hHiNotB (hEq ▸ hCB)
            have hLtHi : coord < hi := lt_of_le_of_ne (by show coord.val ≤ hi.val; omega) hNeHi
            have hInLeft : coord ∈ leftCands :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hCB, hNotWork⟩, hLtHi⟩
            rw [hEmpty] at hInLeft
            exact Finset.notMem_empty coord hInLeft
          have hHiNotBPref : hi ∉ setB.filter (fun coord => coord.val < hi.val + 1) :=
            fun hIn => hHiNotB (Finset.mem_filter.mp hIn).1
          have hHiInWorkPref : hi ∈ workSet.filter (fun coord => coord.val < hi.val + 1) :=
            Finset.mem_filter.mpr ⟨hHiInWork, Nat.lt_succ_self _⟩
          have hStrict :
              prefixCount setB (hi.val + 1) < prefixCount workSet (hi.val + 1) :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hPrefixSub, fun hEq =>
              hHiNotBPref (hEq ▸ hHiInWorkPref)⟩)
          have hLe := hD (hi.val + 1) hi.isLt
          omega
        set lo := leftCands.max' hLeftNonempty
        have hLoMem : lo ∈ leftCands := Finset.max'_mem _ hLeftNonempty
        have hLoInB : lo ∈ setB := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hLoMem).1).1
        have hLoNotWork : lo ∉ workSet := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hLoMem).1).2
        have hLoLtHi : lo < hi := (Finset.mem_filter.mp hLoMem).2
        have hLoMax : ∀ coord ∈ leftCands, coord ≤ lo := fun coord hM => Finset.le_max' _ coord hM
        set shiftedSet := shiftSet lo hi workSet
        have hShiftedEq : shiftedSet = insert lo (workSet.erase hi) := by
          unfold shiftedSet shiftSet
          rw [if_pos ⟨hHiInWork, hLoNotWork⟩]
        have hShiftedInFam : shiftedSet ∈ fam :=
          (isLeftShifted_iff fam).mp hShift lo hi hLoLtHi workSet hWork
        have hShiftedCard : setB.card = shiftedSet.card := by
          rw [hC, shiftSet_card]
        have hShiftedDiffEq : shiftedSet \ setB = (workSet \ setB).erase hi := by
          ext coord
          simp only [hShiftedEq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hNeHi, hInWork⟩, hNotB⟩
            · exact absurd hLoInB hNotB
            · exact ⟨hNeHi, hInWork, hNotB⟩
          · rintro ⟨hNeHi, hInWork, hNotB⟩
            exact ⟨Or.inr ⟨hNeHi, hInWork⟩, hNotB⟩
        have hShiftedDiffCard : (shiftedSet \ setB).card = diffCard := by
          rw [hShiftedDiffEq, Finset.card_erase_of_mem hHiMem, hDiffSucc]
          omega
        -- Verify prefix dominance for `shiftedSet`.
        have hShiftedDom : ∀ len ≤ dim, prefixCount shiftedSet len ≤ prefixCount setB len := by
          intro len hLen
          by_cases hLenLo : len ≤ lo.val
          · have hEqPref :
                shiftedSet.filter (fun coord => coord.val < len) =
                  workSet.filter (fun coord => coord.val < len) := by
              ext coord
              simp only [hShiftedEq, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              have hLoVal : lo.val < hi.val := hLoLtHi
              constructor
              · rintro ⟨rfl | ⟨_, hInWork⟩, hCLt⟩
                · omega
                · exact ⟨hInWork, hCLt⟩
              · rintro ⟨hInWork, hCLt⟩
                exact ⟨Or.inr ⟨fun hEq => by omega, hInWork⟩, hCLt⟩
            have hP : prefixCount shiftedSet len = prefixCount workSet len := by
              unfold prefixCount; rw [hEqPref]
            rw [hP]
            exact hD len hLen
          · by_cases hLenHi : hi.val < len
            · have hEqCard : prefixCount shiftedSet len = prefixCount workSet len := by
                have hHiPref : hi ∈ workSet.filter (fun coord => coord.val < len) :=
                  Finset.mem_filter.mpr ⟨hHiInWork, hLenHi⟩
                have hLoNotPref : lo ∉ (workSet.filter (fun coord => coord.val < len)).erase hi :=
                  fun hIn => hLoNotWork (Finset.mem_filter.mp (Finset.mem_of_mem_erase hIn)).1
                have hEqSet :
                    shiftedSet.filter (fun coord => coord.val < len) =
                      insert lo ((workSet.filter (fun coord => coord.val < len)).erase hi) := by
                  ext coord
                  simp only [hShiftedEq, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                  have hLoVal : lo.val < hi.val := hLoLtHi
                  constructor
                  · rintro ⟨rfl | ⟨hNeHi, hInWork⟩, hCLt⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hNeHi, hInWork, hCLt⟩
                  · rintro (rfl | ⟨hNeHi, hInWork, hCLt⟩)
                    · exact ⟨Or.inl rfl, by omega⟩
                    · exact ⟨Or.inr ⟨hNeHi, hInWork⟩, hCLt⟩
                unfold prefixCount
                rw [hEqSet, Finset.card_insert_of_notMem hLoNotPref,
                  Finset.card_erase_add_one hHiPref]
              rw [hEqCard]
              exact hD len hLen
            · -- Interior interval `lo.val < len ≤ hi.val`: `workSet` and `setB` agree on `(lo, hi)`.
              have hAgreeBetween :
                  ∀ coord : Fin dim, lo.val < coord.val → coord.val < len →
                    (coord ∈ workSet ↔ coord ∈ setB) := by
                intro coord hGtLo hLtLen
                have hLtHi : coord < hi := by show coord.val < hi.val; omega
                constructor
                · intro hInWork
                  by_contra hNotB
                  have hLeMin := hHiMin coord (Finset.mem_sdiff.mpr ⟨hInWork, hNotB⟩)
                  exact not_lt_of_ge hLeMin hLtHi
                · intro hInB
                  by_contra hNotWork
                  have hLeMax := hLoMax coord
                    (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hInB, hNotWork⟩, hLtHi⟩)
                  have hValLe : coord.val ≤ lo.val := hLeMax
                  omega
              -- Prefix count increases by 1 for `shiftedSet` vs `workSet`, and `setB` already beats
              -- `workSet` by at least 1 at `lo.val + 1`, with equal increments on `(lo, len)`.
              have hShiftedInc : prefixCount shiftedSet len = prefixCount workSet len + 1 := by
                have hLoNotPref : lo ∉ workSet.filter (fun coord => coord.val < len) :=
                  fun hIn => hLoNotWork (Finset.mem_filter.mp hIn).1
                have hEqSet :
                    shiftedSet.filter (fun coord => coord.val < len) =
                      insert lo (workSet.filter (fun coord => coord.val < len)) := by
                  ext coord
                  simp only [hShiftedEq, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro ⟨rfl | ⟨_, hInWork⟩, hCLt⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hInWork, hCLt⟩
                  · rintro (rfl | ⟨hInWork, hCLt⟩)
                    · exact ⟨Or.inl rfl, by omega⟩
                    · exact ⟨Or.inr ⟨fun hEq => by subst hEq; omega, hInWork⟩, hCLt⟩
                unfold prefixCount
                rw [hEqSet, Finset.card_insert_of_notMem hLoNotPref]
              have hGapBound :
                  ∀ top : ℕ, lo.val + 1 ≤ top → top ≤ len →
                    prefixCount workSet top + 1 ≤ prefixCount setB top := by
                intro top hLoLe hTopLe
                have hIndTop :
                    ∀ extra : ℕ, lo.val + 1 + extra = top →
                      prefixCount workSet top + 1 ≤ prefixCount setB top := by
                  intro extra
                  induction extra generalizing top with
                  | zero =>
                      intro hEq
                      have hTopEq : top = lo.val + 1 := by omega
                      rw [hTopEq, prefixCount_succ workSet lo.isLt,
                        prefixCount_succ setB lo.isLt, if_neg hLoNotWork, if_pos hLoInB]
                      have hBaseLe := hD lo.val (le_of_lt lo.isLt)
                      omega
                  | succ extra ihE =>
                      intro hEq
                      have hPredLtDim : lo.val + 1 + extra < dim := by omega
                      have hTopEq : top = (lo.val + 1 + extra) + 1 := by omega
                      rw [hTopEq, prefixCount_succ workSet hPredLtDim,
                        prefixCount_succ setB hPredLtDim]
                      have hIff := hAgreeBetween ⟨lo.val + 1 + extra, hPredLtDim⟩ (by dsimp; omega)
                        (by dsimp; omega)
                      have hPredBound := ihE (lo.val + 1 + extra) (by omega) (by omega) rfl
                      by_cases hIn : (⟨lo.val + 1 + extra, hPredLtDim⟩ : Fin dim) ∈ workSet
                      · rw [if_pos hIn, if_pos (hIff.mp hIn)]
                        omega
                      · rw [if_neg hIn, if_neg (fun hB => hIn (hIff.mpr hB))]
                        omega
                exact hIndTop (top - (lo.val + 1)) (by omega)
              rw [hShiftedInc]
              exact hGapBound len (by omega) le_rfl
        exact ih shiftedSet hShiftedDiffCard hShiftedInFam hShiftedCard hShiftedDom
  exact hInd (setA \ setB).card setA rfl hA hCard hDom

/-- Take the `count` smallest elements of a finite set `ground : Finset (Fin dim)`. -/
def smallestSubset {dim : ℕ} (ground : Finset (Fin dim)) (count : ℕ) : Finset (Fin dim) :=
  ((ground.sort (· ≤ ·)).take count).toFinset

theorem smallestSubset_subset {dim : ℕ} (ground : Finset (Fin dim)) (count : ℕ) :
    smallestSubset ground count ⊆ ground := by
  intro coord hMem
  unfold smallestSubset at hMem
  rw [List.mem_toFinset] at hMem
  exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.mem_of_mem_take hMem)

theorem smallestSubset_card {dim : ℕ} {ground : Finset (Fin dim)} {count : ℕ}
    (hLe : count ≤ ground.card) :
    (smallestSubset ground count).card = count := by
  unfold smallestSubset
  have hNodup : ((ground.sort (· ≤ ·)).take count).Nodup :=
    (Finset.sort_nodup (r := (· ≤ ·)) ground).take
  rw [List.toFinset_card_of_nodup hNodup, List.length_take, Finset.length_sort]
  exact Nat.min_eq_left hLe

theorem prefixCount_smallestSubset_ge {dim : ℕ} {ground : Finset (Fin dim)} {count : ℕ}
    (hLe : count ≤ ground.card) (len : ℕ) :
    min count (prefixCount ground len) ≤ prefixCount (smallestSubset ground count) len := by
  set chosen := smallestSubset ground count
  by_cases hAllIn : ground.filter (fun coord => coord.val < len) ⊆ chosen
  · have hLePref : prefixCount ground len ≤ prefixCount chosen len := by
      refine Finset.card_le_card ?_
      intro coord hMem
      exact Finset.mem_filter.mpr ⟨hAllIn hMem, (Finset.mem_filter.mp hMem).2⟩
    exact (Nat.min_le_right _ _).trans hLePref
  · -- Some element of `ground` with `.val < len` was omitted from `chosen`, so every element of
    -- `chosen` must be smaller than it, hence has `.val < len`.
    have hExistsMiss : ∃ miss ∈ ground, miss.val < len ∧ miss ∉ chosen := by
      by_contra hNone
      push Not at hNone
      apply hAllIn
      intro coord hMem
      exact hNone coord (Finset.mem_filter.mp hMem).1 (Finset.mem_filter.mp hMem).2
    obtain ⟨miss, hMissGround, hMissLt, hMissNot⟩ := hExistsMiss
    have hChosenLt : ∀ coord ∈ chosen, coord.val < len := by
      intro coord hCoord
      have hSorted := Finset.pairwise_sort ground (· ≤ ·)
      set sorted := ground.sort (· ≤ ·)
      have hCoordTake : coord ∈ sorted.take count := List.mem_toFinset.mp hCoord
      have hMissInSorted : miss ∈ sorted := (Finset.mem_sort (r := (· ≤ ·))).mpr hMissGround
      have hMissNotTake : miss ∉ sorted.take count := fun h => hMissNot (List.mem_toFinset.mpr h)
      have hAppend : sorted.take count ++ sorted.drop count = sorted := List.take_append_drop count sorted
      have hMissDrop : miss ∈ sorted.drop count := by
        rw [← hAppend] at hMissInSorted
        rcases List.mem_append.mp hMissInSorted with hInT | hInD
        · exact absurd hInT hMissNotTake
        · exact hInD
      rw [← hAppend] at hSorted
      have hCoordLeMiss : coord ≤ miss :=
        (List.pairwise_append.mp hSorted).2.2 coord hCoordTake miss hMissDrop
      exact lt_of_le_of_lt hCoordLeMiss hMissLt
    have hFilterEq : chosen.filter (fun coord => coord.val < len) = chosen :=
      Finset.filter_true_of_mem hChosenLt
    have hCardEq : prefixCount chosen len = count := by
      unfold prefixCount
      rw [hFilterEq, smallestSubset_card hLe]
    rw [hCardEq]
    exact Nat.min_le_left _ _

/-- Every member of a left-shifted intersecting family avoiding coordinate `0` has a balanced prefix
`2 * prefixCount setA len = len` with `2 ≤ len ≤ dim`. -/
theorem exists_balanced_prefix_of_not_mem_origin {dim : ℕ} (hDim : 1 ≤ dim)
    {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam) (hShift : IsLeftShifted fam)
    {setA : Finset (Fin dim)} (hA : setA ∈ fam) (hNotOrig : (⟨0, hDim⟩ : Fin dim) ∉ setA) :
    ∃ len ∈ Finset.Icc 2 dim, 2 * prefixCount setA len = len := by
  by_contra hNone
  have hStrict : ∀ len : ℕ, 1 ≤ len → len ≤ dim → 2 * prefixCount setA len < len := by
    intro len hGe hLe
    induction len with
    | zero => omega
    | succ subLen ih =>
        by_cases hSubEmpty : subLen = 0
        · subst hSubEmpty
          have hEmpty : prefixCount setA 1 = 0 := by
            unfold prefixCount
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro coord hC hLt
            have hEq : coord = ⟨0, hDim⟩ := Fin.ext (by show coord.val = 0; omega)
            exact hNotOrig (hEq ▸ hC)
          change 2 * prefixCount setA 1 < 1
          omega
        · have hSubPred := ih (by omega) (by omega)
          have hAdd := prefixCount_succ setA (len := subLen) (by omega)
          have hLeSucc : 2 * prefixCount setA (subLen + 1) ≤ subLen + 1 := by
            split_ifs at hAdd <;> omega
          have hNe : 2 * prefixCount setA (subLen + 1) ≠ subLen + 1 := by
            intro hEq
            exact hNone ⟨subLen + 1, Finset.mem_Icc.mpr ⟨by omega, hLe⟩, hEq⟩
          omega
  -- Construct a disjoint set in `fam` from the `setA.card` smallest elements of `setAᶜ`.
  have hComplPref : ∀ len ≤ dim, prefixCount setA len + prefixCount setAᶜ len = len := by
    intro len hLen
    have hDisj :
        Disjoint (setA.filter (fun coord => coord.val < len))
          (setAᶜ.filter (fun coord => coord.val < len)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    have hUnion :
        setA.filter (fun coord => coord.val < len) ∪
          setAᶜ.filter (fun coord => coord.val < len) =
        Finset.univ.filter (fun coord : Fin dim => coord.val < len) := by
      ext coord
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      tauto
    have hUnivCard : (Finset.univ.filter (fun coord : Fin dim => coord.val < len)).card = len := by
      have hBij :
          (Finset.univ.filter (fun coord : Fin dim => coord.val < len)).card =
            (Finset.range len).card := by
        refine Finset.card_bij (fun coord _ => coord.val) ?_ ?_ ?_
        · intro coord hC
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hC).2
        · intro left _ right _ hEq
          exact Fin.ext hEq
        · intro idx hIdx
          have hLt : idx < len := Finset.mem_range.mp hIdx
          exact ⟨⟨idx, lt_of_lt_of_le hLt hLen⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt⟩, rfl⟩
      rw [hBij, Finset.card_range]
    unfold prefixCount
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, hUnivCard]
  have hPrefDimA : prefixCount setA dim = setA.card := by
    unfold prefixCount
    rw [Finset.filter_true_of_mem (fun coord _ => coord.isLt)]
  have hPrefDimC : prefixCount setAᶜ dim = setAᶜ.card := by
    unfold prefixCount
    rw [Finset.filter_true_of_mem (fun coord _ => coord.isLt)]
  have hCardLeCompl : setA.card ≤ setAᶜ.card := by
    have hS := hStrict dim hDim le_rfl
    have hSum := hComplPref dim le_rfl
    omega
  set disjSet := smallestSubset setAᶜ setA.card
  have hDisjSub : disjSet ⊆ setAᶜ := smallestSubset_subset setAᶜ setA.card
  have hDisjCard : disjSet.card = setA.card := smallestSubset_card hCardLeCompl
  have hDom : ∀ len ≤ dim, prefixCount setA len ≤ prefixCount disjSet len := by
    intro len hLen
    have hMin := prefixCount_smallestSubset_ge hCardLeCompl len
    have hAValLeCard : prefixCount setA len ≤ setA.card := Finset.card_filter_le _ _
    have hAValLeCompl : prefixCount setA len ≤ prefixCount setAᶜ len := by
      by_cases hLenEmpty : len = 0
      · subst hLenEmpty
        simp [prefixCount]
      · have hS := hStrict len (by omega) hLen
        have hSum := hComplPref len hLen
        omega
    exact (le_min hAValLeCard hAValLeCompl).trans hMin
  have hDisjInFam : disjSet ∈ fam :=
    mem_of_isLeftShifted_of_prefixCount_le hShift hA hDisjCard hDom
  obtain ⟨coord, hCoord⟩ := hInter setA hA disjSet hDisjInFam
  rcases Finset.mem_inter.mp hCoord with ⟨hInA, hInD⟩
  exact Finset.mem_compl.mp (hDisjSub hInD) hInA

/-- Reflect a set across the prefix `{0, ..., len - 1}`: complement inside the prefix and leave
coordinates `≥ len` unchanged. -/
def reflectPrefix {dim : ℕ} (setA : Finset (Fin dim)) (len : ℕ) : Finset (Fin dim) :=
  (Finset.univ.filter (fun coord => coord.val < len) \ setA) ∪
    setA.filter (fun coord => len ≤ coord.val)

theorem reflectPrefix_involutive {dim : ℕ} (setA : Finset (Fin dim)) (len : ℕ) :
    reflectPrefix (reflectPrefix setA len) len = setA := by
  ext coord
  simp only [reflectPrefix, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  by_cases hLt : coord.val < len
  · have hNotGe : ¬ len ≤ coord.val := by omega
    simp [hLt, hNotGe]
  · have hGe : len ≤ coord.val := by omega
    simp [hLt, hGe]

theorem prefixCount_reflectPrefix_of_le {dim : ℕ} (setA : Finset (Fin dim)) {len cut : ℕ}
    (hCut : cut ≤ len) (hLen : len ≤ dim) :
    prefixCount (reflectPrefix setA len) cut + prefixCount setA cut = cut := by
  have hFilterEq :
      (reflectPrefix setA len).filter (fun coord => coord.val < cut) =
        Finset.univ.filter (fun coord : Fin dim => coord.val < cut) \
          setA.filter (fun coord => coord.val < cut) := by
    ext coord
    simp only [reflectPrefix, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hNotA⟩ | ⟨_, hGe⟩, hLtCut⟩
      · exact ⟨hLtCut, fun h => hNotA h.1⟩
      · omega
    · rintro ⟨hLtCut, hNot⟩
      exact ⟨Or.inl ⟨by omega, fun hIn => hNot ⟨hIn, hLtCut⟩⟩, hLtCut⟩
  have hSub :
      setA.filter (fun coord => coord.val < cut) ⊆
        Finset.univ.filter (fun coord : Fin dim => coord.val < cut) := by
    intro coord hMem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hMem).2⟩
  have hUnivCard : (Finset.univ.filter (fun coord : Fin dim => coord.val < cut)).card = cut := by
    have hBij :
        (Finset.univ.filter (fun coord : Fin dim => coord.val < cut)).card =
          (Finset.range cut).card := by
      refine Finset.card_bij (fun coord _ => coord.val) ?_ ?_ ?_
      · intro coord hC
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hC).2
      · intro left _ right _ hEq
        exact Fin.ext hEq
      · intro idx hIdx
        have hLt : idx < cut := Finset.mem_range.mp hIdx
        exact ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt⟩, rfl⟩
    rw [hBij, Finset.card_range]
  unfold prefixCount
  rw [hFilterEq, Finset.card_sdiff_of_subset hSub, hUnivCard]
  have hLe : (setA.filter (fun coord => coord.val < cut)).card ≤ cut := by
    have hCardSub :
        (setA.filter (fun coord => coord.val < cut)).card ≤
          (Finset.univ.filter (fun coord : Fin dim => coord.val < cut)).card :=
      Finset.card_le_card hSub
    rwa [hUnivCard] at hCardSub
  omega

theorem prefixCount_reflectPrefix_of_ge {dim : ℕ} (setA : Finset (Fin dim)) {len cut : ℕ}
    (hGe : len ≤ cut) (hLen : len ≤ dim) (hBal : 2 * prefixCount setA len = len) :
    prefixCount (reflectPrefix setA len) cut = prefixCount setA cut := by
  have hSplitA :
      setA.filter (fun coord => coord.val < cut) =
        setA.filter (fun coord => coord.val < len) ∪
          setA.filter (fun coord => len ≤ coord.val ∧ coord.val < cut) := by
    ext coord
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hA, hLt⟩
      by_cases hL : coord.val < len
      · exact Or.inl ⟨hA, hL⟩
      · exact Or.inr ⟨hA, by omega, hLt⟩
    · rintro (⟨hA, hL⟩ | ⟨hA, _, hLt⟩)
      · exact ⟨hA, by omega⟩
      · exact ⟨hA, hLt⟩
  have hSplitR :
      (reflectPrefix setA len).filter (fun coord => coord.val < cut) =
        (reflectPrefix setA len).filter (fun coord => coord.val < len) ∪
          setA.filter (fun coord => len ≤ coord.val ∧ coord.val < cut) := by
    ext coord
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hR, hLt⟩
      by_cases hL : coord.val < len
      · exact Or.inl ⟨hR, hL⟩
      · rcases Finset.mem_union.mp hR with hPre | hTail
        · exact absurd (Finset.mem_filter.mp (Finset.mem_sdiff.mp hPre).1).2 hL
        · exact Or.inr ⟨(Finset.mem_filter.mp hTail).1, by omega, hLt⟩
    · rintro (⟨hR, hL⟩ | ⟨hA, hGeL, hLt⟩)
      · exact ⟨hR, by omega⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hGeL⟩), hLt⟩
  have hDisjA :
      Disjoint (setA.filter (fun coord => coord.val < len))
        (setA.filter (fun coord => len ≤ coord.val ∧ coord.val < cut)) := by
    refine Finset.disjoint_left.mpr ?_
    intro coord hL hR
    have hLt := (Finset.mem_filter.mp hL).2
    have hGeL := (Finset.mem_filter.mp hR).2.1
    omega
  have hDisjR :
      Disjoint ((reflectPrefix setA len).filter (fun coord => coord.val < len))
        (setA.filter (fun coord => len ≤ coord.val ∧ coord.val < cut)) := by
    refine Finset.disjoint_left.mpr ?_
    intro coord hL hR
    have hLt := (Finset.mem_filter.mp hL).2
    have hGeL := (Finset.mem_filter.mp hR).2.1
    omega
  have hAtLen := prefixCount_reflectPrefix_of_le setA le_rfl hLen
  unfold prefixCount at hAtLen hBal ⊢
  rw [hSplitR, Finset.card_union_of_disjoint hDisjR, hSplitA, Finset.card_union_of_disjoint hDisjA]
  omega

/-- Candidate balanced prefix lengths `len ∈ [2, dim]` where `2 * prefixCount setA len = len`. -/
def balTimes {dim : ℕ} (setA : Finset (Fin dim)) : Finset ℕ :=
  (Finset.Icc 2 dim).filter (fun len => 2 * prefixCount setA len = len)

/-- Smallest balanced prefix length of `setA`, or `0` if none exists. -/
def reflectTime {dim : ℕ} (setA : Finset (Fin dim)) : ℕ :=
  if hNe : (balTimes setA).Nonempty then (balTimes setA).min' hNe else 0

/-- Frankl reflection map: reflect across the smallest balanced prefix of `setA`. -/
def franklReflect {dim : ℕ} (setA : Finset (Fin dim)) : Finset (Fin dim) :=
  reflectPrefix setA (reflectTime setA)

/-- **Frankl Reflection Injection** (levelwise): in any left-shifted intersecting family on
`Fin dim` (`dim ≥ 1`), at every cardinality `level`, the number of sets avoiding `0` is at most
the number of sets containing `0`. -/
theorem frankl_reflection_level_le {dim : ℕ} (hDim : 1 ≤ dim)
    {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam) (hShift : IsLeftShifted fam)
    (level : ℕ) :
    (fam.filter (fun setA => setA.card = level ∧ (⟨0, hDim⟩ : Fin dim) ∉ setA)).card ≤
      (fam.filter (fun setA => setA.card = level ∧ (⟨0, hDim⟩ : Fin dim) ∈ setA)).card := by
  set origin : Fin dim := ⟨0, hDim⟩
  have hTimeSpec :
      ∀ setA ∈ fam, origin ∉ setA →
        2 ≤ reflectTime setA ∧ reflectTime setA ≤ dim ∧
        2 * prefixCount setA (reflectTime setA) = reflectTime setA ∧
        ∀ cut : ℕ, 1 ≤ cut → cut < reflectTime setA → 2 * prefixCount setA cut < cut := by
    intro setA hA hNotOrig
    obtain ⟨len, hLenIcc, hBal⟩ :=
      exists_balanced_prefix_of_not_mem_origin hDim hInter hShift hA hNotOrig
    have hNonempty : (balTimes setA).Nonempty := ⟨len, Finset.mem_filter.mpr ⟨hLenIcc, hBal⟩⟩
    have hEqMin : reflectTime setA = (balTimes setA).min' hNonempty := dif_pos hNonempty
    have hMinMem := Finset.min'_mem (balTimes setA) hNonempty
    rw [← hEqMin] at hMinMem
    rcases Finset.mem_filter.mp hMinMem with ⟨hIcc, hBalMin⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨hGe, hLe⟩
    refine ⟨hGe, hLe, hBalMin, ?_⟩
    intro cut hCutGe hCutLt
    induction cut with
    | zero => omega
    | succ subCut ih =>
        by_cases hSubEmpty : subCut = 0
        · subst hSubEmpty
          have hEmpty : prefixCount setA 1 = 0 := by
            unfold prefixCount
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro coord hC hLt
            have hEq : coord = origin := Fin.ext (by show coord.val = 0; omega)
            exact hNotOrig (hEq ▸ hC)
          change 2 * prefixCount setA 1 < 1
          omega
        · have hPred := ih (by omega) (by omega)
          have hAdd := prefixCount_succ setA (len := subCut) (by omega)
          have hLeSucc : 2 * prefixCount setA (subCut + 1) ≤ subCut + 1 := by
            split_ifs at hAdd <;> omega
          have hNe : 2 * prefixCount setA (subCut + 1) ≠ subCut + 1 := by
            intro hEq
            have hInBal : subCut + 1 ∈ balTimes setA :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hEq⟩
            have hMinLe : reflectTime setA ≤ subCut + 1 := by
              rw [hEqMin]
              exact Finset.min'_le _ _ hInBal
            omega
          omega
  have hPhiTime :
      ∀ setA ∈ fam, origin ∉ setA → reflectTime (franklReflect setA) = reflectTime setA := by
    intro setA hA hNotOrig
    obtain ⟨hGe, hLe, hBal, hStrictBefore⟩ := hTimeSpec setA hA hNotOrig
    set len := reflectTime setA
    have hPhiDef : franklReflect setA = reflectPrefix setA len := rfl
    have hBalPhi : 2 * prefixCount (franklReflect setA) len = len := by
      have hSum := prefixCount_reflectPrefix_of_le setA (len := len) (cut := len) le_rfl hLe
      rw [hPhiDef]
      omega
    have hLenInBal : len ∈ balTimes (franklReflect setA) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hGe, hLe⟩, hBalPhi⟩
    have hNonemptyPhi : (balTimes (franklReflect setA)).Nonempty := ⟨len, hLenInBal⟩
    have hEqMinPhi : reflectTime (franklReflect setA) =
        (balTimes (franklReflect setA)).min' hNonemptyPhi := dif_pos hNonemptyPhi
    rw [hEqMinPhi]
    refine le_antisymm (Finset.min'_le (balTimes (franklReflect setA)) len hLenInBal) ?_
    set minPhi := (balTimes (franklReflect setA)).min' hNonemptyPhi
    have hMinPhiMem := Finset.min'_mem (balTimes (franklReflect setA)) hNonemptyPhi
    rcases Finset.mem_filter.mp hMinPhiMem with ⟨hMinIcc, hMinBal⟩
    rcases Finset.mem_Icc.mp hMinIcc with ⟨hMinGe, _⟩
    change 2 * prefixCount (franklReflect setA) minPhi = minPhi at hMinBal
    change 2 ≤ minPhi at hMinGe
    by_contra hLt
    push Not at hLt
    have hSum := prefixCount_reflectPrefix_of_le setA (len := len) (cut := minPhi) hLt.le hLe
    rw [← hPhiDef] at hSum
    have hStrict := hStrictBefore minPhi (by omega) hLt
    omega
  refine Finset.card_le_card_of_injOn franklReflect ?_ ?_
  · intro setA hA
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA) with ⟨hAFam, hACard, hNotOrig⟩
    obtain ⟨hGe, hLe, hBal, hStrictBefore⟩ := hTimeSpec setA hAFam hNotOrig
    set len := reflectTime setA
    have hPhiDef : franklReflect setA = reflectPrefix setA len := rfl
    have hPhiCard : (franklReflect setA).card = setA.card := by
      have hAtDim := prefixCount_reflectPrefix_of_ge setA (len := len) (cut := dim) hLe hLe hBal
      rw [← hPhiDef] at hAtDim
      unfold prefixCount at hAtDim
      simpa [Finset.filter_true_of_mem (fun coord : Fin dim => fun _ => coord.isLt)] using hAtDim
    have hPhiOrig : origin ∈ franklReflect setA := by
      rw [hPhiDef]
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp [origin]; omega⟩, hNotOrig⟩)
    have hDom : ∀ cut ≤ dim, prefixCount setA cut ≤ prefixCount (franklReflect setA) cut := by
      intro cut hCut
      rw [hPhiDef]
      by_cases hCutEmpty : cut = 0
      · subst hCutEmpty
        simp [prefixCount]
      · by_cases hCutLt : cut < len
        · have hStrict := hStrictBefore cut (by omega) hCutLt
          have hSum := prefixCount_reflectPrefix_of_le setA hCutLt.le hLe
          omega
        · have hGeCut : len ≤ cut := by omega
          rw [prefixCount_reflectPrefix_of_ge setA hGeCut hLe hBal]
    have hPhiInFam : franklReflect setA ∈ fam :=
      mem_of_isLeftShifted_of_prefixCount_le hShift hAFam hPhiCard hDom
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hPhiInFam, hPhiCard.trans hACard, hPhiOrig⟩)
  · intro setA hA setB hB hEq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA) with ⟨hAFam, _, hANotOrig⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hB) with ⟨hBFam, _, hBNotOrig⟩
    have hSameTime : reflectTime setA = reflectTime setB := by
      rw [← hPhiTime setA hAFam hANotOrig, ← hPhiTime setB hBFam hBNotOrig, hEq]
    have hInv :
        reflectPrefix (franklReflect setA) (reflectTime setA) =
          reflectPrefix (franklReflect setB) (reflectTime setB) := by
      rw [hEq, hSameTime]
    simpa [franklReflect, reflectPrefix_involutive] using hInv

/-- **Frankl Reflection Weighted Bound**: in any left-shifted intersecting family on `Fin dim`
(`dim ≥ 1`), the total level-uniform weight is at most twice the weighted degree of coordinate `0`. -/
theorem frankl_reflection_weighted {dim : ℕ} (hDim : 1 ≤ dim)
    {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam) (hShift : IsLeftShifted fam)
    (weight : ℕ → ℕ) :
    weightedSum weight fam ≤ 2 * weightedDeg weight fam ⟨0, hDim⟩ := by
  set origin : Fin dim := ⟨0, hDim⟩
  have hSplit :
      weightedSum weight fam =
        weightedSum weight (fam.filter (origin ∈ ·)) +
          weightedSum weight (fam.filter (origin ∉ ·)) := by
    unfold weightedSum
    exact (Finset.sum_filter_add_sum_filter_not fam (origin ∈ ·) (fun setA => weight setA.card)).symm
  have hByLevel :
      ∀ subFam : Finset (Finset (Fin dim)),
        weightedSum weight subFam =
          ∑ level ∈ Finset.range (dim + 1),
            (subFam.filter (fun setA => setA.card = level)).card * weight level := by
    intro subFam
    have hPart :
        subFam = (Finset.range (dim + 1)).biUnion (fun level =>
          subFam.filter (fun setA => setA.card = level)) := by
      ext setA
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hA
        have hLe : setA.card ≤ dim := by simpa [Fintype.card_fin] using Finset.card_le_univ setA
        exact ⟨setA.card, by omega, hA, rfl⟩
      · rintro ⟨_, _, hA, _⟩
        exact hA
    unfold weightedSum
    conv_lhs => rw [hPart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun level _ => ?_
      have hC : ∑ setA ∈ subFam.filter (fun setA => setA.card = level), weight setA.card =
          ∑ _setA ∈ subFam.filter (fun setA => setA.card = level), weight level :=
        Finset.sum_congr rfl fun setA hA => by rw [(Finset.mem_filter.mp hA).2]
      rw [hC, Finset.sum_const_nat (fun _ _ => rfl)]
    · intro levelA _ levelB _ hNe
      refine Finset.disjoint_left.mpr ?_
      intro setA hA hB
      exact hNe ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
  have hAvoidLeStar :
      weightedSum weight (fam.filter (origin ∉ ·)) ≤
        weightedSum weight (fam.filter (origin ∈ ·)) := by
    rw [hByLevel, hByLevel]
    refine Finset.sum_le_sum fun level _ => ?_
    refine Nat.mul_le_mul_right _ ?_
    have hEqOut :
        (fam.filter (origin ∉ ·)).filter (fun setA => setA.card = level) =
          fam.filter (fun setA => setA.card = level ∧ origin ∉ setA) := by
      ext setA
      simp only [Finset.mem_filter]
      tauto
    have hEqIn :
        (fam.filter (origin ∈ ·)).filter (fun setA => setA.card = level) =
          fam.filter (fun setA => setA.card = level ∧ origin ∈ setA) := by
      ext setA
      simp only [Finset.mem_filter]
      tauto
    rw [hEqOut, hEqIn]
    exact frankl_reflection_level_le hDim hInter hShift level
  unfold weightedDeg
  omega

/-- **One-by-one Left-Shift Dichotomy**: starting from an intersecting family on `Fin dim`
(`dim ≥ 1`) whose every coordinate has weighted degree `< thresh`, repeated single left-shifts
either produce an intersecting family of equal total weight with some coordinate degree in
`[thresh, 2 * thresh)`, or prove that the total weight is strictly below `2 * thresh`. -/
theorem leftShift_degree_or_total_lt {dim : ℕ} (hDim : 1 ≤ dim) (weight : ℕ → ℕ) (thresh : ℕ)
    {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam)
    (hDegLt : ∀ coord : Fin dim, weightedDeg weight fam coord < thresh) :
    (∃ shifted : Finset (Finset (Fin dim)),
      SetIntersecting shifted ∧
      weightedSum weight shifted = weightedSum weight fam ∧
      ∃ coord : Fin dim,
        thresh ≤ weightedDeg weight shifted coord ∧
        weightedDeg weight shifted coord < 2 * thresh) ∨
    weightedSum weight fam < 2 * thresh := by
  have hInd :
      ∀ potential : ℕ,
        ∀ work : Finset (Finset (Fin dim)),
          totalCoordSum work = potential →
          SetIntersecting work →
          (∀ coord : Fin dim, weightedDeg weight work coord < thresh) →
          (∃ shifted : Finset (Finset (Fin dim)),
            SetIntersecting shifted ∧
            weightedSum weight shifted = weightedSum weight work ∧
            ∃ coord : Fin dim,
              thresh ≤ weightedDeg weight shifted coord ∧
              weightedDeg weight shifted coord < 2 * thresh) ∨
          weightedSum weight work < 2 * thresh := by
    intro potential
    induction potential using Nat.strong_induction_on with
    | h potential ih =>
        intro work hPot hWInter hWDeg
        by_cases hLs : IsLeftShifted work
        · right
          have hFrankl := frankl_reflection_weighted hDim hWInter hLs weight
          have hOrig := hWDeg ⟨0, hDim⟩
          omega
        · have hExPair : ∃ lo hi : Fin dim, lo < hi ∧ leftShift lo hi work ≠ work := by
            by_contra hNone
            push Not at hNone
            exact hLs hNone
          obtain ⟨lo, hi, hLt, hNe⟩ := hExPair
          set moved := leftShift lo hi work
          have hMovedInter : SetIntersecting moved := setIntersecting_leftShift lo hi hWInter
          have hMovedWeight : weightedSum weight moved = weightedSum weight work :=
            weightedSum_leftShift weight lo hi work
          have hMovedPot : totalCoordSum moved < potential := by
            rw [← hPot]
            exact totalCoordSum_leftShift_lt hLt hNe
          have hMovedDouble : ∀ coord : Fin dim, weightedDeg weight moved coord < 2 * thresh := by
            intro coord
            by_cases hIsLo : coord = lo
            · subst hIsLo
              have hLe : weightedDeg weight moved coord ≤
                  weightedDeg weight work coord + weightedDeg weight work hi :=
                weightedDeg_leftShift_lo_le weight coord hi work
              have hA := hWDeg coord
              have hB := hWDeg hi
              omega
            · by_cases hIsHi : coord = hi
              · subst hIsHi
                have hLe : weightedDeg weight moved coord ≤ weightedDeg weight work coord :=
                  weightedDeg_leftShift_hi_le weight hLt work
                have hB := hWDeg coord
                omega
              · rw [weightedDeg_leftShift_other weight hIsLo hIsHi work]
                have hC := hWDeg coord
                omega
          by_cases hReached : ∃ coord : Fin dim, thresh ≤ weightedDeg weight moved coord
          · left
            obtain ⟨coord, hGe⟩ := hReached
            exact ⟨moved, hMovedInter, hMovedWeight, coord, hGe, hMovedDouble coord⟩
          · push Not at hReached
            rcases ih _ hMovedPot moved rfl hMovedInter hReached with hFound | hSmall
            · left
              obtain ⟨sh, hShI, hShW, hDeg⟩ := hFound
              exact ⟨sh, hShI, hShW.trans hMovedWeight, hDeg⟩
            · right
              rwa [hMovedWeight] at hSmall
  exact hInd (totalCoordSum fam) fam rfl hInter hDegLt

end EarIntersectingTriangulations
