module

public import EarIntersectingTriangulations.CatalanWeights
public import EarIntersectingTriangulations.Polygon
public import EarIntersectingTriangulations.EarCompression
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import EarIntersectingTriangulations.ChallengeDefs

/-!
# Exact Ear-Intersecting Kalai–Meagher Conjecture with Full Star Uniqueness

This module completes the formal proof of the exact Kalai–Meagher conjecture for ear-intersecting
families of triangulations of a convex `sides`-gon (`sides ≥ 4`), establishing both the sharp upper
bound `|fam| ≤ T_{sides - 1}` and the complete equality characterization (`|fam| = T_{sides - 1}`
if and only if `fam` is a full ear-star).

## Proof structure

* `sides = 4` and `sides = 5`: direct characterization via ear-star counting and crossing diagonals.
* `sides ≥ 6`: split by maximum ear degree `h_max`:
  * **High degree** (`h_max ≥ T_{sides - 1} - T_{sides - 2}`): either `fam ⊆ earStar ear` (giving
    `≤ T_{sides - 1}` with equality iff `fam = earStar ear`), or `high_degree_ear_strict_bound`
    yields `fam.card < T_{sides - 1}`.
  * **Middle degree** (`T_{sides - 2} < h_max < T_{sides - 1} - T_{sides - 2}`):
    `borg_ear_product_bound` and quadratic convexity yield `fam.card < T_{sides - 1}`.
  * **Low degree** (`h_max ≤ T_{sides - 2}`):
    * `6 ≤ sides ≤ 14`: double counting and minimum-ear star-union bounds (with `card_triangulations_hexagon_triple_ears`,
      `card_triangulations_octagon_quad_ears`, and a 5-ear augmentation contradicting the middle-degree
      bound at `sides = 14`).
    * `15 ≤ sides`: parity-aware ear compression (`low_degree_ear_strict_large`).
-/

set_option autoImplicit false

@[expose] public section

namespace EarIntersectingTriangulations

open Finset

/-! ### Exact small Catalan triangulation counts -/

lemma catalan_step {n a b c prev next : ℕ}
    (hPrev : catalan n = prev)
    (hA : n + 2 = a) (hB : n + 1 = b) (hC : 4 * n + 2 = c)
    (hMul : a * next = c * prev) (hPos : 0 < a) :
    catalan b = next := by
  have hRec := catalan_recurrence n
  rw [hA, hB, hC, hPrev] at hRec
  exact Nat.eq_of_mul_eq_mul_left hPos (hRec.trans hMul.symm)

lemma polyTriangCount_of_catalan {m k v : ℕ} (hSub : m - 2 = k) (hCat : catalan k = v) :
    polyTriangCount m = v := by
  unfold polyTriangCount
  rw [hSub]
  exact hCat

theorem polyTriangCount_small_values :
    polyTriangCount 3 = 1 ∧
    polyTriangCount 4 = 2 ∧
    polyTriangCount 5 = 5 ∧
    polyTriangCount 6 = 14 ∧
    polyTriangCount 7 = 42 ∧
    polyTriangCount 8 = 132 ∧
    polyTriangCount 9 = 429 ∧
    polyTriangCount 10 = 1430 ∧
    polyTriangCount 11 = 4862 ∧
    polyTriangCount 12 = 16796 ∧
    polyTriangCount 13 = 58786 := by
  have hA : catalan 1 = 1 := catalan_one
  have hB : catalan 2 = 2 := catalan_two
  have hC : catalan 3 = 5 := catalan_three
  have hD : catalan 4 = 14 := catalan_step hC rfl rfl rfl rfl (by decide)
  have hE : catalan 5 = 42 := catalan_step hD rfl rfl rfl rfl (by decide)
  have hF : catalan 6 = 132 := catalan_step hE rfl rfl rfl rfl (by decide)
  have hG : catalan 7 = 429 := catalan_step hF rfl rfl rfl rfl (by decide)
  have hH : catalan 8 = 1430 := catalan_step hG rfl rfl rfl rfl (by decide)
  have hI : catalan 9 = 4862 := catalan_step hH rfl rfl rfl rfl (by decide)
  have hJ : catalan 10 = 16796 := catalan_step hI rfl rfl rfl rfl (by decide)
  have hK : catalan 11 = 58786 := catalan_step hJ rfl rfl rfl rfl (by decide)
  exact ⟨polyTriangCount_of_catalan rfl hA, polyTriangCount_of_catalan rfl hB,
    polyTriangCount_of_catalan rfl hC, polyTriangCount_of_catalan rfl hD,
    polyTriangCount_of_catalan rfl hE, polyTriangCount_of_catalan rfl hF,
    polyTriangCount_of_catalan rfl hG, polyTriangCount_of_catalan rfl hH,
    polyTriangCount_of_catalan rfl hI, polyTriangCount_of_catalan rfl hJ,
    polyTriangCount_of_catalan rfl hK⟩

/-! ### Middle-degree strict bound (`sides ≥ 6`) -/

/-- **Middle-Degree Strict Bound** (`sides ≥ 6`): if an ear-intersecting family has an ear whose
degree lies strictly between `T_{sides - 2}` and `T_{sides - 1} - T_{sides - 2}`, then
`fam.card < T_{sides - 1}`. -/
theorem intermediate_degree_ear_strict_bound {sides : ℕ} (hSides : 6 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersectingAt (by omega) fam)
    {ear : Chord sides} (hEar : ear ∈ allEars sides (by omega))
    (hLo : polyTriangCount (sides - 2) < earDeg fam ear)
    (hHi : earDeg fam ear < polyTriangCount (sides - 1) - polyTriangCount (sides - 2)) :
    fam.card < polyTriangCount (sides - 1) := by
  have hBorg := borg_ear_product_bound hSides hInter hEar
  have hSum := earDeg_add_avoid_eq_card fam ear
  set deg := earDeg fam ear
  set avoid := (fam.filter (ear ∉ ·)).card
  set triHi := polyTriangCount (sides - 1)
  set triLo := polyTriangCount (sides - 2)
  have hSubLe : triLo ≤ triHi := by omega
  have hStrictProd :
      triLo * (triHi - triLo) < deg * (triHi - deg) := by
    have hZ :
        ((triLo : ℤ) * ((triHi : ℤ) - (triLo : ℤ))) <
          (deg : ℤ) * ((triHi : ℤ) - (deg : ℤ)) := by
      have hFact :
          (deg : ℤ) * ((triHi : ℤ) - (deg : ℤ)) - (triLo : ℤ) * ((triHi : ℤ) - (triLo : ℤ)) =
            ((deg : ℤ) - (triLo : ℤ)) * (((triHi : ℤ) - (triLo : ℤ)) - (deg : ℤ)) := by ring
      have hPosA : (0 : ℤ) < (deg : ℤ) - (triLo : ℤ) := by omega
      have hPosB : (0 : ℤ) < ((triHi : ℤ) - (triLo : ℤ)) - (deg : ℤ) := by omega
      nlinarith
    have hCast :
        ((triLo * (triHi - triLo) : ℕ) : ℤ) < ((deg * (triHi - deg) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hSubLe, Nat.cast_sub (by omega)]
      exact hZ
    exact_mod_cast hCast
  have hAvoidLt : avoid < triHi - deg :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hBorg hStrictProd)
  omega

/-! ### Low-degree strict bound for small polygons (`6 ≤ sides ≤ 14`) -/

/-- **Low-Degree Strict Bound for Small Polygons** (`6 ≤ sides ≤ 14`): any ear-intersecting family
whose every ear has degree at most `T_{sides - 2}` satisfies `fam.card < T_{sides - 1}`. -/
theorem low_degree_ear_strict_small {sides : ℕ} (hLo : 6 ≤ sides) (hHi : sides ≤ 14)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersectingAt (by omega) fam)
    (hLowDeg : ∀ ear ∈ allEars sides (by omega), earDeg fam ear ≤ polyTriangCount (sides - 2)) :
    fam.card < polyTriangCount (sides - 1) := by
  by_cases hEmpty : fam = ∅
  · subst hEmpty
    simpa using polyTriangCount_pos (sides - 1)
  · have hNe : fam.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    let earCount : Triangulation sides → ℕ := fun tri =>
      ((allEars sides (by omega)).filter (· ∈ tri)).card
    obtain ⟨pivot, hPivotFam, hPivotMin⟩ := Finset.exists_min_image fam earCount hNe
    set minEars := earCount pivot
    have hMinGePair : 2 ≤ minEars := pair_le_card_ears (by omega) pivot
    set pivotEars := (allEars sides (by omega)).filter (· ∈ pivot)
    -- Star-union bound: `fam.card + (minEars - 1) ≤ minEars * T_{sides - 2}`.
    have hStarUnion : fam.card + (minEars - 1) ≤ minEars * polyTriangCount (sides - 2) := by
      have hCover : fam.erase pivot ⊆
          pivotEars.biUnion (fun ear => (fam.erase pivot).filter (ear ∈ ·)) := by
        intro tri hTri
        have hTriFam : tri ∈ fam := Finset.mem_of_mem_erase hTri
        obtain ⟨ear, hEarAll, hInP, hInT⟩ := hInter pivot hPivotFam tri hTriFam
        exact Finset.mem_biUnion.mpr ⟨ear, Finset.mem_filter.mpr ⟨hEarAll, hInP⟩,
          Finset.mem_filter.mpr ⟨hTri, hInT⟩⟩
      have hEachLe : ∀ ear ∈ pivotEars,
          ((fam.erase pivot).filter (ear ∈ ·)).card ≤ polyTriangCount (sides - 2) - 1 := by
        intro ear hEarP
        have hEarAll := (Finset.mem_filter.mp hEarP).1
        have hInP := (Finset.mem_filter.mp hEarP).2
        have hEraseEq : (fam.erase pivot).filter (ear ∈ ·) = (fam.filter (ear ∈ ·)).erase pivot := by
          ext tri; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hEraseEq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hPivotFam, hInP⟩)]
        have hDeg := hLowDeg ear hEarAll
        unfold earDeg at hDeg
        omega
      have hEraseLe : (fam.erase pivot).card ≤ minEars * (polyTriangCount (sides - 2) - 1) := by
        calc
          (fam.erase pivot).card
              ≤ (pivotEars.biUnion (fun ear => (fam.erase pivot).filter (ear ∈ ·))).card :=
                Finset.card_le_card hCover
          _ ≤ ∑ ear ∈ pivotEars, ((fam.erase pivot).filter (ear ∈ ·)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ _ear ∈ pivotEars, (polyTriangCount (sides - 2) - 1) :=
                Finset.sum_le_sum hEachLe
          _ = minEars * (polyTriangCount (sides - 2) - 1) := by
                rw [Finset.sum_const_nat (fun _ _ => rfl)]
      have hFamCard : fam.card = (fam.erase pivot).card + 1 :=
        (Finset.card_erase_add_one hPivotFam).symm
      have hPos := polyTriangCount_pos (sides - 2)
      have hMulSub :
          minEars * (polyTriangCount (sides - 2) - 1) + minEars =
            minEars * polyTriangCount (sides - 2) := by
        calc
          minEars * (polyTriangCount (sides - 2) - 1) + minEars
              = minEars * ((polyTriangCount (sides - 2) - 1) + 1) := by ring
          _ = minEars * polyTriangCount (sides - 2) := by rw [Nat.sub_add_cancel hPos]
      omega
    -- Double-counting bound: `∑ tri ∈ fam, earCount tri = ∑ ear ∈ allEars, earDeg fam ear`.
    have hDoubleEq :
        ∑ tri ∈ fam, earCount tri = ∑ ear ∈ allEars sides (by omega), earDeg fam ear := by
      calc
        ∑ tri ∈ fam, earCount tri
            = ∑ tri ∈ fam, ∑ ear ∈ allEars sides (by omega), if ear ∈ tri then 1 else 0 := by
              refine Finset.sum_congr rfl fun tri _ => ?_
              simp only [earCount, Finset.sum_boole, Nat.cast_id]
        _ = ∑ ear ∈ allEars sides (by omega), ∑ tri ∈ fam, if ear ∈ tri then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ ear ∈ allEars sides (by omega), earDeg fam ear := by
              refine Finset.sum_congr rfl fun ear _ => ?_
              simp only [earDeg, Finset.sum_boole, Nat.cast_id]
    have hSumLo : minEars * fam.card ≤ ∑ tri ∈ fam, earCount tri := by
      calc
        minEars * fam.card = ∑ _tri ∈ fam, minEars := by
              rw [Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
        _ ≤ ∑ tri ∈ fam, earCount tri := Finset.sum_le_sum fun tri hTri => hPivotMin tri hTri
    have hSumHi : ∑ ear ∈ allEars sides (by omega), earDeg fam ear ≤
        sides * polyTriangCount (sides - 2) := by
      calc
        ∑ ear ∈ allEars sides (by omega), earDeg fam ear
            ≤ ∑ _ear ∈ allEars sides (by omega), polyTriangCount (sides - 2) :=
              Finset.sum_le_sum fun ear hEar => hLowDeg ear hEar
        _ = sides * polyTriangCount (sides - 2) := by
              rw [Finset.sum_const_nat (fun _ _ => rfl), card_allEars (by omega)]
    have hDoubleCount : minEars * fam.card ≤ sides * polyTriangCount (sides - 2) :=
      hSumLo.trans (hDoubleEq ▸ hSumHi)
    obtain ⟨_, hTQuad, hTPent, hTHex, hTHept, hTOct, hTNon, hTDec, hTUndec, hTDodec, hTTridec⟩ :=
      polyTriangCount_small_values
    have hSidesDisj :
        sides = 6 ∨ sides = 7 ∨ sides = 8 ∨ sides = 9 ∨ sides = 10 ∨
        sides = 11 ∨ sides = 12 ∨ sides = 13 ∨ sides = 14 := by omega
    rcases hSidesDisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- `sides = 6`: `T_4 = 2`, `T_5 = 5`.
      rw [show (6 - 2 : ℕ) = 4 from rfl, hTQuad] at hStarUnion
      rw [show (6 - 1 : ℕ) = 5 from rfl, hTPent]
      by_cases hMinEq : minEars = 2
      · rw [hMinEq] at hStarUnion; omega
      · have hFamSub : fam ⊆ Finset.univ.filter (fun tri : Triangulation 6 =>
            3 ≤ ((allEars 6 (by omega)).filter (· ∈ tri)).card) := fun tri hTri =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change 3 ≤ earCount tri; have := hPivotMin tri hTri; omega⟩
        have hLe := (Finset.card_le_card hFamSub).trans card_triangulations_hexagon_triple_ears.le
        omega
    · -- `sides = 7`: `T_5 = 5`, `T_6 = 14`.
      rw [show (7 - 2 : ℕ) = 5 from rfl, hTPent] at hStarUnion hDoubleCount
      rw [show (7 - 1 : ℕ) = 6 from rfl, hTHex]
      by_cases hMinEq : minEars = 2
      · rw [hMinEq] at hStarUnion; omega
      · have hGe : 3 ≤ minEars := by omega
        have hMul : 3 * fam.card ≤ minEars * fam.card := Nat.mul_le_mul_right fam.card hGe
        omega
    · -- `sides = 8`: `T_6 = 14`, `T_7 = 42`.
      rw [show (8 - 2 : ℕ) = 6 from rfl, hTHex] at hStarUnion
      rw [show (8 - 1 : ℕ) = 7 from rfl, hTHept]
      by_cases hMinLe : minEars ≤ 3
      · have hUp : minEars * 14 ≤ 3 * 14 := Nat.mul_le_mul_right 14 hMinLe
        omega
      · have hFamSub : fam ⊆ Finset.univ.filter (fun tri : Triangulation 8 =>
            4 ≤ ((allEars 8 (by omega)).filter (· ∈ tri)).card) := fun tri hTri =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change 4 ≤ earCount tri; have := hPivotMin tri hTri; omega⟩
        have hLe := (Finset.card_le_card hFamSub).trans card_triangulations_octagon_quad_ears.le
        omega
    · -- `sides = 9`: `T_7 = 42`, `T_8 = 132`.
      rw [show (9 - 2 : ℕ) = 7 from rfl, hTHept] at hStarUnion hDoubleCount
      rw [show (9 - 1 : ℕ) = 8 from rfl, hTOct]
      by_cases hMinLe : minEars ≤ 3
      · have hUp : minEars * 42 ≤ 3 * 42 := Nat.mul_le_mul_right 42 hMinLe
        omega
      · have hGe : 4 ≤ minEars := by omega
        have hMul : 4 * fam.card ≤ minEars * fam.card := Nat.mul_le_mul_right fam.card hGe
        omega
    · -- `sides = 10`: `T_8 = 132`, `T_9 = 429`.
      rw [show (10 - 2 : ℕ) = 8 from rfl, hTOct] at hStarUnion hDoubleCount
      rw [show (10 - 1 : ℕ) = 9 from rfl, hTNon]
      by_cases hMinLe : minEars ≤ 3
      · have hUp : minEars * 132 ≤ 3 * 132 := Nat.mul_le_mul_right 132 hMinLe
        omega
      · have hGe : 4 ≤ minEars := by omega
        have hMul : 4 * fam.card ≤ minEars * fam.card := Nat.mul_le_mul_right fam.card hGe
        omega
    · -- `sides = 11`: `T_9 = 429`, `T_10 = 1430`.
      rw [show (11 - 2 : ℕ) = 9 from rfl, hTNon] at hStarUnion hDoubleCount
      rw [show (11 - 1 : ℕ) = 10 from rfl, hTDec]
      by_cases hMinLe : minEars ≤ 3
      · have hUp : minEars * 429 ≤ 3 * 429 := Nat.mul_le_mul_right 429 hMinLe
        omega
      · have hGe : 4 ≤ minEars := by omega
        have hMul : 4 * fam.card ≤ minEars * fam.card := Nat.mul_le_mul_right fam.card hGe
        omega
    · -- `sides = 12`: `T_10 = 1430`, `T_11 = 4862`.
      rw [show (12 - 2 : ℕ) = 10 from rfl, hTDec] at hStarUnion hDoubleCount
      rw [show (12 - 1 : ℕ) = 11 from rfl, hTUndec]
      by_cases hMinLe : minEars ≤ 3
      · have hUp : minEars * 1430 ≤ 3 * 1430 := Nat.mul_le_mul_right 1430 hMinLe
        omega
      · have hGe : 4 ≤ minEars := by omega
        have hMul : 4 * fam.card ≤ minEars * fam.card := Nat.mul_le_mul_right fam.card hGe
        omega
    · -- `sides = 13`: `T_11 = 4862`, `T_12 = 16796`.
      rw [show (13 - 2 : ℕ) = 11 from rfl, hTUndec] at hStarUnion hDoubleCount
      rw [show (13 - 1 : ℕ) = 12 from rfl, hTDodec]
      by_cases hMinLe : minEars ≤ 3
      · have hUp : minEars * 4862 ≤ 3 * 4862 := Nat.mul_le_mul_right 4862 hMinLe
        omega
      · have hGe : 4 ≤ minEars := by omega
        have hMul : 4 * fam.card ≤ minEars * fam.card := Nat.mul_le_mul_right fam.card hGe
        omega
    · -- `sides = 14`: `T_12 = 16796`, `T_13 = 58786`.
      rw [show (14 - 2 : ℕ) = 12 from rfl, hTDodec] at hStarUnion hDoubleCount hSumHi hLowDeg
      rw [show (14 - 1 : ℕ) = 13 from rfl, hTTridec]
      by_cases hMinLe : minEars ≤ 3
      · have hUp : minEars * 16796 ≤ 3 * 16796 := Nat.mul_le_mul_right 16796 hMinLe
        omega
      · have hGe : 4 ≤ minEars := by omega
        have hMul : 4 * fam.card ≤ minEars * fam.card := Nat.mul_le_mul_right fam.card hGe
        by_contra hNotLt
        have hCardEq : fam.card = 58786 := by omega
        -- Equality forces every member of `fam` to have `4` ears and every ear to have degree `16796`.
        have hSumEqExact : ∑ tri ∈ fam, earCount tri = 4 * fam.card := by
          omega
        have hEveryFour : ∀ tri ∈ fam, earCount tri = 4 := by
          intro tri hTri
          have hGeTri : 4 ≤ earCount tri := hGe.trans (hPivotMin tri hTri)
          by_contra hNeFour
          have hGtFour : 4 < earCount tri := by omega
          have hRest : ∑ u ∈ fam.erase tri, 4 ≤ ∑ u ∈ fam.erase tri, earCount u :=
            Finset.sum_le_sum fun u hU => hGe.trans (hPivotMin u (Finset.mem_of_mem_erase hU))
          have hSplit := (Finset.add_sum_erase fam earCount hTri).symm
          have hConst : ∑ _u ∈ fam.erase tri, 4 = (fam.card - 1) * 4 := by
            rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_erase_of_mem hTri]
          omega
        have hEveryDeg : ∀ ear ∈ allEars 14 (by omega), earDeg fam ear = 16796 := by
          intro ear hEar
          have hLeEar : earDeg fam ear ≤ 16796 := hLowDeg ear hEar
          by_contra hNeDeg
          have hLtDeg : earDeg fam ear < 16796 := by omega
          have hRest : ∑ e ∈ (allEars 14 (by omega)).erase ear, earDeg fam e ≤
              ∑ _e ∈ (allEars 14 (by omega)).erase ear, 16796 :=
            Finset.sum_le_sum fun e hE => hLowDeg e (Finset.mem_of_mem_erase hE)
          have hSplit := (Finset.add_sum_erase (allEars 14 (by omega)) (earDeg fam) hEar).symm
          have hConst : ∑ _e ∈ (allEars 14 (by omega)).erase ear, 16796 = 13 * 16796 := by
            rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_erase_of_mem hEar,
              card_allEars (by omega)]
          omega
        -- Find a 5th ear non-crossing with all 4 ears of `pivot`.
        set apSet : Finset (Fin 14) :=
          Finset.univ.filter (fun ap : Fin 14 => earChord 14 (by omega) ap ∈ pivot)
        have hApImg : apSet.image (earChord 14 (by omega)) = pivotEars := by
          ext c
          simp only [apSet, pivotEars, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨ap, hIn, rfl⟩; exact ⟨earChord_mem_allEars _ _ _, hIn⟩
          · rintro ⟨hAll, hIn⟩
            rcases Finset.mem_image.mp hAll with ⟨ap, _, rfl⟩
            exact ⟨ap, hIn, rfl⟩
        have hApCard : apSet.card = 4 := by
          have hPivFour := hEveryFour pivot hPivotFam
          change pivotEars.card = 4 at hPivFour
          rw [← hApImg, Finset.card_image_of_injective _ (earChord_injective (by omega))] at hPivFour
          exact hPivFour
        set blocked : Finset (Fin 14) := apSet ∪ apSet.image cyclicPred ∪ apSet.image cyclicSucc
        have hBlockedLt : blocked.card < (Finset.univ : Finset (Fin 14)).card := by
          have hLeA : (apSet ∪ apSet.image cyclicPred).card ≤ apSet.card + (apSet.image cyclicPred).card :=
            Finset.card_union_le _ _
          have hLeB : blocked.card ≤ (apSet ∪ apSet.image cyclicPred).card + (apSet.image cyclicSucc).card :=
            Finset.card_union_le _ _
          have hImgP : (apSet.image cyclicPred).card ≤ apSet.card := Finset.card_image_le
          have hImgS : (apSet.image cyclicSucc).card ≤ apSet.card := Finset.card_image_le
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        have hExistsFree : ∃ extraAp : Fin 14, extraAp ∉ blocked := by
          by_contra hAllBlocked
          push Not at hAllBlocked
          have hEqUniv : blocked = Finset.univ := Finset.eq_univ_iff_forall.mpr hAllBlocked
          rw [hEqUniv] at hBlockedLt
          exact lt_irrefl _ hBlockedLt
        obtain ⟨extraAp, hExtraFree⟩ := hExistsFree
        set extraEar := earChord 14 (by omega) extraAp
        have hExtraNotPiv : extraEar ∉ pivotEars := by
          intro hIn
          rw [← hApImg] at hIn
          rcases Finset.mem_image.mp hIn with ⟨ap, hAp, hEq⟩
          have hEqAp : ap = extraAp := earChord_injective (by omega) hEq
          exact hExtraFree (Finset.mem_union_left _ (Finset.mem_union_left _ (hEqAp ▸ hAp)))
        have hExtraNC : ∀ ear ∈ pivotEars, ¬ ChordsCross extraEar ear := by
          intro ear hIn hCross
          rw [← hApImg] at hIn
          rcases Finset.mem_image.mp hIn with ⟨ap, hAp, rfl⟩
          have hAdj := (chordsCross_earChord_iff (by omega) extraAp ap).mp hCross
          rcases hAdj with hR | hL
          · apply hExtraFree
            refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ap, hAp, ?_⟩))
            rw [hR, cyclicPred_cyclicSucc]
          · apply hExtraFree
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ap, hAp, hL.symm⟩)
        set extendedEars := insert extraEar pivotEars
        have hExtSub : extendedEars ⊆ allEars 14 (by omega) :=
          Finset.insert_subset (earChord_mem_allEars _ _ _) (Finset.filter_subset _ _)
        have hExtNC : ∀ chordA ∈ extendedEars, ∀ chordB ∈ extendedEars, ¬ ChordsCross chordA chordB := by
          intro chordA hA chordB hB
          rcases Finset.mem_insert.mp hA with rfl | hAMem <;>
            rcases Finset.mem_insert.mp hB with rfl | hBMem
          · exact chordsCross_irrefl _
          · exact hExtraNC chordB hBMem
          · exact fun h => hExtraNC chordA hAMem (chordsCross_symm h)
          · exact pivot.property.2 chordA (Finset.mem_filter.mp hAMem).2
              chordB (Finset.mem_filter.mp hBMem).2
        obtain ⟨extraTri, hExtraHas⟩ := ear_extension_exists (by omega) hExtSub hExtNC
        have hExtraCount : 5 ≤ earCount extraTri := by
          have hSubE : extendedEars ⊆ (allEars 14 (by omega)).filter (· ∈ extraTri) := fun c hC =>
            Finset.mem_filter.mpr ⟨hExtSub hC, hExtraHas hC⟩
          have hCardExt : extendedEars.card = 5 := by
            rw [Finset.card_insert_of_notMem hExtraNotPiv]
            have hPivFour := hEveryFour pivot hPivotFam
            change pivotEars.card = 4 at hPivFour
            omega
          calc
            5 = extendedEars.card := hCardExt.symm
            _ ≤ earCount extraTri := Finset.card_le_card hSubE
        have hExtraNotFam : extraTri ∉ fam := fun hIn => by
          have hFour := hEveryFour extraTri hIn
          omega
        -- Augment `fam` with `extraTri`: it stays ear-intersecting and enters the middle-degree regime!
        set augFam := insert extraTri fam
        have hAugInter : IsEarIntersectingAt (by omega) augFam := by
          intro triA hA triB hB
          rcases Finset.mem_insert.mp hA with rfl | hAFam <;>
            rcases Finset.mem_insert.mp hB with rfl | hBFam
          · exact ⟨extraEar, earChord_mem_allEars _ _ _,
              hExtraHas (Finset.mem_insert_self _ _), hExtraHas (Finset.mem_insert_self _ _)⟩
          · obtain ⟨ear, hEarAll, hInP, hInB⟩ := hInter pivot hPivotFam triB hBFam
            exact ⟨ear, hEarAll,
              hExtraHas (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hEarAll, hInP⟩)), hInB⟩
          · obtain ⟨ear, hEarAll, hInA, hInP⟩ := hInter triA hAFam pivot hPivotFam
            exact ⟨ear, hEarAll, hInA,
              hExtraHas (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hEarAll, hInP⟩))⟩
          · exact hInter triA hAFam triB hBFam
        have hAugDeg : earDeg augFam extraEar = 16797 := by
          unfold earDeg augFam
          have hExtraIn : extraEar ∈ extraTri := hExtraHas (Finset.mem_insert_self _ _)
          rw [Finset.filter_insert, if_pos hExtraIn,
            Finset.card_insert_of_notMem (fun h => hExtraNotFam (Finset.mem_filter.mp h).1)]
          have hD := hEveryDeg extraEar (earChord_mem_allEars _ _ _)
          unfold earDeg at hD
          omega
        have hCentLt := intermediate_degree_ear_strict_bound (sides := 14) (by omega) hAugInter
          (earChord_mem_allEars 14 (by omega) extraAp)
          (by rw [hAugDeg, show (14 - 2 : ℕ) = 12 from rfl, hTDodec]; omega)
          (by rw [hAugDeg, show (14 - 1 : ℕ) = 13 from rfl, show (14 - 2 : ℕ) = 12 from rfl,
            hTTridec, hTDodec]; omega)
        have hAugCard : augFam.card = 58787 := by
          rw [Finset.card_insert_of_notMem hExtraNotFam, hCardEq]
        rw [hAugCard, show (14 - 1 : ℕ) = 13 from rfl, hTTridec] at hCentLt
        omega

/-! ### Small polygons (`sides = 4` and `sides = 5`) -/

theorem earIntersecting_quad_characterization {fam : Finset (Triangulation 4)}
    (hInter : IsEarIntersectingAt (by omega) fam) :
    fam.card ≤ polyTriangCount 3 ∧
      (fam.card = polyTriangCount 3 ↔ ∃ ear ∈ allEars 4 (by omega), fam = earStar 4 ear) := by
  have hT := polyTriangCount_small_values.1
  rw [hT]
  have hCardLe : fam.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun triA hA triB hB => ?_
    obtain ⟨ear, _, hInA, hInB⟩ := hInter triA hA triB hB
    have hSingA : triA.val = {ear} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨hInA, fun c hC =>
        Finset.card_le_one.mp (by rw [triA.property.1]) c hC ear hInA⟩)
    have hSingB : triB.val = {ear} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨hInB, fun c hC =>
        Finset.card_le_one.mp (by rw [triB.property.1]) c hC ear hInB⟩)
    exact Triangulation.ext (hSingA.trans hSingB.symm)
  refine ⟨hCardLe, ?_⟩
  constructor
  · intro hEq
    obtain ⟨tri, hTriFam⟩ := Finset.card_pos.mp (by omega : 0 < fam.card)
    obtain ⟨apex, hInTri⟩ := exists_ear_mem (by omega : 4 ≤ 4) tri
    set ear := earChord 4 (by omega) apex
    have hEarAll : ear ∈ allEars 4 (by omega) := earChord_mem_allEars _ _ _
    refine ⟨ear, hEarAll, ?_⟩
    have hSub : fam ⊆ earStar 4 ear := by
      intro u hU
      have hUEq : u = tri := Finset.card_le_one.mp hCardLe u hU tri hTriFam
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUEq ▸ hInTri⟩
    have hStarCard : (earStar 4 ear).card = 1 := by
      rw [card_earStar (by omega) hEarAll, hT]
    exact Finset.eq_of_subset_of_card_le hSub (by omega)
  · rintro ⟨ear, hEarAll, rfl⟩
    rw [card_earStar (by omega) hEarAll, hT]

theorem earIntersecting_pentagon_characterization {fam : Finset (Triangulation 5)}
    (hInter : IsEarIntersectingAt (by omega) fam) :
    fam.card ≤ polyTriangCount 4 ∧
      (fam.card = polyTriangCount 4 ↔ ∃ ear ∈ allEars 5 (by omega), fam = earStar 5 ear) := by
  have hT := polyTriangCount_small_values.2.1
  rw [hT]
  by_cases hHasPair : ∃ ear ∈ allEars 5 (by omega), 2 ≤ earDeg fam ear
  · obtain ⟨ear, hEarAll, hDegGe⟩ := hHasPair
    have hStarCard : (earStar 5 ear).card = 2 := by
      rw [card_earStar (by omega) hEarAll, hT]
    have hFilterSub : fam.filter (ear ∈ ·) ⊆ earStar 5 ear := fun tri hTri =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hTri).2⟩
    have hStarEqFilter : fam.filter (ear ∈ ·) = earStar 5 ear :=
      Finset.eq_of_subset_of_card_le hFilterSub (by unfold earDeg at hDegGe; omega)
    have hStarSubFam : earStar 5 ear ⊆ fam := by
      rw [← hStarEqFilter]; exact Finset.filter_subset _ _
    have hFamSubStar : fam ⊆ earStar 5 ear := by
      intro tri hTri
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hEarNot
      rcases Finset.mem_image.mp hEarAll with ⟨apex, _, rfl⟩
      set apA := cyclicShift 2 apex
      set apB := cyclicShift 3 apex
      set earA := earChord 5 (by omega) apA
      set earB := earChord 5 (by omega) apB
      have hCrossAB : ChordsCross earA earB := by
        rw [chordsCross_earChord_iff (by omega)]
        left; unfold cyclicSucc apA apB; rw [cyclicShift_add]
      have hMissChoice : earA ∉ tri ∨ earB ∉ tri := by
        by_contra hBoth
        push Not at hBoth
        exact tri.property.2 earA hBoth.1 earB hBoth.2 hCrossAB
      have hBuild : ∀ (off : ℕ), (off = 2 ∨ off = 3) →
          earChord 5 (by omega) (cyclicShift off apex) ∉ tri → False := by
        intro off hOff hMiss
        set missAp := cyclicShift off apex
        set missEar := earChord 5 (by omega) missAp
        have hNeMiss : earChord 5 (by omega) apex ≠ missEar := by
          intro hEq
          have hApEq : cyclicShift 0 apex = cyclicShift off apex := by
            rw [cyclicShift_base]; exact earChord_injective (by omega) hEq
          have hOffEq := cyclicShift_inj_on_range apex (by omega) (by omega) hApEq
          omega
        have hNCMiss : ¬ ChordsCross (earChord 5 (by omega) apex) missEar := by
          rw [chordsCross_earChord_iff (by omega)]
          have hAdjEq : cyclicAdj 5 (cyclicShift 0 apex) (cyclicShift off apex) ↔
              cyclicAdj 5 apex missAp := by rw [cyclicShift_base]
          rw [← hAdjEq, cyclicAdj_cyclicShift_iff (by omega) apex (by omega) (by omega)]
          omega
        have hPairSub : ({earChord 5 (by omega) apex, missEar} : Finset (Chord 5)) ⊆
            allEars 5 (by omega) :=
          Finset.insert_subset (earChord_mem_allEars _ _ _)
            (Finset.singleton_subset_iff.mpr (earChord_mem_allEars _ _ _))
        have hPairNC : ∀ chordA ∈ ({earChord 5 (by omega) apex, missEar} : Finset (Chord 5)),
            ∀ chordB ∈ ({earChord 5 (by omega) apex, missEar} : Finset (Chord 5)),
            ¬ ChordsCross chordA chordB := by
          intro chordA hA chordB hB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          · exact chordsCross_irrefl _
          · exact hNCMiss
          · exact fun h => hNCMiss (chordsCross_symm h)
          · exact chordsCross_irrefl _
        obtain ⟨starTri, hStarHas⟩ := ear_extension_exists (by omega) hPairSub hPairNC
        have hStarVal : starTri.val = {earChord 5 (by omega) apex, missEar} :=
          (Finset.eq_of_subset_of_card_le hStarHas
            (by rw [starTri.property.1, Finset.card_pair hNeMiss])).symm
        have hStarInFam : starTri ∈ fam :=
          hStarSubFam (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hStarHas (Finset.mem_insert_self _ _)⟩)
        obtain ⟨shared, _, hInStar, hInTri⟩ := hInter starTri hStarInFam tri hTri
        rw [mem_triangulation_iff, hStarVal, Finset.mem_insert, Finset.mem_singleton] at hInStar
        rcases hInStar with rfl | rfl
        · exact hEarNot hInTri
        · exact hMiss hInTri
      rcases hMissChoice with hMissA | hMissB
      · exact hBuild 2 (Or.inl rfl) hMissA
      · exact hBuild 3 (Or.inr rfl) hMissB
    have hEqStar : fam = earStar 5 ear := Finset.Subset.antisymm hFamSubStar hStarSubFam
    refine ⟨by rw [hEqStar, hStarCard], ?_⟩
    exact ⟨fun _ => ⟨ear, hEarAll, hEqStar⟩, fun _ => by rw [hEqStar, hStarCard]⟩
  · push Not at hHasPair
    have hCardLe : fam.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun triA hA triB hB => ?_
      obtain ⟨ear, hEarAll, hInA, hInB⟩ := hInter triA hA triB hB
      have hDegLt := hHasPair ear hEarAll
      unfold earDeg at hDegLt
      have hDegLeUnit : (fam.filter (ear ∈ ·)).card ≤ 1 := by omega
      exact Finset.card_le_one.mp hDegLeUnit triA (Finset.mem_filter.mpr ⟨hA, hInA⟩)
        triB (Finset.mem_filter.mpr ⟨hB, hInB⟩)
    refine ⟨by omega, ?_⟩
    constructor
    · intro hEq; omega
    · rintro ⟨ear, hEarAll, rfl⟩
      rw [card_earStar (by omega) hEarAll, hT]

/-! ### Main Theorem: Exact Ear-Intersecting Kalai–Meagher Conjecture + Full Uniqueness -/

/-- **Exact Ear-Intersecting Kalai–Meagher Theorem (Bound and Full Star Uniqueness)**:
For every `sides ≥ 4` and every ear-intersecting family `fam` of triangulations of a convex
`sides`-gon, `fam.card ≤ T_{sides - 1}`, with equality if and only if `fam` is a full ear-star. -/
theorem kalai_meagher_ear_intersecting_theorem {sides : ℕ} (hsides : 4 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersectingAt hsides fam) :
    fam.card ≤ polyTriangCount (sides - 1) ∧
      (fam.card = polyTriangCount (sides - 1) ↔
        ∃ ear ∈ allEars sides hsides, fam = earStar sides ear) := by
  by_cases hQuad : sides = 4
  · subst hQuad
    exact earIntersecting_quad_characterization hInter
  · by_cases hPent : sides = 5
    · subst hPent
      exact earIntersecting_pentagon_characterization hInter
    · have hSix : 6 ≤ sides := by omega
      -- Split into High Degree, Middle Degree, and Low Degree regimes.
      by_cases hHigh : ∃ ear ∈ allEars sides hsides,
          polyTriangCount (sides - 1) - polyTriangCount (sides - 2) ≤ earDeg fam ear
      · obtain ⟨ear, hEarAll, hDegGe⟩ := hHigh
        by_cases hAvoidEmpty : fam.filter (ear ∉ ·) = ∅
        · have hSubStar : fam ⊆ earStar sides ear := by
            intro tri hTri
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hNot
            have hIn : tri ∈ fam.filter (ear ∉ ·) := Finset.mem_filter.mpr ⟨hTri, hNot⟩
            rw [hAvoidEmpty] at hIn
            exact Finset.notMem_empty tri hIn
          have hStarCard := card_earStar hsides hEarAll
          have hLe : fam.card ≤ polyTriangCount (sides - 1) := by
            rw [← hStarCard]; exact Finset.card_le_card hSubStar
          refine ⟨hLe, ?_⟩
          constructor
          · intro hEq
            exact ⟨ear, hEarAll, Finset.eq_of_subset_of_card_le hSubStar (by omega)⟩
          · rintro ⟨otherEar, hOtherAll, rfl⟩
            exact card_earStar hsides hOtherAll
        · have hStrict := high_degree_ear_strict_bound hSix hInter hEarAll hDegGe
            (Finset.nonempty_iff_ne_empty.mpr hAvoidEmpty)
          refine ⟨hStrict.le, ?_⟩
          constructor
          · intro hEq; omega
          · rintro ⟨otherEar, hOtherAll, rfl⟩
            exact card_earStar hsides hOtherAll
      · push Not at hHigh
        by_cases hCent : ∃ ear ∈ allEars sides hsides, polyTriangCount (sides - 2) < earDeg fam ear
        · obtain ⟨ear, hEarAll, hDegGt⟩ := hCent
          have hStrict := intermediate_degree_ear_strict_bound hSix hInter hEarAll hDegGt (hHigh ear hEarAll)
          refine ⟨hStrict.le, ?_⟩
          constructor
          · intro hEq; omega
          · rintro ⟨otherEar, hOtherAll, rfl⟩
            exact card_earStar hsides hOtherAll
        · push Not at hCent
          have hStrict : fam.card < polyTriangCount (sides - 1) := by
            by_cases hSmall : sides ≤ 14
            · exact low_degree_ear_strict_small hSix hSmall hInter hCent
            · exact low_degree_ear_strict_large (by omega) hInter hCent
          refine ⟨hStrict.le, ?_⟩
          constructor
          · intro hEq; omega
          · rintro ⟨otherEar, hOtherAll, rfl⟩
            exact card_earStar hsides hOtherAll

/-- **Exact Ear-Intersecting Kalai–Meagher Upper Bound**:
For every convex `sides`-gon with `4 ≤ sides` and every ear-intersecting family `fam` of
triangulations, `fam.card ≤ catalan (sides - 3)` (the number `T_{sides - 1} = C_{sides - 3}`
of triangulations of a `(sides - 1)`-gon). -/
theorem earIntersecting_card_le {sides : ℕ} (hsides : 4 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersecting fam) :
    fam.card ≤ catalan (sides - 3) := by
  have hBound :=
    (kalai_meagher_ear_intersecting_theorem hsides
      ((isEarIntersecting_iff_allEars hsides fam).mp hInter)).1
  have hCount : polyTriangCount (sides - 1) = catalan (sides - 3) := by
    unfold polyTriangCount
    exact congrArg catalan (by omega)
  rwa [hCount] at hBound

/-- **Full Ear-Star Uniqueness for Maximum Ear-Intersecting Families**:
For every convex `sides`-gon with `4 ≤ sides` and every ear-intersecting family `fam` of
triangulations, `fam.card = catalan (sides - 3)` if and only if `fam` is the full ear-star
of some ear chord `ear`. -/
theorem earIntersecting_card_eq_iff {sides : ℕ} (hsides : 4 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersecting fam) :
    fam.card = catalan (sides - 3) ↔
      ∃ ear : Chord sides, IsEar ear ∧ IsEarStar ear fam := by
  have hIff :=
    (kalai_meagher_ear_intersecting_theorem hsides
      ((isEarIntersecting_iff_allEars hsides fam).mp hInter)).2
  have hCount : polyTriangCount (sides - 1) = catalan (sides - 3) := by
    unfold polyTriangCount
    exact congrArg catalan (by omega)
  rw [hCount] at hIff
  rw [hIff]
  constructor
  · rintro ⟨ear, hEar, hEq⟩
    exact ⟨ear, (isEar_iff_mem_allEars hsides ear).mpr hEar,
      (isEarStar_iff_eq_earStar ear fam).mpr hEq⟩
  · rintro ⟨ear, hEar, hStar⟩
    exact ⟨ear, (isEar_iff_mem_allEars hsides ear).mp hEar,
      (isEarStar_iff_eq_earStar ear fam).mp hStar⟩

end EarIntersectingTriangulations
