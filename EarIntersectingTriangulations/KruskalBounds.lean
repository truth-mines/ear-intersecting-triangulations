module

public import EarIntersectingTriangulations.CatalanWeights
public import EarIntersectingTriangulations.CrossIntersection
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Kruskal–Katona Complementary-Level Bounds on Non-Crossing Ear Cubes

This module combines Mathlib's `Finset.iterated_kk` and `Finset.kruskal_katona_lovasz_form` with
double counting in regular inclusion graphs and the Catalan weight bounds from `CatalanWeights` to
prove the non-crossing cube cross-intersection inequalities:

* `card_le_card_shadow_iterate_of_subset_powersetCard`: double-counting shadow inequality
  `|fam| ≤ |∂^[levelHi - levelLo] fam|` for `fam ⊆ ground.powersetCard levelHi` when
  `levelLo + levelHi = ground.card`.
* `downSet_level_card_le_complementary`: for any down-set `downSet ⊆ 2^{Fin dim}`, `ambient ≤ dim`,
  and `levelLo ≤ levelHi` with `levelLo + levelHi = ambient`, if `|downSet^(levelHi)| < C(ambient, levelHi)`
  then `|downSet^(levelHi)| ≤ |downSet^(levelLo)|`.
* `crossIntersecting_complementary_level_bound`: complementary-level inequality via up-set closure
  and complement down-set (`Lemma 1(2)`).
* `high_degree_strict_bound`: strict bound `w_H(U) + w_A(V) < T_{sides - 1}` when
  `w_H(U) ≥ T_{sides - 1} - T_{sides - 2}` (`Lemma 1(3)`).
* `shifted_level_bound`: shifted-level bound `7 * w_A(V) ≤ 3 * (T_{sides - 1} - w_H(U))` for
  `sides ≥ 15`, `dim = sides / 2 - 1`, and `13 * w_H(U) > 25 * T_{sides - 2}` (`Lemma 1(4)`).
-/

set_option autoImplicit false

@[expose] public section

namespace EarIntersectingTriangulations

open Finset
open scoped FinsetFamily

/-! ### Double-counting shadow lemma and Kruskal–Katona down-set bounds -/

/-- Double-counting shadow bound: inside a ground set of size `ambient = levelLo + levelHi`,
every family of `levelHi`-subsets has iterated shadow at level `levelLo` at least as large as the
family itself. -/
theorem card_le_card_shadow_iterate_of_subset_powersetCard {dim ambient levelLo levelHi : ℕ}
    {ground : Finset (Fin dim)} (hGround : ground.card = ambient)
    (hLe : levelLo ≤ levelHi) (hSum : levelLo + levelHi = ambient)
    {fam : Finset (Finset (Fin dim))} (hSub : fam ⊆ ground.powersetCard levelHi) :
    fam.card ≤ (∂^[levelHi - levelLo] fam).card := by
  set diff := levelHi - levelLo
  set shad := ∂^[diff] fam
  set pairs := (fam ×ˢ shad).filter (fun pair => pair.2 ⊆ pair.1)
  have hSizedFam : (fam : Set (Finset (Fin dim))).Sized levelHi := by
    intro setA hA
    exact (Finset.mem_powersetCard.mp (hSub (Finset.mem_coe.mp hA))).2
  have hSizedShad : (shad : Set (Finset (Fin dim))).Sized levelLo := by
    have hIter := hSizedFam.shadow_iterate (k := diff)
    have hEq : levelHi - diff = levelLo := by omega
    rwa [hEq] at hIter
  -- Lower count: every `sup ∈ fam` has `C(levelHi, levelLo)` subsets in `shad`.
  have hLower : pairs.card = fam.card * Nat.choose levelHi levelLo := by
    have hFib :
        pairs.card = ∑ sup ∈ fam, (shad.filter (fun sub => sub ⊆ sup)).card := by
      have hBi :
          pairs = fam.biUnion (fun sup => (shad.filter (fun sub => sub ⊆ sup)).map
            ⟨fun sub => (sup, sub), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext pair
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨hSup, hShad⟩, hSub⟩
          exact ⟨pair.1, hSup, pair.2, ⟨hShad, hSub⟩, Prod.mk.eta⟩
        · rintro ⟨sup, hSup, sub, ⟨hShad, hSub⟩, rfl⟩
          exact ⟨⟨hSup, hShad⟩, hSub⟩
      rw [hBi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun sup _ => by rw [Finset.card_map]
      · intro supA _ supB _ hNe
        refine Finset.disjoint_left.mpr ?_
        intro pair hPA hPB
        rcases Finset.mem_map.mp hPA with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hPB with ⟨_, _, hEq⟩
        exact hNe (Prod.mk.inj hEq).1.symm
    rw [hFib]
    have hEach :
        ∀ sup ∈ fam, (shad.filter (fun sub => sub ⊆ sup)).card = Nat.choose levelHi levelLo := by
      intro sup hSup
      have hSupCard : sup.card = levelHi := hSizedFam (Finset.mem_coe.mpr hSup)
      have hEqPow : shad.filter (fun sub => sub ⊆ sup) = sup.powersetCard levelLo := by
        ext sub
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hSh, hSubSup⟩
          exact ⟨hSubSup, hSizedShad (Finset.mem_coe.mpr hSh)⟩
        · rintro ⟨hSubSup, hSubCard⟩
          refine ⟨?_, hSubSup⟩
          rw [Finset.mem_shadow_iterate_iff_exists_sdiff]
          refine ⟨sup, hSup, hSubSup, ?_⟩
          rw [Finset.card_sdiff_of_subset hSubSup, hSupCard, hSubCard]
      rw [hEqPow, Finset.card_powersetCard, hSupCard]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const_nat (fun _ _ => rfl)]
  -- Upper count: every `sub ∈ shad` has at most `C(levelHi, levelLo)` supersets in `fam`.
  have hUpper : pairs.card ≤ shad.card * Nat.choose levelHi levelLo := by
    have hFib :
        pairs.card = ∑ sub ∈ shad, (fam.filter (fun sup => sub ⊆ sup)).card := by
      have hBi :
          pairs = shad.biUnion (fun sub => (fam.filter (fun sup => sub ⊆ sup)).map
            ⟨fun sup => (sup, sub), fun _ _ h => (Prod.mk.inj h).1⟩) := by
        ext pair
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨hSup, hShad⟩, hSub⟩
          exact ⟨pair.2, hShad, pair.1, ⟨hSup, hSub⟩, Prod.mk.eta⟩
        · rintro ⟨sub, hShad, sup, ⟨hSup, hSub⟩, rfl⟩
          exact ⟨⟨hSup, hShad⟩, hSub⟩
      rw [hBi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun sub _ => by rw [Finset.card_map]
      · intro subA _ subB _ hNe
        refine Finset.disjoint_left.mpr ?_
        intro pair hPA hPB
        rcases Finset.mem_map.mp hPA with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hPB with ⟨_, _, hEq⟩
        exact hNe (Prod.mk.inj hEq).2.symm
    rw [hFib]
    calc
      ∑ sub ∈ shad, (fam.filter (fun sup => sub ⊆ sup)).card
          ≤ ∑ _sub ∈ shad, Nat.choose levelHi levelLo := by
            refine Finset.sum_le_sum fun sub hSh => ?_
            have hSubCard : sub.card = levelLo := hSizedShad (Finset.mem_coe.mpr hSh)
            have hSubGround : sub ⊆ ground := by
              rcases Finset.mem_shadow_iterate_iff_exists_sdiff.mp hSh with ⟨sup, hSup, hSubSup, _⟩
              exact hSubSup.trans (Finset.mem_powersetCard.mp (hSub hSup)).1
            have hCardLe :
                (fam.filter (fun sup => sub ⊆ sup)).card ≤
                  ((ground \ sub).powersetCard diff).card := by
              refine Finset.card_le_card_of_injOn (fun sup => sup \ sub) ?_ ?_
              · intro sup hSupMem
                rcases Finset.mem_filter.mp (Finset.mem_coe.mp hSupMem) with ⟨hSupFam, hSubSup⟩
                rcases Finset.mem_powersetCard.mp (hSub hSupFam) with ⟨hSupGround, hSupCard⟩
                refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨?_, ?_⟩)
                · exact Finset.sdiff_subset_sdiff hSupGround le_rfl
                · rw [Finset.card_sdiff_of_subset hSubSup, hSupCard, hSubCard]
              · intro supA hA supB hB hEq
                dsimp only at hEq
                have hSubA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
                have hSubB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
                rw [← Finset.sdiff_union_of_subset hSubA, ← Finset.sdiff_union_of_subset hSubB, hEq]
            have hPowCard : ((ground \ sub).powersetCard diff).card = Nat.choose levelHi levelLo := by
              rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hSubGround, hGround,
                hSubCard]
              have hEqHi : ambient - levelLo = levelHi := by omega
              rw [hEqHi, Nat.choose_symm hLe]
            exact hCardLe.trans hPowCard.le
      _ = shad.card * Nat.choose levelHi levelLo := by
            rw [Finset.sum_const_nat (fun _ _ => rfl)]
  rw [hLower] at hUpper
  exact Nat.le_of_mul_le_mul_right hUpper (Nat.choose_pos hLe)

/-- Kruskal–Katona lower bound for down-sets: if a down-set has at least `C(ambient, levelHi)`
sets at level `levelHi`, then it has at least `C(ambient, levelLo)` sets at every lower level
`levelLo ≤ levelHi`. -/
theorem downSet_level_card_ge_choose_of_ge {dim ambient levelLo levelHi : ℕ}
    {downSet : Finset (Finset (Fin dim))} (hHer : IsHereditary downSet)
    (hAmbLe : ambient ≤ dim) (hLoLe : levelLo ≤ levelHi) (hHiLe : levelHi ≤ ambient)
    (hGe : Nat.choose ambient levelHi ≤ (downSet.filter (fun setA => setA.card = levelHi)).card) :
    Nat.choose ambient levelLo ≤ (downSet.filter (fun setA => setA.card = levelLo)).card := by
  set hiLayer := downSet.filter (fun setA => setA.card = levelHi)
  have hSized : (hiLayer : Set (Finset (Fin dim))).Sized levelHi :=
    fun setA hA => (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
  have hKK := Finset.kruskal_katona_lovasz_form (i := levelHi - levelLo)
    (r := levelHi) (k := ambient) (n := dim) (by omega) hHiLe hAmbLe hSized hGe
  have hSubLo : levelHi - (levelHi - levelLo) = levelLo := by omega
  rw [hSubLo] at hKK
  have hShadSub : ∂^[levelHi - levelLo] hiLayer ⊆ downSet.filter (fun setA => setA.card = levelLo) := by
    intro sub hSub
    rw [Finset.mem_shadow_iterate_iff_exists_sdiff] at hSub
    rcases hSub with ⟨sup, hSup, hSubSup, hDiffCard⟩
    rcases Finset.mem_filter.mp hSup with ⟨hSupDown, hSupCard⟩
    have hSubCard : sub.card = levelLo := by
      have hAdd := Finset.card_sdiff_add_card_eq_card hSubSup
      omega
    exact Finset.mem_filter.mpr ⟨hHer sup hSupDown sub hSubSup, hSubCard⟩
  exact hKK.trans (Finset.card_le_card hShadSub)

/-- Kruskal–Katona complementary-level bound for down-sets: if `ambient ≤ dim`, `levelLo ≤ levelHi`,
`levelLo + levelHi = ambient`, and `|downSet^(levelHi)| < C(ambient, levelHi)`, then
`|downSet^(levelHi)| ≤ |downSet^(levelLo)|`. -/
theorem downSet_level_card_le_complementary {dim ambient levelLo levelHi : ℕ}
    {downSet : Finset (Finset (Fin dim))} (hHer : IsHereditary downSet)
    (hAmbLe : ambient ≤ dim) (hLoLe : levelLo ≤ levelHi) (hSum : levelLo + levelHi = ambient)
    (hLt : (downSet.filter (fun setA => setA.card = levelHi)).card < Nat.choose ambient levelHi) :
    (downSet.filter (fun setA => setA.card = levelHi)).card ≤
      (downSet.filter (fun setA => setA.card = levelLo)).card := by
  set hiLayer := downSet.filter (fun setA => setA.card = levelHi)
  set ground : Finset (Fin dim) := Finset.univ.filter (fun coord => coord.val < ambient)
  have hGroundCard : ground.card = ambient := by
    have hBi : ground.card = (Finset.range ambient).card := by
      refine Finset.card_bij (fun coord _ => coord.val) ?_ ?_ ?_
      · intro coord hC; exact Finset.mem_range.mpr (Finset.mem_filter.mp hC).2
      · intro left _ right _ hEq; exact Fin.ext hEq
      · intro idx hIdx
        have hIdxLt : idx < ambient := Finset.mem_range.mp hIdx
        exact ⟨⟨idx, lt_of_lt_of_le hIdxLt hAmbLe⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIdxLt⟩, rfl⟩
    rw [hBi, Finset.card_range]
  set pool := ground.powersetCard levelHi
  have hPoolCard : pool.card = Nat.choose ambient levelHi := by
    rw [Finset.card_powersetCard, hGroundCard]
  -- Build a colex initial segment of size `hiLayer.card` inside `pool`.
  set colexPool : Finset (_root_.Colex (Finset (Fin dim))) := pool.image _root_.toColex
  have hColexPoolCard : colexPool.card = pool.card :=
    Finset.card_image_of_injective pool (fun _ _ h => _root_.toColex_inj.mp h)
  set sortedPool := colexPool.sort (· ≤ ·)
  set initColex : Finset (_root_.Colex (Finset (Fin dim))) := (sortedPool.take hiLayer.card).toFinset
  set initFam : Finset (Finset (Fin dim)) := initColex.image _root_.ofColex
  have hLePool : hiLayer.card ≤ colexPool.card := by omega
  have hInitSubPool : initFam ⊆ pool := by
    intro setA hA
    rcases Finset.mem_image.mp hA with ⟨col, hCol, rfl⟩
    have hInSorted : col ∈ sortedPool := List.mem_of_mem_take (List.mem_toFinset.mp hCol)
    have hInColexPool : col ∈ colexPool := (Finset.mem_sort (r := (· ≤ ·))).mp hInSorted
    rcases Finset.mem_image.mp hInColexPool with ⟨orig, hOrig, hEq⟩
    have hOrigEq : _root_.ofColex col = orig := by
      rw [← hEq]
      rfl
    rwa [hOrigEq]
  have hInitCard : initFam.card = hiLayer.card := by
    have hOfInj : Function.Injective (_root_.ofColex : _root_.Colex (Finset (Fin dim)) → Finset (Fin dim)) :=
      fun _ _ h => _root_.ofColex_inj.mp h
    rw [Finset.card_image_of_injective initColex hOfInj]
    have hNodup : (sortedPool.take hiLayer.card).Nodup :=
      (Finset.sort_nodup (r := (· ≤ ·)) colexPool).take
    rw [List.toFinset_card_of_nodup hNodup, List.length_take, Finset.length_sort]
    exact Nat.min_eq_left hLePool
  have hPoolInitSeg : Finset.Colex.IsInitSeg pool levelHi := by
    refine ⟨Set.sized_powersetCard _ _, ?_⟩
    intro setA setB hA hBA
    rcases Finset.mem_powersetCard.mp hA with ⟨hAGround, _⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, hBA.2⟩
    intro coord hCoord
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hColexImg :
        _root_.toColex (setB.image Fin.val) < _root_.toColex (setA.image Fin.val) :=
      (Finset.Colex.toColex_image_lt_toColex_image Fin.val_strictMono).mpr hBA.1
    refine Finset.Colex.forall_lt_mono hColexImg.le ?_ coord.val
      (Finset.mem_image.mpr ⟨coord, hCoord, rfl⟩)
    intro val hVal
    rcases Finset.mem_image.mp hVal with ⟨elem, hElem, rfl⟩
    exact (Finset.mem_filter.mp (hAGround hElem)).2
  have hInitSeg : Finset.Colex.IsInitSeg initFam levelHi := by
    refine ⟨fun setA hA => (Finset.mem_powersetCard.mp (hInitSubPool (Finset.mem_coe.mp hA))).2, ?_⟩
    intro setA setB hA hBA
    have hAPool : setA ∈ pool := hInitSubPool hA
    have hBPool : setB ∈ pool := hPoolInitSeg.2 hAPool hBA
    have hBInColex : _root_.toColex setB ∈ colexPool :=
      Finset.mem_image.mpr ⟨setB, hBPool, rfl⟩
    have hBInSorted : _root_.toColex setB ∈ sortedPool :=
      (Finset.mem_sort (r := (· ≤ ·))).mpr hBInColex
    have hAInTake : _root_.toColex setA ∈ sortedPool.take hiLayer.card := by
      rcases Finset.mem_image.mp hA with ⟨col, hCol, hEq⟩
      have hColEq : col = _root_.toColex setA := by
        rw [← hEq]; rfl
      exact List.mem_toFinset.mp (hColEq ▸ hCol)
    have hBInTake : _root_.toColex setB ∈ sortedPool.take hiLayer.card := by
      by_contra hNotTake
      have hAppend : sortedPool.take hiLayer.card ++ sortedPool.drop hiLayer.card = sortedPool :=
        List.take_append_drop hiLayer.card sortedPool
      have hBInDrop : _root_.toColex setB ∈ sortedPool.drop hiLayer.card := by
        rw [← hAppend] at hBInSorted
        rcases List.mem_append.mp hBInSorted with hT | hD
        · exact absurd hT hNotTake
        · exact hD
      have hSorted := Finset.pairwise_sort colexPool (· ≤ ·)
      change sortedPool.Pairwise (· ≤ ·) at hSorted
      rw [← hAppend] at hSorted
      have hLeAB : _root_.toColex setA ≤ _root_.toColex setB :=
        (List.pairwise_append.mp hSorted).2.2 _ hAInTake _ hBInDrop
      exact not_lt_of_ge hLeAB hBA.1
    exact Finset.mem_image.mpr ⟨_root_.toColex setB, List.mem_toFinset.mpr hBInTake, rfl⟩
  have hSizedHi : (hiLayer : Set (Finset (Fin dim))).Sized levelHi :=
    fun setA hA => (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
  have hShadSub : ∂^[levelHi - levelLo] hiLayer ⊆ downSet.filter (fun setA => setA.card = levelLo) := by
    intro sub hSub
    rw [Finset.mem_shadow_iterate_iff_exists_sdiff] at hSub
    rcases hSub with ⟨sup, hSup, hSubSup, hDiffCard⟩
    rcases Finset.mem_filter.mp hSup with ⟨hSupDown, hSupCard⟩
    have hSubCard : sub.card = levelLo := by
      have hAdd := Finset.card_sdiff_add_card_eq_card hSubSup
      omega
    exact Finset.mem_filter.mpr ⟨hHer sup hSupDown sub hSubSup, hSubCard⟩
  calc
    hiLayer.card = initFam.card := hInitCard.symm
    _ ≤ (∂^[levelHi - levelLo] initFam).card :=
          card_le_card_shadow_iterate_of_subset_powersetCard hGroundCard hLoLe hSum hInitSubPool
    _ ≤ (∂^[levelHi - levelLo] hiLayer).card :=
          Finset.iterated_kk hSizedHi hInitCard.le hInitSeg
    _ ≤ (downSet.filter (fun setA => setA.card = levelLo)).card :=
          Finset.card_le_card hShadSub

/-! ### Complementary-level identity and paired-level algebra (`Lemma 1(2)`) -/

/-- Algebraic pairing identity on `{0, ..., top}`: summing `f r * (g (top - r) - g r)` pairs
complementary levels `r` and `top - r` with `2 * r < top`. -/
theorem sum_range_paired_diff (top : ℕ) (countFn weightFn : ℕ → ℤ) :
    ∑ level ∈ Finset.range (top + 1),
        countFn level * (weightFn (top - level) - weightFn level) =
      ∑ level ∈ (Finset.range (top + 1)).filter (fun level => 2 * level < top),
        (weightFn level - weightFn (top - level)) * (countFn (top - level) - countFn level) := by
  set loSet := (Finset.range (top + 1)).filter (fun level => 2 * level < top)
  set eqSet := (Finset.range (top + 1)).filter (fun level => 2 * level = top)
  set hiSet := (Finset.range (top + 1)).filter (fun level => top < 2 * level)
  have hSplit :
      ∑ level ∈ Finset.range (top + 1),
          countFn level * (weightFn (top - level) - weightFn level) =
        ∑ level ∈ loSet, countFn level * (weightFn (top - level) - weightFn level) +
        ∑ level ∈ eqSet, countFn level * (weightFn (top - level) - weightFn level) +
        ∑ level ∈ hiSet, countFn level * (weightFn (top - level) - weightFn level) := by
    have hUnion : Finset.range (top + 1) = (loSet ∪ eqSet) ∪ hiSet := by
      ext level
      simp only [loSet, eqSet, hiSet, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    have hDisjLE : Disjoint loSet eqSet := by
      refine Finset.disjoint_left.mpr fun level hL hE => ?_
      have hLt := (Finset.mem_filter.mp hL).2
      have hEq := (Finset.mem_filter.mp hE).2
      omega
    have hDisjH : Disjoint (loSet ∪ eqSet) hiSet := by
      refine Finset.disjoint_left.mpr fun level hLE hH => ?_
      have hGt := (Finset.mem_filter.mp hH).2
      rcases Finset.mem_union.mp hLE with hL | hE
      · have hLt := (Finset.mem_filter.mp hL).2; omega
      · have hEq := (Finset.mem_filter.mp hE).2; omega
    conv_lhs => rw [hUnion]
    rw [Finset.sum_union hDisjH, Finset.sum_union hDisjLE]
  have hEqEmpty :
      ∑ level ∈ eqSet, countFn level * (weightFn (top - level) - weightFn level) = 0 := by
    refine Finset.sum_eq_zero fun level hMem => ?_
    have hEq := (Finset.mem_filter.mp hMem).2
    have hSelf : top - level = level := by omega
    rw [hSelf, sub_self, mul_zero]
  have hHiReindex :
      ∑ level ∈ hiSet, countFn level * (weightFn (top - level) - weightFn level) =
        ∑ level ∈ loSet, countFn (top - level) * (weightFn level - weightFn (top - level)) := by
    refine Finset.sum_nbij (fun level => top - level) ?_ ?_ ?_ ?_
    · intro level hMem
      rcases Finset.mem_filter.mp hMem with ⟨hR, hGt⟩
      have hLe : level ≤ top := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · intro left hL right hR hEq
      have hLLe : left ≤ top := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hL)).1)
      have hRLe : right ≤ top := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hR)).1)
      dsimp only at hEq
      omega
    · intro level hMem
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hMem) with ⟨hR, hLt⟩
      have hLe : level ≤ top := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
      refine ⟨top - level, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp only; omega⟩
    · intro level hMem
      have hLe : level ≤ top := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hMem).1)
      have hDouble : top - (top - level) = level := by omega
      rw [hDouble]
  rw [hSplit, hEqEmpty, add_zero, hHiReindex, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun level _ => by ring

/-- Up-set closure of a family on `Fin dim`. -/
def upClosure {dim : ℕ} (fam : Finset (Finset (Fin dim))) : Finset (Finset (Fin dim)) :=
  Finset.univ.filter (fun setA => ∃ sub ∈ fam, sub ⊆ setA)

/-- Complement down-set `2^{Fin dim} \ upClosure fam`. -/
def downComp {dim : ℕ} (fam : Finset (Finset (Fin dim))) : Finset (Finset (Fin dim)) :=
  Finset.univ \ upClosure fam

theorem weightedSum_by_level {dim : ℕ} (weight : ℕ → ℕ) (fam : Finset (Finset (Fin dim))) :
    weightedSum weight fam =
      ∑ level ∈ Finset.range (dim + 1),
        (fam.filter (fun setA => setA.card = level)).card * weight level := by
  have hPart :
      fam = (Finset.range (dim + 1)).biUnion (fun level =>
        fam.filter (fun setA => setA.card = level)) := by
    ext setA
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hA
      have hLe : setA.card ≤ dim := by simpa [Fintype.card_fin] using Finset.card_le_univ setA
      exact ⟨setA.card, by omega, hA, rfl⟩
    · rintro ⟨_, _, hA, _⟩; exact hA
  unfold weightedSum
  conv_lhs => rw [hPart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun level _ => ?_
    have hC : ∑ setA ∈ fam.filter (fun setA => setA.card = level), weight setA.card =
        ∑ _setA ∈ fam.filter (fun setA => setA.card = level), weight level :=
      Finset.sum_congr rfl fun setA hA => by rw [(Finset.mem_filter.mp hA).2]
    rw [hC, Finset.sum_const_nat (fun _ _ => rfl)]
  · intro levelA _ levelB _ hNe
    refine Finset.disjoint_left.mpr fun setA hA hB =>
      hNe ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)

theorem weightedSum_univ_eq_sum_choose (dim : ℕ) (weight : ℕ → ℕ) :
    weightedSum weight (Finset.univ : Finset (Finset (Fin dim))) =
      ∑ level ∈ Finset.range (dim + 1), Nat.choose dim level * weight level := by
  rw [weightedSum_by_level]
  refine Finset.sum_congr rfl fun level _ => ?_
  have hEq :
      (Finset.univ : Finset (Finset (Fin dim))).filter (fun setA => setA.card = level) =
        (Finset.univ : Finset (Fin dim)).powersetCard level := by
    ext setA
    simp [Finset.mem_powersetCard]
  rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Properties of the complement down-set `downComp famU` for cross-intersecting nonempty
families `famU, famV ⊆ 2^{Fin dim}` (`Lemma 1(2)`). -/
theorem crossIntersecting_downComp_props {sides dim : ℕ} (hSides : dim + 3 ≤ sides)
    {famU famV : Finset (Finset (Fin dim))}
    (hCross : CrossIntersecting famU famV) (hNonemptyU : famU.Nonempty) (hNonemptyV : famV.Nonempty) :
    IsHereditary (downComp famU) ∧
    ∅ ∈ downComp famU ∧
    Finset.univ ∉ downComp famU ∧
    weightedSum (withEarWeight sides dim) (downComp famU) +
        weightedSum (withEarWeight sides dim) famU ≤ polyTriangCount (sides - 1) ∧
    weightedSum (avoidEarWeight sides dim) famV ≤
      ∑ level ∈ Finset.range dim,
        ((downComp famU).filter (fun setA => setA.card = level)).card *
          withEarWeight sides dim (dim - 1 - level) := by
  have hHer : IsHereditary (downComp famU) := by
    intro setA hA sub hSub
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hUp
    rcases (Finset.mem_filter.mp hUp).2 with ⟨memU, hMemU, hMemSub⟩
    exact (Finset.mem_sdiff.mp hA).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, memU, hMemU, hMemSub.trans hSub⟩)
  have hEmptyMem : ∅ ∈ downComp famU := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hUp
    rcases (Finset.mem_filter.mp hUp).2 with ⟨memU, hMemU, hSubEmpty⟩
    have hEqEmpty : memU = ∅ := Finset.subset_empty.mp hSubEmpty
    exact not_empty_mem_of_crossIntersecting hCross hNonemptyV (hEqEmpty ▸ hMemU)
  have hUnivNotMem : Finset.univ ∉ downComp famU := by
    intro hIn
    obtain ⟨memU, hMemU⟩ := hNonemptyU
    exact (Finset.mem_sdiff.mp hIn).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, memU, hMemU, Finset.subset_univ _⟩)
  have hSubUp : famU ⊆ upClosure famU := fun setA hA =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, setA, hA, le_rfl⟩
  have hSumWeight :
      weightedSum (withEarWeight sides dim) (downComp famU) +
          weightedSum (withEarWeight sides dim) famU ≤ polyTriangCount (sides - 1) := by
    have hDisj : Disjoint (downComp famU) (upClosure famU) := Finset.sdiff_disjoint
    have hUnion : downComp famU ∪ upClosure famU = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hTotal :
        weightedSum (withEarWeight sides dim) (downComp famU) +
            weightedSum (withEarWeight sides dim) (upClosure famU) =
          polyTriangCount (sides - 1) := by
      unfold weightedSum
      rw [← Finset.sum_union hDisj, hUnion]
      change weightedSum (withEarWeight sides dim) Finset.univ = _
      rw [weightedSum_univ_eq_sum_choose, sum_choose_mul_withEarWeight hSides]
    have hLeUp : weightedSum (withEarWeight sides dim) famU ≤
        weightedSum (withEarWeight sides dim) (upClosure famU) :=
      Finset.sum_le_sum_of_subset hSubUp
    omega
  have hVSubCompl : famV ⊆ (downComp famU).image compl := by
    intro setB hB
    refine Finset.mem_image.mpr ⟨setBᶜ, ?_, compl_compl setB⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hUp
    rcases (Finset.mem_filter.mp hUp).2 with ⟨setA, hA, hSubCompl⟩
    obtain ⟨coord, hCoord⟩ := hCross setA hA setB hB
    rcases Finset.mem_inter.mp hCoord with ⟨hInA, hInB⟩
    exact Finset.mem_compl.mp (hSubCompl hInA) hInB
  have hVBound :
      weightedSum (avoidEarWeight sides dim) famV ≤
        ∑ level ∈ Finset.range dim,
          ((downComp famU).filter (fun setA => setA.card = level)).card *
            withEarWeight sides dim (dim - 1 - level) := by
    have hLeImg :
        weightedSum (avoidEarWeight sides dim) famV ≤
          weightedSum (avoidEarWeight sides dim) ((downComp famU).image compl) :=
      Finset.sum_le_sum_of_subset hVSubCompl
    have hImgEq :
        weightedSum (avoidEarWeight sides dim) ((downComp famU).image compl) =
          ∑ setA ∈ downComp famU, withEarWeight sides dim (dim - 1 - setA.card) := by
      unfold weightedSum
      rw [Finset.sum_image (fun _ _ _ _ h => compl_injective h)]
      refine Finset.sum_congr rfl fun setA hA => ?_
      have hCardLt : setA.card < dim := by
        have hLe : setA.card ≤ dim := by simpa [Fintype.card_fin] using Finset.card_le_univ setA
        by_contra hGe
        have hEqDim : setA.card = dim := by omega
        have hEqUniv : setA = Finset.univ :=
          Finset.eq_univ_of_card setA (by simpa [Fintype.card_fin] using hEqDim)
        exact hUnivNotMem (hEqUniv ▸ hA)
      have hComplCard : setAᶜ.card = dim - setA.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      rw [hComplCard, avoidEarWeight_eq_withEarWeight_pred (by omega) (by omega) hSides]
      congr 1
      omega
    have hSumByLevel :
        ∑ setA ∈ downComp famU, withEarWeight sides dim (dim - 1 - setA.card) =
          ∑ level ∈ Finset.range dim,
            ((downComp famU).filter (fun setA => setA.card = level)).card *
              withEarWeight sides dim (dim - 1 - level) := by
      have hPart :
          downComp famU = (Finset.range dim).biUnion (fun level =>
            (downComp famU).filter (fun setA => setA.card = level)) := by
        ext setA
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hA
          have hLe : setA.card ≤ dim := by simpa [Fintype.card_fin] using Finset.card_le_univ setA
          have hLt : setA.card < dim := by
            by_contra hGe
            have hEqUniv : setA = Finset.univ :=
              Finset.eq_univ_of_card setA (by simpa [Fintype.card_fin] using (show setA.card = dim by omega))
            exact hUnivNotMem (hEqUniv ▸ hA)
          exact ⟨setA.card, hLt, hA, rfl⟩
        · rintro ⟨_, _, hA, _⟩; exact hA
      conv_lhs => rw [hPart]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun level _ => ?_
        have hC :
            ∑ setA ∈ (downComp famU).filter (fun setA => setA.card = level),
                withEarWeight sides dim (dim - 1 - setA.card) =
            ∑ _setA ∈ (downComp famU).filter (fun setA => setA.card = level),
                withEarWeight sides dim (dim - 1 - level) :=
          Finset.sum_congr rfl fun setA hA => by rw [(Finset.mem_filter.mp hA).2]
        rw [hC, Finset.sum_const_nat (fun _ _ => rfl)]
      · intro levelA _ levelB _ hNe
        refine Finset.disjoint_left.mpr fun setA hA hB =>
          hNe ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
    rw [hImgEq, hSumByLevel] at hLeImg
    exact hLeImg
  exact ⟨hHer, hEmptyMem, hUnivNotMem, hSumWeight, hVBound⟩

/-- Exact complementary-level inequality (`Lemma 1(2)`). -/
theorem crossIntersecting_complementary_level_bound {sides dim : ℕ} (hDim : 1 ≤ dim)
    (hSides : dim + 3 ≤ sides) {famU famV : Finset (Finset (Fin dim))}
    (hCross : CrossIntersecting famU famV) (hNonemptyU : famU.Nonempty) (hNonemptyV : famV.Nonempty) :
    ((weightedSum (withEarWeight sides dim) famU +
        weightedSum (avoidEarWeight sides dim) famV : ℕ) : ℤ) ≤
      (polyTriangCount (sides - 1) : ℤ) +
        ∑ level ∈ (Finset.range dim).filter (fun level => 2 * level < dim - 1),
          ((withEarWeight sides dim level : ℤ) - (withEarWeight sides dim (dim - 1 - level) : ℤ)) *
            ((((downComp famU).filter (fun setA => setA.card = dim - 1 - level)).card : ℤ) -
              (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ)) := by
  obtain ⟨_, _, hUnivNotMem, hSumWeight, hVBound⟩ :=
    crossIntersecting_downComp_props hSides hCross hNonemptyU hNonemptyV
  have hDownByRange :
      weightedSum (withEarWeight sides dim) (downComp famU) =
        ∑ level ∈ Finset.range dim,
          ((downComp famU).filter (fun setA => setA.card = level)).card *
            withEarWeight sides dim level := by
    rw [weightedSum_by_level, Finset.sum_range_succ]
    have hTopEmpty : (downComp famU).filter (fun setA => setA.card = dim) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro setA hA hCard
      have hEqUniv : setA = Finset.univ :=
        Finset.eq_univ_of_card setA (by simpa [Fintype.card_fin] using hCard)
      exact hUnivNotMem (hEqUniv ▸ hA)
    rw [hTopEmpty, Finset.card_empty, zero_mul, add_zero]
  have hSumInt :
      ((weightedSum (withEarWeight sides dim) famU : ℕ) : ℤ) +
        ((weightedSum (withEarWeight sides dim) (downComp famU) : ℕ) : ℤ) ≤
          (polyTriangCount (sides - 1) : ℤ) := by
    have hC :
        ((weightedSum (withEarWeight sides dim) (downComp famU) +
            weightedSum (withEarWeight sides dim) famU : ℕ) : ℤ) ≤
          (polyTriangCount (sides - 1) : ℤ) := by exact_mod_cast hSumWeight
    push_cast at hC
    linarith
  have hVInt :
      ((weightedSum (avoidEarWeight sides dim) famV : ℕ) : ℤ) ≤
        ∑ level ∈ Finset.range dim,
          (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) *
            (withEarWeight sides dim (dim - 1 - level) : ℤ) := by
    have hC :
        ((weightedSum (avoidEarWeight sides dim) famV : ℕ) : ℤ) ≤
          ((∑ level ∈ Finset.range dim,
            ((downComp famU).filter (fun setA => setA.card = level)).card *
              withEarWeight sides dim (dim - 1 - level) : ℕ) : ℤ) := by
      exact_mod_cast hVBound
    simpa [Nat.cast_sum, Nat.cast_mul] using hC
  have hDownInt :
      ((weightedSum (withEarWeight sides dim) (downComp famU) : ℕ) : ℤ) =
        ∑ level ∈ Finset.range dim,
          (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) *
            (withEarWeight sides dim level : ℤ) := by
    rw [hDownByRange]
    simp [Nat.cast_sum, Nat.cast_mul]
  have hRangeEq : dim = (dim - 1) + 1 := by omega
  have hPair :=
    sum_range_paired_diff (dim - 1)
      (fun level => (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ))
      (fun level => (withEarWeight sides dim level : ℤ))
  rw [← hRangeEq] at hPair
  have hDiffSum :
      (∑ level ∈ Finset.range dim,
          (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) *
            (withEarWeight sides dim (dim - 1 - level) : ℤ)) -
        (∑ level ∈ Finset.range dim,
          (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) *
            (withEarWeight sides dim level : ℤ)) =
      ∑ level ∈ Finset.range dim,
        (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) *
          ((withEarWeight sides dim (dim - 1 - level) : ℤ) - (withEarWeight sides dim level : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun level _ => by ring
  push_cast
  linarith

/-! ### High-Degree Strict Bound (`Lemma 1(3)`) -/

/-- **High-Degree Strict Bound** (`Lemma 1(3)`): for `sides ≥ 6`, `2 ≤ dim`, `dim + 4 ≤ sides`,
and cross-intersecting nonempty families `famU, famV ⊆ 2^{Fin dim}`, if
`w_H(famU) ≥ T_{sides - 1} - T_{sides - 2}` then `w_H(famU) + w_A(famV) < T_{sides - 1}` strictly. -/
theorem high_degree_strict_bound {sides dim : ℕ} (hSidesSix : 6 ≤ sides) (hDimGe : 2 ≤ dim)
    (hSidesDim : dim + 4 ≤ sides) {famU famV : Finset (Finset (Fin dim))}
    (hCross : CrossIntersecting famU famV) (hNonemptyU : famU.Nonempty) (hNonemptyV : famV.Nonempty)
    (hHighDeg : polyTriangCount (sides - 1) - polyTriangCount (sides - 2) ≤
      weightedSum (withEarWeight sides dim) famU) :
    weightedSum (withEarWeight sides dim) famU + weightedSum (avoidEarWeight sides dim) famV <
      polyTriangCount (sides - 1) := by
  have hDimPos : 1 ≤ dim := by omega
  have hSidesThree : dim + 3 ≤ sides := by omega
  obtain ⟨hHer, hEmptyMem, hUnivNotMem, hSumWeight, _⟩ :=
    crossIntersecting_downComp_props hSidesThree hCross hNonemptyU hNonemptyV
  have hDownLe : weightedSum (withEarWeight sides dim) (downComp famU) ≤
      polyTriangCount (sides - 2) := by
    have hMon : polyTriangCount (sides - 2) ≤ polyTriangCount (sides - 1) := by
      have hRec := catalan_recurrence (sides - 4)
      have hSucc : sides - 4 + 1 = sides - 3 := by omega
      rw [hSucc] at hRec
      unfold polyTriangCount
      have hEqA : sides - 1 - 2 = sides - 3 := by omega
      have hEqB : sides - 2 - 2 = sides - 4 := by omega
      rw [hEqA, hEqB]
      have hIdxGe : 2 ≤ sides - 4 := by omega
      have hMul : (sides - 4 + 2) * catalan (sides - 4) ≤ (sides - 4 + 2) * catalan (sides - 3) := by
        nlinarith
      exact Nat.le_of_mul_le_mul_left hMul (by omega)
    omega
  have hCompBound :=
    crossIntersecting_complementary_level_bound hDimPos hSidesThree hCross hNonemptyU hNonemptyV
  have hEmptyLayerCard : ((downComp famU).filter (fun setA => setA.card = 0)).card = 1 := by
    have hEqSingle : (downComp famU).filter (fun setA => setA.card = 0) = {∅} := by
      ext setA
      simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨hEmptyMem, rfl⟩
    rw [hEqSingle, Finset.card_singleton]
  -- Key claim: for every `level > (dim - 1) / 2` (`dim - 1 < 2 * level`, `level ≤ dim - 1`),
  -- `|(downComp famU)^(level)| < C(dim - 1, level)`.
  have hUpperSmall :
      ∀ level : ℕ, dim - 1 < 2 * level → level ≤ dim - 1 →
        ((downComp famU).filter (fun setA => setA.card = level)).card <
          Nat.choose (dim - 1) level := by
    intro level hGtHalf hLeTop
    by_contra hGe
    push Not at hGe
    have hAllGe :
        ∀ idx ∈ Finset.range (level + 1),
          Nat.choose (dim - 1) idx ≤ ((downComp famU).filter (fun setA => setA.card = idx)).card := by
      intro idx hIdx
      have hIdxLe : idx ≤ level := Nat.lt_succ_iff.mp (Finset.mem_range.mp hIdx)
      exact downSet_level_card_ge_choose_of_ge hHer (by omega) hIdxLe hLeTop hGe
    have hDownGeSum :
        ∑ idx ∈ Finset.range (level + 1),
            Nat.choose (dim - 1) idx * withEarWeight sides dim idx ≤
          weightedSum (withEarWeight sides dim) (downComp famU) := by
      rw [weightedSum_by_level]
      have hSubRange : Finset.range (level + 1) ⊆ Finset.range (dim + 1) :=
        Finset.range_mono (by omega)
      calc
        ∑ idx ∈ Finset.range (level + 1),
            Nat.choose (dim - 1) idx * withEarWeight sides dim idx
            ≤ ∑ idx ∈ Finset.range (level + 1),
                ((downComp famU).filter (fun setA => setA.card = idx)).card *
                  withEarWeight sides dim idx :=
              Finset.sum_le_sum fun idx hIdx => Nat.mul_le_mul_right _ (hAllGe idx hIdx)
        _ ≤ ∑ idx ∈ Finset.range (dim + 1),
              ((downComp famU).filter (fun setA => setA.card = idx)).card *
                withEarWeight sides dim idx :=
              Finset.sum_le_sum_of_subset hSubRange
    by_cases hSidesEight : 8 ≤ sides
    · -- General case `sides ≥ 8`: strict half comparison + `3 * T_{n-2} ≤ T_{n-1}`.
      have hTotalSum := sum_range_pred_choose_mul_withEarWeight hDimPos hSidesThree
      set botSum := ∑ idx ∈ Finset.range (level + 1),
        Nat.choose (dim - 1) idx * withEarWeight sides dim idx
      set topSum := ∑ idx ∈ Finset.Icc (level + 1) (dim - 1),
        Nat.choose (dim - 1) idx * withEarWeight sides dim idx
      have hDecomp : botSum + topSum = polyTriangCount (sides - 1) - polyTriangCount (sides - 2) := by
        rw [← hTotalSum]
        have hRangeSplit :
            Finset.range dim = Finset.range (level + 1) ∪ Finset.Icc (level + 1) (dim - 1) := by
          ext idx
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
          omega
        have hDisj : Disjoint (Finset.range (level + 1)) (Finset.Icc (level + 1) (dim - 1)) := by
          refine Finset.disjoint_left.mpr fun idx hL hR => ?_
          have hLt := Finset.mem_range.mp hL
          have hGeL := (Finset.mem_Icc.mp hR).1
          omega
        rw [hRangeSplit, Finset.sum_union hDisj]
      have hTopLtBot : topSum < botSum := by
        set reflRange := Finset.range (dim - 1 - level)
        have hTopLeRefl :
            topSum ≤ ∑ idx ∈ reflRange, Nat.choose (dim - 1) idx * withEarWeight sides dim idx := by
          have hTopReindex :
              topSum = ∑ idx ∈ reflRange,
                Nat.choose (dim - 1) idx * withEarWeight sides dim (dim - 1 - idx) := by
            refine Finset.sum_nbij (fun idx => dim - 1 - idx) ?_ ?_ ?_ ?_
            · intro idx hMem
              rcases Finset.mem_Icc.mp hMem with ⟨hL, hR⟩
              exact Finset.mem_range.mpr (by omega)
            · intro left hL right hR hEq
              have hLLe := (Finset.mem_Icc.mp (Finset.mem_coe.mp hL)).2
              have hRLe := (Finset.mem_Icc.mp (Finset.mem_coe.mp hR)).2
              dsimp only at hEq
              omega
            · intro idx hMem
              have hLt := Finset.mem_range.mp (Finset.mem_coe.mp hMem)
              refine ⟨dim - 1 - idx, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
                by dsimp only; omega⟩
            · intro idx hMem
              rcases Finset.mem_Icc.mp hMem with ⟨_, hR⟩
              have hSym : Nat.choose (dim - 1) idx = Nat.choose (dim - 1) (dim - 1 - idx) :=
                (Nat.choose_symm hR).symm
              have hDbl : dim - 1 - (dim - 1 - idx) = idx := by omega
              rw [hSym, hDbl]
          rw [hTopReindex]
          refine Finset.sum_le_sum fun idx hMem => ?_
          have hLt := Finset.mem_range.mp hMem
          refine Nat.mul_le_mul_left _ (withEarWeight_antitone (by omega) hSidesDim)
        have hReflSub : reflRange ⊆ Finset.range (level + 1) := Finset.range_mono (by omega)
        have hLevelNotRefl : level ∉ reflRange := by
          simp only [reflRange, Finset.mem_range]
          omega
        have hLevelInBot : level ∈ Finset.range (level + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_self level)
        have hTermPos : 0 < Nat.choose (dim - 1) level * withEarWeight sides dim level :=
          Nat.mul_pos (Nat.choose_pos hLeTop) (withEarWeight_pos hSidesDim)
        have hSplitBot :
            ∑ idx ∈ reflRange, Nat.choose (dim - 1) idx * withEarWeight sides dim idx +
              Nat.choose (dim - 1) level * withEarWeight sides dim level ≤ botSum := by
          have hInsSub : insert level reflRange ⊆ Finset.range (level + 1) :=
            Finset.insert_subset hLevelInBot hReflSub
          calc
            ∑ idx ∈ reflRange, Nat.choose (dim - 1) idx * withEarWeight sides dim idx +
                Nat.choose (dim - 1) level * withEarWeight sides dim level
                = ∑ idx ∈ insert level reflRange,
                    Nat.choose (dim - 1) idx * withEarWeight sides dim idx := by
                  rw [Finset.sum_insert hLevelNotRefl, add_comm]
            _ ≤ botSum := Finset.sum_le_sum_of_subset hInsSub
        omega
      have hThree := three_mul_polyTriangCount_le_succ hSidesEight
      omega
    · -- Small polygons `sides ∈ {6, 7}`: direct arithmetic check on the possible `(sides, dim)`.
      have hCatFour : catalan 4 = 14 := by
        have hRec := catalan_recurrence 3
        rw [show (3 + 2 : ℕ) = 5 from rfl, show (3 + 1 : ℕ) = 4 from rfl,
          show (4 * 3 + 2 : ℕ) = 14 from rfl, catalan_three] at hRec
        omega
      have hSidesVal : sides = 6 ∨ sides = 7 := by omega
      rcases hSidesVal with rfl | rfl
      · have hDimEq : dim = 2 := by omega
        subst hDimEq
        have hLevelEq : level = 1 := by omega
        subst hLevelEq
        have hEval :
            ∑ idx ∈ Finset.range (1 + 1), Nat.choose (2 - 1) idx * withEarWeight 6 2 idx = 3 := by
          simp [Finset.sum_range_succ, withEarWeight, cubeWeight, earAvoidWeight,
            catalan_one, catalan_two, catalan_three]
        have hTriQuad : polyTriangCount (6 - 2) = 2 := by
          simp [polyTriangCount, catalan_two]
        omega
      · have hDimVal : dim = 2 ∨ dim = 3 := by omega
        rcases hDimVal with rfl | rfl
        · have hLevelEq : level = 1 := by omega
          subst hLevelEq
          have hEval :
              ∑ idx ∈ Finset.range (1 + 1), Nat.choose (2 - 1) idx * withEarWeight 7 2 idx = 9 := by
            simp [Finset.sum_range_succ, withEarWeight, cubeWeight, earAvoidWeight,
              catalan_two, catalan_three, hCatFour]
          have hTriPent : polyTriangCount (7 - 2) = 5 := by
            simp [polyTriangCount, catalan_three]
          omega
        · have hLevelEq : level = 2 := by omega
          subst hLevelEq
          have hEval :
              ∑ idx ∈ Finset.range (2 + 1), Nat.choose (3 - 1) idx * withEarWeight 7 3 idx = 9 := by
            simp [Finset.sum_range_succ, withEarWeight, cubeWeight, earAvoidWeight,
              catalan_one, catalan_two, catalan_three, hCatFour]
          have hTriPent : polyTriangCount (7 - 2) = 5 := by
            simp [polyTriangCount, catalan_three]
          omega
  -- Now every paired term in `hCompBound` is `≤ 0`, and the `level = 0` term is strictly `< 0`.
  set pairSet := (Finset.range dim).filter (fun level => 2 * level < dim - 1)
  have hTermNonpos :
      ∀ level ∈ pairSet,
        ((withEarWeight sides dim level : ℤ) - (withEarWeight sides dim (dim - 1 - level) : ℤ)) *
          ((((downComp famU).filter (fun setA => setA.card = dim - 1 - level)).card : ℤ) -
            (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ)) ≤ 0 := by
    intro level hMem
    rcases Finset.mem_filter.mp hMem with ⟨hR, hLtHalf⟩
    have hWL : withEarWeight sides dim (dim - 1 - level) ≤ withEarWeight sides dim level :=
      withEarWeight_antitone (by omega) hSidesDim
    have hCompLt :
        ((downComp famU).filter (fun setA => setA.card = dim - 1 - level)).card <
          Nat.choose (dim - 1) (dim - 1 - level) :=
      hUpperSmall (dim - 1 - level) (by omega) (by omega)
    have hCardLe :
        ((downComp famU).filter (fun setA => setA.card = dim - 1 - level)).card ≤
          ((downComp famU).filter (fun setA => setA.card = level)).card :=
      downSet_level_card_le_complementary hHer (by omega) (by omega) (by omega) hCompLt
    have hWInt :
        (0 : ℤ) ≤ (withEarWeight sides dim level : ℤ) -
          (withEarWeight sides dim (dim - 1 - level) : ℤ) := by
      have hC : (withEarWeight sides dim (dim - 1 - level) : ℤ) ≤
          (withEarWeight sides dim level : ℤ) := by exact_mod_cast hWL
      linarith
    have hCInt :
        (((downComp famU).filter (fun setA => setA.card = dim - 1 - level)).card : ℤ) -
          (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) ≤ 0 := by
      have hC :
          (((downComp famU).filter (fun setA => setA.card = dim - 1 - level)).card : ℤ) ≤
            (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) := by
        exact_mod_cast hCardLe
      linarith
    nlinarith
  have hBaseInPair : 0 ∈ pairSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have hBaseTermNeg :
      ((withEarWeight sides dim 0 : ℤ) - (withEarWeight sides dim (dim - 1 - 0) : ℤ)) *
        ((((downComp famU).filter (fun setA => setA.card = dim - 1 - 0)).card : ℤ) -
          (((downComp famU).filter (fun setA => setA.card = 0)).card : ℤ)) < 0 := by
    have hTopLt :
        ((downComp famU).filter (fun setA => setA.card = dim - 1)).card <
          Nat.choose (dim - 1) (dim - 1) :=
      hUpperSmall (dim - 1) (by omega) le_rfl
    rw [Nat.choose_self] at hTopLt
    have hTopEmpty : ((downComp famU).filter (fun setA => setA.card = dim - 1)).card = 0 := by omega
    have hWStrict : withEarWeight sides dim (dim - 1) < withEarWeight sides dim 0 :=
      withEarWeight_strict_antitone (by omega) (by omega) hSidesDim (by omega)
    have hWPos : (0 : ℤ) < (withEarWeight sides dim 0 : ℤ) - (withEarWeight sides dim (dim - 1) : ℤ) := by
      have hC : (withEarWeight sides dim (dim - 1) : ℤ) < (withEarWeight sides dim 0 : ℤ) := by
        exact_mod_cast hWStrict
      linarith
    simp only [Nat.sub_zero, hTopEmpty, hEmptyLayerCard, Nat.cast_zero, Nat.cast_one]
    nlinarith
  have hSumNeg :
      ∑ level ∈ pairSet,
          ((withEarWeight sides dim level : ℤ) - (withEarWeight sides dim (dim - 1 - level) : ℤ)) *
            ((((downComp famU).filter (fun setA => setA.card = dim - 1 - level)).card : ℤ) -
              (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ)) < 0 := by
    rw [← Finset.add_sum_erase _ _ hBaseInPair]
    have hRestNonpos :
        ∑ level ∈ pairSet.erase 0,
            ((withEarWeight sides dim level : ℤ) - (withEarWeight sides dim (dim - 1 - level) : ℤ)) *
              ((((downComp famU).filter (fun setA => setA.card = dim - 1 - level)).card : ℤ) -
                (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ)) ≤ 0 :=
      Finset.sum_nonpos fun level hMem => hTermNonpos level (Finset.mem_of_mem_erase hMem)
    linarith
  have hStrictInt :
      ((weightedSum (withEarWeight sides dim) famU +
          weightedSum (avoidEarWeight sides dim) famV : ℕ) : ℤ) <
        (polyTriangCount (sides - 1) : ℤ) :=
    lt_of_le_of_lt hCompBound (by linarith)
  exact_mod_cast hStrictInt

/-! ### Shifted-Level Bound (`Lemma 1(4)`) -/

/-- **Shifted-Level Bound** (`Lemma 1(4)`): for `sides ≥ 15`, `dim = sides / 2 - 1`, and
cross-intersecting nonempty families `famU, famV ⊆ 2^{Fin dim}`, if
`13 * w_H(famU) > 25 * T_{sides - 2}` then `7 * w_A(famV) ≤ 3 * (T_{sides - 1} - w_H(famU))`. -/
theorem shifted_level_bound {sides dim : ℕ} (hSides : 15 ≤ sides) (hDimEq : dim = sides / 2 - 1)
    {famU famV : Finset (Finset (Fin dim))}
    (hCross : CrossIntersecting famU famV) (hNonemptyU : famU.Nonempty) (hNonemptyV : famV.Nonempty)
    (hThresh : 25 * polyTriangCount (sides - 2) < 13 * weightedSum (withEarWeight sides dim) famU) :
    7 * weightedSum (avoidEarWeight sides dim) famV ≤
      3 * (polyTriangCount (sides - 1) - weightedSum (withEarWeight sides dim) famU) := by
  have hDimGe : 6 ≤ dim := by omega
  have hDimPos : 1 ≤ dim := by omega
  have hDimPair : 2 ≤ dim := by omega
  have hSidesDim : dim + 4 ≤ sides := by omega
  have hSidesThree : dim + 3 ≤ sides := by omega
  obtain ⟨hHer, _, hUnivNotMem, hSumWeight, hVBound⟩ :=
    crossIntersecting_downComp_props hSidesThree hCross hNonemptyU hNonemptyV
  -- Weight ratio `7 * w_H(level + 1) ≤ 3 * w_H(level)` for all `level ≤ dim - 2`.
  have hRatio :
      ∀ level : ℕ, level ≤ dim - 2 →
        7 * withEarWeight sides dim (level + 1) ≤ 3 * withEarWeight sides dim level := by
    intro level hLe
    exact seven_mul_withEarWeight_succ_le_three_mul hSidesDim (by omega) (by omega)
  -- Level `dim - 1` of `downComp famU` is empty.
  have hTopLayerEmpty : ((downComp famU).filter (fun setA => setA.card = dim - 1)).card = 0 := by
    by_contra hNotEmpty
    have hGeUnit : Nat.choose (dim - 1) (dim - 1) ≤
        ((downComp famU).filter (fun setA => setA.card = dim - 1)).card := by
      rw [Nat.choose_self]; omega
    have hAllGe :
        ∀ idx ∈ Finset.range dim,
          Nat.choose (dim - 1) idx ≤ ((downComp famU).filter (fun setA => setA.card = idx)).card := by
      intro idx hIdx
      have hIdxLe : idx ≤ dim - 1 := by
        have hLt := Finset.mem_range.mp hIdx
        omega
      exact downSet_level_card_ge_choose_of_ge hHer (by omega) hIdxLe le_rfl hGeUnit
    have hDownGe :
        polyTriangCount (sides - 1) - polyTriangCount (sides - 2) ≤
          weightedSum (withEarWeight sides dim) (downComp famU) := by
      rw [← sum_range_pred_choose_mul_withEarWeight hDimPos hSidesThree, weightedSum_by_level]
      have hSubRange : Finset.range dim ⊆ Finset.range (dim + 1) := Finset.range_mono (by omega)
      calc
        ∑ idx ∈ Finset.range dim, Nat.choose (dim - 1) idx * withEarWeight sides dim idx
            ≤ ∑ idx ∈ Finset.range dim,
                ((downComp famU).filter (fun setA => setA.card = idx)).card *
                  withEarWeight sides dim idx :=
              Finset.sum_le_sum fun idx hIdx => Nat.mul_le_mul_right _ (hAllGe idx hIdx)
        _ ≤ ∑ idx ∈ Finset.range (dim + 1),
              ((downComp famU).filter (fun setA => setA.card = idx)).card *
                withEarWeight sides dim idx :=
              Finset.sum_le_sum_of_subset hSubRange
    have hTLe : polyTriangCount (sides - 2) ≤ polyTriangCount (sides - 1) := by
      have hThree := three_mul_polyTriangCount_le_succ (sides := sides) (by omega)
      omega
    omega
  -- Split `range (dim - 1)` at `splitLevel = (dim - 2) / 2 + 1`.
  set splitLevel := (dim - 2) / 2 + 1
  set botSum := ∑ idx ∈ Finset.range (splitLevel + 1),
    Nat.choose (dim - 2) idx * withEarWeight sides dim idx
  set topSum := ∑ idx ∈ Finset.Icc (splitLevel + 1) (dim - 2),
    Nat.choose (dim - 2) idx * withEarWeight sides dim idx
  have hBotAddTop :
      botSum + topSum =
        polyTriangCount (sides - 1) - 2 * polyTriangCount (sides - 2) +
          polyTriangCount (sides - 3) := by
    rw [← sum_range_pred_pred_choose_mul_withEarWeight hDimPair hSidesThree]
    have hSplit :
        Finset.range (dim - 1) =
          Finset.range (splitLevel + 1) ∪ Finset.Icc (splitLevel + 1) (dim - 2) := by
      ext idx
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hDisj : Disjoint (Finset.range (splitLevel + 1)) (Finset.Icc (splitLevel + 1) (dim - 2)) := by
      refine Finset.disjoint_left.mpr fun idx hL hR => ?_
      have hLt := Finset.mem_range.mp hL
      have hGeL := (Finset.mem_Icc.mp hR).1
      omega
    rw [hSplit, Finset.sum_union hDisj]
  -- Every index in `topSum` is at least 3 levels above its symmetric partner in `botSum`, giving
  -- `12 * topSum ≤ botSum`.
  have hTopRatio : 12 * topSum ≤ botSum := by
    set partnerSet := Finset.range (dim - 2 - splitLevel)
    have hPartnerSub : partnerSet ⊆ Finset.range (splitLevel + 1) := Finset.range_mono (by omega)
    have hTopReindex :
        topSum = ∑ idx ∈ partnerSet,
          Nat.choose (dim - 2) idx * withEarWeight sides dim (dim - 2 - idx) := by
      refine Finset.sum_nbij (fun idx => dim - 2 - idx) ?_ ?_ ?_ ?_
      · intro idx hMem
        rcases Finset.mem_Icc.mp hMem with ⟨hL, hR⟩
        exact Finset.mem_range.mpr (by omega)
      · intro left hL right hR hEq
        have hLLe := (Finset.mem_Icc.mp (Finset.mem_coe.mp hL)).2
        have hRLe := (Finset.mem_Icc.mp (Finset.mem_coe.mp hR)).2
        dsimp only at hEq
        omega
      · intro idx hMem
        have hLt := Finset.mem_range.mp (Finset.mem_coe.mp hMem)
        refine ⟨dim - 2 - idx, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro idx hMem
        rcases Finset.mem_Icc.mp hMem with ⟨_, hR⟩
        have hSym : Nat.choose (dim - 2) idx = Nat.choose (dim - 2) (dim - 2 - idx) :=
          (Nat.choose_symm hR).symm
        have hDbl : dim - 2 - (dim - 2 - idx) = idx := by omega
        rw [hSym, hDbl]
    have hTermLe :
        ∀ idx ∈ partnerSet,
          12 * withEarWeight sides dim (dim - 2 - idx) ≤ withEarWeight sides dim idx := by
      intro idx hMem
      have hIdxLt := Finset.mem_range.mp hMem
      have hGapThree : idx + 3 ≤ dim - 2 - idx := by omega
      have hAnti : withEarWeight sides dim (dim - 2 - idx) ≤ withEarWeight sides dim (idx + 3) :=
        withEarWeight_antitone hGapThree hSidesDim
      have hRatioLo := hRatio idx (by omega)
      have hRatioSucc := hRatio (idx + 1) (by omega)
      have hRatioHi := hRatio (idx + 2) (by omega)
      have hCube : 343 * withEarWeight sides dim (idx + 3) ≤ 27 * withEarWeight sides dim idx := by
        nlinarith
      nlinarith
    calc
      12 * topSum
          = ∑ idx ∈ partnerSet,
              Nat.choose (dim - 2) idx * (12 * withEarWeight sides dim (dim - 2 - idx)) := by
            rw [hTopReindex, Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ => by ring
      _ ≤ ∑ idx ∈ partnerSet, Nat.choose (dim - 2) idx * withEarWeight sides dim idx :=
            Finset.sum_le_sum fun idx hMem => Nat.mul_le_mul_left _ (hTermLe idx hMem)
      _ ≤ botSum := Finset.sum_le_sum_of_subset hPartnerSub
  -- Deduce `w_H(downComp famU) < botSum`.
  have hDownLtBot : weightedSum (withEarWeight sides dim) (downComp famU) < botSum := by
    have hCatHi : polyTriangCount (sides - 1) < 4 * polyTriangCount (sides - 2) :=
      polyTriangCount_lt_four_mul_pred (sides := sides - 1) (by omega)
    have hCatLo : polyTriangCount (sides - 2) < 4 * polyTriangCount (sides - 3) :=
      polyTriangCount_lt_four_mul_pred (sides := sides - 2) (by omega)
    have hDoubleLe : 2 * polyTriangCount (sides - 2) ≤ polyTriangCount (sides - 1) := by
      have hThree := three_mul_polyTriangCount_le_succ (sides := sides) (by omega)
      omega
    -- `13 * botSum ≥ 12 * (T_{n-1} - 2 * T_{n-2} + T_{n-3})` and `T_{n-1} + 24 * T_{n-2} - 12 * T_{n-3} < 25 * T_{n-2}`.
    have hScaled :
        13 * weightedSum (withEarWeight sides dim) (downComp famU) < 13 * botSum := by
      omega
    omega
  -- Consequently `|(downComp famU)^(level)| < C(dim - 2, level)` for every `splitLevel ≤ level ≤ dim - 2`.
  have hUpperSmall :
      ∀ level : ℕ, dim - 2 < 2 * level → level ≤ dim - 2 →
        ((downComp famU).filter (fun setA => setA.card = level)).card <
          Nat.choose (dim - 2) level := by
    intro level hGtHalf hLeTop
    by_contra hGe
    push Not at hGe
    have hAllGe :
        ∀ idx ∈ Finset.range (splitLevel + 1),
          Nat.choose (dim - 2) idx ≤ ((downComp famU).filter (fun setA => setA.card = idx)).card := by
      intro idx hIdx
      have hIdxLe : idx ≤ level := by
        have hLt := Finset.mem_range.mp hIdx
        omega
      exact downSet_level_card_ge_choose_of_ge hHer (by omega) hIdxLe hLeTop hGe
    have hBotLeDown : botSum ≤ weightedSum (withEarWeight sides dim) (downComp famU) := by
      rw [weightedSum_by_level]
      have hSubRange : Finset.range (splitLevel + 1) ⊆ Finset.range (dim + 1) :=
        Finset.range_mono (by omega)
      calc
        botSum ≤ ∑ idx ∈ Finset.range (splitLevel + 1),
            ((downComp famU).filter (fun setA => setA.card = idx)).card *
              withEarWeight sides dim idx :=
          Finset.sum_le_sum fun idx hIdx => Nat.mul_le_mul_right _ (hAllGe idx hIdx)
        _ ≤ ∑ idx ∈ Finset.range (dim + 1),
              ((downComp famU).filter (fun setA => setA.card = idx)).card *
                withEarWeight sides dim idx :=
          Finset.sum_le_sum_of_subset hSubRange
    omega
  -- Compare `7 * w_A(famV)` with `3 * w_H(downComp famU)` via complementary pairing at `ambient = dim - 2`.
  have hDownEqRange :
      weightedSum (withEarWeight sides dim) (downComp famU) =
        ∑ level ∈ Finset.range (dim - 1),
          ((downComp famU).filter (fun setA => setA.card = level)).card *
            withEarWeight sides dim level := by
    rw [weightedSum_by_level, Finset.sum_range_succ]
    have hDimEmpty : (downComp famU).filter (fun setA => setA.card = dim) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro setA hA hCard
      have hEqUniv : setA = Finset.univ :=
        Finset.eq_univ_of_card setA (by simpa [Fintype.card_fin] using hCard)
      exact hUnivNotMem (hEqUniv ▸ hA)
    rw [hDimEmpty, Finset.card_empty, zero_mul, add_zero]
    have hEqRange : Finset.range dim = Finset.range ((dim - 1) + 1) := by congr 1; omega
    rw [hEqRange, Finset.sum_range_succ, hTopLayerEmpty, zero_mul, add_zero]
  have hSevenLeThree :
      7 * weightedSum (avoidEarWeight sides dim) famV ≤
        3 * ∑ level ∈ Finset.range (dim - 1),
          ((downComp famU).filter (fun setA => setA.card = level)).card *
            withEarWeight sides dim (dim - 2 - level) := by
    have hVTrim :
        weightedSum (avoidEarWeight sides dim) famV ≤
          ∑ level ∈ Finset.range (dim - 1),
            ((downComp famU).filter (fun setA => setA.card = level)).card *
              withEarWeight sides dim (dim - 1 - level) := by
      have hEqRange : Finset.range dim = Finset.range ((dim - 1) + 1) := by congr 1; omega
      have hV' := hVBound
      rw [hEqRange, Finset.sum_range_succ, hTopLayerEmpty, zero_mul, add_zero] at hV'
      exact hV'
    calc
      7 * weightedSum (avoidEarWeight sides dim) famV
          ≤ 7 * ∑ level ∈ Finset.range (dim - 1),
              ((downComp famU).filter (fun setA => setA.card = level)).card *
                withEarWeight sides dim (dim - 1 - level) :=
            Nat.mul_le_mul_left 7 hVTrim
      _ = ∑ level ∈ Finset.range (dim - 1),
            ((downComp famU).filter (fun setA => setA.card = level)).card *
              (7 * withEarWeight sides dim ((dim - 2 - level) + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun level hMem => ?_
            have hLt := Finset.mem_range.mp hMem
            have hEq : dim - 1 - level = (dim - 2 - level) + 1 := by omega
            rw [hEq]
            ring
      _ ≤ ∑ level ∈ Finset.range (dim - 1),
            ((downComp famU).filter (fun setA => setA.card = level)).card *
              (3 * withEarWeight sides dim (dim - 2 - level)) := by
            refine Finset.sum_le_sum fun level hMem => ?_
            have hLt := Finset.mem_range.mp hMem
            exact Nat.mul_le_mul_left _ (hRatio (dim - 2 - level) (by omega))
      _ = 3 * ∑ level ∈ Finset.range (dim - 1),
            ((downComp famU).filter (fun setA => setA.card = level)).card *
              withEarWeight sides dim (dim - 2 - level) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun level _ => by ring
  have hShiftedLeDown :
      ∑ level ∈ Finset.range (dim - 1),
          ((downComp famU).filter (fun setA => setA.card = level)).card *
            withEarWeight sides dim (dim - 2 - level) ≤
        weightedSum (withEarWeight sides dim) (downComp famU) := by
    rw [hDownEqRange]
    have hDiffNonpos :
        (∑ level ∈ Finset.range (dim - 1),
            (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) *
              (withEarWeight sides dim (dim - 2 - level) : ℤ)) -
          (∑ level ∈ Finset.range (dim - 1),
            (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) *
              (withEarWeight sides dim level : ℤ)) ≤ 0 := by
      have hCombine :
          (∑ level ∈ Finset.range (dim - 1),
              (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) *
                (withEarWeight sides dim (dim - 2 - level) : ℤ)) -
            (∑ level ∈ Finset.range (dim - 1),
              (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) *
                (withEarWeight sides dim level : ℤ)) =
          ∑ level ∈ Finset.range ((dim - 2) + 1),
            (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) *
              ((withEarWeight sides dim (dim - 2 - level) : ℤ) -
                (withEarWeight sides dim level : ℤ)) := by
        have hRangeEq : dim - 1 = (dim - 2) + 1 := by omega
        rw [← Finset.sum_sub_distrib, hRangeEq]
        refine Finset.sum_congr rfl fun level _ => by ring
      have hPair :=
        sum_range_paired_diff (dim - 2)
          (fun level => (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ))
          (fun level => (withEarWeight sides dim level : ℤ))
      rw [hCombine, hPair]
      refine Finset.sum_nonpos fun level hMem => ?_
      rcases Finset.mem_filter.mp hMem with ⟨hR, hLtHalf⟩
      have hWL : withEarWeight sides dim (dim - 2 - level) ≤ withEarWeight sides dim level :=
        withEarWeight_antitone (by omega) hSidesDim
      have hCompLt :
          ((downComp famU).filter (fun setA => setA.card = dim - 2 - level)).card <
            Nat.choose (dim - 2) (dim - 2 - level) :=
        hUpperSmall (dim - 2 - level) (by omega) (by omega)
      have hCardLe :
          ((downComp famU).filter (fun setA => setA.card = dim - 2 - level)).card ≤
            ((downComp famU).filter (fun setA => setA.card = level)).card :=
        downSet_level_card_le_complementary hHer (by omega) (by omega) (by omega) hCompLt
      have hWInt :
          (0 : ℤ) ≤ (withEarWeight sides dim level : ℤ) -
            (withEarWeight sides dim (dim - 2 - level) : ℤ) := by
        have hC : (withEarWeight sides dim (dim - 2 - level) : ℤ) ≤
            (withEarWeight sides dim level : ℤ) := by exact_mod_cast hWL
        linarith
      have hCInt :
          (((downComp famU).filter (fun setA => setA.card = dim - 2 - level)).card : ℤ) -
            (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) ≤ 0 := by
        have hC :
            (((downComp famU).filter (fun setA => setA.card = dim - 2 - level)).card : ℤ) ≤
              (((downComp famU).filter (fun setA => setA.card = level)).card : ℤ) := by
          exact_mod_cast hCardLe
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hWInt hCInt
    have hCastLe :
        ((∑ level ∈ Finset.range (dim - 1),
            ((downComp famU).filter (fun setA => setA.card = level)).card *
              withEarWeight sides dim (dim - 2 - level) : ℕ) : ℤ) ≤
          ((∑ level ∈ Finset.range (dim - 1),
            ((downComp famU).filter (fun setA => setA.card = level)).card *
              withEarWeight sides dim level : ℕ) : ℤ) := by
      simp only [Nat.cast_sum, Nat.cast_mul]
      exact sub_nonpos.mp hDiffNonpos
    exact_mod_cast hCastLe
  have hDownLeRem :
      weightedSum (withEarWeight sides dim) (downComp famU) ≤
        polyTriangCount (sides - 1) - weightedSum (withEarWeight sides dim) famU := by
    omega
  exact hSevenLeThree.trans (Nat.mul_le_mul_left 3 (hShiftedLeDown.trans hDownLeRem))

/-- Additive corollary of `shifted_level_bound`:
`7 * (w_H(U) + w_A(V)) ≤ 3 * T_{sides - 1} + 4 * w_H(U)`. -/
theorem shifted_level_sum_bound {sides dim : ℕ} (hSides : 15 ≤ sides) (hDimEq : dim = sides / 2 - 1)
    {famU famV : Finset (Finset (Fin dim))}
    (hCross : CrossIntersecting famU famV) (hNonemptyU : famU.Nonempty) (hNonemptyV : famV.Nonempty)
    (hThresh : 25 * polyTriangCount (sides - 2) < 13 * weightedSum (withEarWeight sides dim) famU) :
    7 * (weightedSum (withEarWeight sides dim) famU +
          weightedSum (avoidEarWeight sides dim) famV) ≤
      3 * polyTriangCount (sides - 1) + 4 * weightedSum (withEarWeight sides dim) famU := by
  have hBound := shifted_level_bound hSides hDimEq hCross hNonemptyU hNonemptyV hThresh
  have hSidesThree : dim + 3 ≤ sides := by omega
  obtain ⟨_, _, _, hSumWeight, _⟩ :=
    crossIntersecting_downComp_props hSidesThree hCross hNonemptyU hNonemptyV
  omega

end EarIntersectingTriangulations
