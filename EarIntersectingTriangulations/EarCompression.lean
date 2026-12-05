module

public import EarIntersectingTriangulations.CatalanWeights
public import EarIntersectingTriangulations.CrossIntersection
public import EarIntersectingTriangulations.KruskalBounds
public import EarIntersectingTriangulations.Polygon
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Ear Compression, Cross-Intersection Reduction, and Range-Cover Bounds

This module implements the exact ear-compression engine on triangulation families and reduces the
degree regimes of the Kalai–Meagher ear-intersecting conjecture to the non-crossing cube bounds
proved in `CrossIntersection` and `KruskalBounds`.

## Main definitions

* `IntersectsOn`, `CrossIntersectsOn`, `earProj`, `earDeg`: ear-pool intersection predicates,
  ear-set projections, and ear degrees of triangulation families.
* `adjEarSwap`: bidirectional adjacent ear-swap bijection induced by `earSwapEquiv`.
* `earCompress`: single-move non-maximal ear compression directly on triangulation families,
  preserving cardinality identically and maintaining ear-pool cross-intersection.

## Main results

* `card_earCompress`, `crossIntersectsOn_earCompress`, `intersectsOn_earCompress`, and exact
  per-ear degree bounds (`earDeg_earCompress_dst_le`, `earDeg_earCompress_neighbor_dst_le`,
  `earDeg_earCompress_neighbor_src_le`, `earDeg_earCompress_outside`).
* `borg_ear_product_bound` and `high_degree_ear_strict_bound`: reduction of the middle-degree
  and high-degree regimes (`sides ≥ 6`) to weighted Borg and Kruskal–Katona bounds.
* `exists_rotated_small_pair_intersection`: Leader–Tan Lemma 8 (`|F_{0,2}| * |F_{1,3}| ≤ T_{n-3}^2`)
  giving a cyclic rotation with at most `T_{n-3}` triangulations containing both `e_0` and `e_2`.
* `cross_cube_range_cover` and `intersecting_cube_range_cover`: range-cover inequalities combining
  weighted Borg, shifted-level Kruskal–Katona, and left-shift / Frankl reflection for `sides ≥ 15`.
* `low_degree_ear_strict_large`: strict bound `fam.card < T_{sides - 1}` for every low-degree
  ear-intersecting family (`max earDeg ≤ T_{sides - 2}`) on `sides ≥ 15` vertices.
-/

set_option autoImplicit false

@[expose] public section

namespace EarIntersectingTriangulations

open Finset

/-! ### Ear-pool intersection, projections, and ear degrees -/

/-- A family of triangulations intersects on `earPool` if every pair of members shares a chord in
`earPool`. -/
def IntersectsOn {sides : ℕ} (earPool : Finset (Chord sides))
    (fam : Finset (Triangulation sides)) : Prop :=
  ∀ triA ∈ fam, ∀ triB ∈ fam, ∃ ear ∈ earPool, ear ∈ triA ∧ ear ∈ triB

/-- Two families of triangulations cross-intersect on `earPool` if every member of the left family
shares a chord in `earPool` with every member of the right family. -/
def CrossIntersectsOn {sides : ℕ} (earPool : Finset (Chord sides))
    (famA famB : Finset (Triangulation sides)) : Prop :=
  ∀ triA ∈ famA, ∀ triB ∈ famB, ∃ ear ∈ earPool, ear ∈ triA ∧ ear ∈ triB

/-- Projection of a triangulation onto a pool of chords. -/
def earProj {sides : ℕ} (earPool : Finset (Chord sides)) (tri : Triangulation sides) :
    Finset (Chord sides) :=
  earPool.filter (· ∈ tri)

/-- Degree of a chord in a family of triangulations. -/
def earDeg {sides : ℕ} (fam : Finset (Triangulation sides)) (chord : Chord sides) : ℕ :=
  (fam.filter (chord ∈ ·)).card

theorem crossIntersectsOn_symm {sides : ℕ} {earPool : Finset (Chord sides)}
    {famA famB : Finset (Triangulation sides)} (hCross : CrossIntersectsOn earPool famA famB) :
    CrossIntersectsOn earPool famB famA := by
  intro triB hB triA hA
  obtain ⟨ear, hEar, hInA, hInB⟩ := hCross triA hA triB hB
  exact ⟨ear, hEar, hInB, hInA⟩

theorem intersectsOn_iff_crossIntersectsOn {sides : ℕ} {earPool : Finset (Chord sides)}
    {fam : Finset (Triangulation sides)} :
    IntersectsOn earPool fam ↔ CrossIntersectsOn earPool fam fam :=
  Iff.rfl

theorem intersectsOn_allEars_iff {sides : ℕ} (hsides : 4 ≤ sides)
    {fam : Finset (Triangulation sides)} :
    IntersectsOn (allEars sides hsides) fam ↔ IsEarIntersectingAt hsides fam :=
  Iff.rfl

theorem card_filter_add_card_filter_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hDisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    refine Finset.disjoint_left.mpr fun x hA hB => (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hA).2
  have hUnion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hDisj, hUnion]

theorem earDeg_add_avoid_eq_card {sides : ℕ} (fam : Finset (Triangulation sides))
    (chord : Chord sides) :
    earDeg fam chord + (fam.filter (chord ∉ ·)).card = fam.card :=
  card_filter_add_card_filter_not fam (chord ∈ ·)

theorem earDeg_mono {sides : ℕ} {famSub famSup : Finset (Triangulation sides)}
    (hSub : famSub ⊆ famSup) (chord : Chord sides) :
    earDeg famSub chord ≤ earDeg famSup chord :=
  Finset.card_le_card (Finset.filter_subset_filter _ hSub)

theorem earDeg_rotate {sides : ℕ} (shift : ℕ) (fam : Finset (Triangulation sides))
    (chord : Chord sides) :
    earDeg (fam.image (rotateTriangulation sides shift)) (rotateChord sides shift chord) =
      earDeg fam chord := by
  unfold earDeg
  have hFilter :
      (fam.image (rotateTriangulation sides shift)).filter (rotateChord sides shift chord ∈ ·) =
        (fam.filter (chord ∈ ·)).image (rotateTriangulation sides shift) := by
    ext tri
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨orig, hOrig, rfl⟩, hIn⟩
      exact ⟨orig, ⟨hOrig, (mem_rotateTriangulation_iff sides shift chord orig).mp hIn⟩, rfl⟩
    · rintro ⟨orig, ⟨hOrig, hIn⟩, rfl⟩
      exact ⟨⟨orig, hOrig, rfl⟩, (mem_rotateTriangulation_iff sides shift chord orig).mpr hIn⟩
  rw [hFilter, Finset.card_image_of_injective _ (rotateTriangulation sides shift).injective]

theorem card_triangulations_pair_noncrossing {sides : ℕ} (hsides : 4 ≤ sides)
    {earA earB : Chord sides} (hEarA : earA ∈ allEars sides hsides)
    (hEarB : earB ∈ allEars sides hsides) (hNe : earA ≠ earB)
    (hNonCross : ¬ ChordsCross earA earB) :
    (Finset.univ.filter (fun tri : Triangulation sides => earA ∈ tri ∧ earB ∈ tri)).card =
      polyTriangCount (sides - 2) := by
  have hFilter :
      Finset.univ.filter (fun tri : Triangulation sides => earA ∈ tri ∧ earB ∈ tri) =
        Finset.univ.filter (fun tri : Triangulation sides =>
          ({earA, earB} : Finset (Chord sides)) ⊆ tri.val) := by
    ext tri
    simp [Finset.insert_subset_iff]
  have hSub : ({earA, earB} : Finset (Chord sides)) ⊆ allEars sides hsides := by
    intro c hMem
    rcases Finset.mem_insert.mp hMem with rfl | hSing
    · exact hEarA
    · rw [Finset.mem_singleton.mp hSing]; exact hEarB
  have hNC : ∀ chordA ∈ ({earA, earB} : Finset (Chord sides)),
      ∀ chordB ∈ ({earA, earB} : Finset (Chord sides)), ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact chordsCross_irrefl _
    · exact hNonCross
    · exact fun h => hNonCross (chordsCross_symm h)
    · exact chordsCross_irrefl _
  rw [hFilter, card_triangulations_superset_noncrossing sides hsides {earA, earB} hSub hNC,
    Finset.card_pair hNe]

/-! ### Bidirectional adjacent ear-swap bijection (`adjEarSwap`) -/

/-- Bidirectional adjacent ear-swap bijection sending triangulations containing `earChord srcAp`
to triangulations containing `earChord dstAp` whenever `dstAp` and `srcAp` are cyclically
adjacent (`sides ≥ 5`). -/
def adjEarSwap (sides : ℕ) (hSides : 5 ≤ sides) (dstAp srcAp : Fin sides)
    (hAdj : cyclicAdj sides dstAp srcAp) :
    { tri : Triangulation sides // earChord sides (by omega) srcAp ∈ tri } ≃
      { tri : Triangulation sides // earChord sides (by omega) dstAp ∈ tri } :=
  if hRight : srcAp = cyclicSucc dstAp then
    (Equiv.subtypeEquivRight (fun _ => by rw [hRight])).trans
      (earSwapEquiv sides hSides dstAp)
  else
    have hLeft : dstAp = cyclicSucc srcAp := by
      rcases hAdj with hR | hL
      · exact absurd hR hRight
      · exact hL
    (earSwapEquiv sides hSides srcAp).symm.trans
      (Equiv.subtypeEquivRight (fun _ => by rw [hLeft]))

/-- `adjEarSwap` preserves membership of every chord whose endpoints avoid `{dstAp, srcAp}`. -/
theorem mem_adjEarSwap_chord_iff {sides : ℕ} (hSides : 5 ≤ sides) {dstAp srcAp : Fin sides}
    (hAdj : cyclicAdj sides dstAp srcAp)
    (packed : { tri : Triangulation sides // earChord sides (by omega) srcAp ∈ tri })
    (chord : Chord sides)
    (hLoNeDst : chord.lo ≠ dstAp) (hLoNeSrc : chord.lo ≠ srcAp)
    (hHiNeDst : chord.hi ≠ dstAp) (hHiNeSrc : chord.hi ≠ srcAp) :
    chord ∈ (adjEarSwap sides hSides dstAp srcAp hAdj packed).1 ↔ chord ∈ packed.1 := by
  unfold adjEarSwap
  split_ifs with hRight
  · subst hRight
    exact mem_earSwapEquiv_chord_iff hSides dstAp packed chord
      hLoNeDst hLoNeSrc hHiNeDst hHiNeSrc
  · have hLeft : dstAp = cyclicSucc srcAp := by
      rcases hAdj with hR | hL
      · exact absurd hR hRight
      · exact hL
    subst hLeft
    set img := (earSwapEquiv sides hSides srcAp).symm packed
    have hBack := mem_earSwapEquiv_chord_iff hSides srcAp img chord
      hLoNeSrc hLoNeDst hHiNeSrc hHiNeDst
    have hApply : (earSwapEquiv sides hSides srcAp img).1 = packed.1 :=
      congrArg Subtype.val ((earSwapEquiv sides hSides srcAp).apply_symm_apply packed)
    rw [hApply] at hBack
    exact hBack.symm

/-- An ear chord has an endpoint in `{dstAp, srcAp}` (for cyclically adjacent `dstAp, srcAp`) if
and only if its apex equals `dstAp`, `srcAp`, or is cyclically adjacent to one of them. -/
theorem earChord_endpoint_in_pair_imp {sides : ℕ} (hSides : 5 ≤ sides) {dstAp srcAp apex : Fin sides}
    (hHit : ¬ ((earChord sides (by omega) apex).lo ≠ dstAp ∧
      (earChord sides (by omega) apex).lo ≠ srcAp ∧
      (earChord sides (by omega) apex).hi ≠ dstAp ∧
      (earChord sides (by omega) apex).hi ≠ srcAp)) :
    apex = dstAp ∨ apex = srcAp ∨ cyclicAdj sides dstAp apex ∨ cyclicAdj sides srcAp apex := by
  have hHitEndpoint :
      dstAp ∈ ({(earChord sides (by omega) apex).lo, (earChord sides (by omega) apex).hi} :
        Finset (Fin sides)) ∨
      srcAp ∈ ({(earChord sides (by omega) apex).lo, (earChord sides (by omega) apex).hi} :
        Finset (Fin sides)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hNeither
    apply hHit
    push Not at hNeither
    exact ⟨Ne.symm hNeither.1.1, Ne.symm hNeither.2.1, Ne.symm hNeither.1.2, Ne.symm hNeither.2.2⟩
  rw [earChord_endpoints] at hHitEndpoint
  simp only [Finset.mem_insert, Finset.mem_singleton] at hHitEndpoint
  rcases hHitEndpoint with (hEq | hEq) | (hEq | hEq)
  · right; right; left
    left
    rw [hEq, cyclicSucc_cyclicPred]
  · right; right; left
    right
    exact hEq
  · right; right; right
    left
    rw [hEq, cyclicSucc_cyclicPred]
  · right; right; right
    right
    exact hEq

theorem earChord_endpoints_avoid_pair {sides : ℕ} (hSides : 5 ≤ sides)
    {dstAp srcAp apex : Fin sides}
    (hNotAdjDst : ¬ cyclicAdj sides dstAp apex) (hNotAdjSrc : ¬ cyclicAdj sides srcAp apex) :
    (earChord sides (by omega) apex).lo ≠ dstAp ∧
    (earChord sides (by omega) apex).lo ≠ srcAp ∧
    (earChord sides (by omega) apex).hi ≠ dstAp ∧
    (earChord sides (by omega) apex).hi ≠ srcAp := by
  have hAvoid : ∀ vertex : Fin sides,
      vertex ∈ ({(earChord sides (by omega) apex).lo,
        (earChord sides (by omega) apex).hi} : Finset (Fin sides)) →
      vertex ≠ dstAp ∧ vertex ≠ srcAp := by
    intro vertex hMem
    rw [earChord_endpoints] at hMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with rfl | rfl
    · refine ⟨fun h => hNotAdjDst (Or.inl (by rw [← h, cyclicSucc_cyclicPred])),
        fun h => hNotAdjSrc (Or.inl (by rw [← h, cyclicSucc_cyclicPred]))⟩
    · refine ⟨fun h => hNotAdjDst (Or.inr h.symm),
        fun h => hNotAdjSrc (Or.inr h.symm)⟩
  have hLo := hAvoid _ (Finset.mem_insert_self _ _)
  have hHi := hAvoid _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact ⟨hLo.1, hLo.2, hHi.1, hHi.2⟩

theorem not_cyclicAdj_of_adj_adj_ne {sides : ℕ} (hSides : 5 ≤ sides)
    {dstAp srcAp apex : Fin sides}
    (hAdj : cyclicAdj sides dstAp srcAp)
    (hAdjSrc : cyclicAdj sides srcAp apex) (hNeDst : apex ≠ dstAp) :
    ¬ cyclicAdj sides dstAp apex ∧ apex ≠ srcAp := by
  have hSrcNeDst : srcAp ≠ dstAp := fun h => cyclicAdj_irrefl (by omega) dstAp (h ▸ hAdj)
  have hApNeSrc : apex ≠ srcAp := fun h => cyclicAdj_irrefl (by omega) srcAp (h ▸ hAdjSrc)
  refine ⟨?_, hApNeSrc⟩
  intro hAdjDst
  have hShiftTriple : ∀ vertex : Fin sides, cyclicSucc (cyclicSucc (cyclicSucc vertex)) ≠ vertex := by
    intro vertex hEq
    have hVal := congrArg Fin.val hEq
    have hV : (cyclicSucc (cyclicSucc (cyclicSucc vertex))).val = (vertex.val + 3) % sides := by
      unfold cyclicSucc
      rw [cyclicShift_add, cyclicShift_add, cyclicShift_val]
    rw [hV] at hVal
    have hLt := vertex.isLt
    by_cases hWrap : vertex.val + 3 < sides
    · rw [Nat.mod_eq_of_lt hWrap] at hVal; omega
    · have hSub : (vertex.val + 3) % sides = vertex.val + 3 - sides := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hSub] at hVal; omega
  rcases hAdj with hDS | hSD <;> rcases hAdjSrc with hSA | hAS <;> rcases hAdjDst with hDA | hAD
  · exact hApNeSrc (hDA.trans hDS.symm)
  · exact hShiftTriple dstAp (by rw [← hDS, ← hSA, ← hAD])
  · exact hNeDst (cyclicSucc_injective sides (hAS.symm.trans hDS))
  · exact hNeDst (cyclicSucc_injective sides (hAS.symm.trans hDS))
  · exact hNeDst (hSA.trans hSD.symm)
  · exact hNeDst (hSA.trans hSD.symm)
  · exact hShiftTriple apex (by rw [← hAS, ← hSD, ← hDA])
  · exact hApNeSrc (cyclicSucc_injective sides (hAD.symm.trans hSD))

/-! ### Unified single-move ear compression (`earCompress`) -/

/-- Chords in `earPool` whose endpoints avoid `{dstAp, srcAp}` and are therefore invariant under
`adjEarSwap`. -/
def corePoolOf {sides : ℕ} (earPool : Finset (Chord sides)) (dstAp srcAp : Fin sides) :
    Finset (Chord sides) :=
  earPool.filter (fun chord =>
    chord.lo ≠ dstAp ∧ chord.lo ≠ srcAp ∧ chord.hi ≠ dstAp ∧ chord.hi ≠ srcAp)

theorem corePoolOf_subset_erase_src {sides : ℕ} (hSides : 5 ≤ sides)
    (earPool : Finset (Chord sides)) {dstAp srcAp : Fin sides} (hAdj : cyclicAdj sides dstAp srcAp) :
    corePoolOf earPool dstAp srcAp ⊆ earPool.erase (earChord sides (by omega) srcAp) := by
  intro chord hMem
  rcases Finset.mem_filter.mp hMem with ⟨hInPool, hAvoid⟩
  refine Finset.mem_erase.mpr ⟨?_, hInPool⟩
  intro hEq
  have hDstInEnd :
      dstAp ∈ ({(earChord sides (by omega) srcAp).lo,
        (earChord sides (by omega) srcAp).hi} : Finset (Fin sides)) := by
    rw [earChord_endpoints]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hAdj with hR | hL
    · left; rw [hR, cyclicPred_cyclicSucc]
    · right; exact hL
  rw [← hEq] at hDstInEnd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hDstInEnd
  rcases hDstInEnd with hLo | hHi
  · exact hAvoid.1 hLo.symm
  · exact hAvoid.2.2.1 hHi.symm

theorem earProj_corePoolOf_adjEarSwap {sides : ℕ} (hSides : 5 ≤ sides)
    (earPool : Finset (Chord sides)) {dstAp srcAp : Fin sides} (hAdj : cyclicAdj sides dstAp srcAp)
    (packed : { tri : Triangulation sides // earChord sides (by omega) srcAp ∈ tri }) :
    earProj (corePoolOf earPool dstAp srcAp) (adjEarSwap sides hSides dstAp srcAp hAdj packed).1 =
      earProj (corePoolOf earPool dstAp srcAp) packed.1 := by
  ext chord
  simp only [earProj, Finset.mem_filter]
  constructor
  · rintro ⟨hCore, hIn⟩
    rcases (Finset.mem_filter.mp hCore).2 with ⟨hLA, hLB, hHA, hHB⟩
    exact ⟨hCore, (mem_adjEarSwap_chord_iff hSides hAdj packed chord hLA hLB hHA hHB).mp hIn⟩
  · rintro ⟨hCore, hIn⟩
    rcases (Finset.mem_filter.mp hCore).2 with ⟨hLA, hLB, hHA, hHB⟩
    exact ⟨hCore, (mem_adjEarSwap_chord_iff hSides hAdj packed chord hLA hLB hHA hHB).mpr hIn⟩

/-- Predicate stating that `fam` already contains a triangulation with `earChord dstAp` matching a
given core-pool projection. -/
def HasDstMatch {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (fam : Finset (Triangulation sides))
    (pat : Finset (Chord sides)) : Prop :=
  ∃ witness ∈ fam, earChord sides (by omega) dstAp ∈ witness ∧
    earProj (corePoolOf earPool dstAp srcAp) witness = pat

instance {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (fam : Finset (Triangulation sides)) (pat : Finset (Chord sides)) :
    Decidable (HasDstMatch hSides earPool dstAp srcAp fam pat) := by
  unfold HasDstMatch
  infer_instance

/-- Members of `fam` moved from `srcAp` to `dstAp` by `earCompress`. -/
def compressMovers {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (fam : Finset (Triangulation sides)) :
    Finset (Triangulation sides) :=
  fam.filter (fun tri => earChord sides (by omega) srcAp ∈ tri ∧
    ¬ HasDstMatch hSides earPool dstAp srcAp fam (earProj (corePoolOf earPool dstAp srcAp) tri))

/-- Members of `fam` left unchanged by `earCompress`. -/
def compressKeepers {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (fam : Finset (Triangulation sides)) :
    Finset (Triangulation sides) :=
  fam \ compressMovers hSides earPool dstAp srcAp fam

/-- Images of `compressMovers` under `adjEarSwap`. -/
def compressImages {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (hAdj : cyclicAdj sides dstAp srcAp)
    (fam : Finset (Triangulation sides)) : Finset (Triangulation sides) :=
  (compressMovers hSides earPool dstAp srcAp fam).attach.image (fun packed =>
    (adjEarSwap sides hSides dstAp srcAp hAdj
      ⟨packed.1, (Finset.mem_filter.mp packed.2).2.1⟩).1)

/-- Single-move non-maximal ear compression pushing `earChord srcAp` to `earChord dstAp`. -/
def earCompress {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (hAdj : cyclicAdj sides dstAp srcAp)
    (fam : Finset (Triangulation sides)) : Finset (Triangulation sides) :=
  compressKeepers hSides earPool dstAp srcAp fam ∪
    compressImages hSides earPool dstAp srcAp hAdj fam

theorem compressMovers_subset {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (fam : Finset (Triangulation sides)) :
    compressMovers hSides earPool dstAp srcAp fam ⊆ fam :=
  Finset.filter_subset _ _

theorem compressKeepers_subset {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (fam : Finset (Triangulation sides)) :
    compressKeepers hSides earPool dstAp srcAp fam ⊆ fam :=
  Finset.sdiff_subset

theorem disjoint_compressKeepers_compressImages {sides : ℕ} (hSides : 5 ≤ sides)
    (earPool : Finset (Chord sides)) (dstAp srcAp : Fin sides) (hAdj : cyclicAdj sides dstAp srcAp)
    (fam : Finset (Triangulation sides)) :
    Disjoint (compressKeepers hSides earPool dstAp srcAp fam)
      (compressImages hSides earPool dstAp srcAp hAdj fam) := by
  refine Finset.disjoint_left.mpr fun tri hKeep hImg => ?_
  have hInFam : tri ∈ fam := compressKeepers_subset hSides earPool dstAp srcAp fam hKeep
  rcases Finset.mem_image.mp hImg with ⟨orig, _, rfl⟩
  have hNoMatch := (Finset.mem_filter.mp orig.2).2.2
  apply hNoMatch
  refine ⟨_, hInFam, ?_, ?_⟩
  · exact (adjEarSwap sides hSides dstAp srcAp hAdj
      ⟨orig.1, (Finset.mem_filter.mp orig.2).2.1⟩).2
  · exact earProj_corePoolOf_adjEarSwap hSides earPool hAdj
      ⟨orig.1, (Finset.mem_filter.mp orig.2).2.1⟩

theorem card_compressImages {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (hAdj : cyclicAdj sides dstAp srcAp)
    (fam : Finset (Triangulation sides)) :
    (compressImages hSides earPool dstAp srcAp hAdj fam).card =
      (compressMovers hSides earPool dstAp srcAp fam).card := by
  unfold compressImages
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro packedA packedB hEq
  have hSubEq :
      (adjEarSwap sides hSides dstAp srcAp hAdj
        ⟨packedA.1, (Finset.mem_filter.mp packedA.2).2.1⟩) =
      (adjEarSwap sides hSides dstAp srcAp hAdj
        ⟨packedB.1, (Finset.mem_filter.mp packedB.2).2.1⟩) := Subtype.ext hEq
  have hOrigEq := (adjEarSwap sides hSides dstAp srcAp hAdj).injective hSubEq
  have hValEq : packedA.1 = packedB.1 :=
    congrArg (fun x : { tri : Triangulation sides // earChord sides (by omega) srcAp ∈ tri } => x.1)
      hOrigEq
  exact Subtype.ext hValEq

/-- Single-move `earCompress` preserves family cardinality identically. -/
theorem card_earCompress {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (hAdj : cyclicAdj sides dstAp srcAp)
    (fam : Finset (Triangulation sides)) :
    (earCompress hSides earPool dstAp srcAp hAdj fam).card = fam.card := by
  unfold earCompress
  rw [Finset.card_union_of_disjoint
      (disjoint_compressKeepers_compressImages hSides earPool dstAp srcAp hAdj fam),
    card_compressImages]
  unfold compressKeepers
  have hSub := compressMovers_subset hSides earPool dstAp srcAp fam
  rw [Finset.card_sdiff_of_subset hSub, Nat.sub_add_cancel (Finset.card_le_card hSub)]

/-- Any triangulation predicate preserved by `adjEarSwap` is preserved by `earCompress`. -/
theorem pred_of_mem_earCompress {sides : ℕ} (hSides : 5 ≤ sides) (earPool : Finset (Chord sides))
    (dstAp srcAp : Fin sides) (hAdj : cyclicAdj sides dstAp srcAp)
    {fam : Finset (Triangulation sides)} {pred : Triangulation sides → Prop}
    (hInv : ∀ packed : { tri : Triangulation sides // earChord sides (by omega) srcAp ∈ tri },
      pred packed.1 → pred (adjEarSwap sides hSides dstAp srcAp hAdj packed).1)
    (hAll : ∀ tri ∈ fam, pred tri) :
    ∀ tri ∈ earCompress hSides earPool dstAp srcAp hAdj fam, pred tri := by
  intro tri hMem
  rcases Finset.mem_union.mp hMem with hKeep | hImg
  · exact hAll tri (compressKeepers_subset hSides earPool dstAp srcAp fam hKeep)
  · rcases Finset.mem_image.mp hImg with ⟨orig, _, rfl⟩
    exact hInv ⟨orig.1, (Finset.mem_filter.mp orig.2).2.1⟩
      (hAll orig.1 (compressMovers_subset hSides earPool dstAp srcAp fam orig.2))

/-- Simultaneous `earCompress` preserves cross-intersection on `earPool.erase (earChord srcAp)`
whenever neither family contains a triangulation with both `earChord srcAp` and an adjacent
neighbor of `dstAp` inside `earPool`. -/
theorem crossIntersectsOn_earCompress {sides : ℕ} (hSides : 5 ≤ sides)
    {earPool : Finset (Chord sides)} (hPoolSub : earPool ⊆ allEars sides (by omega))
    {dstAp srcAp : Fin sides} (hAdj : cyclicAdj sides dstAp srcAp)
    (hDstIn : earChord sides (by omega) dstAp ∈ earPool)
    {famA famB : Finset (Triangulation sides)}
    (hCross : CrossIntersectsOn earPool famA famB)
    (hAvoidA : ∀ tri ∈ famA, earChord sides (by omega) srcAp ∈ tri →
      ∀ ap : Fin sides, cyclicAdj sides dstAp ap → ap ≠ srcAp →
        earChord sides (by omega) ap ∈ earPool → earChord sides (by omega) ap ∉ tri)
    (hAvoidB : ∀ tri ∈ famB, earChord sides (by omega) srcAp ∈ tri →
      ∀ ap : Fin sides, cyclicAdj sides dstAp ap → ap ≠ srcAp →
        earChord sides (by omega) ap ∈ earPool → earChord sides (by omega) ap ∉ tri) :
    CrossIntersectsOn (earPool.erase (earChord sides (by omega) srcAp))
      (earCompress hSides earPool dstAp srcAp hAdj famA)
      (earCompress hSides earPool dstAp srcAp hAdj famB) := by
  set dstEar := earChord sides (by omega) dstAp
  set srcEar := earChord sides (by omega) srcAp
  set core := corePoolOf earPool dstAp srcAp
  have hDstNeSrc : dstEar ≠ srcEar := fun hEq =>
    cyclicAdj_irrefl (by omega) dstAp (earChord_injective hSides hEq ▸ hAdj)
  have hDstInErase : dstEar ∈ earPool.erase srcEar := Finset.mem_erase.mpr ⟨hDstNeSrc, hDstIn⟩
  have hCrossDS : ChordsCross dstEar srcEar := (chordsCross_earChord_iff hSides dstAp srcAp).mpr hAdj
  have hCoreSub : core ⊆ earPool.erase srcEar := corePoolOf_subset_erase_src hSides earPool hAdj
  -- Helper: any chord in `earPool` belonging to a triangulation with `dstEar` and a triangulation
  -- with `srcEar` must lie in `core`.
  have hSharedCore : ∀ {triWithDst triWithSrc : Triangulation sides} {ear : Chord sides},
      dstEar ∈ triWithDst → srcEar ∈ triWithSrc →
      ear ∈ earPool → ear ∈ triWithDst → ear ∈ triWithSrc → ear ∈ core := by
    intro triWithDst triWithSrc ear hD hS hInPool hInD hInS
    rcases Finset.mem_image.mp (hPoolSub hInPool) with ⟨ap, _, rfl⟩
    by_contra hNotCore
    have hNotAvoid : ¬ ((earChord sides (by omega) ap).lo ≠ dstAp ∧
        (earChord sides (by omega) ap).lo ≠ srcAp ∧
        (earChord sides (by omega) ap).hi ≠ dstAp ∧
        (earChord sides (by omega) ap).hi ≠ srcAp) := by
      intro hAv
      exact hNotCore (Finset.mem_filter.mpr ⟨hInPool, hAv⟩)
    rcases earChord_endpoint_in_pair_imp hSides hNotAvoid with
      hApDst | hApSrc | hAdjDst | hAdjSrc
    · rw [hApDst] at hInS; exact triWithSrc.property.2 dstEar hInS srcEar hS hCrossDS
    · rw [hApSrc] at hInD; exact triWithDst.property.2 dstEar hD srcEar hInD hCrossDS
    · exact triWithDst.property.2 dstEar hD (earChord sides (by omega) ap) hInD
        ((chordsCross_earChord_iff hSides dstAp ap).mpr hAdjDst)
    · exact triWithSrc.property.2 srcEar hS (earChord sides (by omega) ap) hInS
        ((chordsCross_earChord_iff hSides srcAp ap).mpr hAdjSrc)
  -- Helper for the mixed `(moved, kept)` branch, used symmetrically for both directions.
  have hMovedKept :
      ∀ {sideA sideB : Finset (Triangulation sides)},
        CrossIntersectsOn earPool sideA sideB →
        (∀ tri ∈ sideA, srcEar ∈ tri → ∀ ap : Fin sides, cyclicAdj sides dstAp ap → ap ≠ srcAp →
          earChord sides (by omega) ap ∈ earPool → earChord sides (by omega) ap ∉ tri) →
        ∀ triA ∈ compressImages hSides earPool dstAp srcAp hAdj sideA,
        ∀ triB ∈ compressKeepers hSides earPool dstAp srcAp sideB,
          ∃ ear ∈ earPool.erase srcEar, ear ∈ triA ∧ ear ∈ triB := by
    intro sideA sideB hCr hAvA triA hImgA triB hKeepB
    rcases Finset.mem_image.mp hImgA with ⟨origA, _, rfl⟩
    set swappedA := adjEarSwap sides hSides dstAp srcAp hAdj
      ⟨origA.1, (Finset.mem_filter.mp origA.2).2.1⟩
    have hOrigAFam : origA.1 ∈ sideA := compressMovers_subset hSides earPool dstAp srcAp sideA origA.2
    have hOrigASrc : srcEar ∈ origA.1 := (Finset.mem_filter.mp origA.2).2.1
    have hCoreEqA : earProj core swappedA.1 = earProj core origA.1 :=
      earProj_corePoolOf_adjEarSwap hSides earPool hAdj ⟨origA.1, hOrigASrc⟩
    have hBFam : triB ∈ sideB := compressKeepers_subset hSides earPool dstAp srcAp sideB hKeepB
    by_cases hDstB : dstEar ∈ triB
    · exact ⟨dstEar, hDstInErase, swappedA.2, hDstB⟩
    · obtain ⟨ear, hEarPool, hEarA, hEarB⟩ := hCr origA.1 hOrigAFam triB hBFam
      by_cases hInCore : ear ∈ core
      · have hInSwapped : ear ∈ swappedA.1 := by
          have hM : ear ∈ earProj core origA.1 := Finset.mem_filter.mpr ⟨hInCore, hEarA⟩
          rw [← hCoreEqA] at hM
          exact (Finset.mem_filter.mp hM).2
        exact ⟨ear, hCoreSub hInCore, hInSwapped, hEarB⟩
      · rcases Finset.mem_image.mp (hPoolSub hEarPool) with ⟨ap, _, rfl⟩
        have hNotAvoid : ¬ ((earChord sides (by omega) ap).lo ≠ dstAp ∧
            (earChord sides (by omega) ap).lo ≠ srcAp ∧
            (earChord sides (by omega) ap).hi ≠ dstAp ∧
            (earChord sides (by omega) ap).hi ≠ srcAp) := by
          intro hAv
          exact hInCore (Finset.mem_filter.mpr ⟨hEarPool, hAv⟩)
        rcases earChord_endpoint_in_pair_imp hSides hNotAvoid with
          hApDst | hApSrc | hAdjDst | hAdjSrc
        · rw [hApDst] at hEarB; exact absurd hEarB hDstB
        · -- `srcEar ∈ triB`, and `triB` was kept, so `HasDstMatch` supplies `witness ∈ sideB`.
          rw [hApSrc] at hEarB
          have hMatchB : HasDstMatch hSides earPool dstAp srcAp sideB (earProj core triB) := by
            by_contra hNo
            have hMover : triB ∈ compressMovers hSides earPool dstAp srcAp sideB :=
              Finset.mem_filter.mpr ⟨hBFam, hEarB, hNo⟩
            exact (Finset.mem_sdiff.mp hKeepB).2 hMover
          obtain ⟨witness, hWitFam, hWitDst, hWitCore⟩ := hMatchB
          obtain ⟨shared, hShPool, hShA, hShW⟩ := hCr origA.1 hOrigAFam witness hWitFam
          have hShCore : shared ∈ core := hSharedCore hWitDst hOrigASrc hShPool hShW hShA
          have hShSwapped : shared ∈ swappedA.1 := by
            have hM : shared ∈ earProj core origA.1 := Finset.mem_filter.mpr ⟨hShCore, hShA⟩
            rw [← hCoreEqA] at hM
            exact (Finset.mem_filter.mp hM).2
          have hShB : shared ∈ triB := by
            have hM : shared ∈ earProj core witness := Finset.mem_filter.mpr ⟨hShCore, hShW⟩
            rw [hWitCore] at hM
            exact (Finset.mem_filter.mp hM).2
          exact ⟨shared, hCoreSub hShCore, hShSwapped, hShB⟩
        · by_cases hEqSrc : ap = srcAp
          · rw [hEqSrc] at hEarB
            have hMatchB : HasDstMatch hSides earPool dstAp srcAp sideB (earProj core triB) := by
              by_contra hNo
              have hMover : triB ∈ compressMovers hSides earPool dstAp srcAp sideB :=
                Finset.mem_filter.mpr ⟨hBFam, hEarB, hNo⟩
              exact (Finset.mem_sdiff.mp hKeepB).2 hMover
            obtain ⟨witness, hWitFam, hWitDst, hWitCore⟩ := hMatchB
            obtain ⟨shared, hShPool, hShA, hShW⟩ := hCr origA.1 hOrigAFam witness hWitFam
            have hShCore : shared ∈ core := hSharedCore hWitDst hOrigASrc hShPool hShW hShA
            have hShSwapped : shared ∈ swappedA.1 := by
              have hM : shared ∈ earProj core origA.1 := Finset.mem_filter.mpr ⟨hShCore, hShA⟩
              rw [← hCoreEqA] at hM
              exact (Finset.mem_filter.mp hM).2
            have hShB : shared ∈ triB := by
              have hM : shared ∈ earProj core witness := Finset.mem_filter.mpr ⟨hShCore, hShW⟩
              rw [hWitCore] at hM
              exact (Finset.mem_filter.mp hM).2
            exact ⟨shared, hCoreSub hShCore, hShSwapped, hShB⟩
          · exact absurd hEarA (hAvA origA.1 hOrigAFam hOrigASrc ap hAdjDst hEqSrc hEarPool)
        · exact absurd ((chordsCross_earChord_iff hSides srcAp ap).mpr hAdjSrc)
            (origA.1.property.2 srcEar hOrigASrc (earChord sides (by omega) ap) hEarA)
  intro triA hA triB hB
  rcases Finset.mem_union.mp hA with hKeepA | hImgA <;>
    rcases Finset.mem_union.mp hB with hKeepB | hImgB
  · -- Both kept.
    have hAFam : triA ∈ famA := compressKeepers_subset hSides earPool dstAp srcAp famA hKeepA
    have hBFam : triB ∈ famB := compressKeepers_subset hSides earPool dstAp srcAp famB hKeepB
    obtain ⟨ear, hEarPool, hEarA, hEarB⟩ := hCross triA hAFam triB hBFam
    by_cases hEqSrc : ear = srcEar
    · rw [hEqSrc] at hEarA hEarB
      have hMatchA : HasDstMatch hSides earPool dstAp srcAp famA (earProj core triA) := by
        by_contra hNo
        exact (Finset.mem_sdiff.mp hKeepA).2 (Finset.mem_filter.mpr ⟨hAFam, hEarA, hNo⟩)
      obtain ⟨witness, hWitFam, hWitDst, hWitCore⟩ := hMatchA
      obtain ⟨shared, hShPool, hShW, hShB⟩ := hCross witness hWitFam triB hBFam
      have hShCore : shared ∈ core := hSharedCore hWitDst hEarB hShPool hShW hShB
      have hShA : shared ∈ triA := by
        have hM : shared ∈ earProj core witness := Finset.mem_filter.mpr ⟨hShCore, hShW⟩
        rw [hWitCore] at hM
        exact (Finset.mem_filter.mp hM).2
      exact ⟨shared, hCoreSub hShCore, hShA, hShB⟩
    · exact ⟨ear, Finset.mem_erase.mpr ⟨hEqSrc, hEarPool⟩, hEarA, hEarB⟩
  · -- Kept A, moved B: symmetric to moved/kept.
    obtain ⟨ear, hEar, hInB, hInA⟩ :=
      hMovedKept (crossIntersectsOn_symm hCross) hAvoidB triB hImgB triA hKeepA
    exact ⟨ear, hEar, hInA, hInB⟩
  · -- Moved A, kept B.
    exact hMovedKept hCross hAvoidA triA hImgA triB hKeepB
  · -- Both moved: both contain `dstEar`.
    rcases Finset.mem_image.mp hImgA with ⟨origA, _, rfl⟩
    rcases Finset.mem_image.mp hImgB with ⟨origB, _, rfl⟩
    exact ⟨dstEar, hDstInErase,
      (adjEarSwap sides hSides dstAp srcAp hAdj ⟨origA.1, (Finset.mem_filter.mp origA.2).2.1⟩).2,
      (adjEarSwap sides hSides dstAp srcAp hAdj ⟨origB.1, (Finset.mem_filter.mp origB.2).2.1⟩).2⟩

theorem intersectsOn_earCompress {sides : ℕ} (hSides : 5 ≤ sides)
    {earPool : Finset (Chord sides)} (hPoolSub : earPool ⊆ allEars sides (by omega))
    {dstAp srcAp : Fin sides} (hAdj : cyclicAdj sides dstAp srcAp)
    (hDstIn : earChord sides (by omega) dstAp ∈ earPool)
    {fam : Finset (Triangulation sides)} (hInter : IntersectsOn earPool fam)
    (hAvoid : ∀ tri ∈ fam, earChord sides (by omega) srcAp ∈ tri →
      ∀ ap : Fin sides, cyclicAdj sides dstAp ap → ap ≠ srcAp →
        earChord sides (by omega) ap ∈ earPool → earChord sides (by omega) ap ∉ tri) :
    IntersectsOn (earPool.erase (earChord sides (by omega) srcAp))
      (earCompress hSides earPool dstAp srcAp hAdj fam) :=
  crossIntersectsOn_earCompress hSides hPoolSub hAdj hDstIn hInter hAvoid hAvoid

/-! ### Exact per-ear degree bounds under `earCompress` -/

theorem earDeg_earCompress_dst_le {sides : ℕ} (hSides : 5 ≤ sides)
    (earPool : Finset (Chord sides)) {dstAp srcAp : Fin sides} (hAdj : cyclicAdj sides dstAp srcAp)
    (fam : Finset (Triangulation sides)) :
    earDeg (earCompress hSides earPool dstAp srcAp hAdj fam) (earChord sides (by omega) dstAp) ≤
      earDeg fam (earChord sides (by omega) dstAp) + earDeg fam (earChord sides (by omega) srcAp) := by
  unfold earDeg earCompress
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint
      ((disjoint_compressKeepers_compressImages hSides earPool dstAp srcAp hAdj fam).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hKeepLe :
      ((compressKeepers hSides earPool dstAp srcAp fam).filter
        (earChord sides (by omega) dstAp ∈ ·)).card ≤
      (fam.filter (earChord sides (by omega) dstAp ∈ ·)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _
      (compressKeepers_subset hSides earPool dstAp srcAp fam))
  have hImgLe :
      ((compressImages hSides earPool dstAp srcAp hAdj fam).filter
        (earChord sides (by omega) dstAp ∈ ·)).card ≤
      (fam.filter (earChord sides (by omega) srcAp ∈ ·)).card := by
    calc
      ((compressImages hSides earPool dstAp srcAp hAdj fam).filter
          (earChord sides (by omega) dstAp ∈ ·)).card
          ≤ (compressImages hSides earPool dstAp srcAp hAdj fam).card := Finset.card_filter_le _ _
      _ = (compressMovers hSides earPool dstAp srcAp fam).card :=
            card_compressImages hSides earPool dstAp srcAp hAdj fam
      _ ≤ (fam.filter (earChord sides (by omega) srcAp ∈ ·)).card := by
            refine Finset.card_le_card fun tri hMem => ?_
            rcases Finset.mem_filter.mp hMem with ⟨hF, hSrc, _⟩
            exact Finset.mem_filter.mpr ⟨hF, hSrc⟩
  omega

theorem earDeg_earCompress_neighbor_dst_le {sides : ℕ} (hSides : 5 ≤ sides)
    (earPool : Finset (Chord sides)) {dstAp srcAp ap : Fin sides}
    (hAdj : cyclicAdj sides dstAp srcAp) (hAdjDst : cyclicAdj sides dstAp ap)
    (fam : Finset (Triangulation sides)) :
    earDeg (earCompress hSides earPool dstAp srcAp hAdj fam) (earChord sides (by omega) ap) ≤
      earDeg fam (earChord sides (by omega) ap) := by
  unfold earDeg earCompress
  rw [Finset.filter_union]
  have hImgEmpty :
      (compressImages hSides earPool dstAp srcAp hAdj fam).filter
        (earChord sides (by omega) ap ∈ ·) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro tri hImg hApIn
    rcases Finset.mem_image.mp hImg with ⟨orig, _, rfl⟩
    have hDstIn := (adjEarSwap sides hSides dstAp srcAp hAdj
      ⟨orig.1, (Finset.mem_filter.mp orig.2).2.1⟩).2
    exact (adjEarSwap sides hSides dstAp srcAp hAdj
      ⟨orig.1, (Finset.mem_filter.mp orig.2).2.1⟩).1.property.2
      (earChord sides (by omega) dstAp) hDstIn (earChord sides (by omega) ap) hApIn
      ((chordsCross_earChord_iff hSides dstAp ap).mpr hAdjDst)
  rw [hImgEmpty, Finset.union_empty]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (compressKeepers_subset hSides earPool dstAp srcAp fam))

theorem earDeg_earCompress_neighbor_src_le {sides : ℕ} (hSides : 5 ≤ sides)
    (earPool : Finset (Chord sides)) {dstAp srcAp ap : Fin sides}
    (hAdj : cyclicAdj sides dstAp srcAp) (hAdjSrc : cyclicAdj sides srcAp ap) (hNeDst : ap ≠ dstAp)
    (fam : Finset (Triangulation sides)) :
    earDeg (earCompress hSides earPool dstAp srcAp hAdj fam) (earChord sides (by omega) ap) ≤
      polyTriangCount (sides - 2) + earDeg fam (earChord sides (by omega) ap) := by
  unfold earDeg earCompress
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint
      ((disjoint_compressKeepers_compressImages hSides earPool dstAp srcAp hAdj fam).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hKeepLe :
      ((compressKeepers hSides earPool dstAp srcAp fam).filter
        (earChord sides (by omega) ap ∈ ·)).card ≤
      (fam.filter (earChord sides (by omega) ap ∈ ·)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _
      (compressKeepers_subset hSides earPool dstAp srcAp fam))
  have hNotAdjDst := (not_cyclicAdj_of_adj_adj_ne hSides hAdj hAdjSrc hNeDst).1
  have hNonCross : ¬ ChordsCross (earChord sides (by omega) dstAp) (earChord sides (by omega) ap) :=
    fun h => hNotAdjDst ((chordsCross_earChord_iff hSides dstAp ap).mp h)
  have hNeEar : earChord sides (by omega) dstAp ≠ earChord sides (by omega) ap :=
    fun h => hNeDst (earChord_injective hSides h).symm
  have hImgSub :
      (compressImages hSides earPool dstAp srcAp hAdj fam).filter
          (earChord sides (by omega) ap ∈ ·) ⊆
        Finset.univ.filter (fun tri : Triangulation sides =>
          earChord sides (by omega) dstAp ∈ tri ∧ earChord sides (by omega) ap ∈ tri) := by
    intro tri hMem
    rcases Finset.mem_filter.mp hMem with ⟨hImg, hApIn⟩
    rcases Finset.mem_image.mp hImg with ⟨orig, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (adjEarSwap sides hSides dstAp srcAp hAdj ⟨orig.1, (Finset.mem_filter.mp orig.2).2.1⟩).2,
      hApIn⟩
  have hImgLe :
      ((compressImages hSides earPool dstAp srcAp hAdj fam).filter
        (earChord sides (by omega) ap ∈ ·)).card ≤ polyTriangCount (sides - 2) := by
    calc
      ((compressImages hSides earPool dstAp srcAp hAdj fam).filter
          (earChord sides (by omega) ap ∈ ·)).card
          ≤ (Finset.univ.filter (fun tri : Triangulation sides =>
              earChord sides (by omega) dstAp ∈ tri ∧ earChord sides (by omega) ap ∈ tri)).card :=
            Finset.card_le_card hImgSub
      _ = polyTriangCount (sides - 2) :=
            card_triangulations_pair_noncrossing (by omega)
              (earChord_mem_allEars _ _ _) (earChord_mem_allEars _ _ _) hNeEar hNonCross
  omega

theorem earDeg_earCompress_outside {sides : ℕ} (hSides : 5 ≤ sides)
    (earPool : Finset (Chord sides)) {dstAp srcAp ap : Fin sides}
    (hAdj : cyclicAdj sides dstAp srcAp)
    (hNotAdjDst : ¬ cyclicAdj sides dstAp ap) (hNotAdjSrc : ¬ cyclicAdj sides srcAp ap)
    (fam : Finset (Triangulation sides)) :
    earDeg (earCompress hSides earPool dstAp srcAp hAdj fam) (earChord sides (by omega) ap) =
      earDeg fam (earChord sides (by omega) ap) := by
  have hAvoid := earChord_endpoints_avoid_pair hSides hNotAdjDst hNotAdjSrc
  set targetEar := earChord sides (by omega) ap
  unfold earDeg earCompress
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint
      ((disjoint_compressKeepers_compressImages hSides earPool dstAp srcAp hAdj fam).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hImgCard :
      ((compressImages hSides earPool dstAp srcAp hAdj fam).filter (targetEar ∈ ·)).card =
        ((compressMovers hSides earPool dstAp srcAp fam).filter (targetEar ∈ ·)).card := by
    have hEqImg :
        (compressImages hSides earPool dstAp srcAp hAdj fam).filter (targetEar ∈ ·) =
          ((compressMovers hSides earPool dstAp srcAp fam).filter (targetEar ∈ ·)).attach.image
            (fun packed =>
              (adjEarSwap sides hSides dstAp srcAp hAdj
                ⟨packed.1, (Finset.mem_filter.mp (Finset.mem_filter.mp packed.2).1).2.1⟩).1) := by
      ext tri
      simp only [compressImages, Finset.mem_filter, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      constructor
      · rintro ⟨⟨orig, hMover, rfl⟩, hInImg⟩
        have hInOrig : targetEar ∈ orig :=
          (mem_adjEarSwap_chord_iff hSides hAdj ⟨orig, (Finset.mem_filter.mp hMover).2.1⟩
            targetEar hAvoid.1 hAvoid.2.1 hAvoid.2.2.1 hAvoid.2.2.2).mp hInImg
        exact ⟨orig, ⟨hMover, hInOrig⟩, rfl⟩
      · rintro ⟨orig, ⟨hMover, hInOrig⟩, rfl⟩
        have hInImg : targetEar ∈ (adjEarSwap sides hSides dstAp srcAp hAdj
            ⟨orig, (Finset.mem_filter.mp hMover).2.1⟩).1 :=
          (mem_adjEarSwap_chord_iff hSides hAdj ⟨orig, (Finset.mem_filter.mp hMover).2.1⟩
            targetEar hAvoid.1 hAvoid.2.1 hAvoid.2.2.1 hAvoid.2.2.2).mpr hInOrig
        exact ⟨⟨orig, hMover, rfl⟩, hInImg⟩
    rw [hEqImg, Finset.card_image_of_injective, Finset.card_attach]
    intro packedA packedB hEq
    have hSubEq :
        adjEarSwap sides hSides dstAp srcAp hAdj
          ⟨packedA.1, (Finset.mem_filter.mp (Finset.mem_filter.mp packedA.2).1).2.1⟩ =
        adjEarSwap sides hSides dstAp srcAp hAdj
          ⟨packedB.1, (Finset.mem_filter.mp (Finset.mem_filter.mp packedB.2).1).2.1⟩ :=
      Subtype.ext hEq
    have hOrigEq := (adjEarSwap sides hSides dstAp srcAp hAdj).injective hSubEq
    have hValEq : packedA.1 = packedB.1 :=
      congrArg (fun x : { tri : Triangulation sides // earChord sides (by omega) srcAp ∈ tri } => x.1)
        hOrigEq
    exact Subtype.ext hValEq
  rw [hImgCard]
  have hPartDisj :
      Disjoint ((compressKeepers hSides earPool dstAp srcAp fam).filter (targetEar ∈ ·))
        ((compressMovers hSides earPool dstAp srcAp fam).filter (targetEar ∈ ·)) := by
    refine Finset.disjoint_left.mpr fun tri hK hM =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hK).1).2 (Finset.mem_filter.mp hM).1
  have hPartUnion :
      (compressKeepers hSides earPool dstAp srcAp fam).filter (targetEar ∈ ·) ∪
        (compressMovers hSides earPool dstAp srcAp fam).filter (targetEar ∈ ·) =
      fam.filter (targetEar ∈ ·) := by
    ext tri
    simp only [compressKeepers, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨hF, _⟩, hT⟩ | ⟨hM, hT⟩)
      · exact ⟨hF, hT⟩
      · exact ⟨compressMovers_subset hSides earPool dstAp srcAp fam hM, hT⟩
    · rintro ⟨hF, hT⟩
      by_cases hM : tri ∈ compressMovers hSides earPool dstAp srcAp fam
      · exact Or.inr ⟨hM, hT⟩
      · exact Or.inl ⟨⟨hF, hM⟩, hT⟩
  rw [← Finset.card_union_of_disjoint hPartDisj, hPartUnion]

/-! ### Contiguous arc compression to a non-crossing ear set -/

/-- Contiguous arc of `arcLen` ear chords starting at `start`. -/
def arcEars (sides : ℕ) (hSides : 5 ≤ sides) (start : Fin sides) (arcLen : ℕ) :
    Finset (Chord sides) :=
  (Finset.range arcLen).image (fun offset =>
    earChord sides (by omega) (cyclicShift offset start))

/-- Even-offset non-crossing sub-arc of `arcEars`. -/
def evenArcEars (sides : ℕ) (hSides : 5 ≤ sides) (start : Fin sides) (arcLen : ℕ) :
    Finset (Chord sides) :=
  ((Finset.range arcLen).filter Even).image (fun offset =>
    earChord sides (by omega) (cyclicShift offset start))

theorem cyclicShift_inj_on_range {sides : ℕ} (start : Fin sides) {offA offB : ℕ}
    (hA : offA < sides) (hB : offB < sides)
    (hEq : cyclicShift offA start = cyclicShift offB start) :
    offA = offB := by
  have hVal := congrArg Fin.val hEq
  simp only [cyclicShift_val] at hVal
  have hS := start.isLt
  have hModA : (start.val + offA) % sides =
      if start.val + offA < sides then start.val + offA else start.val + offA - sides := by
    split_ifs with hLt
    · exact Nat.mod_eq_of_lt hLt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hModB : (start.val + offB) % sides =
      if start.val + offB < sides then start.val + offB else start.val + offB - sides := by
    split_ifs with hLt
    · exact Nat.mod_eq_of_lt hLt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hModA, hModB] at hVal
  split_ifs at hVal <;> omega

theorem arcEars_subset_allEars {sides : ℕ} (hSides : 5 ≤ sides) (start : Fin sides) (arcLen : ℕ) :
    arcEars sides hSides start arcLen ⊆ allEars sides (by omega) := by
  intro c hC
  rcases Finset.mem_image.mp hC with ⟨offset, _, rfl⟩
  exact earChord_mem_allEars _ _ _

theorem evenArcEars_subset_arcEars {sides : ℕ} (hSides : 5 ≤ sides) (start : Fin sides)
    (arcLen : ℕ) :
    evenArcEars sides hSides start arcLen ⊆ arcEars sides hSides start arcLen :=
  Finset.image_subset_image (Finset.filter_subset _ _)

theorem card_evenArcEars {sides : ℕ} (hSides : 5 ≤ sides) (start : Fin sides) {arcLen : ℕ}
    (hLen : arcLen ≤ sides) :
    (evenArcEars sides hSides start arcLen).card = (arcLen + 1) / 2 := by
  unfold evenArcEars
  rw [Finset.card_image_of_injOn]
  · have hBi : ((Finset.range arcLen).filter Even).card = (Finset.range ((arcLen + 1) / 2)).card := by
      refine Finset.card_bij (fun offset _ => offset / 2) ?_ ?_ ?_
      · intro offset hMem
        have hLt := Finset.mem_range.mp (Finset.mem_filter.mp hMem).1
        exact Finset.mem_range.mpr (by omega)
      · intro offA hA offB hB hEq
        rcases (Finset.mem_filter.mp hA).2 with ⟨kA, hkA⟩
        rcases (Finset.mem_filter.mp hB).2 with ⟨kB, hkB⟩
        omega
      · intro idx hIdx
        have hLt := Finset.mem_range.mp hIdx
        exact ⟨2 * idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨idx, by omega⟩⟩,
          by omega⟩
    rw [hBi, Finset.card_range]
  · intro offA hA offB hB hEq
    have hALt : offA < sides := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hA).1) hLen
    have hBLt : offB < sides := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hB).1) hLen
    exact cyclicShift_inj_on_range start hALt hBLt (earChord_injective hSides hEq)

theorem cyclicAdj_cyclicShift_iff {sides : ℕ} (hSides : 5 ≤ sides) (start : Fin sides)
    {offA offB : ℕ} (hA : offA < sides) (hB : offB < sides) :
    cyclicAdj sides (cyclicShift offA start) (cyclicShift offB start) ↔
      offB = offA + 1 ∨ offA = offB + 1 ∨
        (offA = 0 ∧ offB + 1 = sides) ∨ (offB = 0 ∧ offA + 1 = sides) := by
  have hAdvance : ∀ off : ℕ, off < sides →
      cyclicSucc (cyclicShift off start) =
        if off + 1 < sides then cyclicShift (off + 1) start else cyclicShift 0 start := by
    intro off hLt
    unfold cyclicSucc
    rw [cyclicShift_add]
    split_ifs with hWrap
    · rfl
    · have hEqS : off + 1 = sides := by omega
      rw [hEqS, cyclicShift_sides, cyclicShift_base]
  unfold cyclicAdj
  rw [hAdvance offA hA, hAdvance offB hB]
  constructor
  · rintro (hR | hL)
    · split_ifs at hR with hWrap
      · exact Or.inl (cyclicShift_inj_on_range start hB hWrap hR)
      · exact Or.inr (Or.inr (Or.inr ⟨cyclicShift_inj_on_range start hB (by omega) hR, by omega⟩))
    · split_ifs at hL with hWrap
      · exact Or.inr (Or.inl (cyclicShift_inj_on_range start hA hWrap hL))
      · exact Or.inr (Or.inr (Or.inl ⟨cyclicShift_inj_on_range start hA (by omega) hL, by omega⟩))
  · rintro (rfl | rfl | ⟨rfl, hTop⟩ | ⟨rfl, hTop⟩)
    · left; rw [if_pos hB]
    · right; rw [if_pos hA]
    · right; rw [if_neg (by omega)]
    · left; rw [if_neg (by omega)]

theorem evenArcEars_noncrossing {sides : ℕ} (hSides : 5 ≤ sides) (start : Fin sides) {arcLen : ℕ}
    (hLen : arcLen ≤ sides - 1) :
    ∀ chordA ∈ evenArcEars sides hSides start arcLen,
      ∀ chordB ∈ evenArcEars sides hSides start arcLen, ¬ ChordsCross chordA chordB := by
  intro chordA hA chordB hB hCross
  rcases Finset.mem_image.mp hA with ⟨offA, hOffA, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨offB, hOffB, rfl⟩
  have hALt : offA < arcLen := Finset.mem_range.mp (Finset.mem_filter.mp hOffA).1
  have hBLt : offB < arcLen := Finset.mem_range.mp (Finset.mem_filter.mp hOffB).1
  rcases (Finset.mem_filter.mp hOffA).2 with ⟨kA, hkA⟩
  rcases (Finset.mem_filter.mp hOffB).2 with ⟨kB, hkB⟩
  have hAdj := (chordsCross_earChord_iff hSides _ _).mp hCross
  rw [cyclicAdj_cyclicShift_iff hSides start (by omega) (by omega)] at hAdj
  omega

/-- Simultaneous arc cross-compression: reduces cross-intersection on `arcEars start arcLen`
(`arcLen ≤ sides - 1`) to cross-intersection on the non-crossing sub-arc `evenArcEars start arcLen`,
preserving both cardinalities and any predicates invariant under `adjEarSwap` inside the arc. -/
theorem compress_arc_to_noncrossing {sides : ℕ} (hSides : 5 ≤ sides) (start : Fin sides)
    {arcLen : ℕ} (hLen : arcLen ≤ sides - 1)
    {predA predB : Triangulation sides → Prop}
    (hInvA : ∀ off : ℕ, off + 1 < arcLen →
      ∀ hAdj : cyclicAdj sides (cyclicShift off start) (cyclicShift (off + 1) start),
        ∀ packed : { tri : Triangulation sides //
            earChord sides (by omega) (cyclicShift (off + 1) start) ∈ tri },
          predA packed.1 →
          predA (adjEarSwap sides hSides (cyclicShift off start) (cyclicShift (off + 1) start)
            hAdj packed).1)
    (hInvB : ∀ off : ℕ, off + 1 < arcLen →
      ∀ hAdj : cyclicAdj sides (cyclicShift off start) (cyclicShift (off + 1) start),
        ∀ packed : { tri : Triangulation sides //
            earChord sides (by omega) (cyclicShift (off + 1) start) ∈ tri },
          predB packed.1 →
          predB (adjEarSwap sides hSides (cyclicShift off start) (cyclicShift (off + 1) start)
            hAdj packed).1)
    {famA famB : Finset (Triangulation sides)}
    (hPredA : ∀ tri ∈ famA, predA tri) (hPredB : ∀ tri ∈ famB, predB tri)
    (hCross : CrossIntersectsOn (arcEars sides hSides start arcLen) famA famB) :
    ∃ outA outB : Finset (Triangulation sides),
      outA.card = famA.card ∧ outB.card = famB.card ∧
      (∀ tri ∈ outA, predA tri) ∧ (∀ tri ∈ outB, predB tri) ∧
      CrossIntersectsOn (evenArcEars sides hSides start arcLen) outA outB := by
  -- Loop over `idx`: after `idx` compressions, the pool consists of the `idx` even offsets
  -- `< 2 * idx` together with all offsets in `[2 * idx, arcLen)`.
  let poolAt : ℕ → Finset (Chord sides) := fun idx =>
    ((Finset.range arcLen).filter (fun off => off < 2 * idx → Even off)).image
      (fun off => earChord sides (by omega) (cyclicShift off start))
  have hLoop :
      ∀ idx : ℕ, 2 * idx ≤ arcLen →
        ∃ workA workB : Finset (Triangulation sides),
          workA.card = famA.card ∧ workB.card = famB.card ∧
          (∀ tri ∈ workA, predA tri) ∧ (∀ tri ∈ workB, predB tri) ∧
          CrossIntersectsOn (poolAt idx) workA workB := by
    intro idx
    induction idx with
    | zero =>
        intro _
        refine ⟨famA, famB, rfl, rfl, hPredA, hPredB, ?_⟩
        have hEq : poolAt 0 = arcEars sides hSides start arcLen := by
          ext c
          simp [poolAt, arcEars]
        rwa [hEq]
    | succ idx ih =>
        intro hLe
        obtain ⟨workA, workB, hCardA, hCardB, hPA, hPB, hCr⟩ := ih (by omega)
        set dstOff := 2 * idx
        set srcOff := 2 * idx + 1
        set dstAp := cyclicShift dstOff start
        set srcAp := cyclicShift srcOff start
        have hAdj : cyclicAdj sides dstAp srcAp := by
          left
          unfold cyclicSucc dstAp srcAp dstOff srcOff
          rw [cyclicShift_add]
        have hPoolSub : poolAt idx ⊆ allEars sides (by omega) := by
          intro c hC
          rcases Finset.mem_image.mp hC with ⟨off, _, rfl⟩
          exact earChord_mem_allEars _ _ _
        have hDstIn : earChord sides (by omega) dstAp ∈ poolAt idx := by
          refine Finset.mem_image.mpr ⟨dstOff, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), fun _ => ⟨idx, by omega⟩⟩, rfl⟩
        have hArcLtSides : arcLen < sides := Nat.lt_of_le_of_lt hLen (Nat.sub_lt (by omega) (by decide))
        have hDstOffLt : dstOff < sides := Nat.lt_of_lt_of_le (by omega : dstOff < arcLen) hArcLtSides.le
        have hSrcOffLt : srcOff < sides := Nat.lt_of_lt_of_le (by omega : srcOff < arcLen) hArcLtSides.le
        -- The other neighbor of `dstAp` is NOT in `poolAt idx`.
        have hOtherNotIn : ∀ ap : Fin sides, cyclicAdj sides dstAp ap → ap ≠ srcAp →
            earChord sides (by omega) ap ∉ poolAt idx := by
          intro ap hAdjDst hNeSrc hInPool
          rcases Finset.mem_image.mp hInPool with ⟨off, hOff, hEqEar⟩
          have hApEq : ap = cyclicShift off start := (earChord_injective hSides hEqEar).symm
          subst hApEq
          have hOffLt : off < arcLen := Finset.mem_range.mp (Finset.mem_filter.mp hOff).1
          have hOffCond : off < 2 * idx → Even off := (Finset.mem_filter.mp hOff).2
          have hOffLtS : off < sides := lt_trans hOffLt hArcLtSides
          have hAdjS : cyclicAdj sides (cyclicShift dstOff start) (cyclicShift off start) := hAdjDst
          rw [cyclicAdj_cyclicShift_iff hSides start hDstOffLt hOffLtS] at hAdjS
          rcases hAdjS with hSucc | hPred | ⟨hBase, hTop⟩ | ⟨hBase, hTop⟩
          · exact hNeSrc (by unfold srcAp srcOff; rw [hSucc])
          · rcases hOffCond (by omega) with ⟨k, hk⟩
            omega
          · exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hOffLt) hArcLtSides) hTop
          · exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (by omega : dstOff + 1 ≤ arcLen) hArcLtSides) hTop
        set movedA := earCompress hSides (poolAt idx) dstAp srcAp hAdj workA
        set movedB := earCompress hSides (poolAt idx) dstAp srcAp hAdj workB
        have hEraseEq : (poolAt idx).erase (earChord sides (by omega) srcAp) = poolAt (idx + 1) := by
          ext c
          simp only [poolAt, Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hNeSrc, off, ⟨hOffLt, hCond⟩, rfl⟩
            refine ⟨off, ⟨hOffLt, ?_⟩, rfl⟩
            intro hLtSucc
            by_cases hLtOld : off < 2 * idx
            · exact hCond hLtOld
            · by_cases hEqDst : off = 2 * idx
              · exact ⟨idx, by omega⟩
              · exfalso
                have hEqSrc : off = 2 * idx + 1 := by omega
                exact hNeSrc (by rw [hEqSrc])
          · rintro ⟨off, ⟨hOffLt, hCond⟩, rfl⟩
            refine ⟨?_, off, ⟨hOffLt, fun hLtOld => hCond (by omega)⟩, rfl⟩
            intro hEqEar
            have hEqShift : cyclicShift off start = cyclicShift srcOff start :=
              earChord_injective hSides hEqEar
            have hEqOff : off = srcOff :=
              cyclicShift_inj_on_range start (lt_trans hOffLt hArcLtSides) hSrcOffLt hEqShift
            rcases hCond (by omega) with ⟨k, hk⟩
            omega
        have hCrMoved := crossIntersectsOn_earCompress hSides hPoolSub hAdj hDstIn hCr
          (fun _ _ _ ap hAD hNS hIn => absurd hIn (hOtherNotIn ap hAD hNS))
          (fun _ _ _ ap hAD hNS hIn => absurd hIn (hOtherNotIn ap hAD hNS))
        rw [hEraseEq] at hCrMoved
        refine ⟨movedA, movedB, ?_, ?_, ?_, ?_, hCrMoved⟩
        · rw [card_earCompress, hCardA]
        · rw [card_earCompress, hCardB]
        · exact pred_of_mem_earCompress hSides (poolAt idx) dstAp srcAp hAdj
            (hInvA dstOff (by omega) hAdj) hPA
        · exact pred_of_mem_earCompress hSides (poolAt idx) dstAp srcAp hAdj
            (hInvB dstOff (by omega) hAdj) hPB
  obtain ⟨outA, outB, hCA, hCB, hPA, hPB, hCr⟩ := hLoop (arcLen / 2) (by omega)
  have hDoneEq : poolAt (arcLen / 2) = evenArcEars sides hSides start arcLen := by
    ext c
    simp only [poolAt, evenArcEars, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨off, ⟨hLt, hCond⟩, rfl⟩
      refine ⟨off, ⟨hLt, ?_⟩, rfl⟩
      by_cases hLtHalf : off < 2 * (arcLen / 2)
      · exact hCond hLtHalf
      · exact ⟨arcLen / 2, by omega⟩
    · rintro ⟨off, ⟨hLt, hEv⟩, rfl⟩
      exact ⟨off, ⟨hLt, fun _ => hEv⟩, rfl⟩
  rw [hDoneEq] at hCr
  exact ⟨outA, outB, hCA, hCB, hPA, hPB, hCr⟩

/-! ### Projection from a non-crossing ear set to `2^{Fin dim}` -/

/-- Project a triangulation family onto `Finset (Fin baseEars.card)` via `baseEars.equivFin`. -/
noncomputable def projToFinCube {sides : ℕ} (baseEars : Finset (Chord sides))
    (fam : Finset (Triangulation sides)) : Finset (Finset (Fin baseEars.card)) :=
  fam.image (fun tri =>
    Finset.univ.filter (fun coord : Fin baseEars.card =>
      ((baseEars.equivFin.symm coord : { c // c ∈ baseEars }).val) ∈ tri))

theorem projToFinCube_nonempty {sides : ℕ} (baseEars : Finset (Chord sides))
    {fam : Finset (Triangulation sides)} (hNe : fam.Nonempty) :
    (projToFinCube baseEars fam).Nonempty :=
  hNe.image _

theorem crossIntersecting_projToFinCube {sides : ℕ} (baseEars : Finset (Chord sides))
    {famA famB : Finset (Triangulation sides)} (hCross : CrossIntersectsOn baseEars famA famB) :
    CrossIntersecting (projToFinCube baseEars famA) (projToFinCube baseEars famB) := by
  intro setA hA setB hB
  rcases Finset.mem_image.mp hA with ⟨triA, hTriA, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨triB, hTriB, rfl⟩
  obtain ⟨ear, hEarBase, hInA, hInB⟩ := hCross triA hTriA triB hTriB
  refine ⟨baseEars.equivFin ⟨ear, hEarBase⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hInA⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hInB⟩

theorem setIntersecting_projToFinCube {sides : ℕ} (baseEars : Finset (Chord sides))
    {fam : Finset (Triangulation sides)} (hInter : IntersectsOn baseEars fam) :
    SetIntersecting (projToFinCube baseEars fam) :=
  crossIntersecting_projToFinCube baseEars hInter

/-- Upper bound on `fam.card` by the weighted sum over `projToFinCube baseEars fam`, together with
the exact fiber-excess degree bound for every coordinate. -/
theorem card_le_weightedSum_projToFinCube {sides : ℕ} (baseEars : Finset (Chord sides))
    {pred : Triangulation sides → Prop} [DecidablePred pred]
    {weight : ℕ → ℕ}
    (hFiber : ∀ sub ⊆ baseEars,
      (Finset.univ.filter (fun tri : Triangulation sides =>
        pred tri ∧ earProj baseEars tri = sub)).card = weight sub.card)
    {fam : Finset (Triangulation sides)} (hPred : ∀ tri ∈ fam, pred tri) :
    fam.card ≤ weightedSum weight (projToFinCube baseEars fam) ∧
    ∀ coord : Fin baseEars.card,
      weightedDeg weight (projToFinCube baseEars fam) coord ≤
        earDeg fam (baseEars.equivFin.symm coord).val +
          (weightedSum weight (projToFinCube baseEars fam) - fam.card) := by
  set proj := projToFinCube baseEars fam
  let projMap : Triangulation sides → Finset (Fin baseEars.card) := fun tri =>
    Finset.univ.filter (fun coord : Fin baseEars.card =>
      ((baseEars.equivFin.symm coord : { c // c ∈ baseEars }).val) ∈ tri)
  let decode : Finset (Fin baseEars.card) → Finset (Chord sides) := fun setA =>
    setA.image (fun coord => (baseEars.equivFin.symm coord).val)
  have hDecodeSub : ∀ setA : Finset (Fin baseEars.card), decode setA ⊆ baseEars := by
    intro setA c hC
    rcases Finset.mem_image.mp hC with ⟨coord, _, rfl⟩
    exact (baseEars.equivFin.symm coord).property
  have hDecodeCard : ∀ setA : Finset (Fin baseEars.card), (decode setA).card = setA.card := by
    intro setA
    refine Finset.card_image_of_injective setA ?_
    intro coordA coordB hEq
    exact baseEars.equivFin.symm.injective (Subtype.ext hEq)
  have hProjIff : ∀ tri : Triangulation sides, ∀ setA : Finset (Fin baseEars.card),
      projMap tri = setA ↔ earProj baseEars tri = decode setA := by
    intro tri setA
    constructor
    · intro hEq
      ext c
      simp only [earProj, decode, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hInBase, hInTri⟩
        refine ⟨baseEars.equivFin ⟨c, hInBase⟩, ?_, by simp⟩
        rw [← hEq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hInTri⟩
      · rintro ⟨coord, hInA, rfl⟩
        rw [← hEq] at hInA
        exact ⟨(baseEars.equivFin.symm coord).property, (Finset.mem_filter.mp hInA).2⟩
    · intro hEq
      ext coord
      simp only [projMap, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hInTri
        have hInProj : (baseEars.equivFin.symm coord).val ∈ earProj baseEars tri :=
          Finset.mem_filter.mpr ⟨(baseEars.equivFin.symm coord).property, hInTri⟩
        rw [hEq] at hInProj
        rcases Finset.mem_image.mp hInProj with ⟨coord', hInA, hEqVal⟩
        have hEqCoord : coord' = coord := baseEars.equivFin.symm.injective (Subtype.ext hEqVal)
        rwa [← hEqCoord]
      · intro hInA
        have hInDec : (baseEars.equivFin.symm coord).val ∈ decode setA :=
          Finset.mem_image.mpr ⟨coord, hInA, rfl⟩
        rw [← hEq] at hInDec
        exact (Finset.mem_filter.mp hInDec).2
  have hFibCard : ∀ setA : Finset (Fin baseEars.card),
      (fam.filter (fun tri => projMap tri = setA)).card ≤ weight setA.card := by
    intro setA
    have hSub :
        fam.filter (fun tri => projMap tri = setA) ⊆
          Finset.univ.filter (fun tri : Triangulation sides =>
            pred tri ∧ earProj baseEars tri = decode setA) := by
      intro tri hMem
      rcases Finset.mem_filter.mp hMem with ⟨hF, hEq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPred tri hF, (hProjIff tri setA).mp hEq⟩
    calc
      (fam.filter (fun tri => projMap tri = setA)).card
          ≤ (Finset.univ.filter (fun tri : Triangulation sides =>
              pred tri ∧ earProj baseEars tri = decode setA)).card := Finset.card_le_card hSub
      _ = weight (decode setA).card := hFiber (decode setA) (hDecodeSub setA)
      _ = weight setA.card := by rw [hDecodeCard]
  have hFamEqSum : fam.card = ∑ setA ∈ proj, (fam.filter (fun tri => projMap tri = setA)).card := by
    have hPart : fam = proj.biUnion (fun setA => fam.filter (fun tri => projMap tri = setA)) := by
      ext tri
      simp only [proj, projToFinCube, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hF; exact ⟨projMap tri, ⟨tri, hF, rfl⟩, hF, rfl⟩
      · rintro ⟨_, _, hF, _⟩; exact hF
    conv_lhs => rw [hPart]
    rw [Finset.card_biUnion]
    intro setA _ setB _ hNe
    refine Finset.disjoint_left.mpr fun tri hA hB =>
      hNe ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
  have hCardLe : fam.card ≤ weightedSum weight proj := by
    rw [hFamEqSum]
    unfold weightedSum
    exact Finset.sum_le_sum fun setA _ => hFibCard setA
  refine ⟨hCardLe, ?_⟩
  intro coord
  set targetEar := (baseEars.equivFin.symm coord).val
  have hDegEqSum :
      earDeg fam targetEar =
        ∑ setA ∈ proj.filter (coord ∈ ·), (fam.filter (fun tri => projMap tri = setA)).card := by
    unfold earDeg
    have hPart :
        fam.filter (targetEar ∈ ·) =
          (proj.filter (coord ∈ ·)).biUnion (fun setA =>
            fam.filter (fun tri => projMap tri = setA)) := by
      ext tri
      simp only [proj, projToFinCube, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hF, hIn⟩
        refine ⟨projMap tri, ⟨⟨tri, hF, rfl⟩, ?_⟩, hF, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIn⟩
      · rintro ⟨setA, ⟨_, hCoordIn⟩, hF, hEq⟩
        rw [← hEq] at hCoordIn
        exact ⟨hF, (Finset.mem_filter.mp hCoordIn).2⟩
    conv_lhs => rw [hPart]
    rw [Finset.card_biUnion]
    intro setA _ setB _ hNe
    refine Finset.disjoint_left.mpr fun tri hA hB =>
      hNe ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
  have hGapSum :
      ∑ setA ∈ proj, (weight setA.card - (fam.filter (fun tri => projMap tri = setA)).card) =
        weightedSum weight proj - fam.card := by
    have hAdd :
        ∑ setA ∈ proj, (weight setA.card - (fam.filter (fun tri => projMap tri = setA)).card) +
          ∑ setA ∈ proj, (fam.filter (fun tri => projMap tri = setA)).card =
        ∑ setA ∈ proj, weight setA.card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun setA _ => Nat.sub_add_cancel (hFibCard setA)
    rw [← hFamEqSum] at hAdd
    unfold weightedSum
    omega
  have hCoordGap :
      weightedDeg weight proj coord =
        earDeg fam targetEar +
          ∑ setA ∈ proj.filter (coord ∈ ·),
            (weight setA.card - (fam.filter (fun tri => projMap tri = setA)).card) := by
    rw [hDegEqSum, ← Finset.sum_add_distrib]
    unfold weightedDeg weightedSum
    refine Finset.sum_congr rfl fun setA _ => (Nat.add_sub_of_le (hFibCard setA)).symm
  have hSubGap :
      ∑ setA ∈ proj.filter (coord ∈ ·),
          (weight setA.card - (fam.filter (fun tri => projMap tri = setA)).card) ≤
        ∑ setA ∈ proj,
          (weight setA.card - (fam.filter (fun tri => projMap tri = setA)).card) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [hCoordGap, ← hGapSum]
  omega

/-! ### Reduction of middle-degree and high-degree regimes (`sides ≥ 6`) -/

/-- Compresses `(fam.filter (extEar ∈ ·), fam.filter (extEar ∉ ·))` onto a non-crossing ear cube
of dimension `(sides - 2) / 2` for any `sides ≥ 6` and any ear `extEar = earChord extAp`. -/
theorem compress_with_avoid_to_cube {sides : ℕ} (hSides : 6 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersectingAt (by omega) fam)
    (extAp : Fin sides) :
    ∃ dim : ℕ, dim = (sides - 2) / 2 ∧
      ∃ famU famV : Finset (Finset (Fin dim)),
        CrossIntersecting famU famV ∧
        earDeg fam (earChord sides (by omega) extAp) ≤
          weightedSum (withEarWeight sides dim) famU ∧
        (fam.filter (earChord sides (by omega) extAp ∉ ·)).card ≤
          weightedSum (avoidEarWeight sides dim) famV ∧
        ((fam.filter (earChord sides (by omega) extAp ∈ ·)).Nonempty → famU.Nonempty) ∧
        ((fam.filter (earChord sides (by omega) extAp ∉ ·)).Nonempty → famV.Nonempty) := by
  have hFive : 5 ≤ sides := by omega
  set extEar := earChord sides (by omega) extAp
  set famH := fam.filter (extEar ∈ ·)
  set famA := fam.filter (extEar ∉ ·)
  set start := cyclicShift 2 extAp
  set arcLen := sides - 3
  -- Every pair `(triH, triA)` shares an ear in `arcEars start arcLen`.
  have hCrossArc : CrossIntersectsOn (arcEars sides hFive start arcLen) famH famA := by
    intro triH hH triA hA
    obtain ⟨ear, hEarAll, hInH, hInA⟩ :=
      hInter triH (Finset.mem_filter.mp hH).1 triA (Finset.mem_filter.mp hA).1
    rcases Finset.mem_image.mp hEarAll with ⟨ap, _, rfl⟩
    have hExtInH : extEar ∈ triH := (Finset.mem_filter.mp hH).2
    have hExtNotA : extEar ∉ triA := (Finset.mem_filter.mp hA).2
    have hNeExt : ap ≠ extAp := by
      intro hEq
      rw [hEq] at hInA
      exact hExtNotA hInA
    have hNotAdj : ¬ cyclicAdj sides extAp ap := fun hAdj =>
      triH.property.2 extEar hExtInH (earChord sides (by omega) ap) hInH
        ((chordsCross_earChord_iff hFive extAp ap).mpr hAdj)
    -- Express `ap = cyclicShift off start` for some `off < sides - 3`.
    set diff := (ap.val + sides - extAp.val) % sides
    have hDiffEq : cyclicShift diff extAp = ap := by
      apply Fin.ext
      simp only [cyclicShift_val, diff]
      have hA := ap.isLt
      have hE := extAp.isLt
      rw [Nat.add_mod_mod, show extAp.val + (ap.val + sides - extAp.val) = ap.val + sides by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hA]
    have hDiffLt : diff < sides := Nat.mod_lt _ (by omega)
    have hDiffNeBase : diff ≠ 0 := by
      intro hZ
      rw [hZ, cyclicShift_base] at hDiffEq
      exact hNeExt hDiffEq.symm
    have hDiffNeUnit : diff ≠ 1 := by
      intro hU
      rw [hU] at hDiffEq
      exact hNotAdj (Or.inl hDiffEq.symm)
    have hDiffNeTop : diff ≠ sides - 1 := by
      intro hTop
      apply hNotAdj
      right
      rw [← hDiffEq, hTop]
      unfold cyclicSucc
      rw [cyclicShift_add, show sides - 1 + 1 = sides by omega, cyclicShift_sides]
    have hInArc : earChord sides (by omega) ap ∈ arcEars sides hFive start arcLen := by
      refine Finset.mem_image.mpr ⟨diff - 2, Finset.mem_range.mpr (by omega), ?_⟩
      unfold start
      rw [cyclicShift_add, show 2 + (diff - 2) = diff by omega, hDiffEq]
    exact ⟨earChord sides (by omega) ap, hInArc, hInH, hInA⟩
  -- Every `adjEarSwap` inside `arcEars start arcLen` avoids both endpoints of `extEar`.
  have hAvoidExt : ∀ off : ℕ, off + 1 < arcLen →
      ∀ hAdj : cyclicAdj sides (cyclicShift off start) (cyclicShift (off + 1) start),
        ∀ packed : { tri : Triangulation sides //
            earChord sides (by omega) (cyclicShift (off + 1) start) ∈ tri },
          extEar ∈ (adjEarSwap sides hFive (cyclicShift off start) (cyclicShift (off + 1) start)
            hAdj packed).1 ↔ extEar ∈ packed.1 := by
    intro off hOffLt hAdj packed
    have hEnd := earChord_endpoints sides (by omega) extAp
    have hNotEq : ∀ v : Fin sides, v ∈ ({extEar.lo, extEar.hi} : Finset (Fin sides)) →
        v ≠ cyclicShift off start ∧ v ≠ cyclicShift (off + 1) start := by
      intro v hMem
      rw [hEnd] at hMem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
      unfold start
      rw [cyclicShift_add, cyclicShift_add]
      rcases hMem with rfl | rfl
      · refine ⟨?_, ?_⟩
        · intro hEq
          have hEqOff := cyclicShift_inj_on_range extAp (by omega) (by omega) hEq
          omega
        · intro hEq
          have hEqOff := cyclicShift_inj_on_range extAp (by omega) (by omega) hEq
          omega
      · refine ⟨?_, ?_⟩
        · intro hEq
          have hEqOff := cyclicShift_inj_on_range extAp (by omega) (by omega) hEq
          omega
        · intro hEq
          have hEqOff := cyclicShift_inj_on_range extAp (by omega) (by omega) hEq
          omega
    have hLo := hNotEq _ (Finset.mem_insert_self _ _)
    have hHi := hNotEq _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact mem_adjEarSwap_chord_iff hFive hAdj packed extEar hLo.1 hLo.2 hHi.1 hHi.2
  obtain ⟨outH, outA, hCardH, hCardA, hPredH, hPredA, hCrossBase⟩ :=
    compress_arc_to_noncrossing hFive start (arcLen := arcLen) (by omega)
      (predA := (extEar ∈ ·)) (predB := (extEar ∉ ·))
      (fun off hLt hAdj packed hIn => (hAvoidExt off hLt hAdj packed).mpr hIn)
      (fun off hLt hAdj packed hNot hIn => hNot ((hAvoidExt off hLt hAdj packed).mp hIn))
      (fun _ hM => (Finset.mem_filter.mp hM).2)
      (fun _ hM => (Finset.mem_filter.mp hM).2)
      hCrossArc
  set baseEars := evenArcEars sides hFive start arcLen
  have hBaseCard : baseEars.card = (sides - 2) / 2 := by
    rw [card_evenArcEars hFive start (by omega)]
    omega
  have hBaseSub : baseEars ⊆ allEars sides (by omega) :=
    (evenArcEars_subset_arcEars hFive start arcLen).trans (arcEars_subset_allEars hFive start arcLen)
  have hBaseNC := evenArcEars_noncrossing hFive start (by omega : arcLen ≤ sides - 1)
  have hExtNotBase : extEar ∉ baseEars := by
    intro hIn
    rcases Finset.mem_image.mp hIn with ⟨off, hOff, hEq⟩
    have hOffLt : off < arcLen := Finset.mem_range.mp (Finset.mem_filter.mp hOff).1
    have hApEq : cyclicShift (2 + off) extAp = cyclicShift 0 extAp := by
      rw [cyclicShift_base, ← cyclicShift_add]
      exact earChord_injective hFive hEq
    have hOffEq := cyclicShift_inj_on_range extAp (by omega) (by omega) hApEq
    omega
  have hExtNC : ∀ ear ∈ baseEars, ¬ ChordsCross extEar ear := by
    intro ear hIn hCross
    rcases Finset.mem_image.mp hIn with ⟨off, hOff, rfl⟩
    have hOffLt : off < arcLen := Finset.mem_range.mp (Finset.mem_filter.mp hOff).1
    have hAdj := (chordsCross_earChord_iff hFive _ _).mp hCross
    have hAdj' : cyclicAdj sides (cyclicShift 0 extAp) (cyclicShift (2 + off) extAp) := by
      simpa [start, cyclicShift_add, cyclicShift_base] using hAdj
    rw [cyclicAdj_cyclicShift_iff hFive extAp (by omega) (by omega)] at hAdj'
    omega
  have hBoundH := (card_le_weightedSum_projToFinCube baseEars
    (pred := (extEar ∈ ·)) (weight := withEarWeight sides baseEars.card)
    (fun sub hSub => card_triangulations_withEar_inter_eq hFive hBaseSub hBaseNC
      (earChord_mem_allEars _ _ _) hExtNotBase hExtNC hSub)
    hPredH).1
  have hBoundA := (card_le_weightedSum_projToFinCube baseEars
    (pred := (extEar ∉ ·)) (weight := avoidEarWeight sides baseEars.card)
    (fun sub hSub => card_triangulations_avoidEar_inter_eq hFive hBaseSub hBaseNC
      (earChord_mem_allEars _ _ _) hExtNotBase hExtNC hSub)
    hPredA).1
  refine ⟨baseEars.card, hBaseCard, projToFinCube baseEars outH, projToFinCube baseEars outA,
    crossIntersecting_projToFinCube baseEars hCrossBase, ?_, ?_, ?_, ?_⟩
  · change famH.card ≤ _
    rw [← hCardH]; exact hBoundH
  · rw [← hCardA]; exact hBoundA
  · intro hNe
    have hOutNe : outH.Nonempty := Finset.card_pos.mp (by rw [hCardH]; exact Finset.card_pos.mpr hNe)
    exact projToFinCube_nonempty baseEars hOutNe
  · intro hNe
    have hOutNe : outA.Nonempty := Finset.card_pos.mp (by rw [hCardA]; exact Finset.card_pos.mpr hNe)
    exact projToFinCube_nonempty baseEars hOutNe

/-- **Borg Product Bound for Ear Degrees** (`sides ≥ 6`): for any ear-intersecting family and any
ear chord, `h * a ≤ T_{sides - 2} * (T_{sides - 1} - T_{sides - 2})`. -/
theorem borg_ear_product_bound {sides : ℕ} (hSides : 6 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersectingAt (by omega) fam)
    {ear : Chord sides} (hEar : ear ∈ allEars sides (by omega)) :
    earDeg fam ear * (fam.filter (ear ∉ ·)).card ≤
      polyTriangCount (sides - 2) * (polyTriangCount (sides - 1) - polyTriangCount (sides - 2)) := by
  rcases Finset.mem_image.mp hEar with ⟨extAp, _, rfl⟩
  obtain ⟨dim, hDimEq, famU, famV, hCross, hLeU, hLeV, _, _⟩ :=
    compress_with_avoid_to_cube hSides hInter extAp
  have hDimPos : 1 ≤ dim := by omega
  have hSidesDim : dim + 4 ≤ sides := by omega
  have hBorg := weighted_borg_product_bound hDimPos
    (weightA := withEarWeight sides dim) (weightB := avoidEarWeight sides dim)
    (fun lo hi _ hLe _ => withEarWeight_antitone hLe hSidesDim)
    (fun lo hi hLo hLe hHi => avoidEarWeight_antitone hLo hLe hHi hSidesDim)
    hCross
  rw [sum_Icc_choose_mul_withEarWeight hDimPos (by omega),
    sum_Icc_choose_mul_avoidEarWeight hDimPos (by omega)] at hBorg
  exact (Nat.mul_le_mul hLeU hLeV).trans hBorg

/-- **High-Degree Strict Bound** (`sides ≥ 6`): if an ear-intersecting family has an ear of degree
at least `T_{sides - 1} - T_{sides - 2}` and is not contained in that ear's star, then
`fam.card < T_{sides - 1}` strictly. -/
theorem high_degree_ear_strict_bound {sides : ℕ} (hSides : 6 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersectingAt (by omega) fam)
    {ear : Chord sides} (hEar : ear ∈ allEars sides (by omega))
    (hHigh : polyTriangCount (sides - 1) - polyTriangCount (sides - 2) ≤ earDeg fam ear)
    (hAvoidNe : (fam.filter (ear ∉ ·)).Nonempty) :
    fam.card < polyTriangCount (sides - 1) := by
  rcases Finset.mem_image.mp hEar with ⟨extAp, _, rfl⟩
  obtain ⟨dim, hDimEq, famU, famV, hCross, hLeU, hLeV, hNeU, hNeV⟩ :=
    compress_with_avoid_to_cube hSides hInter extAp
  have hDimGe : 2 ≤ dim := by omega
  have hSidesDim : dim + 4 ≤ sides := by omega
  have hDegPos : 0 < earDeg fam (earChord sides (by omega) extAp) := by
    have hDiffPos : 0 < polyTriangCount (sides - 1) - polyTriangCount (sides - 2) := by
      have hRec := catalan_recurrence (sides - 4)
      have hSucc : sides - 4 + 1 = sides - 3 := by omega
      rw [hSucc] at hRec
      unfold polyTriangCount
      have hEqA : sides - 1 - 2 = sides - 3 := by omega
      have hEqB : sides - 2 - 2 = sides - 4 := by omega
      rw [hEqA, hEqB]
      have hPos := catalan_pos (sides - 4)
      have hIdxGe : 2 ≤ sides - 4 := by omega
      have hMul : (sides - 4 + 2) * catalan (sides - 4) <
          (sides - 4 + 2) * catalan (sides - 3) := by nlinarith
      have hLt := Nat.lt_of_mul_lt_mul_left hMul
      omega
    omega
  have hFamHNe : (fam.filter (earChord sides (by omega) extAp ∈ ·)).Nonempty :=
    Finset.card_pos.mp hDegPos
  have hStrict := high_degree_strict_bound hSides hDimGe hSidesDim hCross
    (hNeU hFamHNe) (hNeV hAvoidNe) (hHigh.trans hLeU)
  have hSumEq := earDeg_add_avoid_eq_card fam (earChord sides (by omega) extAp)
  omega

/-! ### Leader–Tan Lemma 8: small `{e_0, e_2}` intersection after rotation (`sides ≥ 15`) -/

/-- Exact fiber cardinality conditioned on containing two fixed non-crossing ears disjoint from
and non-crossing with `baseEars`. -/
theorem card_triangulations_pair_with_baseEars {sides : ℕ} (hSides : 7 ≤ sides)
    {baseEars sub : Finset (Chord sides)} {earA earB : Chord sides}
    (hBase : baseEars ⊆ allEars sides (by omega))
    (hBaseNC : ∀ chordA ∈ baseEars, ∀ chordB ∈ baseEars, ¬ ChordsCross chordA chordB)
    (hEarA : earA ∈ allEars sides (by omega)) (hEarB : earB ∈ allEars sides (by omega))
    (hNeAB : earA ≠ earB) (hNCAB : ¬ ChordsCross earA earB)
    (hANot : earA ∉ baseEars) (hBNot : earB ∉ baseEars)
    (hANC : ∀ ear ∈ baseEars, ¬ ChordsCross earA ear)
    (hBNC : ∀ ear ∈ baseEars, ¬ ChordsCross earB ear)
    (hSub : sub ⊆ baseEars) :
    (Finset.univ.filter (fun tri : Triangulation sides =>
      (earA ∈ tri ∧ earB ∈ tri) ∧ earProj baseEars tri = sub)).card =
    cubeWeight (sides - 2) baseEars.card sub.card := by
  have hFilterEq :
      Finset.univ.filter (fun tri : Triangulation sides =>
        (earA ∈ tri ∧ earB ∈ tri) ∧ earProj baseEars tri = sub) =
      Finset.univ.filter (fun tri : Triangulation sides =>
        insert earA (insert earB sub) ⊆ tri.val ∧ Disjoint (baseEars \ sub) tri.val) := by
    ext tri
    simp only [earProj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff,
      Finset.disjoint_left, Finset.mem_sdiff, mem_triangulation_iff]
    constructor
    · rintro ⟨⟨hInA, hInB⟩, hEq⟩
      refine ⟨⟨hInA, hInB, fun c hC => ?_⟩, fun c hDiff hIn => ?_⟩
      · have hM : c ∈ baseEars.filter (· ∈ tri.val) := by rwa [hEq]
        exact (Finset.mem_filter.mp hM).2
      · have hM : c ∈ baseEars.filter (· ∈ tri.val) := Finset.mem_filter.mpr ⟨hDiff.1, hIn⟩
        rw [hEq] at hM
        exact hDiff.2 hM
    · rintro ⟨⟨hInA, hInB, hHave⟩, hAvoid⟩
      refine ⟨⟨hInA, hInB⟩, ?_⟩
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hInBase, hInTri⟩
        by_contra hNotSub
        exact hAvoid ⟨hInBase, hNotSub⟩ hInTri
      · intro hInSub
        exact ⟨hSub hInSub, hHave hInSub⟩
  have hANotSub : earA ∉ sub := fun h => hANot (hSub h)
  have hBNotSub : earB ∉ sub := fun h => hBNot (hSub h)
  have hANotDiff : earA ∉ baseEars \ sub := fun h => hANot (Finset.mem_sdiff.mp h).1
  have hBNotDiff : earB ∉ baseEars \ sub := fun h => hBNot (Finset.mem_sdiff.mp h).1
  have hUnion :
      insert earA (insert earB sub) ∪ (baseEars \ sub) = insert earA (insert earB baseEars) := by
    rw [Finset.insert_union, Finset.insert_union, Finset.union_sdiff_of_subset hSub]
  have hInsSub : insert earA (insert earB baseEars) ⊆ allEars sides (by omega) :=
    Finset.insert_subset hEarA (Finset.insert_subset hEarB hBase)
  have hInsNC : ∀ chordA ∈ insert earA (insert earB baseEars),
      ∀ chordB ∈ insert earA (insert earB baseEars), ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB
    simp only [Finset.mem_insert] at hA hB
    rcases hA with rfl | rfl | hAMem <;> rcases hB with rfl | rfl | hBMem
    · exact chordsCross_irrefl _
    · exact hNCAB
    · exact hANC chordB hBMem
    · exact fun h => hNCAB (chordsCross_symm h)
    · exact chordsCross_irrefl _
    · exact hBNC chordB hBMem
    · exact fun h => hANC chordA hAMem (chordsCross_symm h)
    · exact fun h => hBNC chordA hAMem (chordsCross_symm h)
    · exact hBaseNC chordA hAMem chordB hBMem
  have hHalf := card_noncrossing_ears_le_half (by omega) hInsSub hInsNC
  rw [Finset.card_insert_of_notMem (by simp [hNeAB, hANot]),
    Finset.card_insert_of_notMem hBNot] at hHalf
  have hDisj : Disjoint (insert earA (insert earB sub)) (baseEars \ sub) :=
    Finset.disjoint_insert_left.mpr ⟨hANotDiff,
      Finset.disjoint_insert_left.mpr ⟨hBNotDiff, Finset.disjoint_sdiff⟩⟩
  have hHaveCard : (insert earA (insert earB sub)).card = sub.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hNeAB, hANotSub]),
      Finset.card_insert_of_notMem hBNotSub]
  have hAvoidCard : (baseEars \ sub).card = baseEars.card - sub.card :=
    Finset.card_sdiff_of_subset hSub
  have hSubLe : sub.card ≤ baseEars.card := Finset.card_le_card hSub
  rw [hFilterEq,
    card_triangulations_mustHave_mustAvoid (by omega) (baseEars \ sub)
      (insert earA (insert earB sub)) hDisj (by rwa [hUnion]) (by rwa [hUnion]) (by omega)]
  unfold cubeWeight
  rw [hHaveCard, hAvoidCard]
  congr 1
  omega

/-- **Leader–Tan Theorem 3 pair-intersection corollary** (via the cross-intersection product
bound of Leader–Tan Lemma 8, `sides ≥ 15`): after an optional cyclic rotation, an ear-intersecting
family has at most `T_{sides - 3}` triangulations containing both `e_0` and `e_2`. -/
theorem exists_rotated_small_pair_intersection {sides : ℕ} (hSides : 15 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersectingAt (by omega) fam) :
    ∃ shift : ℕ,
      ((fam.image (rotateTriangulation sides shift)).filter (fun tri =>
        earChord sides (by omega) ⟨0, by omega⟩ ∈ tri ∧
        earChord sides (by omega) ⟨2, by omega⟩ ∈ tri)).card ≤
      polyTriangCount (sides - 3) := by
  have hFive : 5 ≤ sides := by omega
  set apA : Fin sides := ⟨0, by omega⟩
  set apB : Fin sides := ⟨1, by omega⟩
  set apC : Fin sides := ⟨2, by omega⟩
  set apD : Fin sides := ⟨3, by omega⟩
  set earA := earChord sides (by omega) apA
  set earB := earChord sides (by omega) apB
  set earC := earChord sides (by omega) apC
  set earD := earChord sides (by omega) apD
  set famLeft := fam.filter (fun tri => earA ∈ tri ∧ earC ∈ tri)
  set famRight := fam.filter (fun tri => earB ∈ tri ∧ earD ∈ tri)
  set start : Fin sides := ⟨5, by omega⟩
  set arcLen := sides - 6
  have hCrossArc : CrossIntersectsOn (arcEars sides hFive start arcLen) famLeft famRight := by
    intro triL hL triR hR
    obtain ⟨ear, hEarAll, hInL, hInR⟩ :=
      hInter triL (Finset.mem_filter.mp hL).1 triR (Finset.mem_filter.mp hR).1
    rcases Finset.mem_image.mp hEarAll with ⟨ap, _, rfl⟩
    have hLProps := (Finset.mem_filter.mp hL).2
    have hRProps := (Finset.mem_filter.mp hR).2
    have hNotInBlock : 5 ≤ ap.val ∧ ap.val + 1 < sides := by
      have hApLt := ap.isLt
      -- Rule out each vertex in `{0, 1, 2, 3, 4, sides - 1}` directly.
      have hAdjVal : ∀ u v : Fin sides, v.val = u.val + 1 → cyclicAdj sides u v := by
        intro u v hEq
        left; apply Fin.ext
        simp only [cyclicSucc_val, ← hEq, Nat.mod_eq_of_lt v.isLt]
      have hNotA : ap.val ≠ 0 := fun hV => by
        have hEq : ap = apA := Fin.ext hV
        rw [hEq] at hInR
        exact triR.property.2 earB hRProps.1 earA hInR
          ((chordsCross_earChord_iff hFive apB apA).mpr (cyclicAdj_symm (hAdjVal apA apB rfl)))
      have hNotB : ap.val ≠ 1 := fun hV => by
        have hEq : ap = apB := Fin.ext hV
        rw [hEq] at hInL
        exact triL.property.2 earA hLProps.1 earB hInL
          ((chordsCross_earChord_iff hFive apA apB).mpr (hAdjVal apA apB rfl))
      have hNotC : ap.val ≠ 2 := fun hV => by
        have hEq : ap = apC := Fin.ext hV
        rw [hEq] at hInR
        exact triR.property.2 earB hRProps.1 earC hInR
          ((chordsCross_earChord_iff hFive apB apC).mpr (hAdjVal apB apC rfl))
      have hNotD : ap.val ≠ 3 := fun hV => by
        have hEq : ap = apD := Fin.ext hV
        rw [hEq] at hInL
        exact triL.property.2 earC hLProps.2 earD hInL
          ((chordsCross_earChord_iff hFive apC apD).mpr (hAdjVal apC apD rfl))
      have hNotFour : ap.val ≠ 4 := fun hV =>
        triR.property.2 earD hRProps.2 (earChord sides (by omega) ap) hInR
          ((chordsCross_earChord_iff hFive apD ap).mpr (hAdjVal apD ap (by dsimp [apD]; omega)))
      have hNotTop : ap.val ≠ sides - 1 := fun hV => by
        have hAdjTop : cyclicAdj sides apA ap := by
          right; apply Fin.ext
          simp only [cyclicSucc_val, hV, show sides - 1 + 1 = sides by omega, Nat.mod_self, apA]
        exact triL.property.2 earA hLProps.1 (earChord sides (by omega) ap) hInL
          ((chordsCross_earChord_iff hFive apA ap).mpr hAdjTop)
      omega
    have hInArc : earChord sides (by omega) ap ∈ arcEars sides hFive start arcLen := by
      refine Finset.mem_image.mpr ⟨ap.val - 5, Finset.mem_range.mpr (by omega), ?_⟩
      congr 1
      apply Fin.ext
      simp only [cyclicShift_val, start]
      rw [show 5 + (ap.val - 5) = ap.val by omega, Nat.mod_eq_of_lt ap.isLt]
    exact ⟨earChord sides (by omega) ap, hInArc, hInL, hInR⟩
  -- Every `adjEarSwap` inside `arcEars start arcLen` preserves `earA, earB, earC, earD`.
  have hPreserveSmall : ∀ target : Fin sides, target.val ≤ 3 →
      ∀ off : ℕ, off + 1 < arcLen →
        ∀ hAdj : cyclicAdj sides (cyclicShift off start) (cyclicShift (off + 1) start),
          ∀ packed : { tri : Triangulation sides //
              earChord sides (by omega) (cyclicShift (off + 1) start) ∈ tri },
            earChord sides (by omega) target ∈
              (adjEarSwap sides hFive (cyclicShift off start) (cyclicShift (off + 1) start)
                hAdj packed).1 ↔
            earChord sides (by omega) target ∈ packed.1 := by
    intro target hTLe off hOffLt hAdj packed
    have hEnd := earChord_endpoints sides (by omega) target
    have hAvoid : ∀ v : Fin sides,
        v ∈ ({(earChord sides (by omega) target).lo,
          (earChord sides (by omega) target).hi} : Finset (Fin sides)) →
        v ≠ cyclicShift off start ∧ v ≠ cyclicShift (off + 1) start := by
      intro v hMem
      rw [hEnd] at hMem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
      have hOffVal : (cyclicShift off start).val = 5 + off := by
        simp only [cyclicShift_val, start, Nat.mod_eq_of_lt (by omega : 5 + off < sides)]
      have hOffSuccVal : (cyclicShift (off + 1) start).val = 5 + (off + 1) := by
        simp only [cyclicShift_val, start, Nat.mod_eq_of_lt (by omega : 5 + (off + 1) < sides)]
      rcases hMem with rfl | rfl
      · have hPredVal : (cyclicPred target).val = if target.val = 0 then sides - 1 else target.val - 1 := by
          simp only [cyclicPred_val]
          split_ifs with hZ
          · rw [hZ, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          · rw [show target.val + (sides - 1) = sides + (target.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        refine ⟨fun h => by have hV := congrArg Fin.val h; rw [hPredVal, hOffVal] at hV; split_ifs at hV <;> omega,
          fun h => by have hV := congrArg Fin.val h; rw [hPredVal, hOffSuccVal] at hV; split_ifs at hV <;> omega⟩
      · have hSuccVal : (cyclicSucc target).val = target.val + 1 := by
          simp only [cyclicSucc_val, Nat.mod_eq_of_lt (by omega : target.val + 1 < sides)]
        refine ⟨fun h => by have hV := congrArg Fin.val h; rw [hSuccVal, hOffVal] at hV; omega,
          fun h => by have hV := congrArg Fin.val h; rw [hSuccVal, hOffSuccVal] at hV; omega⟩
    have hLo := hAvoid _ (Finset.mem_insert_self _ _)
    have hHi := hAvoid _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact mem_adjEarSwap_chord_iff hFive hAdj packed (earChord sides (by omega) target)
      hLo.1 hLo.2 hHi.1 hHi.2
  obtain ⟨outL, outR, hCardL, hCardR, hPredL, hPredR, hCrossBase⟩ :=
    compress_arc_to_noncrossing hFive start (arcLen := arcLen) (by omega)
      (predA := fun tri => earA ∈ tri ∧ earC ∈ tri)
      (predB := fun tri => earB ∈ tri ∧ earD ∈ tri)
      (fun off hLt hAdj packed hP =>
        ⟨(hPreserveSmall apA (by dsimp [apA]; omega) off hLt hAdj packed).mpr hP.1,
         (hPreserveSmall apC (by dsimp [apC]; omega) off hLt hAdj packed).mpr hP.2⟩)
      (fun off hLt hAdj packed hP =>
        ⟨(hPreserveSmall apB (by dsimp [apB]; omega) off hLt hAdj packed).mpr hP.1,
         (hPreserveSmall apD (by dsimp [apD]; omega) off hLt hAdj packed).mpr hP.2⟩)
      (fun _ hM => (Finset.mem_filter.mp hM).2)
      (fun _ hM => (Finset.mem_filter.mp hM).2)
      hCrossArc
  set baseEars := evenArcEars sides hFive start arcLen
  have hBaseCard : baseEars.card = (sides - 5) / 2 := by
    rw [card_evenArcEars hFive start (by omega)]
    omega
  have hBaseSub : baseEars ⊆ allEars sides (by omega) :=
    (evenArcEars_subset_arcEars hFive start arcLen).trans (arcEars_subset_allEars hFive start arcLen)
  have hBaseNC := evenArcEars_noncrossing hFive start (by omega : arcLen ≤ sides - 1)
  have hSmallDisjNC : ∀ target : Fin sides, target.val ≤ 3 →
      earChord sides (by omega) target ∉ baseEars ∧
      ∀ ear ∈ baseEars, ¬ ChordsCross (earChord sides (by omega) target) ear := by
    intro target hTLe
    have hBaseVal : ∀ ear ∈ baseEars, ∃ ap : Fin sides,
        5 ≤ ap.val ∧ ap.val + 1 < sides ∧ ear = earChord sides (by omega) ap := by
      intro ear hIn
      rcases Finset.mem_image.mp hIn with ⟨off, hOff, rfl⟩
      have hOffLt : off < arcLen := Finset.mem_range.mp (Finset.mem_filter.mp hOff).1
      refine ⟨cyclicShift off start, ?_, ?_, rfl⟩ <;>
        (simp only [cyclicShift_val, start, Nat.mod_eq_of_lt (by omega : 5 + off < sides)]; omega)
    refine ⟨fun hIn => ?_, fun ear hIn hCross => ?_⟩
    · obtain ⟨ap, hGe, _, hEq⟩ := hBaseVal _ hIn
      have hApEq := earChord_injective hFive hEq
      have hV := congrArg Fin.val hApEq
      omega
    · obtain ⟨ap, hGe, hLt, rfl⟩ := hBaseVal ear hIn
      have hAdj := (chordsCross_earChord_iff hFive target ap).mp hCross
      have hTLt : target.val < ap.val := by omega
      rw [cyclicAdj_iff_val hTLt] at hAdj
      omega
  have hNeAC : earA ≠ earC := fun h => by
    have hV := congrArg Fin.val (earChord_injective hFive h); dsimp [apA, apC] at hV; omega
  have hNeBD : earB ≠ earD := fun h => by
    have hV := congrArg Fin.val (earChord_injective hFive h); dsimp [apB, apD] at hV; omega
  have hNCAC : ¬ ChordsCross earA earC := by
    rw [chordsCross_earChord_iff hFive, cyclicAdj_iff_val (by dsimp [apA, apC]; omega)]
    dsimp [apA, apC]; omega
  have hNCBD : ¬ ChordsCross earB earD := by
    rw [chordsCross_earChord_iff hFive, cyclicAdj_iff_val (by dsimp [apB, apD]; omega)]
    dsimp [apB, apD]; omega
  have hBoundL := (card_le_weightedSum_projToFinCube baseEars
    (pred := fun tri => earA ∈ tri ∧ earC ∈ tri)
    (weight := cubeWeight (sides - 2) baseEars.card)
    (fun sub hSub => card_triangulations_pair_with_baseEars (by omega) hBaseSub hBaseNC
      (earChord_mem_allEars _ _ _) (earChord_mem_allEars _ _ _) hNeAC hNCAC
      (hSmallDisjNC apA (by dsimp [apA]; omega)).1 (hSmallDisjNC apC (by dsimp [apC]; omega)).1
      (hSmallDisjNC apA (by dsimp [apA]; omega)).2 (hSmallDisjNC apC (by dsimp [apC]; omega)).2 hSub)
    hPredL).1
  have hBoundR := (card_le_weightedSum_projToFinCube baseEars
    (pred := fun tri => earB ∈ tri ∧ earD ∈ tri)
    (weight := cubeWeight (sides - 2) baseEars.card)
    (fun sub hSub => card_triangulations_pair_with_baseEars (by omega) hBaseSub hBaseNC
      (earChord_mem_allEars _ _ _) (earChord_mem_allEars _ _ _) hNeBD hNCBD
      (hSmallDisjNC apB (by dsimp [apB]; omega)).1 (hSmallDisjNC apD (by dsimp [apD]; omega)).1
      (hSmallDisjNC apB (by dsimp [apB]; omega)).2 (hSmallDisjNC apD (by dsimp [apD]; omega)).2 hSub)
    hPredR).1
  have hDimPos : 1 ≤ baseEars.card := by omega
  have hAntiCube : ∀ lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ baseEars.card →
      cubeWeight (sides - 2) baseEars.card hi ≤ cubeWeight (sides - 2) baseEars.card lo := by
    intro lo hi _ hLe _
    unfold cubeWeight
    exact earAvoidWeight_mono_avoid (by omega) (by omega)
  have hBorg := weighted_borg_product_bound hDimPos hAntiCube hAntiCube
    (crossIntersecting_projToFinCube baseEars hCrossBase)
  rw [sum_Icc_choose_mul_cubeWeight hDimPos (by omega)] at hBorg
  have hSubEq : sides - 2 - 1 = sides - 3 := by omega
  rw [hSubEq] at hBorg
  have hProd : famLeft.card * famRight.card ≤
      polyTriangCount (sides - 3) * polyTriangCount (sides - 3) := by
    rw [← hCardL, ← hCardR]
    exact (Nat.mul_le_mul hBoundL hBoundR).trans hBorg
  by_cases hLeftSmall : famLeft.card ≤ polyTriangCount (sides - 3)
  · refine ⟨0, ?_⟩
    have hId : fam.image (rotateTriangulation sides 0) = fam := by
      ext tri
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨orig, hOrig, rfl⟩
        have hEq : rotateTriangulation sides 0 orig = orig := by
          apply Triangulation.ext; ext c
          simp [rotateTriangulation, shiftTriangulation, shiftChord_base]
        rwa [hEq]
      · intro hIn
        refine ⟨tri, hIn, ?_⟩
        apply Triangulation.ext; ext c
        simp [rotateTriangulation, shiftTriangulation, shiftChord_base]
    rw [hId]
    exact hLeftSmall
  · have hRightSmall : famRight.card ≤ polyTriangCount (sides - 3) := by nlinarith
    refine ⟨sides - 1, ?_⟩
    have hRotB : rotateChord sides (sides - 1) earB = earA := by
      rw [rotateChord_earChord]
      congr 1; apply Fin.ext
      simp only [rotateVertex_apply, cyclicShift_val, apB, apA]
      rw [show 1 + (sides - 1) = sides by omega, Nat.mod_self]
    have hRotD : rotateChord sides (sides - 1) earD = earC := by
      rw [rotateChord_earChord]
      congr 1; apply Fin.ext
      simp only [rotateVertex_apply, cyclicShift_val, apD, apC]
      rw [show 3 + (sides - 1) = sides + 2 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : 2 < sides)]
    have hFilterImg :
        (fam.image (rotateTriangulation sides (sides - 1))).filter
            (fun tri => earA ∈ tri ∧ earC ∈ tri) =
          famRight.image (rotateTriangulation sides (sides - 1)) := by
      ext tri
      simp only [famRight, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨orig, hOrig, rfl⟩, hAIn, hCIn⟩
        refine ⟨orig, ⟨hOrig, ?_, ?_⟩, rfl⟩
        · rw [← mem_rotateTriangulation_iff sides (sides - 1), hRotB]; exact hAIn
        · rw [← mem_rotateTriangulation_iff sides (sides - 1), hRotD]; exact hCIn
      · rintro ⟨orig, ⟨hOrig, hBIn, hDIn⟩, rfl⟩
        refine ⟨⟨orig, hOrig, rfl⟩, ?_, ?_⟩
        · rw [← hRotB, mem_rotateTriangulation_iff]; exact hBIn
        · rw [← hRotD, mem_rotateTriangulation_iff]; exact hDIn
    rw [hFilterImg, Finset.card_image_of_injective _ (rotateTriangulation sides (sides - 1)).injective]
    exact hRightSmall

/-! ### Range-cover theorems (`sides ≥ 15`) -/

/-- **Cross-Cube Range-Cover Bound** (`sides ≥ 15`, `dim = sides / 2 - 1`): for any
cross-intersecting families `famU, famV ⊆ 2^{Fin dim}`, any `avoidReal ≤ w_A(famV)`, and any
`excess : ℕ`, if `4/3 * T_{sides - 2} ≤ w_H(famU) ≤ 3 * T_{sides - 2} + excess` then
`w_H(famU) + avoidReal + T_{sides - 3} < T_{sides - 1} + excess`. -/
theorem cross_cube_range_cover {sides dim avoidReal excess : ℕ} (hSides : 15 ≤ sides)
    (hDimEq : dim = sides / 2 - 1)
    {famU famV : Finset (Finset (Fin dim))} (hCross : CrossIntersecting famU famV)
    (hAvoidLe : avoidReal ≤ weightedSum (avoidEarWeight sides dim) famV)
    (hDeltaLo : 4 * polyTriangCount (sides - 2) ≤ 3 * weightedSum (withEarWeight sides dim) famU)
    (hDeltaHi : weightedSum (withEarWeight sides dim) famU ≤
      3 * polyTriangCount (sides - 2) + excess) :
    weightedSum (withEarWeight sides dim) famU + avoidReal + polyTriangCount (sides - 3) <
      polyTriangCount (sides - 1) + excess := by
  set delta := weightedSum (withEarWeight sides dim) famU
  set triHi := polyTriangCount (sides - 1)
  set triCent := polyTriangCount (sides - 2)
  set triLo := polyTriangCount (sides - 3)
  by_cases hVEmpty : famV = ∅
  · have hAvoidEmpty : avoidReal = 0 := by
      rw [hVEmpty] at hAvoidLe
      simp only [weightedSum, Finset.sum_empty] at hAvoidLe
      omega
    have hGap := polyTriangCount_star_gap_ineq hSides
    omega
  · have hVNe : famV.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVEmpty
    have hTriCentPos : 0 < triCent := polyTriangCount_pos (sides - 2)
    have hDeltaPos : 0 < delta := by omega
    have hUNe : famU.Nonempty := by
      by_contra hUEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hUEmpty
      have hZ : delta = 0 := by simp [delta, hUEmpty, weightedSum]
      omega
    by_cases hZone : 13 * delta ≤ 25 * triCent
    · -- Borg + quadratic convexity zone: `[4/3 * T_{n-2}, 25/13 * T_{n-2}]`.
      have hDimPos : 1 ≤ dim := by omega
      have hSidesDim : dim + 4 ≤ sides := by omega
      have hBorg := weighted_borg_product_bound hDimPos
        (weightA := withEarWeight sides dim) (weightB := avoidEarWeight sides dim)
        (fun lo hi _ hLe _ => withEarWeight_antitone hLe hSidesDim)
        (fun lo hi hLo hLe hHi => avoidEarWeight_antitone hLo hLe hHi hSidesDim)
        hCross
      rw [sum_Icc_choose_mul_withEarWeight hDimPos (by omega),
        sum_Icc_choose_mul_avoidEarWeight hDimPos (by omega)] at hBorg
      have hProdNat : delta * avoidReal ≤ triCent * (triHi - triCent) :=
        (Nat.mul_le_mul_left delta hAvoidLe).trans hBorg
      have hThree : 3 * triCent ≤ triHi := three_mul_polyTriangCount_le_succ (by omega)
      have hLoIneq : 7 * triCent + 12 * triLo < 3 * triHi := polyTriangCount_borg_lo_ineq hSides
      have hHiIneq : 456 * triCent + 325 * triLo < 156 * triHi := polyTriangCount_borg_hi_ineq hSides
      -- Prove the quadratic inequality in `ℤ` via the exact endpoint identity.
      have hProdInt : (delta : ℤ) * (avoidReal : ℤ) ≤ (triCent : ℤ) * ((triHi : ℤ) - (triCent : ℤ)) := by
        have hCast : ((delta * avoidReal : ℕ) : ℤ) ≤ ((triCent * (triHi - triCent) : ℕ) : ℤ) := by
          exact_mod_cast hProdNat
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : triCent ≤ triHi)] at hCast
      have hU : (0 : ℤ) ≤ 3 * (delta : ℤ) - 4 * (triCent : ℤ) := by omega
      have hV : (0 : ℤ) ≤ 25 * (triCent : ℤ) - 13 * (delta : ℤ) := by omega
      have hPosSum :
          (0 : ℤ) < 13 * (3 * (delta : ℤ) - 4 * (triCent : ℤ)) +
            3 * (25 * (triCent : ℤ) - 13 * (delta : ℤ)) := by
        have hPosInt : (0 : ℤ) < (triCent : ℤ) := by exact_mod_cast hTriCentPos
        linarith
      have hLoInt : 7 * (triCent : ℤ) + 12 * (triLo : ℤ) - 3 * (triHi : ℤ) < 0 := by omega
      have hHiInt : 456 * (triCent : ℤ) + 325 * (triLo : ℤ) - 156 * (triHi : ℤ) < 0 := by omega
      have hQuadId :
          897 * ((delta : ℤ) * (delta : ℤ) - ((triHi : ℤ) - (triLo : ℤ)) * (delta : ℤ) +
              (triCent : ℤ) * ((triHi : ℤ) - (triCent : ℤ))) +
            23 * (3 * (delta : ℤ) - 4 * (triCent : ℤ)) * (25 * (triCent : ℤ) - 13 * (delta : ℤ)) =
          13 * (25 * (triCent : ℤ) - 13 * (delta : ℤ)) *
              (7 * (triCent : ℤ) + 12 * (triLo : ℤ) - 3 * (triHi : ℤ)) +
            3 * (3 * (delta : ℤ) - 4 * (triCent : ℤ)) *
              (456 * (triCent : ℤ) + 325 * (triLo : ℤ) - 156 * (triHi : ℤ)) := by
        ring
      have hRhsNeg :
          13 * (25 * (triCent : ℤ) - 13 * (delta : ℤ)) *
              (7 * (triCent : ℤ) + 12 * (triLo : ℤ) - 3 * (triHi : ℤ)) +
            3 * (3 * (delta : ℤ) - 4 * (triCent : ℤ)) *
              (456 * (triCent : ℤ) + 325 * (triLo : ℤ) - 156 * (triHi : ℤ)) < 0 := by
        nlinarith
      have hQuadNeg :
          (delta : ℤ) * (delta : ℤ) - ((triHi : ℤ) - (triLo : ℤ)) * (delta : ℤ) +
            (triCent : ℤ) * ((triHi : ℤ) - (triCent : ℤ)) < 0 := by
        nlinarith
      have hMulStrict :
          (delta : ℤ) * ((delta : ℤ) + (avoidReal : ℤ) + (triLo : ℤ)) <
            (delta : ℤ) * (triHi : ℤ) := by
        nlinarith
      have hDeltaIntPos : (0 : ℤ) < (delta : ℤ) := by exact_mod_cast hDeltaPos
      have hStrictInt : (delta : ℤ) + (avoidReal : ℤ) + (triLo : ℤ) < (triHi : ℤ) := by
        nlinarith
      omega
    · -- Shifted-level Kruskal–Katona zone: `delta > 25/13 * T_{n-2}`.
      have hThresh : 25 * triCent < 13 * delta := by omega
      have hShifted := shifted_level_sum_bound hSides hDimEq hCross hUNe hVNe hThresh
      have hShiftIneq := polyTriangCount_shifted_ineq hSides
      omega

/-- Coordinate-split identity on `Fin dim` (`dim ≥ 2`): splitting an intersecting family on a
coordinate `coord` yields cross-intersecting families on `Fin (dim - 1)` whose `withEarWeight` and
`avoidEarWeight` sums equal the `coord`-degree and the avoiding weight respectively. -/
theorem split_intersecting_cube_on_coord {sides dim : ℕ} (hDim : 2 ≤ dim)
    (hSides : dim + 3 ≤ sides) {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam)
    (coord : Fin dim) :
    ∃ famU famV : Finset (Finset (Fin (dim - 1))),
      CrossIntersecting famU famV ∧
      weightedSum (withEarWeight sides (dim - 1)) famU =
        weightedDeg (cubeWeight sides dim) fam coord ∧
      weightedSum (avoidEarWeight sides (dim - 1)) famV =
        weightedSum (cubeWeight sides dim) (fam.filter (coord ∉ ·)) := by
  have hDimEq : (dim - 1) + 1 = dim := by omega
  let eFin : Fin ((dim - 1) + 1) ≃ Fin dim := finCongr hDimEq
  let dropEmb : Fin (dim - 1) ↪ Fin dim :=
    ⟨fun idx => eFin (Fin.succAbove (eFin.symm coord) idx),
     fun _ _ h => Fin.succAbove_right_injective (eFin.injective h)⟩
  have hDropNe : ∀ idx : Fin (dim - 1), dropEmb idx ≠ coord := by
    intro idx hEq
    have hApp := congrArg eFin.symm hEq
    change eFin.symm (eFin (Fin.succAbove (eFin.symm coord) idx)) = eFin.symm coord at hApp
    rw [Equiv.symm_apply_apply] at hApp
    exact Fin.succAbove_ne (eFin.symm coord) idx hApp
  have hDropSurj : ∀ other : Fin dim, other ≠ coord → ∃ idx : Fin (dim - 1), dropEmb idx = other := by
    intro other hNe
    have hNeSymm : eFin.symm other ≠ eFin.symm coord := fun h => hNe (eFin.symm.injective h)
    obtain ⟨idx, hIdx⟩ := Fin.exists_succAbove_eq hNeSymm
    refine ⟨idx, ?_⟩
    change eFin (Fin.succAbove (eFin.symm coord) idx) = other
    rw [hIdx, Equiv.apply_symm_apply]
  let restrict : Finset (Fin dim) → Finset (Fin (dim - 1)) := fun setA =>
    setA.preimage dropEmb dropEmb.injective.injOn
  have hLiftWithout : ∀ setA : Finset (Fin dim), coord ∉ setA →
      (restrict setA).map dropEmb = setA := by
    intro setA hNot
    ext x
    simp only [restrict, Finset.mem_map, Finset.mem_preimage]
    constructor
    · rintro ⟨idx, hIn, rfl⟩; exact hIn
    · intro hIn
      obtain ⟨idx, rfl⟩ := hDropSurj x (fun h => hNot (h ▸ hIn))
      exact ⟨idx, hIn, rfl⟩
  have hLiftWith : ∀ setA : Finset (Fin dim), coord ∈ setA →
      insert coord ((restrict setA).map dropEmb) = setA := by
    intro setA hIn
    ext x
    simp only [restrict, Finset.mem_insert, Finset.mem_map, Finset.mem_preimage]
    constructor
    · rintro (rfl | ⟨idx, hM, rfl⟩)
      · exact hIn
      · exact hM
    · intro hM
      by_cases hEq : x = coord
      · exact Or.inl hEq
      · obtain ⟨idx, rfl⟩ := hDropSurj x hEq
        exact Or.inr ⟨idx, hM, rfl⟩
  set famU := (fam.filter (coord ∈ ·)).image restrict
  set famV := (fam.filter (coord ∉ ·)).image restrict
  refine ⟨famU, famV, ?_, ?_, ?_⟩
  · intro setU hU setV hV
    rcases Finset.mem_image.mp hU with ⟨origU, hOrigU, rfl⟩
    rcases Finset.mem_image.mp hV with ⟨origV, hOrigV, rfl⟩
    obtain ⟨hit, hHit⟩ :=
      hInter origU (Finset.mem_filter.mp hOrigU).1 origV (Finset.mem_filter.mp hOrigV).1
    rcases Finset.mem_inter.mp hHit with ⟨hHitU, hHitV⟩
    have hNe : hit ≠ coord := fun hEq => (Finset.mem_filter.mp hOrigV).2 (hEq ▸ hHitV)
    obtain ⟨idx, rfl⟩ := hDropSurj hit hNe
    exact ⟨idx, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hHitU, Finset.mem_preimage.mpr hHitV⟩⟩
  · unfold weightedDeg weightedSum famU
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun setA hA => ?_
      have hCoordIn := (Finset.mem_filter.mp hA).2
      have hNotMap : coord ∉ (restrict setA).map dropEmb := by
        simp only [Finset.mem_map]
        rintro ⟨idx, _, hEq⟩
        exact hDropNe idx hEq
      have hCard : setA.card = (restrict setA).card + 1 := by
        conv_lhs => rw [← hLiftWith setA hCoordIn]
        rw [Finset.card_insert_of_notMem hNotMap, Finset.card_map]
      rw [hCard]
      unfold withEarWeight cubeWeight
      congr 1 <;> omega
    · intro setA hA setB hB hEq
      have hInA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      have hInB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
      rw [← hLiftWith setA hInA, ← hLiftWith setB hInB, hEq]
  · unfold weightedSum famV
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun setA hA => ?_
      have hAFam := (Finset.mem_filter.mp hA).1
      have hCoordNot := (Finset.mem_filter.mp hA).2
      have hCard : (restrict setA).card = setA.card := by
        conv_rhs => rw [← hLiftWithout setA hCoordNot]
        rw [Finset.card_map]
      have hNonemptyA : setA.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr
          (fun hE => not_empty_mem_of_setIntersecting hInter (hE ▸ hAFam))
      have hCardPos : 1 ≤ (restrict setA).card := by rw [hCard]; exact Finset.card_pos.mpr hNonemptyA
      have hCardLe : (restrict setA).card ≤ dim - 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (restrict setA)
      rw [avoidEarWeight_eq_withEarWeight_pred hCardPos hCardLe (by omega), hCard]
      unfold withEarWeight cubeWeight
      congr 1 <;> omega
    · intro setA hA setB hB hEq
      have hNotA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      have hNotB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
      rw [← hLiftWithout setA hNotA, ← hLiftWithout setB hNotB, hEq]

/-- **Intersecting-Cube Range-Cover Bound** (`sides ≥ 15`, `dim = sides / 2`): if every coordinate
of an intersecting family `fam ⊆ 2^{Fin dim}` has `cubeWeight`-degree at most
`3 * T_{sides - 2} + excess`, then `w(fam) + T_{sides - 3} < T_{sides - 1} + excess`. -/
theorem intersecting_cube_range_cover {sides dim excess : ℕ} (hSides : 15 ≤ sides)
    (hDimEq : dim = sides / 2) {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam)
    (hDegLe : ∀ coord : Fin dim,
      weightedDeg (cubeWeight sides dim) fam coord ≤ 3 * polyTriangCount (sides - 2) + excess) :
    weightedSum (cubeWeight sides dim) fam + polyTriangCount (sides - 3) <
      polyTriangCount (sides - 1) + excess := by
  set thresh := (4 * polyTriangCount (sides - 2) + 2) / 3
  have hFourLe : 4 * polyTriangCount (sides - 2) ≤ 3 * thresh := by omega
  have hThreeThresh : 3 * thresh ≤ 4 * polyTriangCount (sides - 2) + 2 := by omega
  -- `polyTriangCount (sides - 2) ≥ 5` for `sides ≥ 15`.
  have hTriCentGeFive : 5 ≤ polyTriangCount (sides - 2) := by
    have hCatMono : ∀ a b : ℕ, a ≤ b → catalan a ≤ catalan b := by
      intro a b hLe
      induction hLe with
      | refl => exact le_rfl
      | @step m _ ih =>
          have hRec := catalan_recurrence m
          have hMul : (m + 2) * catalan m ≤ (m + 2) * catalan (m + 1) := by nlinarith
          exact ih.trans (Nat.le_of_mul_le_mul_left hMul (by omega))
    have hGe : catalan 3 ≤ catalan (sides - 2 - 2) := hCatMono 3 (sides - 2 - 2) (by omega)
    rw [catalan_three] at hGe
    exact hGe
  have hDoubleLeThree : 2 * thresh ≤ 3 * polyTriangCount (sides - 2) := by omega
  have hDoubleGap : 2 * thresh + polyTriangCount (sides - 3) < polyTriangCount (sides - 1) := by
    have hGap := polyTriangCount_star_gap_ineq hSides
    omega
  -- Helper: any intersecting family of the same weight with some coordinate degree in
  -- `[thresh, 3 * T_{n-2} + excess]` satisfies the strict bound via `cross_cube_range_cover`.
  have hFromHighCoord :
      ∀ {work : Finset (Finset (Fin dim))}, SetIntersecting work →
        ∀ coord : Fin dim,
          thresh ≤ weightedDeg (cubeWeight sides dim) work coord →
          weightedDeg (cubeWeight sides dim) work coord ≤ 3 * polyTriangCount (sides - 2) + excess →
          weightedSum (cubeWeight sides dim) work + polyTriangCount (sides - 3) <
            polyTriangCount (sides - 1) + excess := by
    intro work hWInter coord hLo hHi
    have hDimPair : 2 ≤ dim := by omega
    have hDimSides : dim + 3 ≤ sides := by omega
    obtain ⟨famU, famV, hCross, hEqU, hEqV⟩ :=
      split_intersecting_cube_on_coord hDimPair hDimSides hWInter coord
    have hSplit :
        weightedSum (cubeWeight sides dim) work =
          weightedDeg (cubeWeight sides dim) work coord +
            weightedSum (cubeWeight sides dim) (work.filter (coord ∉ ·)) := by
      unfold weightedDeg weightedSum
      exact (Finset.sum_filter_add_sum_filter_not work (coord ∈ ·)
        (fun setA => cubeWeight sides dim setA.card)).symm
    have hRC := cross_cube_range_cover hSides (dim := dim - 1) (by omega) hCross
      (avoidReal := weightedSum (cubeWeight sides dim) (work.filter (coord ∉ ·)))
      (excess := excess) hEqV.symm.le (by rw [hEqU]; omega) (by rw [hEqU]; exact hHi)
    rw [hSplit, ← hEqU]
    exact hRC
  by_cases hSomeHigh : ∃ coord : Fin dim, thresh ≤ weightedDeg (cubeWeight sides dim) fam coord
  · obtain ⟨coord, hLo⟩ := hSomeHigh
    exact hFromHighCoord hInter coord hLo (hDegLe coord)
  · push Not at hSomeHigh
    rcases leftShift_degree_or_total_lt (by omega : 1 ≤ dim) (cubeWeight sides dim) thresh
        hInter hSomeHigh with hShifted | hTotalLt
    · obtain ⟨shifted, hShInter, hShWeight, coord, hShLo, hShHi⟩ := hShifted
      rw [← hShWeight]
      exact hFromHighCoord hShInter coord hShLo (by omega)
    · omega

/-! ### Parity-aware low-degree compression schedules (`sides ≥ 15`) -/

/-- Remaining ear pool during the odd-pair sweep: keeps `{e_1, e_3, ..., e_{2*count - 1}}`,
all tail ears `{e_{2*count + 1}, ..., e_{sides - 1}}`, and optionally `e_0`. -/
def sweepPool (sides : ℕ) (hSides : 5 ≤ sides) (keepOrigin : Bool) (count : ℕ) :
    Finset (Chord sides) :=
  (Finset.univ.filter (fun ap : Fin sides =>
    (ap.val = 0 ∧ keepOrigin = true) ∨
    (1 ≤ ap.val ∧ ap.val < 2 * count ∧ ¬ Even ap.val) ∨
    (2 * count + 1 ≤ ap.val))).image (earChord sides (by omega))

/-- Shared odd-pair sweep advancing `count` from `1` up to `sides / 2 - 1` while tracking exact
per-ear degree invariants for both parities. -/
theorem sweep_odd_pairs {sides : ℕ} (hSides : 15 ≤ sides) (keepOrigin : Bool)
    (bound : ℕ) (hBound : bound = polyTriangCount (sides - 2))
    {famInit : Finset (Triangulation sides)}
    (hInterInit : IntersectsOn (sweepPool sides (by omega) keepOrigin 1) famInit)
    (hDegOrigin : keepOrigin = true → earDeg famInit (earChord sides (by omega) ⟨0, by omega⟩) ≤ bound)
    (hDegUnit : earDeg famInit (earChord sides (by omega) ⟨1, by omega⟩) ≤
      if keepOrigin then 2 * bound else 3 * bound)
    (hDegTriple : earDeg famInit (earChord sides (by omega) ⟨3, by omega⟩) ≤ 2 * bound)
    (hDegTail : ∀ ap : Fin sides, 4 ≤ ap.val → ap.val + 1 < sides →
      earDeg famInit (earChord sides (by omega) ap) ≤ bound)
    (hDegTop : earDeg famInit (earChord sides (by omega) ⟨sides - 1, by omega⟩) ≤
      if keepOrigin then bound else 2 * bound) :
    ∀ count : ℕ, 1 ≤ count →
      (hBoundCount : 2 * count + 1 < sides - (if keepOrigin then 0 else 1)) →
      ∃ famWork : Finset (Triangulation sides),
        famWork.card = famInit.card ∧
        IntersectsOn (sweepPool sides (by omega) keepOrigin count) famWork ∧
        (keepOrigin = true → earDeg famWork (earChord sides (by omega) ⟨0, by omega⟩) ≤ bound) ∧
        earDeg famWork (earChord sides (by omega) ⟨1, by omega⟩) ≤
          (if keepOrigin then 2 * bound else 3 * bound) ∧
        (∀ ap : Fin sides, 3 ≤ ap.val → ap.val < 2 * count → ¬ Even ap.val →
          earDeg famWork (earChord sides (by omega) ap) ≤ 3 * bound) ∧
        earDeg famWork (earChord sides (by omega) ⟨2 * count + 1, by
          cases keepOrigin <;> simp at hBoundCount <;> omega⟩) ≤ 2 * bound ∧
        (∀ ap : Fin sides, 2 * count + 2 ≤ ap.val → ap.val + 1 < sides →
          earDeg famWork (earChord sides (by omega) ap) ≤ bound) ∧
        (2 * count + 1 < sides - 1 →
          earDeg famWork (earChord sides (by omega) ⟨sides - 1, by omega⟩) ≤
            if keepOrigin then bound else 2 * bound) := by
  have hFive : 5 ≤ sides := by omega
  intro count
  induction count with
  | zero => intro hGe; omega
  | succ sub ih =>
      intro _ hLtSides
      have hSubLimit : 2 * (sub + 1) + 1 < sides := by
        cases keepOrigin <;> simp at hLtSides <;> omega
      by_cases hBase : sub = 0
      · subst hBase
        refine ⟨famInit, rfl, hInterInit, hDegOrigin, hDegUnit, ?_, hDegTriple, ?_, ?_⟩
        · intro ap hGe hLt; omega
        · intro ap hGe hLt; exact hDegTail ap (by omega) hLt
        · intro _; exact hDegTop
      · obtain ⟨famPrior, hCardP, hInterP, hOrigP, hUnitP, hOddP, hFrontP, hTailP, hTopP⟩ :=
          ih (by omega) (by cases keepOrigin <;> simp at hLtSides ⊢ <;> omega)
        set dstVal := 2 * sub + 1
        set srcVal := 2 * sub + 2
        set spillVal := 2 * sub + 3
        set dstAp : Fin sides := ⟨dstVal, by omega⟩
        set srcAp : Fin sides := ⟨srcVal, by omega⟩
        set spillAp : Fin sides := ⟨spillVal, by omega⟩
        have hAdj : cyclicAdj sides dstAp srcAp := by
          left; apply Fin.ext
          simp only [cyclicSucc_val, dstAp, srcAp, dstVal, srcVal]
          rw [Nat.mod_eq_of_lt (by omega)]
        have hAdjSpill : cyclicAdj sides srcAp spillAp := by
          left; apply Fin.ext
          simp only [cyclicSucc_val, srcAp, spillAp, srcVal, spillVal]
          rw [Nat.mod_eq_of_lt (by omega)]
        have hPoolSub : sweepPool sides hFive keepOrigin sub ⊆ allEars sides (by omega) := by
          intro c hC
          rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩
          exact earChord_mem_allEars _ _ _
        have hDstIn : earChord sides (by omega) dstAp ∈ sweepPool sides hFive keepOrigin sub := by
          refine Finset.mem_image.mpr ⟨dstAp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          right; right; dsimp [dstAp, dstVal]; omega
        -- The other neighbor of `dstAp` is `2 * sub`, which is NOT in `sweepPool ... sub`.
        have hAvoidDstNeighbor : ∀ ap : Fin sides, cyclicAdj sides dstAp ap → ap ≠ srcAp →
            earChord sides (by omega) ap ∉ sweepPool sides hFive keepOrigin sub := by
          intro ap hAdjD hNeS hIn
          rcases Finset.mem_image.mp hIn with ⟨origAp, hOrig, hEq⟩
          have hApEq : origAp = ap := earChord_injective hFive hEq
          subst origAp
          have hCond := (Finset.mem_filter.mp hOrig).2
          have hApVal : ap.val = 2 * sub := by
            rcases hAdjD with hR | hL
            · exfalso; apply hNeS; apply Fin.ext
              rw [hR]; simp only [cyclicSucc_val, dstAp, srcAp, dstVal, srcVal]
              exact Nat.mod_eq_of_lt (by omega)
            · have hV := congrArg Fin.val hL
              simp only [cyclicSucc_val, dstAp, dstVal] at hV
              have hLt := ap.isLt
              by_cases hWrap : ap.val + 1 < sides
              · rw [Nat.mod_eq_of_lt hWrap] at hV; omega
              · have hTop : ap.val + 1 = sides := by omega
                rw [hTop, Nat.mod_self] at hV; omega
          rcases hCond with ⟨hZ, _⟩ | ⟨_, _, hOdd⟩ | hGe
          · omega
          · exact hOdd ⟨sub, by omega⟩
          · omega
        set famMoved := earCompress hFive (sweepPool sides hFive keepOrigin sub) dstAp srcAp hAdj famPrior
        have hEraseEq :
            (sweepPool sides hFive keepOrigin sub).erase (earChord sides (by omega) srcAp) =
              sweepPool sides hFive keepOrigin (sub + 1) := by
          ext c
          simp only [sweepPool, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hNe, ap, hCond, rfl⟩
            have hValNe : ap.val ≠ 2 * sub + 2 := fun hV =>
              hNe (by congr 1; exact Fin.ext hV)
            refine ⟨ap, ?_, rfl⟩
            rcases hCond with hO | ⟨hG, hL, hOdd⟩ | hTail
            · exact Or.inl hO
            · exact Or.inr (Or.inl ⟨hG, by omega, hOdd⟩)
            · by_cases hEqDst : ap.val = 2 * sub + 1
              · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
                rintro ⟨k, hk⟩; omega
              · exact Or.inr (Or.inr (by omega))
          · rintro ⟨ap, hCond, rfl⟩
            refine ⟨?_, ap, ?_, rfl⟩
            · intro hEq
              have hV := congrArg Fin.val (earChord_injective hFive hEq)
              dsimp [srcAp, srcVal] at hV
              rcases hCond with ⟨hZ, _⟩ | ⟨_, hL, hOdd⟩ | hTail
              · omega
              · exact hOdd ⟨sub + 1, by omega⟩
              · omega
            · rcases hCond with hO | ⟨hG, hL, hOdd⟩ | hTail
              · exact Or.inl hO
              · by_cases hLtOld : ap.val < 2 * sub
                · exact Or.inr (Or.inl ⟨hG, hLtOld, hOdd⟩)
                · have hNotEvenSub : ap.val ≠ 2 * sub := fun hEv => hOdd ⟨sub, by omega⟩
                  exact Or.inr (Or.inr (by omega))
              · exact Or.inr (Or.inr (by omega))
        have hInterMoved := intersectsOn_earCompress hFive hPoolSub hAdj hDstIn hInterP
          (fun _ _ _ ap hAD hNS hIn => absurd hIn (hAvoidDstNeighbor ap hAD hNS))
        rw [hEraseEq] at hInterMoved
        -- Helper: vertices outside `{2*sub, 2*sub + 1, 2*sub + 2, 2*sub + 3}` keep exact degree.
        have hOutside : ∀ ap : Fin sides,
            ap.val ≠ 2 * sub → ap.val ≠ 2 * sub + 1 →
            ap.val ≠ 2 * sub + 2 → ap.val ≠ 2 * sub + 3 →
            earDeg famMoved (earChord sides (by omega) ap) =
              earDeg famPrior (earChord sides (by omega) ap) := by
          intro ap hA hB hC hD
          have hApLt := ap.isLt
          have hNotAdjVal : ∀ u : Fin sides, 1 ≤ u.val → u.val + 1 < sides →
              ap.val + 1 ≠ u.val → u.val + 1 ≠ ap.val → ¬ cyclicAdj sides u ap := by
            intro u hULo hUHi hNeLo hNeHi hAdjU
            rcases hAdjU with hR | hL
            · have hV := congrArg Fin.val hR
              simp only [cyclicSucc_val, Nat.mod_eq_of_lt hUHi] at hV; omega
            · have hV := congrArg Fin.val hL
              simp only [cyclicSucc_val] at hV
              by_cases hWrap : ap.val + 1 < sides
              · rw [Nat.mod_eq_of_lt hWrap] at hV; omega
              · have hTop : ap.val + 1 = sides := by omega
                rw [hTop, Nat.mod_self] at hV; omega
          exact earDeg_earCompress_outside hFive (sweepPool sides hFive keepOrigin sub) hAdj
            (hNotAdjVal dstAp (by dsimp [dstAp, dstVal]; omega) (by dsimp [dstAp, dstVal]; omega)
              (by dsimp [dstAp, dstVal]; omega) (by dsimp [dstAp, dstVal]; omega))
            (hNotAdjVal srcAp (by dsimp [srcAp, srcVal]; omega) (by dsimp [srcAp, srcVal]; omega)
              (by dsimp [srcAp, srcVal]; omega) (by dsimp [srcAp, srcVal]; omega))
            famPrior
        refine ⟨famMoved, ?_, hInterMoved, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [card_earCompress, hCardP]
        · intro hK
          rw [hOutside ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          exact hOrigP hK
        · rw [hOutside ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          exact hUnitP
        · intro ap hGe hLt hOdd
          by_cases hEqDst : ap.val = 2 * sub + 1
          · have hApEq : ap = dstAp := Fin.ext hEqDst
            rw [hApEq]
            have hDstLe : earDeg famMoved (earChord sides (by omega) dstAp) ≤
                earDeg famPrior (earChord sides (by omega) dstAp) +
                earDeg famPrior (earChord sides (by omega) srcAp) :=
              earDeg_earCompress_dst_le hFive (sweepPool sides hFive keepOrigin sub) hAdj famPrior
            have hSrcLe := hTailP srcAp (by dsimp [srcAp, srcVal]; omega) (by dsimp [srcAp, srcVal]; omega)
            omega
          · have hLtOld : ap.val < 2 * sub := by
              by_contra hGeOld
              have hEqEven : ap.val = 2 * sub := by omega
              exact hOdd ⟨sub, by omega⟩
            rw [hOutside ap (by omega) (by omega) (by omega) (by omega)]
            exact hOddP ap hGe hLtOld hOdd
        · -- `spillAp = ⟨2 * (sub + 1) + 1, _⟩`: receives spill `≤ T_{n-2} = bound`.
          have hSpillEq : (⟨2 * (sub + 1) + 1, by
              cases keepOrigin <;> simp at hLtSides <;> omega⟩ : Fin sides) = spillAp := by
            apply Fin.ext; dsimp [spillAp, spillVal]; omega
          rw [hSpillEq]
          have hSpillLe : earDeg famMoved (earChord sides (by omega) spillAp) ≤
              bound + earDeg famPrior (earChord sides (by omega) spillAp) := by
            have hRaw : earDeg famMoved (earChord sides (by omega) spillAp) ≤
                polyTriangCount (sides - 2) + earDeg famPrior (earChord sides (by omega) spillAp) :=
              earDeg_earCompress_neighbor_src_le hFive
                (sweepPool sides hFive keepOrigin sub) hAdj hAdjSpill
                (fun h => by have hV := congrArg Fin.val h; dsimp [spillAp, dstAp, spillVal, dstVal] at hV; omega)
                famPrior
            omega
          by_cases hSpillTop : spillVal + 1 < sides
          · have hPriorLe := hTailP spillAp (by dsimp [spillAp, spillVal]; omega) hSpillTop
            omega
          · have hTopEq : spillAp = ⟨sides - 1, by omega⟩ := by
              apply Fin.ext; dsimp [spillAp, spillVal]; omega
            rw [hTopEq] at hSpillLe ⊢
            have hTopPrior := hTopP (by omega)
            cases keepOrigin
            · simp at hLtSides; omega
            · simp only [↓reduceIte] at hTopPrior
              omega
        · intro ap hGe hLt
          rw [hOutside ap (by omega) (by omega) (by omega) (by omega)]
          exact hTailP ap (by omega) hLt
        · intro hStrictTop
          rw [hOutside ⟨sides - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega)]
          exact hTopP (by omega)

/-- **Low-Degree Strict Bound for Large Polygons** (`sides ≥ 15`): any ear-intersecting family
whose every ear has degree at most `T_{sides - 2}` satisfies `fam.card < T_{sides - 1}`. -/
theorem low_degree_ear_strict_large {sides : ℕ} (hSides : 15 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersectingAt (by omega) fam)
    (hLowDeg : ∀ ear ∈ allEars sides (by omega), earDeg fam ear ≤ polyTriangCount (sides - 2)) :
    fam.card < polyTriangCount (sides - 1) := by
  have hFive : 5 ≤ sides := by omega
  set bound := polyTriangCount (sides - 2)
  -- Rotate so that `|F_{0,2}| ≤ T_{sides - 3}`.
  obtain ⟨shift, hSmallPair⟩ := exists_rotated_small_pair_intersection hSides hInter
  set rotFam := fam.image (rotateTriangulation sides shift)
  have hRotCard : rotFam.card = fam.card :=
    Finset.card_image_of_injective _ (rotateTriangulation sides shift).injective
  have hRotInter : IsEarIntersectingAt (by omega) rotFam :=
    isEarIntersecting_rotate (by omega) shift hInter
  have hRotLowDeg : ∀ ear ∈ allEars sides (by omega), earDeg rotFam ear ≤ bound := by
    intro ear hEar
    set preEar := (rotateChord sides shift).symm ear
    have hPreAll : preEar ∈ allEars sides (by omega) := by
      rw [← rotateChord_mem_allEars_iff sides (by omega) shift preEar, Equiv.apply_symm_apply]
      exact hEar
    have hEqDeg : earDeg rotFam ear = earDeg fam preEar := by
      have h := earDeg_rotate shift fam preEar
      rwa [Equiv.apply_symm_apply] at h
    rw [hEqDeg]
    exact hLowDeg preEar hPreAll
  rw [← hRotCard]
  -- Drop `F_{0,2}` to obtain `famStart` with `rotFam.card ≤ famStart.card + T_{sides - 3}`.
  set apOrigin : Fin sides := ⟨0, by omega⟩
  set apUnit : Fin sides := ⟨1, by omega⟩
  set apPair : Fin sides := ⟨2, by omega⟩
  set apTriple : Fin sides := ⟨3, by omega⟩
  set earOrigin := earChord sides (by omega) apOrigin
  set earUnit := earChord sides (by omega) apUnit
  set earPair := earChord sides (by omega) apPair
  set earTriple := earChord sides (by omega) apTriple
  set famStart := rotFam.filter (fun tri => ¬ (earOrigin ∈ tri ∧ earPair ∈ tri))
  have hStartCard : rotFam.card ≤ famStart.card + polyTriangCount (sides - 3) := by
    have hAdd := card_filter_add_card_filter_not rotFam (fun tri => earOrigin ∈ tri ∧ earPair ∈ tri)
    change (rotFam.filter (fun tri => earOrigin ∈ tri ∧ earPair ∈ tri)).card + famStart.card = rotFam.card at hAdd
    omega
  -- Opening compression: `e_2 → e_1` on `allEars`.
  have hAdjOpen : cyclicAdj sides apUnit apPair := by
    left; apply Fin.ext
    simp [cyclicSucc_val, apUnit, apPair, Nat.mod_eq_of_lt (by omega : 2 < sides)]
  have hAdjTriple : cyclicAdj sides apPair apTriple := by
    left; apply Fin.ext
    simp [cyclicSucc_val, apPair, apTriple, Nat.mod_eq_of_lt (by omega : 3 < sides)]
  have hAdjOrigin : cyclicAdj sides apUnit apOrigin := by
    right; apply Fin.ext
    simp [cyclicSucc_val, apUnit, apOrigin, Nat.mod_eq_of_lt (by omega : 1 < sides)]
  set famOpen := earCompress hFive (allEars sides (by omega)) apUnit apPair hAdjOpen famStart
  have hOpenCard : famOpen.card = famStart.card :=
    card_earCompress hFive (allEars sides (by omega)) apUnit apPair hAdjOpen famStart
  have hStartInter : IntersectsOn (allEars sides (by omega)) famStart := fun triA hA triB hB =>
    hRotInter triA (Finset.mem_filter.mp hA).1 triB (Finset.mem_filter.mp hB).1
  have hOpenInter : IntersectsOn ((allEars sides (by omega)).erase earPair) famOpen := by
    refine intersectsOn_earCompress hFive le_rfl hAdjOpen (earChord_mem_allEars _ _ _) hStartInter ?_
    intro tri hTri hPairIn ap hAdjU hNeP _
    have hApOrigin : ap = apOrigin := by
      rcases hAdjU with hR | hL
      · exfalso; apply hNeP; apply Fin.ext
        rw [hR]; simp [cyclicSucc_val, apUnit, apPair, Nat.mod_eq_of_lt (by omega : 2 < sides)]
      · apply Fin.ext
        have hV := congrArg Fin.val hL
        simp only [cyclicSucc_val, apUnit] at hV
        have hLt := ap.isLt
        by_cases hWrap : ap.val + 1 < sides
        · rw [Nat.mod_eq_of_lt hWrap] at hV; dsimp [apOrigin]; omega
        · have hTop : ap.val + 1 = sides := by omega
          rw [hTop, Nat.mod_self] at hV; omega
    subst hApOrigin
    intro hZIn
    exact (Finset.mem_filter.mp hTri).2 ⟨hZIn, hPairIn⟩
  have hStartDegLe : ∀ ear ∈ allEars sides (by omega), earDeg famStart ear ≤ bound := fun ear hE =>
    (earDeg_mono (Finset.filter_subset _ _) ear).trans (hRotLowDeg ear hE)
  have hOpenDegOrigin : earDeg famOpen earOrigin ≤ bound :=
    (earDeg_earCompress_neighbor_dst_le hFive _ hAdjOpen hAdjOrigin famStart).trans
      (hStartDegLe earOrigin (earChord_mem_allEars _ _ _))
  have hOpenDegUnit : earDeg famOpen earUnit ≤ 2 * bound := by
    have hLe : earDeg famOpen earUnit ≤ earDeg famStart earUnit + earDeg famStart earPair :=
      earDeg_earCompress_dst_le hFive (allEars sides (by omega)) hAdjOpen famStart
    have hA := hStartDegLe earUnit (earChord_mem_allEars _ _ _)
    have hB := hStartDegLe earPair (earChord_mem_allEars _ _ _)
    omega
  have hOpenDegTriple : earDeg famOpen earTriple ≤ 2 * bound := by
    have hLe : earDeg famOpen earTriple ≤ bound + earDeg famStart earTriple :=
      earDeg_earCompress_neighbor_src_le hFive (allEars sides (by omega)) hAdjOpen
        hAdjTriple (by intro h; have hV := congrArg Fin.val h; dsimp [apTriple, apUnit] at hV; omega) famStart
    have hA := hStartDegLe earTriple (earChord_mem_allEars _ _ _)
    omega
  have hOpenDegTail : ∀ ap : Fin sides, 4 ≤ ap.val →
      earDeg famOpen (earChord sides (by omega) ap) ≤ bound := by
    intro ap hGe
    have hApLt := ap.isLt
    have hNotAdj : ∀ u : Fin sides, 1 ≤ u.val → u.val ≤ 2 → ¬ cyclicAdj sides u ap := by
      intro u hULo hUHi hAdjU
      rcases hAdjU with hR | hL
      · have hV := congrArg Fin.val hR
        simp only [cyclicSucc_val, Nat.mod_eq_of_lt (by omega : u.val + 1 < sides)] at hV; omega
      · have hV := congrArg Fin.val hL
        simp only [cyclicSucc_val] at hV
        by_cases hWrap : ap.val + 1 < sides
        · rw [Nat.mod_eq_of_lt hWrap] at hV; omega
        · have hTop : ap.val + 1 = sides := by omega
          rw [hTop, Nat.mod_self] at hV; omega
    rw [earDeg_earCompress_outside hFive (allEars sides (by omega)) hAdjOpen
      (hNotAdj apUnit (by dsimp [apUnit]; omega) (by dsimp [apUnit]; omega))
      (hNotAdj apPair (by dsimp [apPair]; omega) (by dsimp [apPair]; omega)) famStart]
    exact hStartDegLe _ (earChord_mem_allEars _ _ _)
  have hOpenPoolEq : (allEars sides (by omega)).erase earPair = sweepPool sides hFive true 1 := by
    ext c
    simp only [allEars, sweepPool, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hNe, ap, rfl⟩
      have hVNe : ap.val ≠ 2 := fun hV => hNe (by congr 1; exact Fin.ext hV)
      refine ⟨ap, ?_, rfl⟩
      by_cases hZ : ap.val = 0
      · exact Or.inl ⟨hZ, trivial⟩
      · by_cases hU : ap.val = 1
        · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
          rintro ⟨k, hk⟩; omega
        · exact Or.inr (Or.inr (by omega))
    · rintro ⟨ap, hCond, rfl⟩
      refine ⟨?_, ap, rfl⟩
      intro hEq
      have hV := congrArg Fin.val (earChord_injective hFive hEq)
      dsimp [apPair] at hV
      rcases hCond with ⟨hZ, _⟩ | ⟨_, hL, _⟩ | hG <;> omega
  rw [hOpenPoolEq] at hOpenInter
  -- Branch by parity of `sides`.
  by_cases hEven : Even sides
  · -- Even `sides = 2 * half`.
    rcases hEven with ⟨half, hHalfEq⟩
    have hSweep := sweep_odd_pairs hSides true bound rfl hOpenInter
      (fun _ => hOpenDegOrigin) (by simpa using hOpenDegUnit) hOpenDegTriple
      (fun ap hGe _ => hOpenDegTail ap hGe) (by simpa using hOpenDegTail ⟨sides - 1, by omega⟩ (by dsimp; omega))
      (half - 1) (by omega) (by simp; omega)
    obtain ⟨famSweep, hCardS, hInterS, hDegZ, hDegU, hDegOdds, hDegFront, _, _⟩ := hSweep
    -- Closing compression: `e_0 → e_{sides - 1}`.
    set apTop : Fin sides := ⟨sides - 1, by omega⟩
    have hAdjClose : cyclicAdj sides apTop apOrigin := by
      left; apply Fin.ext
      simp [cyclicSucc_val, apTop, apOrigin, show sides - 1 + 1 = sides by omega]
    have hAdjCloseSpill : cyclicAdj sides apOrigin apUnit := by
      left; apply Fin.ext
      simp [cyclicSucc_val, apOrigin, apUnit, Nat.mod_eq_of_lt (by omega : 1 < sides)]
    have hPoolSubS : sweepPool sides hFive true (half - 1) ⊆ allEars sides (by omega) := by
      intro c hC; rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩; exact earChord_mem_allEars _ _ _
    have hTopInS : earChord sides (by omega) apTop ∈ sweepPool sides hFive true (half - 1) := by
      refine Finset.mem_image.mpr ⟨apTop, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      right; right; dsimp [apTop]; omega
    have hAvoidPenult : ∀ ap : Fin sides, cyclicAdj sides apTop ap → ap ≠ apOrigin →
        earChord sides (by omega) ap ∉ sweepPool sides hFive true (half - 1) := by
      intro ap hAdjT hNeZ hIn
      rcases Finset.mem_image.mp hIn with ⟨origAp, hOrig, hEq⟩
      have hApEq : origAp = ap := earChord_injective hFive hEq
      subst origAp
      have hCond := (Finset.mem_filter.mp hOrig).2
      have hApVal : ap.val = sides - 2 := by
        rcases hAdjT with hR | hL
        · exfalso; apply hNeZ; apply Fin.ext
          rw [hR]; simp [cyclicSucc_val, apTop, apOrigin, show sides - 1 + 1 = sides by omega]
        · have hV := congrArg Fin.val hL
          simp only [cyclicSucc_val, apTop] at hV
          have hLt := ap.isLt
          by_cases hWrap : ap.val + 1 < sides
          · rw [Nat.mod_eq_of_lt hWrap] at hV; omega
          · have hTop : ap.val + 1 = sides := by omega
            rw [hTop, Nat.mod_self] at hV; omega
      rcases hCond with ⟨hZ, _⟩ | ⟨_, _, hOdd⟩ | hG
      · omega
      · exact hOdd ⟨half - 1, by omega⟩
      · omega
    set famDone := earCompress hFive (sweepPool sides hFive true (half - 1)) apTop apOrigin hAdjClose famSweep
    have hDoneCard : famDone.card = famStart.card := by
      rw [card_earCompress, hCardS, hOpenCard]
    have hDoneInter := intersectsOn_earCompress hFive hPoolSubS hAdjClose hTopInS hInterS
      (fun _ _ _ ap hAT hNZ hIn => absurd hIn (hAvoidPenult ap hAT hNZ))
    set oddEars : Finset (Chord sides) :=
      (Finset.univ.filter (fun ap : Fin sides => ¬ Even ap.val)).image (earChord sides (by omega))
    have hDonePoolEq : (sweepPool sides hFive true (half - 1)).erase earOrigin = oddEars := by
      ext c
      simp only [sweepPool, oddEars, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hNe, ap, hCond, rfl⟩
        have hVNe : ap.val ≠ 0 := fun hV => hNe (by congr 1; exact Fin.ext hV)
        refine ⟨ap, ?_, rfl⟩
        rcases hCond with ⟨hZ, _⟩ | ⟨_, _, hOdd⟩ | hG
        · omega
        · exact hOdd
        · have hApLt := ap.isLt
          have hEqTop : ap.val = sides - 1 := by omega
          rintro ⟨k, hk⟩; omega
      · rintro ⟨ap, hOdd, rfl⟩
        have hVNe : ap.val ≠ 0 := fun hZ => hOdd ⟨0, by omega⟩
        refine ⟨fun hEq => hVNe (congrArg Fin.val (earChord_injective hFive hEq)), ap, ?_, rfl⟩
        by_cases hLt : ap.val < 2 * (half - 1)
        · exact Or.inr (Or.inl ⟨by omega, hLt, hOdd⟩)
        · have hNeEven : ap.val ≠ 2 * (half - 1) := fun hE => hOdd ⟨half - 1, by omega⟩
          exact Or.inr (Or.inr (by omega))
    rw [hDonePoolEq] at hDoneInter
    have hOddCard : oddEars.card = sides / 2 := by
      unfold oddEars
      rw [Finset.card_image_of_injective _ (earChord_injective hFive)]
      have hBi : (Finset.univ.filter (fun ap : Fin sides => ¬ Even ap.val)).card =
          (Finset.range half).card := by
        refine Finset.card_bij (fun ap _ => ap.val / 2) ?_ ?_ ?_
        · intro ap _; exact Finset.mem_range.mpr (by have := ap.isLt; omega)
        · intro apA hA apB hB hEq
          have hOA := (Finset.mem_filter.mp hA).2
          have hOB := (Finset.mem_filter.mp hB).2
          have hModA : apA.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one apA.val with hEv | hOd
            · exact absurd ⟨apA.val / 2, by omega⟩ hOA
            · exact hOd
          have hModB : apB.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one apB.val with hEv | hOd
            · exact absurd ⟨apB.val / 2, by omega⟩ hOB
            · exact hOd
          exact Fin.ext (by omega)
        · intro idx hIdx
          have hLt := Finset.mem_range.mp hIdx
          refine ⟨⟨2 * idx + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rintro ⟨k, hk⟩; dsimp at hk; omega⟩,
            by dsimp; omega⟩
      rw [hBi, Finset.card_range]; omega
    have hOddSub : oddEars ⊆ allEars sides (by omega) := by
      intro c hC; rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩; exact earChord_mem_allEars _ _ _
    have hOddNC : ∀ chordA ∈ oddEars, ∀ chordB ∈ oddEars, ¬ ChordsCross chordA chordB := by
      intro chordA hA chordB hB hCross
      rcases Finset.mem_image.mp hA with ⟨apA, hApA, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨apB, hApB, rfl⟩
      have hOA := (Finset.mem_filter.mp hApA).2
      have hOB := (Finset.mem_filter.mp hApB).2
      have hAdj := (chordsCross_earChord_iff hFive apA apB).mp hCross
      have hFlip : ∀ u v : Fin sides, v = cyclicSucc u → ¬ Even u.val → Even v.val := by
        intro u v hEq hOU
        have hV := congrArg Fin.val hEq
        simp only [cyclicSucc_val] at hV
        have hULt := u.isLt
        by_cases hWrap : u.val + 1 < sides
        · rw [Nat.mod_eq_of_lt hWrap] at hV
          rcases Nat.mod_two_eq_zero_or_one u.val with hEv | hOd
          · exact absurd ⟨u.val / 2, by omega⟩ hOU
          · exact ⟨(u.val + 1) / 2, by omega⟩
        · have hTop : u.val + 1 = sides := by omega
          rw [hTop, Nat.mod_self] at hV
          exact ⟨0, by omega⟩
      rcases hAdj with hR | hL
      · exact hOB (hFlip apA apB hR hOA)
      · exact hOA (hFlip apB apA hL hOB)
    -- Every ear in `oddEars` has degree `≤ 3 * bound` in `famDone`.
    have hDoneDegLe : ∀ ear ∈ oddEars, earDeg famDone ear ≤ 3 * bound := by
      intro ear hIn
      rcases Finset.mem_image.mp hIn with ⟨ap, hAp, rfl⟩
      have hOdd := (Finset.mem_filter.mp hAp).2
      have hApLt := ap.isLt
      by_cases hIsTop : ap.val = sides - 1
      · have hEq : ap = apTop := Fin.ext hIsTop
        rw [hEq]
        have hLe : earDeg famDone (earChord sides (by omega) apTop) ≤
            earDeg famSweep (earChord sides (by omega) apTop) +
            earDeg famSweep (earChord sides (by omega) apOrigin) :=
          earDeg_earCompress_dst_le hFive _ hAdjClose famSweep
        have hFrontEq : (⟨2 * (half - 1) + 1, by omega⟩ : Fin sides) = apTop := by
          apply Fin.ext; dsimp [apTop]; omega
        rw [hFrontEq] at hDegFront
        have hZ : earDeg famSweep (earChord sides (by omega) apOrigin) ≤ bound := hDegZ rfl
        omega
      · by_cases hIsUnit : ap.val = 1
        · have hEq : ap = apUnit := Fin.ext hIsUnit
          rw [hEq]
          have hLe : earDeg famDone earUnit ≤ bound + earDeg famSweep earUnit :=
            earDeg_earCompress_neighbor_src_le hFive _ hAdjClose hAdjCloseSpill
              (by intro h; have hV := congrArg Fin.val h; dsimp [apUnit, apTop] at hV; omega) famSweep
          simp only [↓reduceIte] at hDegU
          change earDeg famSweep earUnit ≤ 2 * bound at hDegU
          change earDeg famDone earUnit ≤ 3 * bound
          omega
        · have hApGe : 3 ≤ ap.val := by
            have hNeZ : ap.val ≠ 0 := fun h => hOdd ⟨0, by omega⟩
            have hNePair : ap.val ≠ 2 := fun h => hOdd ⟨1, by omega⟩
            omega
          have hApLtPenult : ap.val < sides - 2 := by
            have hNePen : ap.val ≠ sides - 2 := fun h => hOdd ⟨half - 1, by omega⟩
            omega
          have hNotAdjTop : ¬ cyclicAdj sides apTop ap := by
            rintro (hR | hL)
            · have hV := congrArg Fin.val hR
              simp only [cyclicSucc_val, apTop, show sides - 1 + 1 = sides by omega, Nat.mod_self] at hV
              omega
            · have hV := congrArg Fin.val hL
              simp only [cyclicSucc_val, apTop, Nat.mod_eq_of_lt (by omega : ap.val + 1 < sides)] at hV
              omega
          have hNotAdjOrigin : ¬ cyclicAdj sides apOrigin ap := by
            rintro (hR | hL)
            · have hV := congrArg Fin.val hR
              simp only [cyclicSucc_val, apOrigin, Nat.mod_eq_of_lt (by omega : 0 + 1 < sides)] at hV
              omega
            · have hV := congrArg Fin.val hL
              simp only [cyclicSucc_val, apOrigin, Nat.mod_eq_of_lt (by omega : ap.val + 1 < sides)] at hV
              omega
          rw [earDeg_earCompress_outside hFive _ hAdjClose hNotAdjTop hNotAdjOrigin famSweep]
          exact hDegOdds ap hApGe (by omega) hOdd
    -- Project `famDone` onto `2^{Fin oddEars.card}` and apply `intersecting_cube_range_cover`.
    obtain ⟨hCardLe, hDegCube⟩ := card_le_weightedSum_projToFinCube oddEars
      (pred := fun _ => True) (weight := cubeWeight sides oddEars.card)
      (fun sub hSub => by
        simpa [earProj] using card_triangulations_inter_eq_noncrossing hFive hOddSub hOddNC hSub)
      (fun _ _ => trivial) (fam := famDone)
    set excess := weightedSum (cubeWeight sides oddEars.card) (projToFinCube oddEars famDone) - famDone.card
    have hDegCubeBound : ∀ coord : Fin oddEars.card,
        weightedDeg (cubeWeight sides oddEars.card) (projToFinCube oddEars famDone) coord ≤
          3 * bound + excess := by
      intro coord
      have hC := hDegCube coord
      have hD := hDoneDegLe (oddEars.equivFin.symm coord).val (oddEars.equivFin.symm coord).property
      omega
    have hRC :
        weightedSum (cubeWeight sides oddEars.card) (projToFinCube oddEars famDone) +
          polyTriangCount (sides - 3) < polyTriangCount (sides - 1) + excess :=
      intersecting_cube_range_cover hSides hOddCard (excess := excess)
        (setIntersecting_projToFinCube oddEars hDoneInter) hDegCubeBound
    omega
  · -- Odd `sides = 2 * half + 1`.
    set half := sides / 2
    have hOddSides : sides = 2 * half + 1 := by
      rcases Nat.mod_two_eq_zero_or_one sides with hEv | hOd
      · exact absurd ⟨sides / 2, by omega⟩ hEven
      · omega
    -- Move `e_0 → e_1` on `sweepPool ... true 1` (so `e_0` is deleted and `e_1` is isolated).
    set apTop : Fin sides := ⟨sides - 1, by omega⟩
    have hAdjOriginTop : cyclicAdj sides apOrigin apTop := by
      right; apply Fin.ext
      simp [cyclicSucc_val, apOrigin, apTop, show sides - 1 + 1 = sides by omega]
    have hOpenPoolSub : sweepPool sides hFive true 1 ⊆ allEars sides (by omega) := by
      intro c hC; rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩; exact earChord_mem_allEars _ _ _
    have hUnitInOpen : earUnit ∈ sweepPool sides hFive true 1 := by
      refine Finset.mem_image.mpr ⟨apUnit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      right; left; refine ⟨by dsimp [apUnit]; omega, by dsimp [apUnit]; omega, ?_⟩
      rintro ⟨k, hk⟩; dsimp [apUnit] at hk; omega
    have hAvoidPair : ∀ ap : Fin sides, cyclicAdj sides apUnit ap → ap ≠ apOrigin →
        earChord sides (by omega) ap ∉ sweepPool sides hFive true 1 := by
      intro ap hAdjU hNeZ hIn
      rcases Finset.mem_image.mp hIn with ⟨origAp, hOrig, hEq⟩
      have hApEq : origAp = ap := earChord_injective hFive hEq
      subst origAp
      have hCond := (Finset.mem_filter.mp hOrig).2
      have hApVal : ap.val = 2 := by
        rcases hAdjU with hR | hL
        · rw [hR]; simp [cyclicSucc_val, apUnit, Nat.mod_eq_of_lt (by omega : 2 < sides)]
        · exfalso; apply hNeZ; apply Fin.ext
          have hV := congrArg Fin.val hL
          simp only [cyclicSucc_val, apUnit] at hV
          have hLt := ap.isLt
          by_cases hWrap : ap.val + 1 < sides
          · rw [Nat.mod_eq_of_lt hWrap] at hV; dsimp [apOrigin]; omega
          · have hTop : ap.val + 1 = sides := by omega
            rw [hTop, Nat.mod_self] at hV; omega
      rcases hCond with ⟨hZ, _⟩ | ⟨_, hL, _⟩ | hG <;> omega
    set famIso := earCompress hFive (sweepPool sides hFive true 1) apUnit apOrigin hAdjOrigin famOpen
    have hIsoCard : famIso.card = famStart.card := by rw [card_earCompress, hOpenCard]
    have hIsoInter := intersectsOn_earCompress hFive hOpenPoolSub hAdjOrigin hUnitInOpen hOpenInter
      (fun _ _ _ ap hAU hNZ hIn => absurd hIn (hAvoidPair ap hAU hNZ))
    have hIsoPoolEq :
        (sweepPool sides hFive true 1).erase earOrigin = sweepPool sides hFive false 1 := by
      ext c
      simp only [sweepPool, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hNe, ap, hCond, rfl⟩
        have hVNe : ap.val ≠ 0 := fun hV => hNe (by congr 1; exact Fin.ext hV)
        refine ⟨ap, ?_, rfl⟩
        rcases hCond with ⟨hZ, _⟩ | hSpan | hTail
        · omega
        · exact Or.inr (Or.inl hSpan)
        · exact Or.inr (Or.inr hTail)
      · rintro ⟨ap, hCond, rfl⟩
        rcases hCond with ⟨_, hF⟩ | hSpan | hTail
        · exact absurd hF (by decide)
        · refine ⟨fun hEq => by
              have hV := congrArg Fin.val (earChord_injective hFive hEq); dsimp [apOrigin] at hV; omega,
            ap, Or.inr (Or.inl hSpan), rfl⟩
        · refine ⟨fun hEq => by
              have hV := congrArg Fin.val (earChord_injective hFive hEq); dsimp [apOrigin] at hV; omega,
            ap, Or.inr (Or.inr hTail), rfl⟩
    rw [hIsoPoolEq] at hIsoInter
    have hIsoDegUnit : earDeg famIso earUnit ≤ 3 * bound := by
      have hLe : earDeg famIso earUnit ≤ earDeg famOpen earUnit + earDeg famOpen earOrigin :=
        earDeg_earCompress_dst_le hFive _ hAdjOrigin famOpen
      omega
    have hIsoDegTop : earDeg famIso (earChord sides (by omega) apTop) ≤ 2 * bound := by
      have hLe : earDeg famIso (earChord sides (by omega) apTop) ≤
          bound + earDeg famOpen (earChord sides (by omega) apTop) :=
        earDeg_earCompress_neighbor_src_le hFive _ hAdjOrigin hAdjOriginTop
          (by intro h; have hV := congrArg Fin.val h; dsimp [apTop, apUnit] at hV; omega) famOpen
      have hPrior := hOpenDegTail apTop (by dsimp [apTop]; omega)
      omega
    have hIsoDegInside : ∀ ap : Fin sides, 3 ≤ ap.val → ap.val + 1 < sides →
        earDeg famIso (earChord sides (by omega) ap) =
          earDeg famOpen (earChord sides (by omega) ap) := by
      intro ap hGe hLt
      have hNotAdjU : ¬ cyclicAdj sides apUnit ap := by
        rintro (hR | hL)
        · have hV := congrArg Fin.val hR
          simp only [cyclicSucc_val, apUnit, Nat.mod_eq_of_lt (by omega : 2 < sides)] at hV; omega
        · have hV := congrArg Fin.val hL
          simp only [cyclicSucc_val, apUnit, Nat.mod_eq_of_lt hLt] at hV; omega
      have hNotAdjZ : ¬ cyclicAdj sides apOrigin ap := by
        rintro (hR | hL)
        · have hV := congrArg Fin.val hR
          simp only [cyclicSucc_val, apOrigin, Nat.mod_eq_of_lt (by omega : 1 < sides)] at hV; omega
        · have hV := congrArg Fin.val hL
          simp only [cyclicSucc_val, apOrigin, Nat.mod_eq_of_lt hLt] at hV; omega
      exact earDeg_earCompress_outside hFive _ hAdjOrigin hNotAdjU hNotAdjZ famOpen
    obtain ⟨famSweep, hCardS, hInterS, _, hDegU, hDegOdds, hDegPenult, _, hDegTop⟩ :=
      sweep_odd_pairs hSides false bound rfl hIsoInter
        (fun h => absurd h (by decide))
        (by simpa using hIsoDegUnit)
        (by rw [hIsoDegInside apTriple (by dsimp [apTriple]; omega) (by dsimp [apTriple]; omega)]
            exact hOpenDegTriple)
        (fun ap hGe hLt => by rw [hIsoDegInside ap (by omega) hLt]; exact hOpenDegTail ap hGe)
        (by simpa using hIsoDegTop)
        (half - 1) (by omega) (by simp; omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hDegU hDegTop
    have hDegTop' : earDeg famSweep (earChord sides (by omega) apTop) ≤ 2 * bound :=
      hDegTop (by omega)
    set apPenult : Fin sides := ⟨sides - 2, by omega⟩
    have hPenultEq : (⟨2 * (half - 1) + 1, by omega⟩ : Fin sides) = apPenult := by
      apply Fin.ext; dsimp [apPenult]; omega
    rw [hPenultEq] at hDegPenult
    set earPenult := earChord sides (by omega) apPenult
    set earTop := earChord sides (by omega) apTop
    set baseNon : Finset (Chord sides) :=
      (Finset.univ.filter (fun ap : Fin sides =>
        1 ≤ ap.val ∧ ap.val < sides - 2 ∧ ¬ Even ap.val)).image (earChord sides (by omega))
    have hBaseNonCard : baseNon.card = sides / 2 - 1 := by
      unfold baseNon
      rw [Finset.card_image_of_injective _ (earChord_injective hFive)]
      have hBi : (Finset.univ.filter (fun ap : Fin sides =>
          1 ≤ ap.val ∧ ap.val < sides - 2 ∧ ¬ Even ap.val)).card = (Finset.range (half - 1)).card := by
        refine Finset.card_bij (fun ap _ => ap.val / 2) ?_ ?_ ?_
        · intro ap hM
          have hHi := (Finset.mem_filter.mp hM).2.2.1
          have hOdd := (Finset.mem_filter.mp hM).2.2.2
          have hNeEven : ap.val ≠ 2 * (half - 1) := fun hE => hOdd ⟨half - 1, by omega⟩
          exact Finset.mem_range.mpr (by omega)
        · intro apA hA apB hB hEq
          have hOA := (Finset.mem_filter.mp hA).2.2.2
          have hOB := (Finset.mem_filter.mp hB).2.2.2
          have hMA : apA.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one apA.val with hEv | hOd
            · exact absurd ⟨apA.val / 2, by omega⟩ hOA
            · exact hOd
          have hMB : apB.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one apB.val with hEv | hOd
            · exact absurd ⟨apB.val / 2, by omega⟩ hOB
            · exact hOd
          exact Fin.ext (by omega)
        · intro idx hIdx
          have hLt := Finset.mem_range.mp hIdx
          refine ⟨⟨2 * idx + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega,
              by rintro ⟨k, hk⟩; dsimp at hk; omega⟩, by dsimp; omega⟩
      rw [hBi, Finset.card_range]
    have hBaseNonSub : baseNon ⊆ allEars sides (by omega) := by
      intro c hC; rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩; exact earChord_mem_allEars _ _ _
    have hBaseNonNC : ∀ chordA ∈ baseNon, ∀ chordB ∈ baseNon, ¬ ChordsCross chordA chordB := by
      intro chordA hA chordB hB hCross
      rcases Finset.mem_image.mp hA with ⟨apA, hApA, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨apB, hApB, rfl⟩
      rcases (Finset.mem_filter.mp hApA).2 with ⟨hALo, hAHi, hOA⟩
      rcases (Finset.mem_filter.mp hApB).2 with ⟨hBLo, hBHi, hOB⟩
      have hAdj := (chordsCross_earChord_iff hFive apA apB).mp hCross
      rcases hAdj with hR | hL
      · have hV := congrArg Fin.val hR
        simp only [cyclicSucc_val, Nat.mod_eq_of_lt (by omega : apA.val + 1 < sides)] at hV
        rcases Nat.mod_two_eq_zero_or_one apA.val with hEv | hOd
        · exact hOA ⟨apA.val / 2, by omega⟩
        · exact hOB ⟨(apA.val + 1) / 2, by omega⟩
      · have hV := congrArg Fin.val hL
        simp only [cyclicSucc_val, Nat.mod_eq_of_lt (by omega : apB.val + 1 < sides)] at hV
        rcases Nat.mod_two_eq_zero_or_one apB.val with hEv | hOd
        · exact hOB ⟨apB.val / 2, by omega⟩
        · exact hOA ⟨(apB.val + 1) / 2, by omega⟩
    have hSweepPoolEq :
        sweepPool sides hFive false (half - 1) = insert earPenult (insert earTop baseNon) := by
      ext c
      simp only [sweepPool, baseNon, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ap, hCond, rfl⟩
        rcases hCond with ⟨_, hF⟩ | ⟨hLo, hHi, hOdd⟩ | hTail
        · exact absurd hF (by decide)
        · exact Or.inr (Or.inr ⟨ap, ⟨hLo, by omega, hOdd⟩, rfl⟩)
        · have hApLt := ap.isLt
          by_cases hP : ap.val = sides - 2
          · left; congr 1; exact Fin.ext hP
          · right; left; congr 1; apply Fin.ext; dsimp [apTop]; omega
      · rintro (rfl | rfl | ⟨ap, ⟨hLo, hHi, hOdd⟩, rfl⟩)
        · exact ⟨apPenult, Or.inr (Or.inr (by dsimp [apPenult]; omega)), rfl⟩
        · exact ⟨apTop, Or.inr (Or.inr (by dsimp [apTop]; omega)), rfl⟩
        · have hNeEven : ap.val ≠ 2 * (half - 1) := fun hE => hOdd ⟨half - 1, by omega⟩
          exact ⟨ap, Or.inr (Or.inl ⟨hLo, by omega, hOdd⟩), rfl⟩
    have hAdjPT : cyclicAdj sides apTop apPenult := by
      right; apply Fin.ext
      simp only [cyclicSucc_val, apTop, apPenult, Nat.mod_eq_of_lt (by omega : sides - 2 + 1 < sides)]
      omega
    have hCrossPT : ChordsCross earTop earPenult :=
      (chordsCross_earChord_iff hFive apTop apPenult).mpr hAdjPT
    have hEndDisjNC : ∀ endAp : Fin sides, (endAp = apPenult ∨ endAp = apTop) →
        earChord sides (by omega) endAp ∉ baseNon ∧
        ∀ ear ∈ baseNon, ¬ ChordsCross (earChord sides (by omega) endAp) ear := by
      intro endAp hEnd
      have hEndGe : sides - 2 ≤ endAp.val := by
        rcases hEnd with rfl | rfl <;> (dsimp [apPenult, apTop]; omega)
      refine ⟨fun hIn => ?_, fun ear hIn hCross => ?_⟩
      · rcases Finset.mem_image.mp hIn with ⟨ap, hAp, hEq⟩
        have hV := congrArg Fin.val (earChord_injective hFive hEq)
        have hHi := (Finset.mem_filter.mp hAp).2.2.1
        omega
      · rcases Finset.mem_image.mp hIn with ⟨ap, hAp, rfl⟩
        rcases (Finset.mem_filter.mp hAp).2 with ⟨hLo, hHi, hOdd⟩
        have hAdj := (chordsCross_earChord_iff hFive endAp ap).mp hCross
        have hLt : ap.val < endAp.val := by omega
        rw [show cyclicAdj sides endAp ap ↔ cyclicAdj sides ap endAp from
          ⟨cyclicAdj_symm, cyclicAdj_symm⟩, cyclicAdj_iff_val hLt] at hAdj
        rcases hAdj with hInc | ⟨hZ, _⟩
        · rcases hEnd with rfl | rfl
          · dsimp [apPenult] at hInc
            exact hOdd ⟨half - 1, by omega⟩
          · dsimp [apTop] at hInc; omega
        · omega
    -- Helper for direct range-cover split when either `earPenult` or `earTop` has degree `≥ thresh`.
    set thresh := (4 * bound + 2) / 3
    have hDirectSplit :
        ∀ (extAp otherAp : Fin sides),
          (extAp = apPenult ∧ otherAp = apTop) ∨ (extAp = apTop ∧ otherAp = apPenult) →
          thresh ≤ earDeg famSweep (earChord sides (by omega) extAp) →
          earDeg famSweep (earChord sides (by omega) extAp) ≤ 2 * bound →
          famStart.card + polyTriangCount (sides - 3) < polyTriangCount (sides - 1) := by
      intro extAp otherAp hPair hLoDeg hHiDeg
      set extEar := earChord sides (by omega) extAp
      set otherEar := earChord sides (by omega) otherAp
      have hCrossEO : ChordsCross extEar otherEar := by
        rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact chordsCross_symm hCrossPT
        · exact hCrossPT
      have hExtOr : extAp = apPenult ∨ extAp = apTop := by
        rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      set famH := famSweep.filter (extEar ∈ ·)
      set famA := famSweep.filter (extEar ∉ ·)
      have hCrossHA : CrossIntersectsOn baseNon famH famA := by
        intro triH hH triA hA
        obtain ⟨ear, hEarPool, hInH, hInA⟩ :=
          hInterS triH (Finset.mem_filter.mp hH).1 triA (Finset.mem_filter.mp hA).1
        rw [hSweepPoolEq] at hEarPool
        simp only [Finset.mem_insert] at hEarPool
        have hExtInH : extEar ∈ triH := (Finset.mem_filter.mp hH).2
        have hExtNotA : extEar ∉ triA := (Finset.mem_filter.mp hA).2
        have hOtherNotH : otherEar ∉ triH := fun hIn =>
          triH.property.2 extEar hExtInH otherEar hIn hCrossEO
        rcases hEarPool with rfl | rfl | hInBase
        · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hInA hExtNotA
          · exact absurd hInH hOtherNotH
        · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hInH hOtherNotH
          · exact absurd hInA hExtNotA
        · exact ⟨ear, hInBase, hInH, hInA⟩
      have hBoundH := (card_le_weightedSum_projToFinCube baseNon
        (pred := (extEar ∈ ·)) (weight := withEarWeight sides baseNon.card)
        (fun sub hSub => card_triangulations_withEar_inter_eq hFive hBaseNonSub hBaseNonNC
          (earChord_mem_allEars _ _ _) (hEndDisjNC extAp hExtOr).1 (hEndDisjNC extAp hExtOr).2 hSub)
        (fun _ hM => (Finset.mem_filter.mp hM).2) (fam := famH)).1
      have hBoundA := (card_le_weightedSum_projToFinCube baseNon
        (pred := (extEar ∉ ·)) (weight := avoidEarWeight sides baseNon.card)
        (fun sub hSub => card_triangulations_avoidEar_inter_eq hFive hBaseNonSub hBaseNonNC
          (earChord_mem_allEars _ _ _) (hEndDisjNC extAp hExtOr).1 (hEndDisjNC extAp hExtOr).2 hSub)
        (fun _ hM => (Finset.mem_filter.mp hM).2) (fam := famA)).1
      set excessH := weightedSum (withEarWeight sides baseNon.card) (projToFinCube baseNon famH) - famH.card
      have hLoH : thresh ≤ famH.card := hLoDeg
      have hHiH : famH.card ≤ 2 * bound := hHiDeg
      have hRC := cross_cube_range_cover hSides hBaseNonCard (avoidReal := famA.card)
        (excess := excessH) (crossIntersecting_projToFinCube baseNon hCrossHA)
        hBoundA (by change 4 * bound ≤ _; omega) (by change _ ≤ 3 * bound + excessH; omega)
      have hSumS := earDeg_add_avoid_eq_card famSweep extEar
      change famH.card + famA.card = famSweep.card at hSumS
      rw [hCardS, hIsoCard] at hSumS
      omega
    by_cases hPenHigh : thresh ≤ earDeg famSweep earPenult
    · have hLt := hDirectSplit apPenult apTop (Or.inl ⟨rfl, rfl⟩) hPenHigh hDegPenult
      omega
    · by_cases hTopHigh : thresh ≤ earDeg famSweep earTop
      · have hLt := hDirectSplit apTop apPenult (Or.inr ⟨rfl, rfl⟩) hTopHigh hDegTop'
        omega
      · -- Both `earPenult` and `earTop` have degree `< thresh`: do closing compression `e_{n-2} → e_{n-1}`!
        have hPoolSubS : sweepPool sides hFive false (half - 1) ⊆ allEars sides (by omega) := by
          intro c hC; rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩; exact earChord_mem_allEars _ _ _
        have hTopInS : earTop ∈ sweepPool sides hFive false (half - 1) := by
          rw [hSweepPoolEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hAvoidOrigin : ∀ ap : Fin sides, cyclicAdj sides apTop ap → ap ≠ apPenult →
            earChord sides (by omega) ap ∉ sweepPool sides hFive false (half - 1) := by
          intro ap hAdjT hNeP hIn
          rcases Finset.mem_image.mp hIn with ⟨origAp, hOrig, hEq⟩
          have hApEq : origAp = ap := earChord_injective hFive hEq
          subst origAp
          have hCond := (Finset.mem_filter.mp hOrig).2
          have hApZ : ap.val = 0 := by
            rcases hAdjT with hR | hL
            · rw [hR]; simp [cyclicSucc_val, apTop, show sides - 1 + 1 = sides by omega]
            · exfalso; apply hNeP; apply Fin.ext
              have hV := congrArg Fin.val hL
              simp only [cyclicSucc_val, apTop] at hV
              have hLt := ap.isLt
              by_cases hWrap : ap.val + 1 < sides
              · rw [Nat.mod_eq_of_lt hWrap] at hV; dsimp [apPenult]; omega
              · have hTop : ap.val + 1 = sides := by omega
                rw [hTop, Nat.mod_self] at hV; omega
          rcases hCond with ⟨_, hF⟩ | ⟨hLo, _, _⟩ | hG
          · exact absurd hF (by decide)
          · omega
          · omega
        set famDone := earCompress hFive (sweepPool sides hFive false (half - 1)) apTop apPenult hAdjPT famSweep
        have hDoneCard : famDone.card = famStart.card := by
          rw [card_earCompress, hCardS, hIsoCard]
        have hDoneInter := intersectsOn_earCompress hFive hPoolSubS hAdjPT hTopInS hInterS
          (fun _ _ _ ap hAT hNP hIn => absurd hIn (hAvoidOrigin ap hAT hNP))
        set doneEars := insert earTop baseNon
        have hDonePoolEq : (sweepPool sides hFive false (half - 1)).erase earPenult = doneEars := by
          rw [hSweepPoolEq]
          have hPenNotIn : earPenult ∉ insert earTop baseNon := by
            simp only [Finset.mem_insert]
            rintro (hEq | hInBase)
            · have hV := congrArg Fin.val (earChord_injective hFive hEq)
              dsimp [apPenult, apTop] at hV; omega
            · exact (hEndDisjNC apPenult (Or.inl rfl)).1 hInBase
          exact Finset.erase_insert hPenNotIn
        rw [hDonePoolEq] at hDoneInter
        have hDoneEarsCard : doneEars.card = sides / 2 := by
          unfold doneEars
          rw [Finset.card_insert_of_notMem (hEndDisjNC apTop (Or.inr rfl)).1, hBaseNonCard]
          omega
        have hDoneEarsSub : doneEars ⊆ allEars sides (by omega) :=
          Finset.insert_subset (earChord_mem_allEars _ _ _) hBaseNonSub
        have hDoneEarsNC : ∀ chordA ∈ doneEars, ∀ chordB ∈ doneEars, ¬ ChordsCross chordA chordB := by
          intro chordA hA chordB hB
          rcases Finset.mem_insert.mp hA with rfl | hAMem <;>
            rcases Finset.mem_insert.mp hB with rfl | hBMem
          · exact chordsCross_irrefl _
          · exact (hEndDisjNC apTop (Or.inr rfl)).2 chordB hBMem
          · exact fun h => (hEndDisjNC apTop (Or.inr rfl)).2 chordA hAMem (chordsCross_symm h)
          · exact hBaseNonNC chordA hAMem chordB hBMem
        -- Verify `2 * thresh ≤ 3 * bound`.
        have hBoundGeFive : 5 ≤ bound := by
          have hCatMono : ∀ a b : ℕ, a ≤ b → catalan a ≤ catalan b := by
            intro a b hLe
            induction hLe with
            | refl => exact le_rfl
            | @step m _ ih =>
                have hRec := catalan_recurrence m
                have hMul : (m + 2) * catalan m ≤ (m + 2) * catalan (m + 1) := by nlinarith
                exact ih.trans (Nat.le_of_mul_le_mul_left hMul (by omega))
          have hGe := hCatMono 3 (sides - 2 - 2) (by omega)
          rw [catalan_three] at hGe
          exact hGe
        have hDoneDegLe : ∀ ear ∈ doneEars, earDeg famDone ear ≤ 3 * bound := by
          intro ear hIn
          rcases Finset.mem_insert.mp hIn with rfl | hInBase
          · have hLe : earDeg famDone earTop ≤ earDeg famSweep earTop + earDeg famSweep earPenult :=
              earDeg_earCompress_dst_le hFive _ hAdjPT famSweep
            omega
          · rcases Finset.mem_image.mp hInBase with ⟨ap, hAp, rfl⟩
            rcases (Finset.mem_filter.mp hAp).2 with ⟨hLo, hHi, hOdd⟩
            have hNotAdjTop : ¬ cyclicAdj sides apTop ap := fun h =>
              (hEndDisjNC apTop (Or.inr rfl)).2 (earChord sides (by omega) ap) hInBase
                ((chordsCross_earChord_iff hFive apTop ap).mpr h)
            have hNotAdjPen : ¬ cyclicAdj sides apPenult ap := fun h =>
              (hEndDisjNC apPenult (Or.inl rfl)).2 (earChord sides (by omega) ap) hInBase
                ((chordsCross_earChord_iff hFive apPenult ap).mpr h)
            rw [earDeg_earCompress_outside hFive _ hAdjPT hNotAdjTop hNotAdjPen famSweep]
            by_cases hIsU : ap.val = 1
            · have hEq : ap = apUnit := Fin.ext hIsU
              rw [hEq]; exact hDegU
            · have hGeThree : 3 ≤ ap.val := by
                have hNePair : ap.val ≠ 2 := fun h => hOdd ⟨1, by omega⟩
                omega
              have hNeEven : ap.val ≠ 2 * (half - 1) := fun hE => hOdd ⟨half - 1, by omega⟩
              exact hDegOdds ap hGeThree (by omega) hOdd
        obtain ⟨hCardLe, hDegCube⟩ := card_le_weightedSum_projToFinCube doneEars
          (pred := fun _ => True) (weight := cubeWeight sides doneEars.card)
          (fun sub hSub => by
            simpa [earProj] using card_triangulations_inter_eq_noncrossing hFive hDoneEarsSub hDoneEarsNC hSub)
          (fun _ _ => trivial) (fam := famDone)
        set excess :=
          weightedSum (cubeWeight sides doneEars.card) (projToFinCube doneEars famDone) - famDone.card
        have hDegCubeBound : ∀ coord : Fin doneEars.card,
            weightedDeg (cubeWeight sides doneEars.card) (projToFinCube doneEars famDone) coord ≤
              3 * bound + excess := by
          intro coord
          have hC := hDegCube coord
          have hD := hDoneDegLe (doneEars.equivFin.symm coord).val
            (doneEars.equivFin.symm coord).property
          omega
        have hRC :
            weightedSum (cubeWeight sides doneEars.card) (projToFinCube doneEars famDone) +
              polyTriangCount (sides - 3) < polyTriangCount (sides - 1) + excess :=
          intersecting_cube_range_cover hSides hDoneEarsCard (excess := excess)
            (setIntersecting_projToFinCube doneEars hDoneInter) hDegCubeBound
        omega

end EarIntersectingTriangulations
