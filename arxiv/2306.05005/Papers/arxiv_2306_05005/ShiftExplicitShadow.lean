module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Yang, Ercai Chen, Xiaoyao Zhou,
   "Non-dense orbit sets carry full metric mean dimension", arXiv:2306.05005 (v2),
   https://arxiv.org/abs/2306.05005v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05005/README.md.
-/

public import Papers.arxiv_2306_05005.ShiftCounterexamplesSetup

/-!
# Explicit Coordinate-Level Shadowing and Scaled Shift Schedule

This module constructs the explicit list-based specification-shadowing map `explicitShadowList` on
two-sided full shifts, builds the growing schedule `buildShiftSchedule` used in the counterexamples,
verifies all Section 3.1 standing hypotheses (`(3.3)`–`(3.6)`, gap shadowing, maximal separated
sets, and `upperMetricMeanDim = 1`), and provides the coordinate-stability and Bowen-ball lower
bound lemmas used in `ShiftCounterexamples.lean`. Verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2306_05005.explicitShadowList`, `Papers.arxiv_2306_05005.shiftLevelList`:
  coordinate-wise list specification shadowing map for two-sided shifts.
- `Papers.arxiv_2306_05005.moranExplicitShadow_mem_scaled`: membership of `explicitShadowList`
  in `cylinderShadowSet G (twoSidedShift (ShiftAlph K)) shiftEps y w`.
- `Papers.arxiv_2306_05005.buildShiftSchedule`,
  `Papers.arxiv_2306_05005.scaledShift_standing_props`: explicit growing schedule and
  verification of all Section 3.1 standing inequalities.
- `Papers.arxiv_2306_05005.shift_qStar_mem_moranFractal`,
  `Papers.arxiv_2306_05005.shift_bowenBall_decay_violated`: diagonal limit point `q_star` in
  `moranFractal` violating exponential Bowen-ball decay under growing schedules.
-/

public section

namespace Papers.arxiv_2306_05005

open Dynamics MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

attribute [local instance] alphFinDiscreteMetricSpace

section ExplicitShadow

/-- Boolean predicate testing whether coordinate `i` lies in the `N`-padded window of
`(x, a, b)`. -/
@[expose] def explicitShadowPred {α : Type*} (N : ℕ) (i : ℤ) (p : (ℤ → α) × ℕ × ℕ) : Bool :=
  decide ((p.2.1 : ℤ) - (N : ℤ) ≤ i ∧ i ≤ (p.2.2 : ℤ) + (N : ℤ))

/-- Explicit coordinate-level shadowing sequence matching a list `L` of `(orbit, start, stop)`
segments with padding radius `N` and default symbol `fallback`. -/
@[expose] def explicitShadowList {α : Type*} (L : List ((ℤ → α) × ℕ × ℕ)) (N : ℕ)
    (fallback : α) (i : ℤ) : α :=
  match L.find? (explicitShadowPred N i) with
  | some p => p.1 (i - (p.2.1 : ℤ))
  | none => fallback

private lemma list_isChain_forall_tail {β : Type*} {R : β → β → Prop}
    (htrans : ∀ a b c : β, R a b → R b c → R a c) {q : β} {L : List β}
    (hchain : (q :: L).IsChain R) : ∀ r ∈ L, R q r := by
  induction L generalizing q with
  | nil => intro r hr; simp at hr
  | cons r' L' ih =>
    rw [List.isChain_cons_cons] at hchain
    intro r hr; rw [List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact hchain.1
    · exact htrans q r' r hchain.1 (ih hchain.2 r hr')

lemma explicitShadowList_eq_of_mem {α : Type*} {N : ℕ} {fallback : α}
    {L : List ((ℤ → α) × ℕ × ℕ)} (hle : ∀ p ∈ L, p.2.1 ≤ p.2.2)
    (hchain : L.IsChain fun p q ↦ p.2.2 + (2 * N + 1) ≤ q.2.1)
    {p : (ℤ → α) × ℕ × ℕ} (hp : p ∈ L) {i : ℤ}
    (hi1 : (p.2.1 : ℤ) - (N : ℤ) ≤ i) (hi2 : i ≤ (p.2.2 : ℤ) + (N : ℤ)) :
    explicitShadowList L N fallback i = p.1 (i - (p.2.1 : ℤ)) := by
  induction L with
  | nil => simp at hp
  | cons q L' ih =>
    have hq_all : ∀ r ∈ L', q.2.2 + (2 * N + 1) ≤ r.2.1 := by
      have hsub :
          ((q :: L').map Prod.snd).IsChain fun a b ↦ a.2 + (2 * N + 1) ≤ b.1 ∧ a.1 ≤ a.2 :=
        List.isChain_iff_getElem.mpr fun idx hidx ↦ by
          simp only [List.length_map] at hidx; simp only [List.getElem_map]
          exact ⟨List.isChain_iff_getElem.mp hchain idx hidx, hle _ (List.getElem_mem _)⟩
      have htrans : ∀ a b c : ℕ × ℕ, (a.2 + (2 * N + 1) ≤ b.1 ∧ a.1 ≤ a.2) →
          (b.2 + (2 * N + 1) ≤ c.1 ∧ b.1 ≤ b.2) → (a.2 + (2 * N + 1) ≤ c.1 ∧ a.1 ≤ a.2) :=
        fun _ _ _ h1 h2 ↦ ⟨by omega, h1.2⟩
      exact fun r hr ↦
        (list_isChain_forall_tail htrans hsub r.2 (List.mem_map.mpr ⟨r, hr, rfl⟩)).1
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · dsimp only [explicitShadowList]
      rw [List.find?_cons_of_pos (p := explicitShadowPred N i) (decide_eq_true ⟨hi1, hi2⟩)]
    · have hgap := hq_all p hp'
      have hfalse : explicitShadowPred N i q = false := decide_eq_false (by omega)
      dsimp only [explicitShadowList]
      rw [List.find?_cons_of_neg (p := explicitShadowPred N i) (by simp [hfalse])]
      exact ih (fun r hr ↦ hle r (by simp [hr])) hchain.of_cons hp'

lemma explicitShadowList_eq_fallback {α : Type*} {N : ℕ} {fallback : α}
    {L : List ((ℤ → α) × ℕ × ℕ)} {i : ℤ}
    (hout : ∀ p ∈ L, i < (p.2.1 : ℤ) - (N : ℤ) ∨ (p.2.2 : ℤ) + (N : ℤ) < i) :
    explicitShadowList L N fallback i = fallback := by
  induction L with
  | nil => simp [explicitShadowList]
  | cons q L' ih =>
    have hq := hout q (by simp)
    have hfalse : explicitShadowPred N i q = false := decide_eq_false (by omega)
    dsimp only [explicitShadowList]
    rw [List.find?_cons_of_neg (p := explicitShadowPred N i) (by simp [hfalse])]
    exact ih fun p hp ↦ hout p (by simp [hp])

/-- Shift a two-sided sequence `u : ℤ → α` forward by `n : ℕ` steps. -/
@[expose] def shiftByNat {α : Type*} (u : ℤ → α) (n : ℕ) : ℤ → α := fun i ↦ u (i + (n : ℤ))

/-- List of `(orbit, start, stop)` segments encoding the `G.chunks i` sub-chunks and `y`-markers
for a single block at level `i` starting at index `t₀`. -/
@[expose] def shiftBlockList {α : Type*} (G : MoranSchedule (ℤ → α)) (y : ℤ → α) (i t₀ : ℕ)
    (u : ℤ → α) : List ((ℤ → α) × ℕ × ℕ) :=
  ((List.range (G.chunks i - 1)).flatMap fun r ↦
    [(shiftByNat u (r * G.M), t₀ + G.chunkRelStart r, t₀ + G.chunkRelStart r + G.M - 1),
     (y, t₀ + G.markerRelPos r, t₀ + G.markerRelPos r)]) ++
  [(shiftByNat u ((G.chunks i - 1) * G.M),
    t₀ + G.chunkRelStart (G.chunks i - 1), t₀ + G.hatLen i - 1)]

/-- List of `(orbit, start, stop)` segments encoding all sub-chunks and `y`-markers of a level-`k`
word `w : G.Prefix k`. -/
@[expose] def shiftLevelList {α : Type*} (G : MoranSchedule (ℤ → α)) (y : ℤ → α) (k : ℕ)
    (w : G.Prefix k) : List ((ℤ → α) × ℕ × ℕ) :=
  (List.finRange k).flatMap fun i : Fin k ↦
    (List.finRange (G.N i.1)).flatMap fun j : Fin (G.N i.1) ↦
      shiftBlockList G y i.1 (G.blockStart i.1 j.1) (w i j).1

private lemma isChain_append_two {β : Type*} {R : β → β → Prop} {l₁ l₂ : List β}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hjoin : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, R a b) : (l₁ ++ l₂).IsChain R := by
  induction l₁ generalizing l₂ with
  | nil => simpa using h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons y ys =>
        simp only [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hjoin x (by simp) y (by simp), h₂⟩
    | cons x' xs' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2 h₂ fun a ha b hb ↦ hjoin a (by simpa using ha) b hb⟩

private lemma isChain_flatMap_of {ι β : Type*} {R : β → β → Prop}
    (F : ι → List β) (hF : ∀ i, (F i).IsChain R) (hF_ne : ∀ i, F i ≠ [])
    (l : List ι) (hl : l.IsChain fun i j ↦ ∀ a ∈ (F i).getLast?, ∀ b ∈ (F j).head?, R a b) :
    (l.flatMap F).IsChain R := by
  induction l with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons]
    cases is with
    | nil => simp [hF i]
    | cons j js =>
      rw [List.isChain_cons_cons] at hl
      refine isChain_append_two (hF i) (ih hl.2) fun a ha b hb ↦ ?_
      rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (hF_ne j)] at hb
      exact hl.1 a ha b hb

private lemma mem_shiftBlockList_bounds {α : Type*} {G : MoranSchedule (ℤ → α)} {y : ℤ → α}
    {i t₀ : ℕ} {u : ℤ → α} (hM : 1 ≤ G.M) (hn : G.M < G.n i) {p : (ℤ → α) × ℕ × ℕ}
    (hp : p ∈ shiftBlockList G y i t₀ u) :
    t₀ ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ t₀ + G.hatLen i - 1 := by
  rw [shiftBlockList, List.mem_append, List.mem_flatMap, List.mem_singleton] at hp
  rcases hp with ⟨r, hr, hpr⟩ | rfl
  · rw [List.mem_range] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl <;> dsimp only
    · have hlen : G.chunkLen i r = G.M := by rw [MoranSchedule.chunkLen_def, ite_eq_left (by omega)]
      have hlt := G.chunk_end_lt_hatLen hM hn (by omega : r < G.chunks i) (s := G.M - 1) (by omega)
      refine ⟨by omega, by omega, by omega⟩
    · have hlt := G.marker_lt_hatLen hM hn hr; refine ⟨by omega, le_rfl, by omega⟩
  · dsimp only
    have hcm := G.chunks_sub_one_mul_lt hM hn
    rw [MoranSchedule.chunkRelStart_def, MoranSchedule.hatLen_def]
    have h2 : (G.chunks i - 1) * (G.M + 2 * G.m + 1) =
        (G.chunks i - 1) * G.M + (G.chunks i - 1) * (2 * G.m + 1) := by ring
    exact ⟨by omega, by omega, le_rfl⟩

private lemma isChain_shiftBlockList {α : Type*} {G : MoranSchedule (ℤ → α)} {y : ℤ → α}
    {i t₀ : ℕ} {u : ℤ → α} (hM : 1 ≤ G.M) :
    (shiftBlockList G y i t₀ u).IsChain fun p q ↦ p.2.2 + G.m ≤ q.2.1 := by
  let seg : ℕ → List ((ℤ → α) × ℕ × ℕ) := fun r ↦
    [(shiftByNat u (r * G.M), t₀ + G.chunkRelStart r, t₀ + G.chunkRelStart r + G.M - 1),
     (y, t₀ + G.markerRelPos r, t₀ + G.markerRelPos r)]
  have hseg : ∀ r, (seg r).IsChain fun p q ↦ p.2.2 + G.m ≤ q.2.1 := fun r ↦ by
    simp only [seg, List.isChain_cons_cons, List.isChain_singleton, and_true,
      MoranSchedule.chunkRelStart_def, MoranSchedule.markerRelPos_def]; omega
  have hpref : ((List.range (G.chunks i - 1)).flatMap seg).IsChain
      fun p q ↦ p.2.2 + G.m ≤ q.2.1 := by
    refine isChain_flatMap_of seg hseg (fun _ ↦ by simp [seg]) _
      (List.isChain_iff_getElem.mpr fun idx hidx a ha b hb ↦ by
        simp only [List.getElem_range] at ha hb
        simp only [seg, List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq, List.head?_cons] at ha hb; subst ha hb
        simp only [MoranSchedule.markerRelPos_def, MoranSchedule.chunkRelStart_def]
        have hmul : (idx + 1) * (G.M + 2 * G.m + 1) =
            idx * (G.M + 2 * G.m + 1) + G.M + 2 * G.m + 1 := by ring
        omega)
  refine isChain_append_two hpref (List.isChain_singleton _) fun a ha b hb ↦ ?_
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
  obtain ⟨r, hr, har⟩ := List.mem_flatMap.mp (List.mem_of_getLast? ha)
  rw [List.mem_range] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at har
  have hmul : r * (G.M + 2 * G.m + 1) + (G.M + 2 * G.m + 1) ≤
      (G.chunks i - 1) * (G.M + 2 * G.m + 1) := by
    rw [← add_one_mul]; exact Nat.mul_le_mul_right _ hr
  rcases har with rfl | rfl <;>
    simp only [MoranSchedule.chunkRelStart_def, MoranSchedule.markerRelPos_def] at * <;> omega

private lemma shiftLevelList_bounds {α : Type*} {G : MoranSchedule (ℤ → α)} {y : ℤ → α}
    {k : ℕ} {w : G.Prefix k} (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) :
    ∀ p ∈ shiftLevelList G y k w, p.2.1 ≤ p.2.2 := by
  intro p hp
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
  exact (mem_shiftBlockList_bounds hM (hn i.1) hj).2.1

private lemma isChain_shiftLevelList {α : Type*} {G : MoranSchedule (ℤ → α)} {y : ℤ → α}
    {k : ℕ} {w : G.Prefix k} (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i) :
    (shiftLevelList G y k w).IsChain fun p q ↦ p.2.2 + G.m ≤ q.2.1 := by
  let rowList : Fin k → List ((ℤ → α) × ℕ × ℕ) := fun i ↦
    (List.finRange (G.N i.1)).flatMap fun j : Fin (G.N i.1) ↦
      shiftBlockList G y i.1 (G.blockStart i.1 j.1) (w i j).1
  have hne : ∀ i t₀ u, shiftBlockList G y i t₀ u ≠ [] := fun _ _ _ ↦ by simp [shiftBlockList]
  have hrow_ne : ∀ i : Fin k, rowList i ≠ [] := fun i hnil ↦ by
    have hfin_ne : List.finRange (G.N i.1) ≠ [] := fun hnil' ↦ by
      have hlen := congrArg List.length hnil'
      simp only [List.length_finRange, List.length_nil] at hlen; have := hN i.1; omega
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hfin_ne
    exact hne _ _ _ ((List.flatMap_eq_nil_iff.mp hnil) j hj)
  have hrow_chain : ∀ i : Fin k, (rowList i).IsChain fun p q ↦ p.2.2 + G.m ≤ q.2.1 := fun i ↦ by
    refine isChain_flatMap_of
      (fun j : Fin (G.N i.1) ↦ shiftBlockList G y i.1 (G.blockStart i.1 j.1) (w i j).1)
      (fun _ ↦ isChain_shiftBlockList hM) (fun _ ↦ hne _ _ _) (List.finRange (G.N i.1)) ?_
    refine List.isChain_iff_getElem.mpr fun idx hidx a ha b hb ↦ ?_
    have h1 := mem_shiftBlockList_bounds hM (hn i.1) (List.mem_of_getLast? ha)
    have h2 := mem_shiftBlockList_bounds hM (hn i.1) (List.mem_of_head? hb)
    have hhat := G.two_le_hatLen hM (hn i.1)
    have hgap := G.blockStart_add_hatLen_le_blockStart_succ i.1 (List.finRange (G.N i.1))[idx].1
    have hsucc : G.blockStart i.1 ((List.finRange (G.N i.1))[idx].1 + 1) =
        G.blockStart i.1 (List.finRange (G.N i.1))[idx + 1].1 := by simp
    rw [hsucc] at hgap; omega
  refine isChain_flatMap_of rowList hrow_chain hrow_ne (List.finRange k) ?_
  refine List.isChain_iff_getElem.mpr fun idx hidx a ha b hb ↦ ?_
  obtain ⟨j₁, _, hj₁⟩ := List.mem_flatMap.mp (List.mem_of_getLast? ha)
  obtain ⟨j₂, _, hj₂⟩ := List.mem_flatMap.mp (List.mem_of_head? hb)
  simp only [List.getElem_finRange, Fin.cast_mk] at hj₁ hj₂
  have h1 := mem_shiftBlockList_bounds hM (hn idx) hj₁
  have h2 := mem_shiftBlockList_bounds hM (hn (idx + 1)) hj₂
  have hhat := G.two_le_hatLen hM (hn idx)
  have hlt_lvl := G.blockStart_add_hatLen_le_levelTime_succ (by simpa using j₁.2 : j₁.1 < G.N idx)
  have hb_ge : G.levelTime (idx + 1) ≤ G.blockStart (idx + 1) j₂.1 := by
    rw [MoranSchedule.blockStart_def]; exact Nat.le_add_right _ _
  omega

lemma explicitShadowList_moran_eq_fallback_neg {α : Type*} (G : MoranSchedule (ℤ → α))
    (y : ℤ → α) (fallback : α) {k : ℕ} (w : G.Prefix k) {i : ℤ} (hi : i < -(8 : ℤ)) :
    explicitShadowList (shiftLevelList G y k w) 8 fallback i = fallback :=
  explicitShadowList_eq_fallback fun _ _ ↦ Or.inl (by omega)

lemma explicitShadowList_moran_agree_lt {α : Type*} (G : MoranSchedule (ℤ → α))
    (y : ℤ → α) (fallback : α) (hm_eq : G.m = 17) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hN : ∀ i, 1 ≤ G.N i) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (w : G.Prefix k₂)
    {i : ℤ} (hi : i < (G.levelTime k₁ : ℤ) - 8) :
    explicitShadowList (shiftLevelList G y k₂ w) 8 fallback i =
      explicitShadowList (shiftLevelList G y k₁ (G.restrictPrefix hk w)) 8 fallback i := by
  let L₁ := shiftLevelList G y k₁ (G.restrictPrefix hk w)
  let L₂ := shiftLevelList G y k₂ w
  have hle₁ := shiftLevelList_bounds (G := G) (y := y) (w := G.restrictPrefix hk w) hM hn
  have hle₂ := shiftLevelList_bounds (G := G) (y := y) (w := w) hM hn
  have hch₁ : L₁.IsChain fun p q ↦ p.2.2 + (2 * 8 + 1) ≤ q.2.1 := by
    simpa [hm_eq, L₁] using isChain_shiftLevelList (G := G) (y := y)
      (w := G.restrictPrefix hk w) hM hn hN
  have hch₂ : L₂.IsChain fun p q ↦ p.2.2 + (2 * 8 + 1) ≤ q.2.1 := by
    simpa [hm_eq, L₂] using isChain_shiftLevelList (G := G) (y := y) (w := w) hM hn hN
  by_cases hex : ∃ p ∈ L₁, (p.2.1 : ℤ) - 8 ≤ i ∧ i ≤ (p.2.2 : ℤ) + 8
  · obtain ⟨p, hp₁, hi1, hi2⟩ := hex
    have hp₂ : p ∈ L₂ := by
      obtain ⟨idx, _, hrow⟩ := List.mem_flatMap.mp hp₁
      refine List.mem_flatMap.mpr ⟨⟨idx.1, lt_of_lt_of_le idx.2 hk⟩, List.mem_finRange _, ?_⟩
      simpa [MoranSchedule.restrictPrefix_apply] using hrow
    exact (explicitShadowList_eq_of_mem hle₂ hch₂ hp₂ hi1 hi2).trans
      (explicitShadowList_eq_of_mem hle₁ hch₁ hp₁ hi1 hi2).symm
  · push Not at hex
    have hnone₁ : explicitShadowList L₁ 8 fallback i = fallback :=
      explicitShadowList_eq_fallback fun p hp ↦ by have := hex p hp; omega
    have hnone₂ : explicitShadowList L₂ 8 fallback i = fallback := by
      refine explicitShadowList_eq_fallback fun p hp ↦ ?_
      obtain ⟨idx, _, hrow⟩ := List.mem_flatMap.mp hp
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hrow
      by_cases hidx : idx.1 < k₁
      · have hp₁ : p ∈ L₁ := List.mem_flatMap.mpr
          ⟨⟨idx.1, hidx⟩, List.mem_finRange _, List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by
            simpa [MoranSchedule.restrictPrefix_apply] using hj⟩⟩
        have := hex p hp₁; omega
      · have hge : k₁ ≤ idx.1 := by omega
        have hb := mem_shiftBlockList_bounds hM (hn idx.1) hj
        have hblk : G.levelTime k₁ ≤ G.blockStart idx.1 j.1 := by
          have hl := G.levelTime_mono hge; rw [MoranSchedule.blockStart_def]; omega
        omega
    exact hnone₂.trans hnone₁.symm

end ExplicitShadow

section ScaledShiftSystem

/-- Metric space structure on `ℤ → ShiftAlph K` obtained by scaling the weighted shift metric
by `shiftLam`. -/
@[expose, instance_reducible]
noncomputable def scaledShiftMetricSpace (K : Type*) [MetricSpace K] [CompactSpace K] :
    MetricSpace (ℤ → ShiftAlph K) :=
  let _ : MetricSpace (ℤ → ShiftAlph K) := shiftWeightedMetricSpace (ShiftAlph K)
  scaledMetricSpace (ℤ → ShiftAlph K) shiftLam shiftLam_pos

private lemma moranExplicitShadow_mem_weighted {K : Type*} [MetricSpace K] [CompactSpace K]
    (G : MoranSchedule (ℤ → ShiftAlph K)) (y : ℤ → ShiftAlph K) (fallback : ShiftAlph K)
    (hm_eq : G.m = 17) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i)
    {k : ℕ} (w : G.Prefix k) :
    explicitShadowList (shiftLevelList G y k w) 8 fallback ∈
      @cylinderShadowSet (ℤ → ShiftAlph K)
        (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace
        G (twoSidedShift (ShiftAlph K)) (1 / 20) y k w := by
  let _ : MetricSpace (ℤ → ShiftAlph K) := shiftWeightedMetricSpace (ShiftAlph K)
  rw [@mem_cylinderShadowSet_iff (ℤ → ShiftAlph K)
    (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace]
  intro i j
  have hchain : (shiftLevelList G y k w).IsChain fun p q ↦ p.2.2 + (2 * 8 + 1) ≤ q.2.1 := by
    simpa [hm_eq] using isChain_shiftLevelList (G := G) (y := y) (w := w) hM hn hN
  have hle := shiftLevelList_bounds (G := G) (y := y) (w := w) hM hn
  have hmem_lvl : ∀ p ∈ shiftBlockList G y i.1 (G.blockStart i.1 j.1) (w i j).1,
      p ∈ shiftLevelList G y k w := fun p hp ↦
    List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_flatMap.mpr ⟨j, List.mem_finRange _, hp⟩⟩
  have hdist_of : ∀ p ∈ shiftLevelList G y k w, ∀ t : ℕ, p.2.1 ≤ t → t ≤ p.2.2 →
      dist ((twoSidedShift (ShiftAlph K))^[t]
        (explicitShadowList (shiftLevelList G y k w) 8 fallback))
        ((twoSidedShift (ShiftAlph K))^[t - p.2.1] p.1) < 1 / 20 := fun p hp t ht1 ht2 ↦ by
    change shiftWeightedDist _ _ < 1 / 20
    refine lt_of_le_of_lt (shiftWeightedDist_le_of_eq_on_Icc (N := 8) fun n hn8 ↦ ?_) ?_
    · rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply,
        explicitShadowList_eq_of_mem (fallback := fallback) hle hchain hp
          (i := n + (t : ℤ)) (by omega) (by omega),
        Int.ofNat_sub ht1, add_sub_assoc]
    · have hmul : Metric.diam (Set.univ : Set (ShiftAlph K)) * (2 / (2 : ℝ) ^ 8) ≤
          1 * (2 / (2 : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_right alph_diam_le_one (by positivity)
      linarith
  rw [@mem_blockShadowSet_iff (ℤ → ShiftAlph K)
    (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace]
  refine ⟨fun r hr s hs ↦ ?_, fun r hr ↦ ?_⟩
  · have hp_mem : (shiftByNat (w i j).1 (r * G.M),
        G.blockStart i.1 j.1 + G.chunkRelStart r,
        G.blockStart i.1 j.1 + G.chunkRelStart r + G.chunkLen i.1 r - 1) ∈
        shiftBlockList G y i.1 (G.blockStart i.1 j.1) (w i j).1 := by
      rw [shiftBlockList, List.mem_append, List.mem_flatMap, List.mem_singleton]
      by_cases hlt : r + 1 < G.chunks i.1
      · left; refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
        rw [MoranSchedule.chunkLen_def, ite_eq_left hlt]; simp
      · right; have hr_eq : r = G.chunks i.1 - 1 := by omega
        subst hr_eq; have h2c := G.two_le_chunks hM (hn i.1)
        rw [MoranSchedule.chunkLen_def, ite_eq_right (by omega),
          MoranSchedule.chunkRelStart_def, MoranSchedule.hatLen_def]
        have hcm := G.chunks_sub_one_mul_lt hM (hn i.1)
        have h2 : (G.chunks i.1 - 1) * (G.M + (2 * G.m + 1)) =
            (G.chunks i.1 - 1) * G.M + (G.chunks i.1 - 1) * (2 * G.m + 1) := by ring
        simp only [Nat.add_assoc]; congr 2; omega
    have hle_end : G.blockStart i.1 j.1 + G.chunkRelStart r + s ≤
        (shiftByNat (w i j).1 (r * G.M),
          G.blockStart i.1 j.1 + G.chunkRelStart r,
          G.blockStart i.1 j.1 + G.chunkRelStart r + G.chunkLen i.1 r - 1).2.2 := by
      dsimp only; omega
    have hd := hdist_of _ (hmem_lvl _ hp_mem) (G.blockStart i.1 j.1 + G.chunkRelStart r + s)
      (Nat.le_add_right _ _) hle_end
    have hsub : G.blockStart i.1 j.1 + G.chunkRelStart r + s -
        (G.blockStart i.1 j.1 + G.chunkRelStart r) = s := by omega
    have hshift : ((twoSidedShift (ShiftAlph K))^[s] (shiftByNat (w i j).1 (r * G.M))) =
        (twoSidedShift (ShiftAlph K))^[r * G.M + s] (w i j).1 := by
      funext m; rw [Prod.ext_iff]; constructor
      · funext idx
        rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
        dsimp only [shiftByNat]
        rw [show m + (s : ℤ) + ((r * G.M : ℕ) : ℤ) = m + ((r * G.M + s : ℕ) : ℤ) by
          push_cast; ring]
      · rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
        dsimp only [shiftByNat]
        rw [show m + (s : ℤ) + ((r * G.M : ℕ) : ℤ) = m + ((r * G.M + s : ℕ) : ℤ) by
          push_cast; ring]
    rw [hsub, hshift] at hd
    rwa [← Function.iterate_add_apply,
      show G.chunkRelStart r + s + G.blockStart i.1 j.1 =
        G.blockStart i.1 j.1 + G.chunkRelStart r + s by ring]
  · have hp_mem : (y, G.blockStart i.1 j.1 + G.markerRelPos r,
        G.blockStart i.1 j.1 + G.markerRelPos r) ∈
        shiftBlockList G y i.1 (G.blockStart i.1 j.1) (w i j).1 := by
      rw [shiftBlockList, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨r, List.mem_range.mpr hr, by simp⟩
    have hd := hdist_of _ (hmem_lvl _ hp_mem) (G.blockStart i.1 j.1 +
      G.markerRelPos r) le_rfl le_rfl
    rw [Nat.sub_self, Function.iterate_zero_apply] at hd
    rwa [← Function.iterate_add_apply,
      show G.markerRelPos r + G.blockStart i.1 j.1 =
        G.blockStart i.1 j.1 + G.markerRelPos r by ring]

lemma moranExplicitShadow_mem_scaled {K : Type*} [MetricSpace K] [CompactSpace K]
    (G : MoranSchedule (ℤ → ShiftAlph K)) (y : ℤ → ShiftAlph K) (fallback : ShiftAlph K)
    (hm_eq : G.m = 17) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i)
    {k : ℕ} (w : G.Prefix k) :
    explicitShadowList (shiftLevelList G y k w) 8 fallback ∈
      @cylinderShadowSet (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toPseudoMetricSpace
        G (twoSidedShift (ShiftAlph K)) shiftEps y k w := by
  have hbase := moranExplicitShadow_mem_weighted G y fallback hm_eq hM hn hN w
  rw [@mem_cylinderShadowSet_iff (ℤ → ShiftAlph K)
    (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace] at hbase
  rw [@mem_cylinderShadowSet_iff (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toPseudoMetricSpace]
  intro i j
  obtain ⟨hc, hm⟩ := (@mem_blockShadowSet_iff (ℤ → ShiftAlph K)
    (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace _ _ _ _ _ _).mp (hbase i j)
  rw [@mem_blockShadowSet_iff (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toPseudoMetricSpace]
  refine ⟨fun r hr s hs ↦ ?_, fun r hr ↦ ?_⟩
  · rw [@scaledMetricSpace_dist (ℤ → ShiftAlph K) (shiftWeightedMetricSpace (ShiftAlph K))
      shiftLam shiftLam_pos, shiftEps_def]
    exact (mul_lt_mul_iff_right₀ (NNReal.coe_pos.mpr shiftLam_pos)).mpr (hc r hr s hs)
  · rw [@scaledMetricSpace_dist (ℤ → ShiftAlph K) (shiftWeightedMetricSpace (ShiftAlph K))
      shiftLam shiftLam_pos, shiftEps_def]
    exact (mul_lt_mul_iff_right₀ (NNReal.coe_pos.mpr shiftLam_pos)).mpr (hm r hr)

/-- Growing `MoranSchedule` on `ℤ → ShiftAlph K` with `M = 5000`, `m = 17`,
`n i = (10000 + i) * 5000 + 1`, and `N i = i + 1`. -/
@[expose] noncomputable def buildShiftSchedule {K : Type*} [MetricSpace K] [CompactSpace K]
    (k₀ : K) : MoranSchedule (ℤ → ShiftAlph K) :=
  let _ : MetricSpace (ℤ → ShiftAlph K) := shiftWeightedMetricSpace (ShiftAlph K)
  ⟨5000, 17, fun i ↦ (10000 + i) * 5000 + 1, fun i ↦ i + 1,
    fun i ↦ (exists_maximal_isMetricSeparated_alph k₀ ((10000 + i) * 5000 + 1)).choose⟩

private lemma shiftSchedule_hatLen {K : Type*} [MetricSpace K] [CompactSpace K] (k₀ : K) (i : ℕ) :
    (buildShiftSchedule k₀).hatLen i + 17 =
      ((10000 + i) * 5000 + 1) + (((10000 + i) * 5000 + 1 - 1) / 5000) * 35 + 17 := by
  dsimp only [buildShiftSchedule]; rw [MoranSchedule.hatLen_def, MoranSchedule.chunks_def]; simp

private lemma shiftSchedule_levelTime {K : Type*} [MetricSpace K] [CompactSpace K] (k₀ : K)
    (m : ℕ) :
    (buildShiftSchedule k₀).levelTime m =
      ∑ i ∈ Finset.range m, (i + 1) * ((buildShiftSchedule k₀).hatLen i + 17) := by
  induction m with
  | zero => simp
  | succ m ih => rw [MoranSchedule.levelTime_succ, Finset.sum_range_succ, ih]; rfl

private lemma shiftSchedule_levelTime_ge {K : Type*} [MetricSpace K] [CompactSpace K] (k₀ : K)
    (k : ℕ) : 50000000 * k ≤ (buildShiftSchedule k₀).levelTime k := by
  rw [shiftSchedule_levelTime]
  calc 50000000 * k
      = ∑ _ ∈ Finset.range k, 50000000 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    _ ≤ ∑ i ∈ Finset.range k, (i + 1) * ((buildShiftSchedule k₀).hatLen i + 17) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [shiftSchedule_hatLen, Nat.add_sub_cancel, Nat.mul_div_left _ (by norm_num)]; nlinarith

private lemma shiftSchedule_slack_ineq {K : Type*} [MetricSpace K] [CompactSpace K] (k₀ : K)
    (k : ℕ) (hk : 1 ≤ k) :
    let G := buildShiftSchedule k₀
    (∑ i ∈ Finset.range k, G.N i * (G.n i + 6)) * 2483 < (G.levelTime k - 17) * 2466 := by
  intro G
  have hlt := schedule_slack_ineq k hk
  have hlvl : G.levelTime k = ∑ i ∈ Finset.range k, (i + 1) * (((10000 + i) * 5000 + 1) +
      (((10000 + i) * 5000 + 1 - 1) / 5000) * 35 + 17) := by
    rw [show G = buildShiftSchedule k₀ from rfl, shiftSchedule_levelTime]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [shiftSchedule_hatLen]
  dsimp only at hlt
  change (∑ i ∈ Finset.range k, G.N i * (G.n i + 6)) * 2483 + 2466 * 17 <
    (∑ i ∈ Finset.range k, (i + 1) * (((10000 + i) * 5000 + 1) +
      (((10000 + i) * 5000 + 1 - 1) / 5000) * 35 + 17)) * 2466 at hlt
  rw [← hlvl, Nat.mul_comm 2466 17] at hlt; rw [Nat.sub_mul]
  exact Nat.lt_sub_of_add_lt hlt

private lemma isClosed_bowenClosedBall_scaled {K : Type*} [MetricSpace K] [CompactSpace K]
    (q_star : ℤ → ShiftAlph K) (n : ℕ) :
    @IsClosed (ℤ → ShiftAlph K)
      (scaledShiftMetricSpace K).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      {x : ℤ → ShiftAlph K | ∀ τ < n,
        @dist (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toDist
          ((twoSidedShift (ShiftAlph K))^[τ] x)
          ((twoSidedShift (ShiftAlph K))^[τ] q_star) ≤ (shiftLam : ℝ) * (1 / 40)} := by
  let _ : MetricSpace (ℤ → ShiftAlph K) := scaledShiftMetricSpace K
  have heq : {x : ℤ → ShiftAlph K | ∀ τ < n, dist ((twoSidedShift (ShiftAlph K))^[τ] x)
      ((twoSidedShift (ShiftAlph K))^[τ] q_star) ≤ (shiftLam : ℝ) * (1 / 40)} =
      ⋂ τ ∈ Finset.range n, {x | dist ((twoSidedShift (ShiftAlph K))^[τ] x)
        ((twoSidedShift (ShiftAlph K))^[τ] q_star) ≤ (shiftLam : ℝ) * (1 / 40)} := by
    ext x; simp
  rw [heq]
  exact isClosed_biInter fun τ _ ↦
    isClosed_le (((twoSidedShift (ShiftAlph K)).continuous.iterate τ).dist continuous_const)
      continuous_const

private lemma scaledShift_hasGapShadowing {K : Type*} [MetricSpace K] [CompactSpace K] (k₀ : K) :
    @HasGapShadowing (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toPseudoMetricSpace
      (twoSidedShift (ShiftAlph K)) shiftEps (fun _ ↦ 17) := by
  let _ : MetricSpace (ℤ → ShiftAlph K) := shiftWeightedMetricSpace (ShiftAlph K)
  have hbase : HasGapShadowing (twoSidedShift (ShiftAlph K)) (1 / 20) (fun _ ↦ 17) := by
    intro k hk x a b hab hgap_i
    let L : List ((ℤ → ShiftAlph K) × ℕ × ℕ) := (List.finRange k).map fun j ↦ (x j, a j, b j)
    refine ⟨explicitShadowList L 8 (shiftAlphZero k₀), fun j t ht1 ht2 ↦ ?_⟩
    have hj_mem : (x j, a j, b j) ∈ L := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hL_le : ∀ p ∈ L, p.2.1 ≤ p.2.2 := fun p hp ↦ by
      obtain ⟨j', _, rfl⟩ := List.mem_map.mp hp; exact hab j'
    have hL_chain : L.IsChain fun p q ↦ p.2.2 + (2 * 8 + 1) ≤ q.2.1 :=
      List.isChain_iff_getElem.mpr fun idx hidx ↦ by
        simp only [L, List.length_map, List.length_finRange] at hidx
        simp only [L, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        exact (hgap_i idx hidx).2
    change shiftWeightedDist _ _ < 1 / 20
    refine lt_of_le_of_lt (shiftWeightedDist_le_of_eq_on_Icc (N := 8) fun n hn8 ↦ ?_) ?_
    · rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
      have hagree := explicitShadowList_eq_of_mem (fallback :=
        shiftAlphZero k₀) hL_le hL_chain hj_mem
        (i := n + (t : ℤ)) (by dsimp only; omega) (by dsimp only; omega)
      rw [hagree]; exact congrArg (x j) (by dsimp only; omega)
    · have hmul : Metric.diam (Set.univ : Set (ShiftAlph K)) * (2 / (2 : ℝ) ^ 8) ≤
          1 * (2 / (2 : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_right alph_diam_le_one (by positivity)
      linarith
  exact hasGapShadowing_scaledMetricSpace shiftLam shiftLam_pos hbase

private lemma scaledShift_const_dist_and_not_transitive {K : Type*} [MetricSpace K]
    [CompactSpace K] (k₀ : K) :
    let _ : MetricSpace (ℤ → ShiftAlph K) := scaledShiftMetricSpace K
    let z₀ : ℤ → ShiftAlph K := Function.const ℤ (shiftAlphZero k₀)
    let y : ℤ → ShiftAlph K := Function.const ℤ (shiftAlphOne k₀)
    (∀ q : ℕ, 2 * shiftEps₀ ≤
      @dist (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toDist
        y ((twoSidedShift (ShiftAlph K))^[q] z₀)) ∧
      (@IsTransitivePoint (ℤ → ShiftAlph K)
        (scaledShiftMetricSpace K).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (twoSidedShift (ShiftAlph K)) z₀ → False) := by
  have hy_base : ∀ q : ℕ, 2 * (1 / 4 : ℝ) ≤
      shiftWeightedDist (Function.const ℤ (shiftAlphOne k₀))
        ((twoSidedShift (ShiftAlph K))^[q] (Function.const ℤ (shiftAlphZero k₀))) := by
    let _ : MetricSpace (ℤ → ShiftAlph K) := shiftWeightedMetricSpace (ShiftAlph K)
    intro q
    have hcoord := div_two_pow_le_shiftWeightedDist
      (Function.const ℤ (shiftAlphOne k₀))
      ((twoSidedShift (ShiftAlph K))^[q] (Function.const ℤ (shiftAlphZero k₀))) 0
    have hfq0 : ((twoSidedShift (ShiftAlph K))^[q] (Function.const ℤ (shiftAlphZero k₀))) 0 =
        shiftAlphZero k₀ := by rw [twoSidedShift_iterate_apply]; rfl
    have h10 : (Function.const ℤ (shiftAlphOne k₀) : ℤ → ShiftAlph K) 0 = shiftAlphOne k₀ := rfl
    rw [hfq0, h10, dist_shiftAlphOne_shiftAlphZero, Int.natAbs_zero, pow_zero, div_one] at hcoord
    linarith [hcoord]
  let _ : MetricSpace (ℤ → ShiftAlph K) := scaledShiftMetricSpace K
  intro _ z₀ y
  have hy_dist : ∀ q : ℕ, 2 * shiftEps₀ ≤ dist y ((twoSidedShift (ShiftAlph K))^[q] z₀) := by
    intro q
    change 2 * shiftEps₀ ≤
      (shiftLam : ℝ) * shiftWeightedDist y ((twoSidedShift (ShiftAlph K))^[q] z₀)
    have hq := hy_base q; rw [shiftEps₀_def]
    nlinarith [NNReal.coe_pos.mpr shiftLam_pos]
  refine ⟨hy_dist, fun htr ↦ ?_⟩
  rw [isTransitivePoint_iff] at htr
  have hmem : y ∈ @closure (ℤ → ShiftAlph K)
      (scaledShiftMetricSpace K).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (Set.range fun n : ℕ ↦ (twoSidedShift (ShiftAlph K))^[n] z₀) := by
    rw [htr.closure_eq]; trivial
  have heps₀ : 0 < shiftEps₀ := by
    rw [shiftEps₀_def]; have : (0 : ℝ) < shiftLam := shiftLam_pos; positivity
  obtain ⟨_, ⟨q, rfl⟩, hdu⟩ := Metric.mem_closure_iff.mp hmem shiftEps₀ heps₀
  linarith [hy_dist q]

/-- Verification of all Section 3.1 standing hypotheses and schedule inequalities `(3.3)`–`(3.6)`
for the rescaled shift system on `ℤ → ShiftAlph K`. -/
lemma scaledShift_standing_props {K : Type*} [MetricSpace K] [CompactSpace K] (k₀ : K)
    (hdim_base : @upperMetricMeanDim (ℤ → ShiftAlph K)
      (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace
      (twoSidedShift (ShiftAlph K)) Set.univ = 1) :
    let _ : MetricSpace (ℤ → ShiftAlph K) := scaledShiftMetricSpace K
    let G := buildShiftSchedule k₀
    let f := twoSidedShift (ShiftAlph K)
    let z₀ : ℤ → ShiftAlph K := Function.const ℤ (shiftAlphZero k₀)
    let y : ℤ → ShiftAlph K := Function.const ℤ (shiftAlphOne k₀)
    upperMetricMeanDim f Set.univ = 1 ∧
      ¬ IsTransitivePoint f z₀ ∧
      0 < shiftEps₀ ∧ 0 < shiftEps ∧ shiftEps < shiftEps₀ ∧ 7 * shiftEps < 1 ∧
      (∀ q : ℕ, 2 * shiftEps₀ ≤ dist y (f^[q] z₀)) ∧
      0 < shiftParamGamma ∧ 2 * shiftParamGamma < shiftParamC ∧
      ENNReal.ofReal shiftParamC < upperMetricMeanDim f Set.univ ∧
      bowenCarathScaleEntropy f (nonDenseOrbitSet f z₀) shiftEps /
        ENNReal.ofReal (-Real.log shiftEps) ≤
        bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal shiftParamGamma ∧
      (bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal shiftParamGamma) *
        ENNReal.ofReal ((-Real.log shiftEps) / (-Real.log (7 * shiftEps))) ≤
        bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) +
          ENNReal.ofReal (2 * shiftParamGamma) ∧
      HasGapShadowing f shiftEps (fun _ ↦ G.m) ∧
      1 ≤ G.M ∧ (∀ i, G.M < G.n i) ∧ StrictMono G.n ∧
      (∀ i, 1 ≤ G.N i) ∧ StrictMono G.N ∧
      (2 * (G.m : ℝ) * shiftParamC / ((G.M : ℝ) + 2 * (G.m : ℝ)) < shiftParamGamma) ∧
      (∀ i, (G.S i).Nonempty) ∧
      (∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * shiftEps) (G.S i)) ∧
      (∀ i x, IsMetricSeparated f Set.univ (G.n i) (7 * shiftEps) (insert x ↑(G.S i)) → x ∈ G.S i) ∧
      (∀ i, (G.S i).card ≤ (2 ^ 800) ^ (G.n i + 6)) ∧
      (∀ i, Real.exp ((G.n i : ℝ) *
        ((shiftParamC - shiftParamGamma) * (-Real.log (7 * shiftEps)))) ≤
        ((G.S i).card : ℝ)) ∧
      (∀ i, Real.exp ((G.n i : ℝ) * (shiftParamC - shiftParamGamma)) *
        (-Real.log (7 * shiftEps)) ≤ ((G.S i).card : ℝ)) := by
  have hbase_sep : @scaleEntropySep (ℤ → ShiftAlph K)
      (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace
      (twoSidedShift (ShiftAlph K)) Set.univ (1 / 20) ≤ ENNReal.ofReal (800 * Real.log 2) :=
    scaleEntropySep_shiftAlph_le K
  have hspec : ∀ i : ℕ,
      @IsMetricSeparated (ℤ → ShiftAlph K)
        (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace
        (twoSidedShift (ShiftAlph K)) Set.univ ((10000 + i) * 5000 + 1) (7 / 20)
        ((buildShiftSchedule k₀).S i) ∧
      (2 ^ 800) ^ ((10000 + i) * 5000 + 1) ≤ ((buildShiftSchedule k₀).S i).card ∧
      ((buildShiftSchedule k₀).S i).card ≤ (2 ^ 800) ^ (((10000 + i) * 5000 + 1) + 6) ∧
      ∀ x, @IsMetricSeparated (ℤ → ShiftAlph K)
        (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace
        (twoSidedShift (ShiftAlph K)) Set.univ ((10000 + i) * 5000 + 1) (7 / 20)
        (insert x ((buildShiftSchedule k₀).S i : Set (ℤ → ShiftAlph K))) →
        x ∈ (buildShiftSchedule k₀).S i := fun i ↦ by
    let _ : MetricSpace (ℤ → ShiftAlph K) := shiftWeightedMetricSpace (ShiftAlph K)
    exact (exists_maximal_isMetricSeparated_alph k₀ ((10000 + i) * 5000 + 1)).choose_spec
  obtain ⟨hy_dist, hz₀⟩ := scaledShift_const_dist_and_not_transitive k₀
  obtain ⟨hγ_pos, h2γ_lt, hC_lt, h36, hCsub, _, h35_real⟩ := shiftParam_props
  have hdim_X : @upperMetricMeanDim (ℤ → ShiftAlph K)
      (scaledShiftMetricSpace K).toPseudoMetricSpace
      (twoSidedShift (ShiftAlph K)) Set.univ = 1 :=
    (@upperMetricMeanDim_scaledMetricSpace (ℤ → ShiftAlph K)
      (shiftWeightedMetricSpace (ShiftAlph K)) shiftLam shiftLam_pos _ Set.univ).trans hdim_base
  let _ : MetricSpace (ℤ → ShiftAlph K) := scaledShiftMetricSpace K
  intro _ G f z₀ y
  have hlam' : (0 : ℝ) < shiftLam := shiftLam_pos
  have heps₀_pos : 0 < shiftEps₀ := by rw [shiftEps₀_def]; positivity
  have heps_pos : 0 < shiftEps := by rw [shiftEps_def]; positivity
  have heps_lt : shiftEps < shiftEps₀ := by
    rw [shiftEps_def, shiftEps₀_def]; exact (mul_lt_mul_iff_right₀ hlam').mpr (by norm_num)
  have h7eps_lt : 7 * shiftEps < 1 := by
    have h1 : 7 * shiftEps = (shiftLam : ℝ) * (7 / 20) := by rw [shiftEps_def]; ring
    rw [h1]; nlinarith [shiftLam_le_one]
  have hC_enn : ENNReal.ofReal shiftParamC < upperMetricMeanDim f Set.univ := by
    rw [hdim_X, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; exact hC_lt
  have hbowen_dim : bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) = 1 := by
    have hcomp_sc : CompactSpace (Metric.ScaledMetric (alphScaleCoeff K) K) := by
      have hr : Set.range (Metric.ScaledMetric.ofVal (alphScaleCoeff K) :
          K → Metric.ScaledMetric (alphScaleCoeff K) K) = Set.univ :=
        Set.range_eq_univ.mpr fun ⟨y⟩ ↦ ⟨y, rfl⟩
      exact ⟨by
        rw [← hr, ← Set.image_univ]
        exact isCompact_univ.image (Metric.ScaledMetric.continuous_ofVal _)⟩
    have hcomp_prod : CompactSpace (ShiftAlph K) :=
      @instCompactSpaceProd AlphFin (Metric.ScaledMetric (alphScaleCoeff K) K) _ _ _ hcomp_sc
    have hcomp_pi : CompactSpace (ℤ → ShiftAlph K) :=
      @Pi.compactSpace ℤ (fun _ ↦ ShiftAlph K) (fun _ ↦ inferInstance) (fun _ ↦ hcomp_prod)
    exact (@bowenUpperMetricMeanDim_nonDenseOrbitSet_eq (ℤ → ShiftAlph K)
      (scaledShiftMetricSpace K) hcomp_pi f (twoSidedShift (ShiftAlph K)).continuous
      (@hasSpecification_scaledMetricSpace (ℤ → ShiftAlph K)
        (shiftWeightedMetricSpace (ShiftAlph K)) shiftLam shiftLam_pos _
        (hasSpecification_twoSidedShift_weighted (ShiftAlph K))) z₀ hz₀).trans hdim_X
  have hcarath_le : bowenCarathScaleEntropy f (nonDenseOrbitSet f z₀) shiftEps ≤
      ENNReal.ofReal (800 * Real.log 2) := by
    refine (bowenCarathScaleEntropy_mono_subset (Set.subset_univ _) shiftEps).trans ?_
    refine (bowenCarathScaleEntropy_le_expGrowthSup_metricSep f ⟨z₀, trivial⟩ heps_pos).trans ?_
    have heq : (fun n ↦ (@metricSepMaxcard (ℤ → ShiftAlph K)
          (scaledShiftMetricSpace K).toPseudoMetricSpace
          f Set.univ n shiftEps : ℝ≥0∞)) =
        (fun n ↦ (@metricSepMaxcard (ℤ → ShiftAlph K)
          (shiftWeightedMetricSpace (ShiftAlph K)).toPseudoMetricSpace
          f Set.univ n (1 / 20) : ℝ≥0∞)) := by
      ext n
      rw [shiftEps_def, @metricSepMaxcard_scaledMetricSpace (ℤ → ShiftAlph K)
        (shiftWeightedMetricSpace (ShiftAlph K)) shiftLam shiftLam_pos
        (twoSidedShift (ShiftAlph K)) Set.univ n (1 / 20)]
    rw [heq]; exact hbase_sep
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h34 : bowenCarathScaleEntropy f (nonDenseOrbitSet f z₀) shiftEps /
      ENNReal.ofReal (-Real.log shiftEps) ≤
      bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal shiftParamGamma := by
    have hden_ge : ENNReal.ofReal (2000 * Real.log 2) ≤ ENNReal.ofReal (-Real.log shiftEps) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog20 : -Real.log (1 / 20 : ℝ) = Real.log 20 := by
        rw [one_div, Real.log_inv, neg_neg]
      rw [neg_log_shiftEps_eq, hlog20]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 20)]
    have hquot : ENNReal.ofReal (800 * Real.log 2) / ENNReal.ofReal (2000 * Real.log 2) =
        ENNReal.ofReal (2 / 5) := by
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1; field_simp [hlog2_pos.ne']; norm_num
    refine (ENNReal.div_le_div hcarath_le hden_ge).trans ?_
    rw [hquot, hbowen_dim, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans le_self_add
  have h35 : (bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal shiftParamGamma) *
      ENNReal.ofReal ((-Real.log shiftEps) / (-Real.log (7 * shiftEps))) ≤
      bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) +
        ENNReal.ofReal (2 * shiftParamGamma) := by
    rw [hbowen_dim, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hγ_pos.le,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add zero_le_one (by linarith)]
    exact ENNReal.ofReal_le_ofReal h35_real
  have heq7 : 7 * shiftEps = (shiftLam : ℝ) * (7 / 20) := by rw [shiftEps_def]; ring
  have hM_eq : G.M = 5000 := rfl
  have hm_eq : G.m = 17 := rfl
  have hn_eq : ∀ i, G.n i = (10000 + i) * 5000 + 1 := fun _ ↦ rfl
  have hN_eq : ∀ i, G.N i = i + 1 := fun _ ↦ rfl
  have hS_eq : ∀ i, G.S i =
      (@exists_maximal_isMetricSeparated_alph K _ _ k₀ ((10000 + i) * 5000 + 1)).choose :=
    fun _ ↦ rfl
  have hcard_nat : ∀ i : ℕ, (2 ^ 800) ^ G.n i ≤ (G.S i).card := fun i ↦ by
    rw [hS_eq, hn_eq]; exact (hspec i).2.1
  have hcard_real : ∀ i : ℕ, ((2 ^ 800 : ℕ) : ℝ) ^ G.n i ≤ ((G.S i).card : ℝ) := fun i ↦ by
    have h1 := (Nat.cast_le (α := ℝ)).mpr (hcard_nat i)
    rwa [Nat.cast_pow] at h1
  refine ⟨hdim_X, hz₀, heps₀_pos, heps_pos, heps_lt, h7eps_lt, hy_dist,
    hγ_pos, h2γ_lt, hC_enn, h34, h35, scaledShift_hasGapShadowing k₀,
    by rw [hM_eq]; norm_num,
    fun i ↦ by rw [hM_eq, hn_eq]; omega,
    strictMono_nat_of_lt_succ fun i ↦ by rw [hn_eq, hn_eq]; omega,
    fun i ↦ by rw [hN_eq]; exact Nat.succ_pos i,
    strictMono_nat_of_lt_succ fun i ↦ by rw [hN_eq, hN_eq]; omega,
    by rw [hm_eq, hM_eq]; exact h36,
    fun i ↦ Finset.card_pos.mp
      (lt_of_lt_of_le (pow_pos (card_alphFin ▸ Fintype.card_pos) _) (hcard_nat i)),
    fun i ↦ by
      rw [heq7]
      have hs := (@isMetricSeparated_scaledMetricSpace_iff (ℤ → ShiftAlph K)
        (shiftWeightedMetricSpace (ShiftAlph K)) shiftLam shiftLam_pos
        (twoSidedShift (ShiftAlph K)) Set.univ (G.n i) (7 / 20) (G.S i)).mpr
        (by rw [hS_eq, hn_eq]; exact (hspec i).1)
      exact hs,
    fun i x hx ↦ by
      rw [heq7] at hx
      have hs := (@isMetricSeparated_scaledMetricSpace_iff (ℤ → ShiftAlph K)
        (shiftWeightedMetricSpace (ShiftAlph K)) shiftLam shiftLam_pos
        (twoSidedShift (ShiftAlph K)) Set.univ (G.n i) (7 / 20)
        (insert x (G.S i : Set (ℤ → ShiftAlph K)))).mp hx
      rw [hS_eq, hn_eq] at hs; exact hS_eq i ▸ (hspec i).2.2.2 x hs,
    fun i ↦ by rw [hS_eq, hn_eq]; exact (hspec i).2.2.1,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · have hcast : ((2 ^ 800 : ℕ) : ℝ) ^ G.n i = (2 : ℝ) ^ (G.n i * 800) := by
      have hcardR : ((2 ^ 800 : ℕ) : ℝ) = (2 : ℝ) ^ (800 : ℕ) := by
        rw [← card_alphFin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
          Nat.cast_ofNat]
      rw [hcardR, ← pow_mul, mul_comm 800 (G.n i)]
    have h800 : ((800 : ℕ) : ℝ) = 800 := rfl
    rw [hCsub,
      show (G.n i : ℝ) * (800 * Real.log 2) = ((G.n i * 800 : ℕ) : ℝ) * Real.log 2 by
        rw [Nat.cast_mul, h800]; ring,
      Real.exp_nat_mul, Real.exp_log two_pos, ← hcast]
    exact hcard_real i
  · have hni : 50000001 ≤ G.n i := by rw [hn_eq]; omega
    exact (exp_rho_mul_d_lt_two_pow_800 hni).trans (hcard_real i)

lemma moranMeasureWith_integral_eq_sum {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] (G : MoranSchedule X)
    (hS : ∀ i, (G.S i).Nonempty) (z : (k : ℕ) → G.Prefix k → X) (k : ℕ)
    (bcf : BoundedContinuousFunction X ℝ) :
    (∫ ω : X, bcf ω ∂(moranProbMeasureWith G hS z k : Measure X)) =
      (Fintype.card (G.Prefix k) : ℝ)⁻¹ * ∑ w : G.Prefix k, bcf (z k w) := by
  rw [moranProbMeasureWith_toMeasure, moranMeasureWith_def, integral_smul_measure,
    integral_finsetSum_measure (fun w _ ↦ bcf.integrable _),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun w _ ↦ integral_dirac _ _

lemma moranMeasureWith_integral_eq_const {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] (G : MoranSchedule X)
    (hS : ∀ i, (G.S i).Nonempty) (z : (k : ℕ) → G.Prefix k → X) (k : ℕ)
    (bcf : BoundedContinuousFunction X ℝ) (c : ℝ) (hc : ∀ w : G.Prefix k, bcf (z k w) = c) :
    (∫ ω : X, bcf ω ∂(moranProbMeasureWith G hS z k : Measure X)) = c := by
  rw [moranMeasureWith_integral_eq_sum]
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (G.Prefix k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_prefix_pos G hS k).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

lemma shift_qStar_mem_moranFractal {K : Type*} [MetricSpace K] [CompactSpace K] (k₀ : K)
    (hS : ∀ i, ((buildShiftSchedule k₀).S i).Nonempty) :
    let G := buildShiftSchedule k₀
    let y : ℤ → ShiftAlph K := Function.const ℤ (shiftAlphOne k₀)
    let z : (k : ℕ) → G.Prefix k → ℤ → ShiftAlph K :=
      fun k w ↦ explicitShadowList (shiftLevelList G y k w) 8 (shiftAlphZero k₀)
    let w_star : (k : ℕ) → G.Prefix k := fun _ i _ ↦ ⟨(hS i.1).choose, (hS i.1).choose_spec⟩
    let q_star : ℤ → ShiftAlph K := fun i ↦ z (i.natAbs + 1) (w_star (i.natAbs + 1)) i
    (∀ {k : ℕ}, 1 ≤ k → ∀ {i : ℤ}, i < (G.levelTime k : ℤ) - 8 → q_star i = z k (w_star k) i) ∧
      q_star ∈ @moranFractal (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toPseudoMetricSpace
        G (twoSidedShift (ShiftAlph K)) shiftEps y := by
  let _ : MetricSpace (ℤ → ShiftAlph K) := scaledShiftMetricSpace K
  intro G y z w_star q_star
  have hM_eq : G.M = 5000 := rfl
  have hn_eq : ∀ i, G.n i = (10000 + i) * 5000 + 1 := fun _ ↦ rfl
  have hN_eq : ∀ i, G.N i = i + 1 := fun _ ↦ rfl
  have hM : 1 ≤ G.M := by rw [hM_eq]; norm_num
  have hn : ∀ i, G.M < G.n i := fun i ↦ by rw [hM_eq, hn_eq]; omega
  have hN : ∀ i, 1 ≤ G.N i := fun i ↦ by rw [hN_eq]; exact Nat.succ_pos i
  have hz_mem : ∀ k w, z k w ∈ cylinderShadowSet G (twoSidedShift (ShiftAlph K)) shiftEps y w :=
    fun k w ↦ moranExplicitShadow_mem_scaled G y (shiftAlphZero k₀) rfl hM hn hN w
  have hw_restrict : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂), G.restrictPrefix hk (w_star k₂) = w_star k₁ :=
    fun hk ↦ by funext i j; simp [MoranSchedule.restrictPrefix_apply, w_star]
  have hq_agree : ∀ {k : ℕ}, 1 ≤ k → ∀ {i : ℤ},
      i < (G.levelTime k : ℤ) - 8 → q_star i = z k (w_star k) i := by
    intro k hk i hi
    rcases le_or_gt k (i.natAbs + 1) with hle | hlt
    · have h1 := explicitShadowList_moran_agree_lt G y (shiftAlphZero k₀) rfl hM hn hN hle
        (w_star (i.natAbs + 1)) hi
      rwa [hw_restrict hle] at h1
    · have hg : 50000000 * (i.natAbs + 1) ≤ G.levelTime (i.natAbs + 1) :=
        shiftSchedule_levelTime_ge k₀ (i.natAbs + 1)
      have hlvl_gt : i < (G.levelTime (i.natAbs + 1) : ℤ) - 8 := by omega
      have h2 := explicitShadowList_moran_agree_lt G y (shiftAlphZero k₀) rfl hM hn hN hlt.le
        (w_star k) hlvl_gt
      rw [hw_restrict hlt.le] at h2; exact h2.symm
  refine ⟨hq_agree, ?_⟩
  rw [mem_moranFractal_iff]; intro k; rw [mem_moranLevel_iff]
  refine ⟨w_star k, Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / 4)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let K' := max (max k 1) (R + 1)
  have hK'_ge : k ≤ K' := (le_max_left k 1).trans (le_max_left _ _)
  have hK'_1 : 1 ≤ K' := (le_max_right k 1).trans (le_max_left _ _)
  have hq'_mem :
      z K' (w_star K') ∈ cylinderShadowSet G (twoSidedShift _) shiftEps y (w_star k) := by
    have hsub := cylinderShadowSet_subset_restrictPrefix G (twoSidedShift _) shiftEps y hK'_ge
      (w_star K')
    rw [hw_restrict hK'_ge] at hsub; exact hsub (hz_mem K' (w_star K'))
  refine ⟨z K' (w_star K'), hq'_mem, ?_⟩
  change (shiftLam : ℝ) * shiftWeightedDist q_star (z K' (w_star K')) < δ
  have hdist_le : shiftWeightedDist q_star (z K' (w_star K')) ≤
      Metric.diam (Set.univ : Set (ShiftAlph K)) * (2 / (2 : ℝ) ^ R) := by
    refine shiftWeightedDist_le_of_eq_on_Icc (N := R) fun i hiR ↦ ?_
    have hg : 50000000 * K' ≤ G.levelTime K' := shiftSchedule_levelTime_ge k₀ K'
    exact hq_agree hK'_1 (by omega)
  have hdiam_le : Metric.diam (Set.univ : Set (ShiftAlph K)) * (2 / (2 : ℝ) ^ R) ≤
      2 * (1 / 2 : ℝ) ^ R :=
    (mul_le_mul_of_nonneg_right alph_diam_le_one (by positivity)).trans_eq
      (by rw [one_mul, one_div, inv_pow]; ring)
  have hmul_le : (shiftLam : ℝ) * shiftWeightedDist q_star (z K' (w_star K')) ≤
      1 * shiftWeightedDist q_star (z K' (w_star K')) :=
    mul_le_mul_of_nonneg_right shiftLam_le_one (shiftWeightedDist_nonneg _ _)
  linarith

private lemma shift_moranMeasure_Fcl_ge {K : Type*} [MetricSpace K] [CompactSpace K] (k₀ : K)
    [mS : MeasurableSpace (ℤ → ShiftAlph K)]
    (hborel : @BorelSpace (ℤ → ShiftAlph K)
      (scaledShiftMetricSpace K).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace mS)
    (hS : ∀ i, ((buildShiftSchedule k₀).S i).Nonempty)
    (w_star : (k : ℕ) → (buildShiftSchedule k₀).Prefix k) (q_star : ℤ → ShiftAlph K)
    (hq_agree : ∀ {k : ℕ}, 1 ≤ k → ∀ {i : ℤ},
      i < ((buildShiftSchedule k₀).levelTime k : ℤ) - 8 →
      q_star i = explicitShadowList (shiftLevelList (buildShiftSchedule k₀)
        (Function.const ℤ (shiftAlphOne k₀)) k (w_star k)) 8 (shiftAlphZero k₀) i)
    {k m : ℕ} (hk1 : 1 ≤ k) (hm_ge : k ≤ m) :
    let G := buildShiftSchedule k₀
    let y : ℤ → ShiftAlph K := Function.const ℤ (shiftAlphOne k₀)
    let z : (r : ℕ) → G.Prefix r → ℤ → ShiftAlph K :=
      fun r w ↦ explicitShadowList (shiftLevelList G y r w) 8 (shiftAlphZero k₀)
    let n := G.levelTime k - 17
    let F_cl : Set (ℤ → ShiftAlph K) :=
      {x | ∀ τ < n,
        @dist (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toDist
          ((twoSidedShift (ShiftAlph K))^[τ] x)
          ((twoSidedShift (ShiftAlph K))^[τ] q_star) ≤ (shiftLam : ℝ) * (1 / 40)}
    ((Fintype.card (G.Prefix k) : ℝ≥0∞)⁻¹) ≤ (moranProbMeasureWith G hS z m : Measure _) F_cl := by
  classical
  let _ : MetricSpace (ℤ → ShiftAlph K) := scaledShiftMetricSpace K
  intro G y z n F_cl
  have hM_eq : G.M = 5000 := rfl
  have hn_eq : ∀ i, G.n i = (10000 + i) * 5000 + 1 := fun _ ↦ rfl
  have hN_eq : ∀ i, G.N i = i + 1 := fun _ ↦ rfl
  have hM : 1 ≤ G.M := by rw [hM_eq]; norm_num
  have hn : ∀ i, G.M < G.n i := fun i ↦ by rw [hM_eq, hn_eq]; omega
  have hN : ∀ i, 1 ≤ G.N i := fun i ↦ by rw [hN_eq]; exact Nat.succ_pos i
  let Tail := (t : Fin (m - k)) → Fin (G.N (k + t.1)) → G.S (k + t.1)
  let extWord : Tail → G.Prefix m := fun u i ↦
    if hi : i.1 < k then w_star k ⟨i.1, hi⟩
    else cast (congrArg (fun r ↦ Fin (G.N r) → G.S r) (by omega : k + (i.1 - k) = i.1))
      (u ⟨i.1 - k, by omega⟩)
  have hext_inj : Function.Injective extWord := fun u₁ u₂ heq ↦ by
    funext t l; let i : Fin m := ⟨k + t.1, by omega⟩
    have hcon := congr_fun heq i
    have hi_not : ¬ (i.1 < k) := by dsimp only [i]; omega
    simp only [extWord, dite_eq_right hi_not] at hcon
    have hidx : k + (i.1 - k) = i.1 := by dsimp only [i]; omega
    have hunc := congrArg (cast (congrArg (fun r ↦ Fin (G.N r) → G.S r) hidx.symm)) hcon
    rw [cast_cast, cast_cast, cast_eq, cast_eq] at hunc
    have hfeq : (⟨i.1 - k, by omega⟩ : Fin (m - k)) = t := Fin.ext (by dsimp only [i]; omega)
    have hfun : u₁ ⟨i.1 - k, by omega⟩ = u₂ ⟨i.1 - k, by omega⟩ := hunc
    rw [hfeq] at hfun; exact congr_fun hfun l
  have hext_rest : ∀ u, G.restrictPrefix hm_ge (extWord u) = w_star k := fun u ↦ by
    funext i; have hi : (⟨i.1, lt_of_lt_of_le i.2 hm_ge⟩ : Fin m).1 < k := i.2
    simp [MoranSchedule.restrictPrefix_apply, extWord, hi]
  have hext_mem : ∀ u, z m (extWord u) ∈ F_cl := fun u τ hτ ↦ by
    change (shiftLam : ℝ) *
      shiftWeightedDist ((twoSidedShift (ShiftAlph K))^[τ] (z m (extWord u)))
        ((twoSidedShift (ShiftAlph K))^[τ] q_star) ≤ (shiftLam : ℝ) * (1 / 40)
    refine mul_le_mul_of_nonneg_left ?_ shiftLam.coe_nonneg
    refine le_trans (shiftWeightedDist_le_of_eq_on_Icc (N := 8) fun j hj8 ↦ ?_) ?_
    · rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
      have hge := shiftSchedule_levelTime_ge k₀ k
      have hi_lt : j + (τ : ℤ) < (G.levelTime k : ℤ) - 8 := by dsimp only [n] at hτ; omega
      have h1 := explicitShadowList_moran_agree_lt G y (shiftAlphZero k₀) rfl hM hn hN hm_ge
        (extWord u) hi_lt
      rw [hext_rest u] at h1; exact h1.trans (hq_agree hk1 hi_lt).symm
    · have hmul : Metric.diam (Set.univ : Set (ShiftAlph K)) * (2 / (2 : ℝ) ^ 8) ≤
          1 * (2 / (2 : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_right alph_diam_le_one (by positivity)
      linarith
  let _ : @OpensMeasurableSpace (ℤ → ShiftAlph K)
      (scaledShiftMetricSpace K).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace mS :=
    @BorelSpace.opensMeasurable _ _ _ hborel
  rw [moranProbMeasureWith_toMeasure,
    moranMeasureWith_apply G z m (isClosed_bowenClosedBall_scaled q_star n).measurableSet]
  let good := (Finset.univ : Finset (G.Prefix m)).filter fun w ↦ z m w ∈ F_cl
  have hcard_le : Fintype.card Tail ≤ good.card := by
    have himg : (Finset.univ : Finset Tail).image extWord ⊆ good := fun w hw ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_mem u⟩
    simpa [Finset.card_image_of_injective _ hext_inj] using Finset.card_le_card himg
  have hprod_eq : Fintype.card (G.Prefix m) = Fintype.card (G.Prefix k) * Fintype.card Tail := by
    rw [G.card_prefix_eq, G.card_prefix_eq]; dsimp only [Tail]; rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ (G.S i).card ^ G.N i) m,
      Fin.prod_univ_eq_prod_range (fun i ↦ (G.S i).card ^ G.N i) k,
      Fin.prod_univ_eq_prod_range (fun t ↦ (G.S (k + t)).card ^ G.N (k + t)) (m - k),
      ← Finset.prod_range_add, Nat.add_sub_cancel' hm_ge]
  set A := Fintype.card (G.Prefix k)
  set B := Fintype.card Tail
  have hA_pos : 0 < A := card_prefix_pos G hS k
  have hB_pos : 0 < B := Nat.pos_of_mul_pos_left (hprod_eq ▸ card_prefix_pos G hS m)
  have hA0 : (A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
  have hB0 : (B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  calc (A : ℝ≥0∞)⁻¹
      = (A : ℝ≥0∞)⁻¹ * ((B : ℝ≥0∞)⁻¹ * (B : ℝ≥0∞)) := by
        rw [ENNReal.inv_mul_cancel hB0 (ENNReal.natCast_ne_top _), mul_one]
    _ = ((A * B : ℕ) : ℝ≥0∞)⁻¹ * (B : ℝ≥0∞) := by
        rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hA0) (Or.inl (ENNReal.natCast_ne_top _))]; ring
    _ ≤ ((Fintype.card (G.Prefix m) : ℕ) : ℝ≥0∞)⁻¹ * (good.card : ℝ≥0∞) := by
        rw [hprod_eq]; gcongr

lemma shift_bowenBall_decay_violated {K : Type*} [MetricSpace K] [CompactSpace K] (k₀ : K)
    [mS : MeasurableSpace (ℤ → ShiftAlph K)]
    (hborel : @BorelSpace (ℤ → ShiftAlph K)
      (scaledShiftMetricSpace K).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace mS)
    (hS : ∀ i, ((buildShiftSchedule k₀).S i).Nonempty)
    (hS_ub : ∀ i, ((buildShiftSchedule k₀).S i).card ≤
      (2 ^ 800) ^ ((buildShiftSchedule k₀).n i + 6))
    {μ : ProbabilityMeasure (ℤ → ShiftAlph K)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : @Tendsto ℕ (ProbabilityMeasure (ℤ → ShiftAlph K))
      (fun r ↦ moranProbMeasureWith (buildShiftSchedule k₀) hS
        (fun k w ↦ explicitShadowList (shiftLevelList (buildShiftSchedule k₀)
          (Function.const ℤ (shiftAlphOne k₀)) k w) 8 (shiftAlphZero k₀)) (φ r))
      atTop (@nhds _ (@ProbabilityMeasure.instTopologicalSpace (ℤ → ShiftAlph K) _
        (scaledShiftMetricSpace K).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _) μ))
    (w_star : (k : ℕ) → (buildShiftSchedule k₀).Prefix k) (q_star : ℤ → ShiftAlph K)
    (hq_agree : ∀ {k : ℕ}, 1 ≤ k → ∀ {i : ℤ},
      i < ((buildShiftSchedule k₀).levelTime k : ℤ) - 8 →
      q_star i = explicitShadowList (shiftLevelList (buildShiftSchedule k₀)
        (Function.const ℤ (shiftAlphOne k₀)) k (w_star k)) 8 (shiftAlphZero k₀) i)
    (hq_frac : q_star ∈ @moranFractal (ℤ → ShiftAlph K)
      (scaledShiftMetricSpace K).toPseudoMetricSpace
      (buildShiftSchedule k₀) (twoSidedShift (ShiftAlph K))
      shiftEps (Function.const ℤ (shiftAlphOne k₀))) (N : ℕ) :
    ∃ n ≥ N, (@bowenBall (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toPseudoMetricSpace
        (twoSidedShift (ShiftAlph K)) n q_star shiftEps ∩
      @moranFractal (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toPseudoMetricSpace
        (buildShiftSchedule k₀) (twoSidedShift (ShiftAlph K)) shiftEps
        (Function.const ℤ (shiftAlphOne k₀))).Nonempty ∧
      ENNReal.ofReal (Real.exp (-((n : ℝ) * ((shiftParamC - 2 * shiftParamGamma) *
        (-Real.log (7 * shiftEps)))))) <
        (μ : Measure (ℤ → ShiftAlph K))
          (@bowenBall (ℤ → ShiftAlph K) (scaledShiftMetricSpace K).toPseudoMetricSpace
            (twoSidedShift (ShiftAlph K)) n q_star shiftEps) := by
  let _ : MetricSpace (ℤ → ShiftAlph K) := scaledShiftMetricSpace K
  let _ : @OpensMeasurableSpace (ℤ → ShiftAlph K)
      (scaledShiftMetricSpace K).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace mS :=
    @BorelSpace.opensMeasurable _ _ _ hborel
  let G := buildShiftSchedule k₀
  let y : ℤ → ShiftAlph K := Function.const ℤ (shiftAlphOne k₀)
  let f := twoSidedShift (ShiftAlph K)
  let z : (k : ℕ) → G.Prefix k → ℤ → ShiftAlph K :=
    fun k w ↦ explicitShadowList (shiftLevelList G y k w) 8 (shiftAlphZero k₀)
  let k := max 1 N
  have hk1 : 1 ≤ k := le_max_left _ _
  let n := G.levelTime k - 17
  have hg := shiftSchedule_levelTime_ge k₀ k
  have hn_ge : N ≤ n := by change N ≤ (buildShiftSchedule k₀).levelTime k - 17; omega
  have heps_pos : 0 < shiftEps := by
    rw [shiftEps_def]; have : (0 : ℝ) < shiftLam := shiftLam_pos; positivity
  refine ⟨n, hn_ge, ⟨q_star, mem_bowenBall_self f n q_star heps_pos, hq_frac⟩, ?_⟩
  let F_cl : Set (ℤ → ShiftAlph K) :=
    {x | ∀ τ < n, dist (f^[τ] x) (f^[τ] q_star) ≤ (shiftLam : ℝ) * (1 / 40)}
  have hF_sub : F_cl ⊆ bowenBall f n q_star shiftEps := fun x hx τ hτ ↦ by
    refine lt_of_le_of_lt (hx τ hτ) ?_
    rw [shiftEps_def]
    exact (mul_lt_mul_iff_right₀ (NNReal.coe_pos.mpr shiftLam_pos)).mpr (by norm_num)
  have hev_meas : ∀ᶠ r in atTop, ((Fintype.card (G.Prefix k) : ℝ≥0∞)⁻¹) ≤
      (moranProbMeasureWith G hS z (φ r) : Measure (ℤ → ShiftAlph K)) F_cl := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with r hr
    exact shift_moranMeasure_Fcl_ge k₀ hborel hS w_star q_star hq_agree hk1 hr
  have hμ_F : ((Fintype.card (G.Prefix k) : ℝ≥0∞)⁻¹) ≤ (μ : Measure (ℤ → ShiftAlph K)) F_cl :=
    (le_limsup_of_frequently_le hev_meas.frequently (by isBoundedDefault)).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
        (isClosed_bowenClosedBall_scaled q_star n))
  let M_exp := 800 * ∑ i ∈ Finset.range k, G.N i * (G.n i + 6)
  have hcard_pref_ub : Fintype.card (G.Prefix k) ≤ 2 ^ M_exp := by
    rw [G.card_prefix_eq, Fin.prod_univ_eq_prod_range (fun i ↦ (G.S i).card ^ G.N i) k]
    calc ∏ i ∈ Finset.range k, (G.S i).card ^ G.N i
        ≤ ∏ i ∈ Finset.range k, ((2 ^ 800) ^ (G.n i + 6)) ^ G.N i := by
            gcongr with i _; exact hS_ub i
      _ = ∏ i ∈ Finset.range k, 2 ^ (800 * (G.N i * (G.n i + 6))) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ = 2 ^ M_exp := by
            dsimp only [M_exp]; rw [Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
  have hslack := shiftSchedule_slack_ineq k₀ k hk1
  have hreal_exp : Real.exp (-((n : ℝ) * ((shiftParamC - 2 * shiftParamGamma) *
      (-Real.log (7 * shiftEps))))) < ((2 ^ M_exp : ℕ) : ℝ)⁻¹ := by
    have hC2γ := shiftParam_props.2.2.2.2.2.1
    have hsum_real : ((∑ i ∈ Finset.range k, G.N i * (G.n i + 6) : ℕ) : ℝ) * 2483 <
        (n : ℝ) * 2466 := by exact_mod_cast hslack
    have hlog_lt : (M_exp : ℝ) * Real.log 2 <
        (n : ℝ) * ((shiftParamC - 2 * shiftParamGamma) * (-Real.log (7 * shiftEps))) := by
      rw [hC2γ]
      have hc_pos : (0 : ℝ) < (1600 * Real.log (2 : ℝ)) / 2483 := by positivity
      have hmul := mul_lt_mul_of_pos_right hsum_real hc_pos
      have h800 : ((800 : ℕ) : ℝ) = 800 := rfl
      dsimp only [M_exp]; rw [Nat.cast_mul, h800]; linarith
    rw [Real.exp_neg]
    calc (Real.exp ((n : ℝ) * ((shiftParamC - 2 * shiftParamGamma) * (-Real.log (7 * shiftEps)))))⁻¹
        < (Real.exp ((M_exp : ℝ) * Real.log 2))⁻¹ :=
          inv_strictAnti₀ (Real.exp_pos _) (Real.exp_lt_exp.mpr hlog_lt)
      _ = ((2 ^ M_exp : ℕ) : ℝ)⁻¹ := by
          rw [Real.exp_nat_mul, Real.exp_log two_pos, Nat.cast_pow, Nat.cast_ofNat]
  have henn_lt : ENNReal.ofReal (Real.exp (-((n : ℝ) * ((shiftParamC - 2 * shiftParamGamma) *
      (-Real.log (7 * shiftEps)))))) < ((Fintype.card (G.Prefix k) : ℝ≥0∞)⁻¹) := by
    have hpow_le : ((2 ^ M_exp : ℕ) : ℝ≥0∞)⁻¹ ≤ ((Fintype.card (G.Prefix k) : ℝ≥0∞)⁻¹) :=
      ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hcard_pref_ub)
    have hof_inv : ENNReal.ofReal (((2 ^ M_exp : ℕ) : ℝ)⁻¹) = ((2 ^ M_exp : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal_exp
    rw [hof_inv] at hlt_enn; exact lt_of_lt_of_le hlt_enn hpow_le
  exact lt_of_lt_of_le henn_lt (hμ_F.trans (measure_mono hF_sub))

end ScaledShiftSystem

end Papers.arxiv_2306_05005
