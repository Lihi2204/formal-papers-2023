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

public import Papers.arxiv_2306_05005.MoranSchedule

/-!
# Moran-Like Fractal Construction, Orbit Avoidance, and Level Separation

Building on the combinatorial schedule bounds and level/fractal compactness properties in
`Papers.arxiv_2306_05005.MoranSchedule`, this module establishes nonempty cylinder shadowing via
`HasGapShadowing`, constructs chosen level witnesses `moranWitness`, proves nonemptiness of the
limiting Moran-like fractal `moranFractal G f ε y`, establishes containment in the non-dense
forward orbit set `nonDenseOrbitSet f z₀`, and proves pairwise `(t_k, 5 * ε)` separation and
blockwise prefix separation of level witnesses.

## Main declarations

- `Papers.arxiv_2306_05005.nonempty_cylinderShadowSet`,
  `Papers.arxiv_2306_05005.moranWitness`,
  `Papers.arxiv_2306_05005.nonempty_moranFractal`: existence of specification shadowing points
  and nonemptiness of `moranFractal`.
- `Papers.arxiv_2306_05005.moranFractal_subset_nonDenseOrbitSet`: orbit avoidance
  `moranFractal G f ε y ⊆ E(z₀)`.
- `Papers.arxiv_2306_05005.exists_lt_blockEnd_five_mul_lt_dist`,
  `Papers.arxiv_2306_05005.bowenDist_gt_five_mul_of_ne`,
  `Papers.arxiv_2306_05005.moranWitness_inj`,
  `Papers.arxiv_2306_05005.isStrictBowenSeparated_range_moranWitness`: blockwise separation,
  `(t_k, 5 * ε)` separation, and injectivity of level witnesses.

## Source correspondence

Corresponds to Section 3.1.1 and the first part of Section 3.1.2 of `arXiv:2306.05005`:

- Recursive Moran construction (`Section 3.1.1`): `Papers.arxiv_2306_05005.MoranSchedule`,
  `Papers.arxiv_2306_05005.blockShadowSet`, `Papers.arxiv_2306_05005.cylinderShadowSet`,
  `Papers.arxiv_2306_05005.moranLevel`, `Papers.arxiv_2306_05005.moranFractal` (in
  `Defs.lean`), and `Papers.arxiv_2306_05005.nonempty_cylinderShadowSet`,
  `Papers.arxiv_2306_05005.nonempty_moranFractal` (defining `moranLevel` as the union
  `⋃ w, closure (cylinderShadowSet ... w)` in place of the source `\bigcap` typo at `main.tex:324`,
  and fixing the spurious final `+ M + m` offset at `main.tex:310`).
- Non-dense orbit containment (`Lemma 3.1`):
  `Papers.arxiv_2306_05005.moranFractal_subset_nonDenseOrbitSet` (using the sharp horizon
  `2 * M + 3 * m + 1`).
- Level witness cardinality and separation (`Lemma 3.2`):
  `Papers.arxiv_2306_05005.exists_lt_blockEnd_five_mul_lt_dist`,
  `Papers.arxiv_2306_05005.bowenDist_gt_five_mul_of_ne`,
  `Papers.arxiv_2306_05005.moranWitness_inj`,
  `Papers.arxiv_2306_05005.isStrictBowenSeparated_range_moranWitness`,
  `Papers.arxiv_2306_05005.MoranSchedule.card_prefix_eq`.
-/

public section

namespace Papers.arxiv_2306_05005

open Dynamics Set Filter Topology

section ScheduleIntervals

variable {X : Type*}

private lemma isChain_append_of {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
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

private lemma isChain_flatten_map {ι α : Type*} {R : α → α → Prop}
    (F : ι → List α) (hF : ∀ i, (F i).IsChain R) (hF_ne : ∀ i, F i ≠ [])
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
      refine isChain_append_of (hF i) (ih hl.2) fun a ha b hb ↦ ?_
      rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (hF_ne j)] at hb
      exact hl.1 a ha b hb

private def blockIntervals (G : MoranSchedule X) (f : X → X) (y : X) (i t₀ : ℕ) (u : X) :
    List (X × ℕ × ℕ) :=
  ((List.range (G.chunks i - 1)).flatMap fun r ↦
    [(f^[r * G.M] u, t₀ + G.chunkRelStart r, t₀ + G.chunkRelStart r + G.M - 1),
     (y, t₀ + G.markerRelPos r, t₀ + G.markerRelPos r)]) ++
  [(f^[(G.chunks i - 1) * G.M] u,
    t₀ + G.chunkRelStart (G.chunks i - 1),
    t₀ + G.hatLen i - 1)]

private lemma blockIntervals_ne_nil (G : MoranSchedule X) (f : X → X) (y : X) (i t₀ : ℕ)
    (u : X) : blockIntervals G f y i t₀ u ≠ [] := by
  simp [blockIntervals]

private lemma mem_blockIntervals_bounds {G : MoranSchedule X} {f : X → X} {y : X} {i t₀ : ℕ}
    {u : X} (hM : 1 ≤ G.M) (hn : G.M < G.n i) {p : X × ℕ × ℕ}
    (hp : p ∈ blockIntervals G f y i t₀ u) :
    t₀ ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ t₀ + G.hatLen i - 1 := by
  rw [blockIntervals, List.mem_append, List.mem_flatMap, List.mem_singleton] at hp
  rcases hp with ⟨r, hr, hpr⟩ | rfl
  · rw [List.mem_range] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl <;> dsimp only
    · have hlen : G.chunkLen i r = G.M := by
        rw [MoranSchedule.chunkLen_def]
        split_ifs with hlt
        · rfl
        · omega
      have hlt := G.chunk_end_lt_hatLen hM hn (by omega : r < G.chunks i) (s := G.M - 1) (by omega)
      refine ⟨by omega, by omega, by omega⟩
    · have hlt := G.marker_lt_hatLen hM hn hr
      refine ⟨by omega, le_rfl, by omega⟩
  · dsimp only
    have hcm := G.chunks_sub_one_mul_lt hM hn
    rw [MoranSchedule.chunkRelStart_def, MoranSchedule.hatLen_def]
    have h2 : (G.chunks i - 1) * (G.M + 2 * G.m + 1) =
        (G.chunks i - 1) * G.M + (G.chunks i - 1) * (2 * G.m + 1) := by ring
    exact ⟨by omega, by omega, le_rfl⟩

private lemma isChain_blockIntervals {G : MoranSchedule X} {f : X → X} {y : X} {i t₀ : ℕ} {u : X}
    (hM : 1 ≤ G.M) :
    (blockIntervals G f y i t₀ u).IsChain fun p q ↦ p.2.2 < q.2.1 ∧ p.2.2 + G.m ≤ q.2.1 := by
  let seg : ℕ → List (X × ℕ × ℕ) := fun r ↦
    [(f^[r * G.M] u, t₀ + G.chunkRelStart r, t₀ + G.chunkRelStart r + G.M - 1),
     (y, t₀ + G.markerRelPos r, t₀ + G.markerRelPos r)]
  have hseg : ∀ r, (seg r).IsChain fun p q ↦ p.2.2 < q.2.1 ∧ p.2.2 + G.m ≤ q.2.1 := fun r ↦ by
    simp only [seg, List.isChain_cons_cons, List.isChain_singleton, and_true,
      MoranSchedule.chunkRelStart_def, MoranSchedule.markerRelPos_def]
    omega
  have hrange : (List.range (G.chunks i - 1)).IsChain fun r₁ r₂ ↦ r₂ = r₁ + 1 :=
    List.isChain_iff_getElem.mpr fun j hj ↦ by simp
  have hpref : ((List.range (G.chunks i - 1)).flatMap seg).IsChain
      fun p q ↦ p.2.2 < q.2.1 ∧ p.2.2 + G.m ≤ q.2.1 := by
    refine isChain_flatten_map seg hseg (fun _ ↦ by simp [seg]) _ (hrange.imp ?_)
    intro r₁ r₂ hreq a ha b hb
    subst hreq
    simp only [seg, List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq, List.head?_cons] at ha hb
    subst ha hb
    simp only [MoranSchedule.markerRelPos_def, MoranSchedule.chunkRelStart_def]
    have hmul : (r₁ + 1) * (G.M + 2 * G.m + 1) =
        r₁ * (G.M + 2 * G.m + 1) + G.M + 2 * G.m + 1 := by ring
    omega
  refine isChain_append_of hpref (List.isChain_singleton _) fun a ha b hb ↦ ?_
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
  subst hb
  have ha_mem := List.mem_of_getLast? ha
  rw [List.mem_flatMap] at ha_mem
  obtain ⟨r, hr, har⟩ := ha_mem
  rw [List.mem_range] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at har
  have hmul : r * (G.M + 2 * G.m + 1) + (G.M + 2 * G.m + 1) ≤
      (G.chunks i - 1) * (G.M + 2 * G.m + 1) := by
    rw [← add_one_mul]
    exact Nat.mul_le_mul_right _ hr
  rcases har with rfl | rfl <;>
    simp only [MoranSchedule.chunkRelStart_def, MoranSchedule.markerRelPos_def] at * <;> omega

private def levelIntervals (G : MoranSchedule X) (f : X → X) (y : X) (k : ℕ)
    (w : G.Prefix k) : List (X × ℕ × ℕ) :=
  (List.finRange k).flatMap fun (i : Fin k) ↦
    (List.finRange (G.N i.1)).flatMap fun (j : Fin (G.N i.1)) ↦
      blockIntervals G f y i.1 (G.blockStart i.1 j.1) (w i j).1

private lemma levelIntervals_bounds {G : MoranSchedule X} {f : X → X} {y : X} {k : ℕ}
    {w : G.Prefix k} (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) :
    ∀ p ∈ levelIntervals G f y k w, p.2.1 ≤ p.2.2 := by
  intro p hp
  unfold levelIntervals at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨i, _, hi⟩ := hp
  rw [List.mem_flatMap] at hi
  obtain ⟨j, _, hj⟩ := hi
  exact (mem_blockIntervals_bounds hM (hn i.1) hj).2.1

private lemma isChain_levelIntervals {G : MoranSchedule X} {f : X → X} {y : X} {k : ℕ}
    {w : G.Prefix k} (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i) :
    (levelIntervals G f y k w).IsChain fun p q ↦ p.2.2 < q.2.1 ∧ p.2.2 + G.m ≤ q.2.1 := by
  let rowList : Fin k → List (X × ℕ × ℕ) := fun i ↦
    (List.finRange (G.N i.1)).flatMap fun (j : Fin (G.N i.1)) ↦
      blockIntervals G f y i.1 (G.blockStart i.1 j.1) (w i j).1
  have hrow_ne : ∀ i : Fin k, rowList i ≠ [] := fun i ↦ by
    have hfin_ne : List.finRange (G.N i.1) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_finRange, List.length_nil] at hlen
      have hiN := hN i.1
      omega
    intro hnil
    dsimp only [rowList] at hnil
    rw [List.flatMap_eq_nil_iff] at hnil
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hfin_ne
    exact blockIntervals_ne_nil G f y i.1 (G.blockStart i.1 j.1) (w i j).1 (hnil j hj)
  have hrow_chain : ∀ i : Fin k,
      (rowList i).IsChain fun p q ↦ p.2.2 < q.2.1 ∧ p.2.2 + G.m ≤ q.2.1 := fun i ↦ by
    change ((List.finRange (G.N i.1)).flatMap fun (j : Fin (G.N i.1)) ↦
        blockIntervals G f y i.1 (G.blockStart i.1 j.1) (w i j).1).IsChain _
    refine isChain_flatten_map
      (fun j : Fin (G.N i.1) ↦ blockIntervals G f y i.1 (G.blockStart i.1 j.1) (w i j).1)
      (fun _ ↦ isChain_blockIntervals hM)
      (fun _ ↦ blockIntervals_ne_nil _ _ _ _ _ _)
      (List.finRange (G.N i.1)) ?_
    refine List.isChain_iff_getElem.mpr fun idx hidx a ha b hb ↦ ?_
    have ha_mem := List.mem_of_getLast? ha
    have hb_mem := List.mem_of_head? hb
    have h1 := mem_blockIntervals_bounds hM (hn i.1) ha_mem
    have h2 := mem_blockIntervals_bounds hM (hn i.1) hb_mem
    have hhat := G.two_le_hatLen hM (hn i.1)
    have hgap := G.blockStart_add_hatLen_le_blockStart_succ i.1 (List.finRange (G.N i.1))[idx].1
    have hsucc : G.blockStart i.1 ((List.finRange (G.N i.1))[idx].1 + 1) =
        G.blockStart i.1 (List.finRange (G.N i.1))[idx + 1].1 := by simp
    rw [hsucc] at hgap
    omega
  change ((List.finRange k).flatMap rowList).IsChain _
  refine isChain_flatten_map rowList hrow_chain hrow_ne (List.finRange k) ?_
  refine List.isChain_iff_getElem.mpr fun idx hidx a ha b hb ↦ ?_
  have ha_mem := List.mem_of_getLast? ha
  have hb_mem := List.mem_of_head? hb
  dsimp only [rowList] at ha_mem hb_mem
  rw [List.mem_flatMap] at ha_mem hb_mem
  obtain ⟨j₁, _, hj₁⟩ := ha_mem
  obtain ⟨j₂, _, hj₂⟩ := hb_mem
  simp only [List.getElem_finRange, Fin.cast_mk] at hj₁ hj₂
  have h1 := mem_blockIntervals_bounds hM (hn idx) hj₁
  have h2 := mem_blockIntervals_bounds hM (hn (idx + 1)) hj₂
  have hhat := G.two_le_hatLen hM (hn idx)
  have hj1_lt : j₁.1 < G.N idx := by simpa using j₁.2
  have hlt_lvl := G.blockStart_add_hatLen_le_levelTime_succ hj1_lt
  have hb_ge : G.levelTime (idx + 1) ≤ G.blockStart (idx + 1) j₂.1 := by
    rw [MoranSchedule.blockStart_def]
    exact Nat.le_add_right _ _
  omega

private lemma mem_blockIntervals_chunk {G : MoranSchedule X} (f : X → X) (y : X) (i t₀ : ℕ)
    (u : X) (hM : 1 ≤ G.M) (hn : G.M < G.n i) {r : ℕ} (hr : r < G.chunks i) :
    (f^[r * G.M] u, t₀ + G.chunkRelStart r,
      t₀ + G.chunkRelStart r + G.chunkLen i r - 1) ∈ blockIntervals G f y i t₀ u := by
  rw [blockIntervals, List.mem_append, List.mem_flatMap, List.mem_singleton]
  by_cases hlt : r + 1 < G.chunks i
  · left
    refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
    rw [MoranSchedule.chunkLen_def, ite_eq_left hlt]
    simp
  · right
    have hr_eq : r = G.chunks i - 1 := by omega
    subst hr_eq
    have h2c : 2 ≤ G.chunks i := G.two_le_chunks hM hn
    rw [MoranSchedule.chunkLen_def, ite_eq_right (by omega),
      MoranSchedule.chunkRelStart_def, MoranSchedule.hatLen_def]
    have hcm := G.chunks_sub_one_mul_lt hM hn
    have h2 : (G.chunks i - 1) * (G.M + (2 * G.m + 1)) =
        (G.chunks i - 1) * G.M + (G.chunks i - 1) * (2 * G.m + 1) := by ring
    simp only [Nat.add_assoc]
    congr 2
    omega

private lemma mem_blockIntervals_marker (G : MoranSchedule X) (f : X → X) (y : X) (i t₀ : ℕ)
    (u : X) {r : ℕ} (hr : r < G.chunks i - 1) :
    (y, t₀ + G.markerRelPos r, t₀ + G.markerRelPos r) ∈ blockIntervals G f y i t₀ u := by
  rw [blockIntervals, List.mem_append, List.mem_flatMap]
  left
  exact ⟨r, List.mem_range.mpr hr, by simp⟩

end ScheduleIntervals

section Shadowing

variable {X : Type*} [PseudoMetricSpace X]

private lemma shadow_list {f : X → X} {ε : ℝ} {m : ℕ}
    (hm : HasGapShadowing f ε (fun _ ↦ m)) (L : List (X × ℕ × ℕ)) (hL_ne : L ≠ [])
    (hle : ∀ p ∈ L, p.2.1 ≤ p.2.2)
    (hchain : L.IsChain fun p q ↦ p.2.2 < q.2.1 ∧ p.2.2 + m ≤ q.2.1) :
    ∃ z : X, ∀ p ∈ L, ∀ t : ℕ, p.2.1 ≤ t → t ≤ p.2.2 →
      dist (f^[t] z) (f^[t - p.2.1] p.1) < ε := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
  let x : Fin L.length → X := fun j ↦ L[j].1
  let a : Fin L.length → ℕ := fun j ↦ L[j].2.1
  let b : Fin L.length → ℕ := fun j ↦ L[j].2.2
  have hab : ∀ j : Fin L.length, a j ≤ b j := fun j ↦ hle L[j] (List.getElem_mem _)
  have hgap : ∀ (j : ℕ) (hj : j + 1 < L.length),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + m ≤ a ⟨j + 1, hj⟩ :=
    fun j hj ↦ List.isChain_iff_getElem.mp hchain j hj
  obtain ⟨z, hz⟩ := hm L.length hpos x a b hab hgap
  refine ⟨z, fun p hp t ht1 ht2 ↦ ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
  exact hz ⟨idx, hidx⟩ t ht1 ht2

/-- Under `HasGapShadowing f ε (fun _ ↦ G.m)` and valid schedule bounds, every cylinder
shadowing set `cylinderShadowSet G f ε y w` is nonempty. -/
theorem nonempty_cylinderShadowSet (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X)
    (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty) :
    ∀ (k : ℕ) (w : G.Prefix k), (cylinderShadowSet G f ε y w).Nonempty := by
  intro k w
  cases k with
  | zero =>
    obtain ⟨x₀, _⟩ := hS 0
    refine ⟨x₀, ?_⟩
    rw [mem_cylinderShadowSet_iff]
    intro i
    exact Fin.elim0 i
  | succ k =>
    let L := levelIntervals G f y (k + 1) w
    have hL_ne : L ≠ [] := by
      intro hnil
      dsimp only [L] at hnil
      unfold levelIntervals at hnil
      rw [List.flatMap_eq_nil_iff] at hnil
      have hrow := hnil ⟨0, Nat.succ_pos k⟩ (List.mem_finRange _)
      rw [List.flatMap_eq_nil_iff] at hrow
      have h0 : (0 : ℕ) < G.N 0 := hN 0
      exact blockIntervals_ne_nil G f y 0 (G.blockStart 0 0) (w ⟨0, Nat.succ_pos k⟩ ⟨0, h0⟩).1
        (hrow ⟨0, h0⟩ (List.mem_finRange _))
    obtain ⟨z, hz⟩ := shadow_list hm L hL_ne (levelIntervals_bounds hM hn)
      (isChain_levelIntervals hM hn hN)
    refine ⟨z, ?_⟩
    rw [mem_cylinderShadowSet_iff]
    intro i j
    have hblock_sub : ∀ p ∈ blockIntervals G f y i.1 (G.blockStart i.1 j.1) (w i j).1, p ∈ L := by
      intro p hp
      dsimp only [L]
      unfold levelIntervals
      rw [List.mem_flatMap]
      exact ⟨i, List.mem_finRange _, List.mem_flatMap.mpr ⟨j, List.mem_finRange _, hp⟩⟩
    rw [mem_blockShadowSet_iff]
    refine ⟨fun r hr s hs ↦ ?_, fun r hr ↦ ?_⟩
    · have hp := hblock_sub _ (mem_blockIntervals_chunk f y i.1 (G.blockStart i.1 j.1) (w i j).1
        hM (hn i.1) hr)
      have h1 : G.blockStart i.1 j.1 + G.chunkRelStart r ≤
          G.blockStart i.1 j.1 + G.chunkRelStart r + s := Nat.le_add_right _ _
      have h2 : G.blockStart i.1 j.1 + G.chunkRelStart r + s ≤
          G.blockStart i.1 j.1 + G.chunkRelStart r + G.chunkLen i.1 r - 1 := by omega
      have hstep := hz _ hp (G.blockStart i.1 j.1 + G.chunkRelStart r + s) h1 h2
      have hsub : G.blockStart i.1 j.1 + G.chunkRelStart r + s -
          (G.blockStart i.1 j.1 + G.chunkRelStart r) = s := by omega
      rw [hsub, ← Function.iterate_add_apply,
        show s + r * G.M = r * G.M + s by ring] at hstep
      rw [← Function.iterate_add_apply,
        show G.chunkRelStart r + s + G.blockStart i.1 j.1 =
          G.blockStart i.1 j.1 + G.chunkRelStart r + s by ring]
      exact hstep
    · have hp := hblock_sub _ (mem_blockIntervals_marker G f y i.1 (G.blockStart i.1 j.1)
        (w i j).1 hr)
      have hstep := hz _ hp (G.blockStart i.1 j.1 + G.markerRelPos r) le_rfl le_rfl
      rw [Nat.sub_self, Function.iterate_zero_apply] at hstep
      rw [← Function.iterate_add_apply,
        show G.markerRelPos r + G.blockStart i.1 j.1 =
          G.blockStart i.1 j.1 + G.markerRelPos r by ring]
      exact hstep

/-- Chosen shadowing point `z(w) ∈ cylinderShadowSet G f ε y w` for a finite word `w : G.Prefix k`.
-/
noncomputable def moranWitness (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X)
    (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty) {k : ℕ} (w : G.Prefix k) : X :=
  (nonempty_cylinderShadowSet G f ε y hm hM hn hN hS k w).some

/-- Every chosen witness `moranWitness` lies in `cylinderShadowSet G f ε y w`. -/
lemma moranWitness_mem (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X)
    (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty) {k : ℕ} (w : G.Prefix k) :
    moranWitness G f ε y hm hM hn hN hS w ∈ cylinderShadowSet G f ε y w := by
  exact (nonempty_cylinderShadowSet G f ε y hm hM hn hN hS k w).some_mem

/-- On a compact space, `moranFractal G f ε y` is nonempty whenever every `moranLevel G f ε y k`
contains a witness. -/
theorem nonempty_moranFractal [CompactSpace X] (G : MoranSchedule X) (f : X → X) (ε : ℝ)
    (y : X) (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty) :
    (moranFractal G f ε y).Nonempty := by
  rw [moranFractal_def]
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (moranLevel G f ε y) (fun k ↦ moranLevel_antitone G f ε y (Nat.le_succ k))
    (fun k ↦ ?_) (isClosed_moranLevel G f ε y 0).isCompact (isClosed_moranLevel G f ε y)
  let w : G.Prefix k := fun i _ ↦ ⟨(hS i.1).choose, (hS i.1).choose_spec⟩
  exact ⟨moranWitness G f ε y hm hM hn hN hS w, mem_moranLevel_iff.mpr
    ⟨w, subset_closure (moranWitness_mem G f ε y hm hM hn hN hS w)⟩⟩

end Shadowing

section OrbitAvoidance

variable {X : Type*}

private lemma exists_level_and_block_of_lt {G : MoranSchedule X} (hM : 1 ≤ G.M)
    (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i) (j : ℕ) :
    ∃ i : ℕ, ∃ l : Fin (G.N i),
      G.blockStart i l.1 ≤ j ∧ j < G.blockStart i l.1 + G.hatLen i + G.m := by
  have hj_lt : j < G.levelTime (j + 1) := by
    have hge := G.levelTime_ge (k := j + 1) hM hn hN; omega
  classical
  have hex : ∃ k : ℕ, j < G.levelTime k := ⟨j + 1, hj_lt⟩
  let k' := Nat.find hex
  have hk'_lt : j < G.levelTime k' := Nat.find_spec hex
  have hk'_pos : 0 < k' := by
    rcases k'.eq_zero_or_pos with h0 | hp
    · rw [h0, MoranSchedule.levelTime_zero] at hk'_lt; omega
    · exact hp
  let i := k' - 1
  have hi_le : G.levelTime i ≤ j := by
    by_contra! hlt; exact Nat.find_min hex (by omega : i < k') hlt
  have hi_lt : j < G.levelTime (i + 1) := by rwa [show i + 1 = k' by omega]
  rw [MoranSchedule.levelTime_succ] at hi_lt
  have hstep_pos : 0 < G.hatLen i + G.m := by have := G.two_le_hatLen hM (hn i); omega
  let l_nat := (j - G.levelTime i) / (G.hatLen i + G.m)
  have hl_lt : l_nat < G.N i := (Nat.div_lt_iff_lt_mul hstep_pos).mpr (by omega)
  have hdiv : l_nat * (G.hatLen i + G.m) ≤ j - G.levelTime i := Nat.div_mul_le_self _ _
  have hlt_rem : j - G.levelTime i < l_nat * (G.hatLen i + G.m) + (G.hatLen i + G.m) := by
    have := Nat.lt_div_mul_add hstep_pos (a := j - G.levelTime i); omega
  refine ⟨i, ⟨l_nat, hl_lt⟩, ?_, ?_⟩ <;> dsimp only <;>
    rw [MoranSchedule.blockStart_def] <;> omega

private lemma exists_marker_within_horizon (G : MoranSchedule X) (hM : 1 ≤ G.M)
    (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i) (j : ℕ) :
    ∃ k : ℕ, ∃ (i : Fin k) (l : Fin (G.N i.1)) (r : ℕ), r < G.chunks i.1 - 1 ∧
      j ≤ G.blockStart i.1 l.1 + G.markerRelPos r ∧
      G.blockStart i.1 l.1 + G.markerRelPos r < j + (2 * G.M + 3 * G.m + 1) := by
  obtain ⟨i, l, hlo, hhi⟩ := exists_level_and_block_of_lt hM hn hN j
  let offset := j - G.blockStart i l.1
  have hoffset_lt : offset < G.hatLen i + G.m := by omega
  have h2c : 2 ≤ G.chunks i := G.two_le_chunks hM (hn i)
  by_cases hlast : offset ≤ G.markerRelPos (G.chunks i - 2)
  · by_cases hfirst : offset ≤ G.markerRelPos 0
    · refine ⟨i + 1, ⟨i, Nat.lt_succ_self i⟩, l, 0, by dsimp; omega, by dsimp; omega, ?_⟩
      dsimp only; rw [MoranSchedule.markerRelPos_def, Nat.zero_mul, zero_add] at hfirst ⊢; omega
    · let P := G.M + 2 * G.m + 1
      have hP_pos : 0 < P := by omega
      have h0 : G.M + G.m < offset := by
        rw [MoranSchedule.markerRelPos_def, Nat.zero_mul, zero_add] at hfirst
        exact lt_of_not_ge hfirst
      let d := offset - (G.M + G.m) - 1
      let r := d / P + 1
      have hd_lt : d < (G.chunks i - 2) * P := by
        rw [MoranSchedule.markerRelPos_def] at hlast
        change offset - (G.M + G.m) - 1 < (G.chunks i - 2) * (G.M + 2 * G.m + 1); omega
      have hr_lt : r < G.chunks i - 1 := by
        have hq : d / P < G.chunks i - 2 := (Nat.div_lt_iff_lt_mul hP_pos).mpr hd_lt; omega
      have hmul1 : (d / P) * P ≤ d := Nat.div_mul_le_self d P
      have hmul2 : d < (d / P) * P + P := Nat.lt_div_mul_add hP_pos
      have hrP : r * P = (d / P) * P + P := by dsimp only [r]; ring
      have hmark_lt : offset ≤ G.markerRelPos r := by
        rw [MoranSchedule.markerRelPos_def]; change offset ≤ r * P + G.M + G.m; rw [hrP]; omega
      have hmark_gap : G.markerRelPos r < offset + P := by
        rw [MoranSchedule.markerRelPos_def]; change r * P + G.M + G.m < offset + P; rw [hrP]; omega
      refine ⟨i + 1, ⟨i, Nat.lt_succ_self i⟩, l, r, hr_lt, by dsimp; omega, ?_⟩
      dsimp only; omega
  · push Not at hlast
    have hcm := G.le_chunks_mul (i := i) hM
    have hhat_sub : G.hatLen i - G.markerRelPos (G.chunks i - 2) ≤ G.M + G.m + 1 := by
      rw [MoranSchedule.hatLen_def, MoranSchedule.markerRelPos_def]
      have hsplit : G.chunks i - 1 = (G.chunks i - 2) + 1 := by omega
      have h1 : (G.chunks i - 2) * (G.M + 2 * G.m + 1) + (2 * G.m + 1) =
          (G.chunks i - 2) * G.M + (G.chunks i - 1) * (2 * G.m + 1) := by rw [hsplit]; ring
      have hle_mul : G.n i ≤ (G.chunks i - 2) * G.M + 2 * G.M := by
        have hc : G.chunks i = (G.chunks i - 2) + 2 := by omega
        rw [hc, add_mul] at hcm; exact hcm
      omega
    have h2c_next : ∀ i', 2 ≤ G.chunks i' := fun i' ↦ G.two_le_chunks hM (hn i')
    by_cases hl_succ : l.1 + 1 < G.N i
    · have hnext : G.blockStart i (l.1 + 1) = G.blockStart i l.1 + G.hatLen i + G.m := by
        rw [MoranSchedule.blockStart_def, MoranSchedule.blockStart_def, add_mul, one_mul]; omega
      refine ⟨i + 1, ⟨i, Nat.lt_succ_self i⟩, ⟨l.1 + 1, hl_succ⟩, 0, ?_, ?_, ?_⟩ <;> dsimp only
      · have h2ci := h2c_next i; omega
      · rw [hnext, MoranSchedule.markerRelPos_def]; omega
      · rw [hnext, MoranSchedule.markerRelPos_def]; omega
    · have hl_eq : l.1 + 1 = G.N i := by omega
      have hNmul : G.N i * (G.hatLen i + G.m) = (l.1 + 1) * (G.hatLen i + G.m) :=
        congrArg (· * (G.hatLen i + G.m)) hl_eq.symm
      have hnext : G.blockStart (i + 1) 0 = G.blockStart i l.1 + G.hatLen i + G.m := by
        rw [MoranSchedule.blockStart_def, MoranSchedule.levelTime_succ, zero_mul, add_zero,
          MoranSchedule.blockStart_def, hNmul, add_mul, one_mul]; omega
      refine ⟨i + 2, ⟨i + 1, Nat.lt_succ_self (i + 1)⟩, ⟨0, hN (i + 1)⟩, 0, ?_, ?_, ?_⟩ <;>
        dsimp only
      · have h2ci := h2c_next (i + 1); omega
      · rw [hnext, MoranSchedule.markerRelPos_def]; omega
      · rw [hnext, MoranSchedule.markerRelPos_def]; omega

variable [PseudoMetricSpace X]

/-- On a pseudometric space, if `x ∈ closure (cylinderShadowSet G f ε y w)` under continuous `f`,
then the iterate distances at block markers are at most `ε`. -/
lemma dist_marker_le_of_mem_closure_cylinderShadowSet {f : X → X} (hf : Continuous f)
    {G : MoranSchedule X} {ε : ℝ} {y : X} {k : ℕ} {w : G.Prefix k} {x : X}
    (hx : x ∈ closure (cylinderShadowSet G f ε y w)) (i : Fin k) (l : Fin (G.N i))
    {r : ℕ} (hr : r < G.chunks i - 1) :
    dist (f^[G.blockStart i l + G.markerRelPos r] x) y ≤ ε := by
  have hsub : cylinderShadowSet G f ε y w ⊆
      {z : X | dist (f^[G.blockStart i l + G.markerRelPos r] z) y ≤ ε} := fun z hz ↦ by
    rw [mem_cylinderShadowSet_iff] at hz
    have hz' := (mem_blockShadowSet_iff.mp (hz i l)).2 r hr
    rw [← Function.iterate_add_apply,
      show G.markerRelPos r + G.blockStart i l = G.blockStart i l + G.markerRelPos r by ring]
      at hz'
    exact hz'.le
  have hclosed : IsClosed {z : X | dist (f^[G.blockStart i l + G.markerRelPos r] z) y ≤ ε} :=
    isClosed_le ((hf.iterate _).dist continuous_const) continuous_const
  exact closure_minimal hsub hclosed hx

/-- **Orbit avoidance**: for continuous `f` and `0 < ε` on a `MoranSchedule` with `1 ≤ G.M`,
`G.M < G.n i`, and `1 ≤ G.N i`, if every iterate of `z₀` stays at distance at least `2 * ε` from
`y`, then every point of `moranFractal G f ε y` lies in `nonDenseOrbitSet f z₀`. -/
theorem moranFractal_subset_nonDenseOrbitSet {f : X → X} (hf : Continuous f)
    {G : MoranSchedule X} {ε : ℝ} (hε : 0 < ε) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hN : ∀ i, 1 ≤ G.N i) {y z₀ : X} (hy : ∀ q : ℕ, 2 * ε ≤ dist y (f^[q] z₀)) :
    moranFractal G f ε y ⊆ nonDenseOrbitSet f z₀ := by
  intro x hx
  refine mem_nonDenseOrbitSet_of_disjoint_bowenBall hf (2 * G.M + 3 * G.m + 1) hε fun j hj ↦ ?_
  obtain ⟨k, i, l, r, hr, hge, hlt⟩ := exists_marker_within_horizon G hM hn hN j
  let q := G.blockStart i.1 l.1 + G.markerRelPos r - j
  have hq_lt : q < 2 * G.M + 3 * G.m + 1 := by omega
  have hq_add : q + j = G.blockStart i.1 l.1 + G.markerRelPos r := by omega
  rw [mem_moranFractal_iff] at hx
  obtain ⟨w, hw⟩ := mem_moranLevel_iff.mp (hx k)
  have hdist_mark := dist_marker_le_of_mem_closure_cylinderShadowSet hf hw i l hr
  have hdist_bow := hj q hq_lt
  rw [← Function.iterate_add_apply, hq_add] at hdist_bow
  have htri : dist y (f^[q] z₀) < 2 * ε := by
    linarith [dist_triangle_left y (f^[q] z₀) (f^[G.blockStart i.1 l.1 + G.markerRelPos r] x)]
  exact not_lt_of_ge (hy q) htri

end OrbitAvoidance

section LevelSeparation

variable {X : Type*} [PseudoMetricSpace X]

/-- **Blockwise separation**: if `1 ≤ G.M`, `G.M < G.n i`, every `G.S i` is
`(G.n i, 7 * ε)`-separated, `z₁ ∈ cylinderShadowSet G f ε y w₁`,
`z₂ ∈ cylinderShadowSet G f ε y w₂`, and `w₁` differs from `w₂` at `(i, l)`, then `z₁` and `z₂`
separate strictly by more than `5 * ε` before time `G.blockStart i l + G.hatLen i`. -/
theorem exists_lt_blockEnd_five_mul_lt_dist {f : X → X} {G : MoranSchedule X} {ε : ℝ} {y : X}
    (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i))
    {k : ℕ} {w₁ w₂ : G.Prefix k}
    {z₁ z₂ : X} (hz₁ : z₁ ∈ cylinderShadowSet G f ε y w₁)
    (hz₂ : z₂ ∈ cylinderShadowSet G f ε y w₂)
    {i : Fin k} {l : Fin (G.N i)} (hne : w₁ i l ≠ w₂ i l) :
    ∃ τ < G.blockStart i l + G.hatLen i, 5 * ε < dist (f^[τ] z₁) (f^[τ] z₂) := by
  have hcoe_ne : (w₁ i l).1 ≠ (w₂ i l).1 := Subtype.coe_ne_coe.mpr hne
  obtain ⟨t, ht, h7⟩ := (hS_sep i).2 (Finset.mem_coe.mpr (w₁ i l).2)
    (Finset.mem_coe.mpr (w₂ i l).2) hcoe_ne
  obtain ⟨r, hr, s, hs, hrs⟩ := G.chunk_decompose hM ht
  refine ⟨G.blockStart i l + G.chunkRelStart r + s, ?_, ?_⟩
  · have := G.chunk_end_lt_hatLen hM (hn i) hr hs
    omega
  · rw [mem_cylinderShadowSet_iff] at hz₁ hz₂
    have d1 := (mem_blockShadowSet_iff.mp (hz₁ i l)).1 r hr s hs
    have d2 := (mem_blockShadowSet_iff.mp (hz₂ i l)).1 r hr s hs
    rw [hrs, ← Function.iterate_add_apply,
      show G.chunkRelStart r + s + G.blockStart i l =
        G.blockStart i l + G.chunkRelStart r + s by ring] at d1 d2
    linarith [h7, d1, d2, dist_comm (f^[G.blockStart i l + G.chunkRelStart r + s] z₁)
        (f^[t] (w₁ i l).1),
      dist_triangle (f^[t] (w₁ i l).1)
        (f^[G.blockStart i l + G.chunkRelStart r + s] z₁) (f^[t] (w₂ i l).1),
      dist_triangle (f^[G.blockStart i l + G.chunkRelStart r + s] z₁)
        (f^[G.blockStart i l + G.chunkRelStart r + s] z₂) (f^[t] (w₂ i l).1)]

private lemma dist_iterate_le_bowenDist' {f : X → X} {n τ : ℕ} (hτ : τ < n) (x y : X) :
    dist (f^[τ] x) (f^[τ] y) ≤ bowenDist f n x y := by
  cases n with
  | zero => exact absurd hτ (Nat.not_lt_zero τ)
  | succ m =>
    rw [bowenDist_succ]
    exact Finset.le_sup' (fun j : Fin (m + 1) ↦ dist (f^[(j : ℕ)] x) (f^[(j : ℕ)] y))
      (Finset.mem_univ ⟨τ, hτ⟩)

/-- Any two points shadowing distinct words `w₁ ≠ w₂ : G.Prefix k` satisfy
`5 * ε < bowenDist f (G.levelTime k) z₁ z₂`. -/
theorem bowenDist_gt_five_mul_of_ne {f : X → X} {G : MoranSchedule X} {ε : ℝ} {y : X}
    (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i))
    {k : ℕ} {w₁ w₂ : G.Prefix k} (hne : w₁ ≠ w₂)
    {z₁ z₂ : X} (hz₁ : z₁ ∈ cylinderShadowSet G f ε y w₁)
    (hz₂ : z₂ ∈ cylinderShadowSet G f ε y w₂) :
    5 * ε < bowenDist f (G.levelTime k) z₁ z₂ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hi
  obtain ⟨τ, hτ_end, hdist⟩ :=
    exists_lt_blockEnd_five_mul_lt_dist hM hn hS_sep hz₁ hz₂ hl
  have hτ_lvl : τ < G.levelTime k := by
    have h1 := G.blockStart_add_hatLen_le_levelTime_succ l.2
    have h2 : G.levelTime (i.1 + 1) ≤ G.levelTime k := G.levelTime_mono i.2
    omega
  exact hdist.trans_le (dist_iterate_le_bowenDist' hτ_lvl z₁ z₂)

/-- On a pseudometric space under continuous `f`, distinct level-`k` prefixes have disjoint closed
cylinder shadows `closure (cylinderShadowSet G f ε y w)` whenever `0 < ε`. -/
theorem disjoint_closure_cylinderShadowSet {f : X → X} (hf : Continuous f)
    {G : MoranSchedule X} {ε : ℝ} {y : X} (hε : 0 < ε) (hM : 1 ≤ G.M)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i))
    {k : ℕ} {w₁ w₂ : G.Prefix k} (hne : w₁ ≠ w₂) :
    Disjoint (closure (cylinderShadowSet G f ε y w₁))
      (closure (cylinderShadowSet G f ε y w₂)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hi
  have hcoe_ne : (w₁ i l).1 ≠ (w₂ i l).1 := Subtype.coe_ne_coe.mpr hl
  obtain ⟨t, ht, h7⟩ := (hS_sep i).2 (Finset.mem_coe.mpr (w₁ i l).2)
    (Finset.mem_coe.mpr (w₂ i l).2) hcoe_ne
  obtain ⟨r, hr, s, hs, hrs⟩ := G.chunk_decompose hM ht
  let τ := G.blockStart i l + G.chunkRelStart r + s
  have hle_of : ∀ (w : G.Prefix k), x ∈ closure (cylinderShadowSet G f ε y w) →
      dist (f^[τ] x) (f^[t] (w i l).1) ≤ ε := fun w hx ↦ by
    have hsub : cylinderShadowSet G f ε y w ⊆
        {z : X | dist (f^[τ] z) (f^[t] (w i l).1) ≤ ε} := fun z hz ↦ by
      have hz' := (mem_blockShadowSet_iff.mp ((mem_cylinderShadowSet_iff.mp hz) i l)).1 r hr s hs
      rw [hrs, ← Function.iterate_add_apply,
        show G.chunkRelStart r + s + G.blockStart i l = τ by ring] at hz'
      exact hz'.le
    have hclosed : IsClosed {z : X | dist (f^[τ] z) (f^[t] (w i l).1) ≤ ε} :=
      isClosed_le ((hf.iterate τ).dist continuous_const) continuous_const
    exact closure_minimal hsub hclosed hx
  have d1 := hle_of w₁ hx₁
  have d2 := hle_of w₂ hx₂
  have htri : dist (f^[t] (w₁ i l).1) (f^[t] (w₂ i l).1) ≤ 2 * ε := by
    rw [dist_comm (f^[τ] x)] at d1
    linarith [dist_triangle (f^[t] (w₁ i l).1) (f^[τ] x) (f^[t] (w₂ i l).1)]
  linarith

/-- Level witnesses `moranWitness ... w` are injective in `w : G.Prefix k` when `0 < ε`. -/
theorem moranWitness_inj {f : X → X} {G : MoranSchedule X} {ε : ℝ} {y : X}
    (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hε : 0 < ε) (hM : 1 ≤ G.M)
    (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i)) (k : ℕ) :
    Function.Injective (moranWitness G f ε y hm hM hn hN hS (k := k)) := by
  intro w₁ w₂ heq
  by_contra hne
  have h5 := bowenDist_gt_five_mul_of_ne hM hn hS_sep hne
    (moranWitness_mem G f ε y hm hM hn hN hS w₁)
    (moranWitness_mem G f ε y hm hM hn hN hS w₂)
  rw [heq, bowenDist_self] at h5
  linarith

/-- The range of `moranWitness` on `G.Prefix k` is strictly `(G.levelTime k, 5 * ε)`-separated in
the Bowen metric. -/
theorem isStrictBowenSeparated_range_moranWitness {f : X → X} {G : MoranSchedule X} {ε : ℝ}
    {y : X} (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hM : 1 ≤ G.M)
    (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i)) (k : ℕ) :
    IsStrictBowenSeparated f Set.univ (G.levelTime k) (5 * ε)
      (Set.range (moranWitness G f ε y hm hM hn hN hS (k := k))) := by
  refine ⟨Set.subset_univ _, fun z₁ hz₁ z₂ hz₂ hzne ↦ ?_⟩
  obtain ⟨w₁, rfl⟩ := hz₁
  obtain ⟨w₂, rfl⟩ := hz₂
  have hwne : w₁ ≠ w₂ := fun h ↦ hzne (congrArg _ h)
  exact bowenDist_gt_five_mul_of_ne hM hn hS_sep hwne
    (moranWitness_mem G f ε y hm hM hn hN hS w₁)
    (moranWitness_mem G f ε y hm hM hn hN hS w₂)

end LevelSeparation

end Papers.arxiv_2306_05005
