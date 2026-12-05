module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Earnest Akofor, "On Quasiconvexity of
   Precompact-Subset Spaces", arXiv:2308.07725, https://arxiv.org/abs/2308.07725, DOI:
   https://doi.org/10.1007/s41478-024-00827-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07725.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Representation of Lipschitz Paths in Compact Hyperspaces

This module establishes component path extraction and maximal path representations for Lipschitz
paths in the compact hyperspace `NonemptyCompacts X`, together with the endpoint-relation versus
index-set cardinality witness on `ℝ²` and the no-nonconstant-rectifiable-path corollary.

## Main declarations
- `exists_lipschitzPath_mem_of_nonemptyCompacts`,
  `exists_lipschitzPath_mem_of_nonemptyCompacts_target`,
  `exists_lipschitzPath_mem_of_nonemptyCompacts_at`,
  `exists_lipschitzPath_mem_of_compacts_subspace`: component extraction for Lipschitz paths in
  `NonemptyCompacts X` and its subspaces.
- `exists_maximal_lipschitzPaths_of_nonemptyCompacts`,
  `isLipschitzXConnected_of_nonemptyCompacts_path`: maximal Lipschitz path representation in
  `NonemptyCompacts X` and bridge to `IsLipschitzXConnected`.
- `indexSetCounterexamplePath`, `indexSetCounterexamplePath_isQuasigeodesicPath`,
  `indexSetCounterexamplePath_not_mem_geodesicPaths`,
  `indexSetCounterexamplePath_infinite_repr`, `indexSetCounterexamplePathSup`,
  `indexSetCounterexamplePathSup_mem_geodesicPaths`,
  `indexSetCounterexamplePathSup_infinite_repr`: separation witnesses showing that a representing
  path family must be infinite while every endpoint relation in `A ×ˢ B` has cardinality `1`.
- `no_nonconstant_rectifiable_nonemptyCompacts`: nonexistence of nonconstant rectifiable paths in
  `NonemptyCompacts X` when `X` has no nonconstant rectifiable paths.

## Source correspondence
- `main.tex`: Section 3 (`\label{QGeodComp}`, and the nonconstant rectifiable path remark at
  line 574).

## Formalization Notes
- **`IndexSetrmk` metric and cardinality clarifications**: `\label{IndexSetrmk}` states that
  `t ↦ {t} × [0, min t (1 - t)]` is a geodesic in `K(ℝ²)` from `{(0, 0)}` to `{(1, 0)}` and that
  the index set `Γ` need not have the cardinality of a subset of `A × B`. Under the Euclidean
  `ℓ²` metric (`EuclideanSpace ℝ (Fin 2)`), this path is a `√2`-quasigeodesic (`L = √2`) rather
  than a `1`-geodesic (`dist_H (γ 0) (γ (1/2)) = 1 / √2 > 1 / 2`), whereas under the `ℓ^∞`
  metric (`ℝ × ℝ`) it is a `1`-geodesic. Moreover, a countable dense family of paths can represent
  the path via closure; the actual cardinality obstruction is that `R ⊆ A ×ˢ B` is a singleton
  while any representing family `S` must be infinite (`S.Infinite`, hence not subsingleton). -/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2308_07725

/-! ### Component Path Extraction in `NonemptyCompacts X` -/

section ComponentExtraction

private lemma exists_mem_dist_le_of_lipschitzWith {X : Type*} [MetricSpace X] {L : ℝ}
    (hL : 0 ≤ L) {γ : C(I, NonemptyCompacts X)} (hγ : LipschitzWith L.toNNReal γ)
    (u v : I) {x : X} (hx : x ∈ γ u) :
    ∃ y ∈ γ v, dist x y ≤ L * dist u v := by
  have hfin : Metric.hausdorffEDist ((γ u : NonemptyCompacts X) : Set X) (γ v : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (γ u).nonempty (γ v).nonempty
      (γ u).isCompact.isBounded (γ v).isCompact.isBounded
  obtain ⟨y, hy, hinf⟩ := (γ v).isCompact.exists_infDist_eq_dist (γ v).nonempty x
  have hle : dist x y ≤ dist (γ u) (γ v) := by
    rw [← hinf, TopologicalSpace.NonemptyCompacts.dist_eq]
    exact Metric.infDist_le_hausdorffDist_of_mem hx hfin
  exact ⟨y, hy, hle.trans (by simpa only [Real.coe_toNNReal L hL] using hγ.dist_le_mul u v)⟩

private noncomputable def dyadicPt (k : ℕ) (j : Fin (2 ^ k + 1)) : I :=
  ⟨(j : ℝ) / (2 ^ k : ℝ), div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.isLt) (by positivity)⟩

private lemma dyadicPt_zero (k : ℕ) : dyadicPt k 0 = 0 := Subtype.ext (by simp [dyadicPt])

private lemma dyadicPt_injective (k : ℕ) : Function.Injective (dyadicPt k) := by
  intro j₁ j₂ h
  have hne : (2 ^ k : ℝ) ≠ 0 := by positivity
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hne
    ((div_eq_div_iff hne hne).mp (congrArg Subtype.val h))))

private lemma dyadicPt_refine {k m : ℕ} (hkm : k ≤ m) (j : Fin (2 ^ k + 1)) :
    ∃ j' : Fin (2 ^ m + 1), dyadicPt m j' = dyadicPt k j := by
  have hj_le : (j : ℕ) * 2 ^ (m - k) ≤ 2 ^ m :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)).trans_eq
      (by rw [← pow_add, Nat.add_sub_of_le hkm])
  refine ⟨⟨(j : ℕ) * 2 ^ (m - k), Nat.lt_succ_of_le hj_le⟩, Subtype.ext ?_⟩
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  simp only [dyadicPt, Nat.cast_mul, Nat.cast_pow, hpow]
  exact mul_div_mul_right _ _ (by positivity)

private noncomputable def dyadicI : Set I := ⋃ k : ℕ, range (dyadicPt k)

private lemma dense_dyadicI : Dense dyadicI := by
  rw [Metric.dense_iff]
  intro t r hr
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  have hk_div : (1 : ℝ) / (2 ^ k : ℝ) < r := by simpa only [one_div, inv_pow] using hk
  let j : ℕ := Nat.floor ((t : ℝ) * (2 ^ k : ℝ))
  have hj_le : j ≤ 2 ^ k := Nat.floor_le_of_le
    (by exact_mod_cast mul_le_of_le_one_left (by positivity) t.2.2)
  let jf : Fin (2 ^ k + 1) := ⟨j, Nat.lt_succ_of_le hj_le⟩
  refine ⟨dyadicPt k jf, ?_, mem_iUnion.mpr ⟨k, jf, rfl⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  have hpos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hlo : (dyadicPt k jf : ℝ) ≤ (t : ℝ) :=
    (div_le_iff₀ hpos).mpr (Nat.floor_le (mul_nonneg t.2.1 (by positivity)))
  have hhi : (t : ℝ) - (dyadicPt k jf : ℝ) < 1 / (2 ^ k : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((t : ℝ) * (2 ^ k : ℝ))
    rw [show (dyadicPt k jf : ℝ) = (j : ℝ) / (2 ^ k : ℝ) from rfl,
      sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpos]
    linarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact hhi.trans hk_div

private noncomputable def dyadicPtNat (k i : ℕ) : I :=
  dyadicPt k ⟨min i (2 ^ k), Nat.lt_succ_of_le (min_le_right _ _)⟩

private noncomputable def dyadicChain {X : Type*} [MetricSpace X] {L : ℝ} (hL : 0 ≤ L)
    {γ : C(I, NonemptyCompacts X)} (hγ : LipschitzWith L.toNNReal γ)
    {a : X} (ha : a ∈ γ 0) (k : ℕ) :
    (i : ℕ) → {x : X // x ∈ γ (dyadicPtNat k i)}
  | 0 => ⟨a, by simpa only [dyadicPtNat, Nat.zero_min, Fin.zero_eta, dyadicPt_zero] using ha⟩
  | i + 1 =>
    let prev := dyadicChain hL hγ ha k i
    let h := exists_mem_dist_le_of_lipschitzWith hL hγ
      (dyadicPtNat k i) (dyadicPtNat k (i + 1)) prev.2
    ⟨h.choose, h.choose_spec.1⟩

private lemma dyadicChain_dist_le_of_le {X : Type*} [MetricSpace X] {L : ℝ} (hL : 0 ≤ L)
    {γ : C(I, NonemptyCompacts X)} (hγ : LipschitzWith L.toNNReal γ)
    {a : X} (ha : a ∈ γ 0) (k : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 ^ k) :
    dist (dyadicChain hL hγ ha k i : X) (dyadicChain hL hγ ha k j : X) ≤
      L * (((j : ℝ) - i) / (2 ^ k : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ m ih =>
    have hm : i + m ≤ 2 ^ k := by omega
    have hj' : i + m + 1 ≤ 2 ^ k := by omega
    have hstep : dist (dyadicChain hL hγ ha k (i + m) : X)
        (dyadicChain hL hγ ha k (i + m + 1) : X) ≤
        L * dist (dyadicPtNat k (i + m)) (dyadicPtNat k (i + m + 1)) :=
      (exists_mem_dist_le_of_lipschitzWith hL hγ (dyadicPtNat k (i + m))
        (dyadicPtNat k (i + m + 1)) (dyadicChain hL hγ ha k (i + m)).2).choose_spec.2
    have hdist_pt : dist (dyadicPtNat k (i + m)) (dyadicPtNat k (i + m + 1)) = 1 / (2 ^ k : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [dyadicPtNat, dyadicPt, Nat.min_eq_left hm, Nat.min_eq_left hj', Nat.cast_add,
        Nat.cast_one]
      rw [show ((i : ℝ) + m) / (2 ^ k : ℝ) - ((i : ℝ) + m + 1) / (2 ^ k : ℝ) =
        -(1 / (2 ^ k : ℝ)) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [hdist_pt] at hstep
    calc
      dist (dyadicChain hL hγ ha k i : X) (dyadicChain hL hγ ha k (i + (m + 1)) : X)
        ≤ dist (dyadicChain hL hγ ha k i : X) (dyadicChain hL hγ ha k (i + m) : X) +
            dist (dyadicChain hL hγ ha k (i + m) : X)
              (dyadicChain hL hγ ha k (i + m + 1) : X) := dist_triangle _ _ _
      _ ≤ L * ((((i + m : ℕ) : ℝ) - i) / (2 ^ k : ℝ)) + L * (1 / (2 ^ k : ℝ)) :=
          add_le_add (ih (Nat.le_add_right i m) hm) hstep
      _ = L * ((((i + (m + 1) : ℕ) : ℝ) - i) / (2 ^ k : ℝ)) := by push_cast; ring

private lemma dyadicChain_lipschitz {X : Type*} [MetricSpace X] {L : ℝ} (hL : 0 ≤ L)
    {γ : C(I, NonemptyCompacts X)} (hγ : LipschitzWith L.toNNReal γ)
    {a : X} (ha : a ∈ γ 0) (k : ℕ) (i j : Fin (2 ^ k + 1)) :
    dist (dyadicChain hL hγ ha k i : X) (dyadicChain hL hγ ha k j : X) ≤
      L * dist (dyadicPt k i) (dyadicPt k j) := by
  wlog hij : (i : ℕ) ≤ j generalizing i j
  · rw [dist_comm, dist_comm (dyadicPt k i)]
    exact this j i (Nat.le_of_not_ge hij)
  have hle := dyadicChain_dist_le_of_le hL hγ ha k hij (Nat.le_of_lt_succ j.isLt)
  have hdist : dist (dyadicPt k i) (dyadicPt k j) = (((j : ℝ) - i) / (2 ^ k : ℝ)) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [dyadicPt]
    rw [← sub_div, abs_div, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)),
      abs_of_nonneg (by positivity)]
  rwa [hdist]

/-- Given an `L`-Lipschitz path `γ : C(I, NonemptyCompacts X)` (`0 ≤ L`) and an initial point
`a ∈ γ 0`, there exists an `L`-Lipschitz path `c : C(I, X)` starting at `a` with `c t ∈ γ t`
for all `t : I` (and `c 1 ∈ γ 1`). -/
theorem exists_lipschitzPath_mem_of_nonemptyCompacts {X : Type*} [MetricSpace X]
    {L : ℝ} (hL : 0 ≤ L) (γ : C(I, NonemptyCompacts X))
    (hγ : LipschitzWith L.toNNReal γ) {a : X} (ha : a ∈ γ 0) :
    ∃ c : C(I, X), LipschitzWith L.toNNReal c ∧ c 0 = a ∧ c 1 ∈ γ 1 ∧ ∀ t : I, c t ∈ γ t := by
  classical
  have hD_dense : Dense dyadicI := dense_dyadicI
  have hD_cnt : Countable dyadicI :=
    (Set.countable_iUnion fun k ↦ Set.countable_range _).to_subtype
  have h0D : (0 : I) ∈ dyadicI := mem_iUnion.mpr ⟨0, 0, dyadicPt_zero 0⟩
  let K : Set X := ⋃ C ∈ range γ, (C : Set X)
  have hK : IsCompact K :=
    NonemptyCompacts.isCompact_biUnion_coe_of_isCompact (isCompact_range γ.continuous)
  let g : (k : ℕ) → Fin (2 ^ k + 1) → X := fun k j ↦ (dyadicChain hL hγ ha k j : X)
  have hg_mem : ∀ (k : ℕ) (j : Fin (2 ^ k + 1)), g k j ∈ γ (dyadicPt k j) := fun k j ↦ by
    have hj_eq : dyadicPtNat k j = dyadicPt k j := by
      simp [dyadicPtNat, Nat.min_eq_left (Nat.le_of_lt_succ j.isLt)]
    exact hj_eq ▸ (dyadicChain hL hγ ha k j).2
  let f : ℕ → dyadicI → X := fun k d ↦
    if h : ∃ j : Fin (2 ^ k + 1), dyadicPt k j = d.1 then g k h.choose
    else (γ d.1).nonempty.some
  have hf_at : ∀ (k : ℕ) (j : Fin (2 ^ k + 1)) (hd : dyadicPt k j ∈ dyadicI),
      f k ⟨dyadicPt k j, hd⟩ = g k j := by
    intro k j hd; dsimp only [f]; split_ifs with h'
    · rw [dyadicPt_injective k h'.choose_spec]
    · exact False.elim (h' ⟨j, rfl⟩)
  have hf_mem : ∀ k (d : dyadicI), f k d ∈ γ d.1 := by
    intro k d; dsimp only [f]; split_ifs with h'
    · have hmem := hg_mem k h'.choose; rwa [h'.choose_spec] at hmem
    · exact (γ d.1).nonempty.some_mem
  have hfK : ∀ k (d : dyadicI), f k d ∈ K :=
    fun k d ↦ mem_biUnion (mem_range_self d.1) (hf_mem k d)
  obtain ⟨s, hs_mono, gLim, hgLimK, hgLim_tendsto⟩ :=
    exists_strictMono_forall_tendsto_of_countable hK.isSeqCompact f hfK
  have hgLim_lip : LipschitzWith L.toNNReal gLim := by
    refine LipschitzWith.of_dist_le' fun d₁ d₂ ↦ ?_
    obtain ⟨k₁, j₁, hj₁⟩ := mem_iUnion.mp d₁.2
    obtain ⟨k₂, j₂, hj₂⟩ := mem_iUnion.mp d₂.2
    have hev : ∀ᶠ n in atTop, dist (f (s n) d₁) (f (s n) d₂) ≤ L * dist d₁ d₂ := by
      rw [eventually_atTop]
      refine ⟨max k₁ k₂, fun n hn ↦ ?_⟩
      obtain ⟨j₁', hj₁'⟩ := dyadicPt_refine
        ((le_max_left k₁ k₂ |>.trans hn).trans (hs_mono.id_le n)) j₁
      obtain ⟨j₂', hj₂'⟩ := dyadicPt_refine
        ((le_max_right k₁ k₂ |>.trans hn).trans (hs_mono.id_le n)) j₂
      have hd₁ : d₁ = ⟨dyadicPt (s n) j₁', hj₁'.trans hj₁ ▸ d₁.2⟩ :=
        Subtype.ext (hj₁'.trans hj₁).symm
      have hd₂ : d₂ = ⟨dyadicPt (s n) j₂', hj₂'.trans hj₂ ▸ d₂.2⟩ :=
        Subtype.ext (hj₂'.trans hj₂).symm
      rw [hd₁, hf_at (s n) j₁', hd₂, hf_at (s n) j₂']
      exact by
        simpa only [Subtype.dist_eq] using
          (dyadicChain_lipschitz hL hγ ha (s n) j₁' j₂' :
            dist (g (s n) j₁') (g (s n) j₂') ≤ L * dist (dyadicPt (s n) j₁') (dyadicPt (s n) j₂'))
    simpa only [Real.coe_toNNReal L hL] using
      le_of_tendsto ((hgLim_tendsto d₁).dist (hgLim_tendsto d₂)) hev
  have hgLim_zero : gLim ⟨0, h0D⟩ = a := by
    have hconst : (fun n ↦ f (s n) ⟨0, h0D⟩) = fun _ ↦ a := funext fun n ↦ by
      have hd0 : (⟨0, h0D⟩ : dyadicI) = ⟨dyadicPt (s n) 0, (dyadicPt_zero (s n)).symm ▸ h0D⟩ :=
        Subtype.ext (dyadicPt_zero (s n)).symm
      rw [hd0, hf_at (s n) 0]; rfl
    exact tendsto_nhds_unique (hconst ▸ hgLim_tendsto ⟨0, h0D⟩) tendsto_const_nhds
  have hgLim_mem : ∀ d : dyadicI, gLim d ∈ γ d.1 := fun d ↦
    (γ d.1).isCompact.isClosed.mem_of_tendsto (hgLim_tendsto d)
      (Eventually.of_forall fun n ↦ hf_mem (s n) d)
  obtain ⟨cFun, hcFun_lip, -, hcFun_ext⟩ :=
    Metric.exists_lipschitzWith_extend_of_isCompact_of_dense hD_dense hK hgLim_lip hgLimK
  let c : C(I, X) := ⟨cFun, hcFun_lip.continuous⟩
  have hc_mem : ∀ t : I, c t ∈ γ t := by
    intro t
    obtain ⟨u, huD, hu_tendsto⟩ :=
      mem_closure_iff_seq_limit.mp (hD_dense.closure_eq ▸ mem_univ t)
    have hbound : ∀ n, Metric.infDist (c t) (γ t : Set X) ≤
        dist (γ (u n)) (γ t) + dist (c t) (c (u n)) := fun n ↦ by
      have htri := Metric.infDist_le_infDist_add_dist (x := c t) (y := c (u n)) (s := (γ t : Set X))
      have hfin : Metric.hausdorffEDist ((γ (u n) : NonemptyCompacts X) : Set X) (γ t : Set X) ≠
          ⊤ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (γ (u n)).nonempty (γ t).nonempty
            (γ (u n)).isCompact.isBounded (γ t).isCompact.isBounded
      have hcu_mem : c (u n) ∈ γ (u n) := by
        change cFun (⟨u n, huD n⟩ : dyadicI).1 ∈ γ (u n)
        rw [hcFun_ext ⟨u n, huD n⟩]; exact hgLim_mem ⟨u n, huD n⟩
      have hinf : Metric.infDist (c (u n)) (γ t : Set X) ≤ dist (γ (u n)) (γ t) := by
        rw [TopologicalSpace.NonemptyCompacts.dist_eq]
        exact Metric.infDist_le_hausdorffDist_of_mem hcu_mem hfin
      linarith
    have hγ_u : Tendsto (fun n ↦ γ (u n)) atTop (𝓝 (γ t)) :=
      γ.continuous.continuousAt.tendsto.comp hu_tendsto
    have hc_u : Tendsto (fun n ↦ c (u n)) atTop (𝓝 (c t)) :=
      c.continuous.continuousAt.tendsto.comp hu_tendsto
    have hγ_tend : Tendsto (fun n ↦ dist (γ (u n)) (γ t)) atTop (𝓝 0) := by
      simpa only [dist_self] using hγ_u.dist (tendsto_const_nhds (x := γ t))
    have hc_tend : Tendsto (fun n ↦ dist (c t) (c (u n))) atTop (𝓝 0) := by
      simpa only [dist_self] using (tendsto_const_nhds (x := c t)).dist hc_u
    have hzero_tend :
        Tendsto (fun n ↦ dist (γ (u n)) (γ t) + dist (c t) (c (u n))) atTop (𝓝 0) := by
      simpa only [add_zero] using hγ_tend.add hc_tend
    have hinf_le : Metric.infDist (c t) (γ t : Set X) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hzero_tend (Eventually.of_forall hbound)
    exact ((γ t).isCompact.isClosed.mem_iff_infDist_zero (γ t).nonempty).mpr
      (le_antisymm hinf_le Metric.infDist_nonneg)
  refine ⟨c, hcFun_lip, ?_, hc_mem 1, hc_mem⟩
  change cFun (⟨0, h0D⟩ : dyadicI).1 = a
  rw [hcFun_ext ⟨0, h0D⟩, hgLim_zero]

/-- Symmetric backward-endpoint component extraction for an `L`-Lipschitz path in
`NonemptyCompacts X`. -/
theorem exists_lipschitzPath_mem_of_nonemptyCompacts_target {X : Type*} [MetricSpace X]
    {L : ℝ} (hL : 0 ≤ L) (γ : C(I, NonemptyCompacts X))
    (hγ : LipschitzWith L.toNNReal γ) {b : X} (hb : b ∈ γ 1) :
    ∃ c : C(I, X), LipschitzWith L.toNNReal c ∧ c 0 ∈ γ 0 ∧ c 1 = b ∧ ∀ t : I, c t ∈ γ t := by
  let rev : C(I, I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have hrev_lip : LipschitzWith 1 rev := LipschitzWith.of_dist_le_mul fun u v ↦ by
    simp only [rev, ContinuousMap.coe_mk, Subtype.dist_eq, Real.dist_eq, unitInterval.coe_symm_eq,
      NNReal.coe_one, one_mul]
    rw [show (1 - (u : ℝ)) - (1 - (v : ℝ)) = -((u : ℝ) - v) by ring, abs_neg]
  have hγ'_lip : LipschitzWith L.toNNReal (γ.comp rev) := by
    simpa only [ContinuousMap.coe_comp, mul_one] using hγ.comp hrev_lip
  have hb' : b ∈ (γ.comp rev) 0 := by
    change b ∈ γ (unitInterval.symm 0); rwa [unitInterval.symm_zero]
  obtain ⟨c', hc'_lip, hc'0, -, hc'_mem⟩ :=
    exists_lipschitzPath_mem_of_nonemptyCompacts hL (γ.comp rev) hγ'_lip hb'
  let c : C(I, X) := c'.comp rev
  refine ⟨c, by simpa only [c, ContinuousMap.coe_comp, mul_one] using hc'_lip.comp hrev_lip,
    ?_, ?_, fun t ↦ ?_⟩
  · change c' (unitInterval.symm 0) ∈ γ 0; rw [unitInterval.symm_zero]
    have hmem := hc'_mem 1
    change c' 1 ∈ γ (unitInterval.symm 1) at hmem
    rwa [unitInterval.symm_one] at hmem
  · change c' (unitInterval.symm 1) = b; rwa [unitInterval.symm_one]
  · change c' (unitInterval.symm t) ∈ γ t
    have hmem := hc'_mem (unitInterval.symm t)
    change c' (unitInterval.symm t) ∈ γ (unitInterval.symm (unitInterval.symm t)) at hmem
    rwa [unitInterval.symm_symm] at hmem

/-- Interior-point component extraction: for any `s : I` and `x ∈ γ s`, an `L`-Lipschitz path
`γ : C(I, NonemptyCompacts X)` admits an `L`-Lipschitz path `c : C(I, X)` passing through `x` at
time `s` with `c t ∈ γ t` for all `t : I`. -/
theorem exists_lipschitzPath_mem_of_nonemptyCompacts_at {X : Type*} [MetricSpace X]
    {L : ℝ} (hL : 0 ≤ L) (γ : C(I, NonemptyCompacts X))
    (hγ : LipschitzWith L.toNNReal γ) (s : I) {x : X} (hx : x ∈ γ s) :
    ∃ c : C(I, X), LipschitzWith L.toNNReal c ∧ c 0 ∈ γ 0 ∧ c 1 ∈ γ 1 ∧ c s = x ∧
      ∀ t : I, c t ∈ γ t := by
  rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
  · have hs_eq : s = 0 := Subtype.ext hs0.symm
    subst hs_eq
    obtain ⟨c, hclip, hc0, hc1, hcmem⟩ := exists_lipschitzPath_mem_of_nonemptyCompacts hL γ hγ hx
    exact ⟨c, hclip, hc0 ▸ hx, hc1, hc0, hcmem⟩
  rcases eq_or_lt_of_le s.2.2 with hs1 | hs1_lt
  · have hs_eq : s = 1 := Subtype.ext hs1
    subst hs_eq
    obtain ⟨c, hclip, hc0, hc1, hcmem⟩ :=
      exists_lipschitzPath_mem_of_nonemptyCompacts_target hL γ hγ hx
    exact ⟨c, hclip, hc0, hc1 ▸ hx, hc1, hcmem⟩
  have h1s_pos : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1_lt
  let α₁ : C(I, I) := ⟨Icc.convexComb 0 s, Icc.continuous_convexComb 0 s⟩
  let α₂ : C(I, I) := ⟨Icc.convexComb s 1, Icc.continuous_convexComb s 1⟩
  have hα₁_lip : LipschitzWith (s : ℝ).toNNReal α₁ := LipschitzWith.of_dist_le' fun u v ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [α₁, ContinuousMap.coe_mk, Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add]
    rw [← sub_mul, abs_mul, abs_of_nonneg hs_pos.le, mul_comm]
  have hα₂_lip : LipschitzWith (1 - (s : ℝ)).toNNReal α₂ := LipschitzWith.of_dist_le' fun u v ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [α₂, ContinuousMap.coe_mk, Icc.coe_convexComb, Icc.coe_one, mul_one]
    rw [show ((1 - (u : ℝ)) * (s : ℝ) + (u : ℝ)) - ((1 - (v : ℝ)) * (s : ℝ) + (v : ℝ)) =
      (1 - (s : ℝ)) * ((u : ℝ) - v) by ring, abs_mul, abs_of_nonneg h1s_pos.le]
  let L₁ : ℝ := L * (s : ℝ)
  let L₂ : ℝ := L * (1 - (s : ℝ))
  have hL₁ : 0 ≤ L₁ := mul_nonneg hL hs_pos.le
  have hL₂ : 0 ≤ L₂ := mul_nonneg hL h1s_pos.le
  obtain ⟨c₁, hc₁_lip, -, hc₁_1, hc₁_mem⟩ := exists_lipschitzPath_mem_of_nonemptyCompacts_target hL₁
    (γ.comp α₁) (by rw [Real.toNNReal_mul hL]; exact hγ.comp hα₁_lip)
    (by simpa only [α₁, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Icc.convexComb_one] using hx)
  obtain ⟨c₂, hc₂_lip, hc₂_0, -, hc₂_mem⟩ := exists_lipschitzPath_mem_of_nonemptyCompacts hL₂
    (γ.comp α₂) (by rw [Real.toNNReal_mul hL]; exact hγ.comp hα₂_lip)
    (by simpa only [α₂, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Icc.convexComb_zero] using hx)
  let β₁ : I → I := fun t ↦ projIcc 0 1 zero_le_one ((t : ℝ) / (s : ℝ))
  let β₂ : I → I := fun t ↦ projIcc 0 1 zero_le_one (((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ)))
  have hβ₁_s : β₁ s = 1 := by simp [β₁, div_self hs_pos.ne']
  have hβ₂_s : β₂ s = 0 := by simp [β₂]
  have hβ₁_mem : ∀ {u : I}, (u : ℝ) ≤ (s : ℝ) → (β₁ u : ℝ) = (u : ℝ) / (s : ℝ) := fun {u} hus ↦
    congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨div_nonneg u.2.1 hs_pos.le, (div_le_one hs_pos).mpr hus⟩)
  have hβ₂_mem : ∀ {u : I}, (s : ℝ) ≤ (u : ℝ) →
      (β₂ u : ℝ) = ((u : ℝ) - (s : ℝ)) / (1 - (s : ℝ)) := fun {u} hsu ↦
    congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨div_nonneg (sub_nonneg.mpr hsu) h1s_pos.le,
        (div_le_one h1s_pos).mpr (sub_le_sub_right u.2.2 _)⟩)
  let c : C(I, X) :=
    ⟨fun t ↦ if (t : ℝ) ≤ (s : ℝ) then c₁ (β₁ t) else c₂ (β₂ t), by
      refine Continuous.if_le
        (c₁.continuous.comp (continuous_projIcc.comp (continuous_subtype_val.div_const _)))
        (c₂.continuous.comp
          (continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)))
        continuous_subtype_val continuous_const fun t ht ↦ ?_
      rw [Subtype.ext ht, hβ₁_s, hβ₂_s, hc₁_1, hc₂_0]⟩
  have hc_le : ∀ {t : I}, (t : ℝ) ≤ (s : ℝ) → c t = c₁ (β₁ t) := fun h ↦ by
    simp only [c, ContinuousMap.coe_mk, h, ↓reduceIte]
  have hc_ge : ∀ {t : I}, (s : ℝ) ≤ (t : ℝ) → c t = c₂ (β₂ t) := fun {t} ht ↦ by
    rcases eq_or_lt_of_le ht with hts | hlt
    · rw [Subtype.ext hts.symm, hc_le le_rfl, hβ₁_s, hβ₂_s, hc₁_1, hc₂_0]
    · simp only [c, ContinuousMap.coe_mk, not_le.mpr hlt, ↓reduceIte]
  have hc_lip : LipschitzWith L.toNNReal c := by
    let part : Fin 3 → I := ![0, s, 1]
    have hpart_mono : Monotone part := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact le_rfl | exact absurd hij (by decide) | exact Subtype.coe_le_coe.mp s.2.1 |
          exact Subtype.coe_le_coe.mp s.2.2 | exact zero_le_one
    refine Path.lipschitzWith_of_partition ⟨c, rfl, rfl⟩ part rfl rfl hpart_mono L.toNNReal
      fun i u hu v hv ↦ ?_
    rw [Real.coe_toNNReal L hL]
    fin_cases i
    · change dist (c u) (c v) ≤ L * dist u v
      rw [hc_le hu.2, hc_le hv.2]
      have hsub := hc₁_lip.dist_le_mul (β₁ u) (β₁ v)
      rw [Real.coe_toNNReal L₁ hL₁, Subtype.dist_eq, Real.dist_eq, hβ₁_mem hu.2, hβ₁_mem hv.2,
        ← sub_div, abs_div, abs_of_pos hs_pos] at hsub
      refine hsub.trans_eq ?_
      rw [Subtype.dist_eq, Real.dist_eq]; dsimp only [L₁]; field_simp [hs_pos.ne']
    · change dist (c u) (c v) ≤ L * dist u v
      rw [hc_ge hu.1, hc_ge hv.1]
      have hsub := hc₂_lip.dist_le_mul (β₂ u) (β₂ v)
      rw [Real.coe_toNNReal L₂ hL₂, Subtype.dist_eq, Real.dist_eq, hβ₂_mem hu.1, hβ₂_mem hv.1,
        show ((u : ℝ) - s) / (1 - s) - ((v : ℝ) - s) / (1 - s) = ((u : ℝ) - v) / (1 - s)
          by ring, abs_div, abs_of_pos h1s_pos] at hsub
      refine hsub.trans_eq ?_
      rw [Subtype.dist_eq, Real.dist_eq]; dsimp only [L₂]; field_simp [h1s_pos.ne']
  have hc_mem : ∀ t : I, c t ∈ γ t := fun t ↦ by
    rcases le_total (t : ℝ) (s : ℝ) with hts | hst
    · have hα : α₁ (β₁ t) = t := Subtype.ext (by
        simp only [α₁, ContinuousMap.coe_mk, Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add,
          hβ₁_mem hts]
        field_simp [hs_pos.ne'])
      rw [hc_le hts]
      have hmem := hc₁_mem (β₁ t); change c₁ (β₁ t) ∈ γ (α₁ (β₁ t)) at hmem; rwa [hα] at hmem
    · have hα : α₂ (β₂ t) = t := Subtype.ext (by
        simp only [α₂, ContinuousMap.coe_mk, Icc.coe_convexComb, Icc.coe_one, mul_one,
          hβ₂_mem hst]
        field_simp [h1s_pos.ne']; ring)
      rw [hc_ge hst]
      have hmem := hc₂_mem (β₂ t); change c₂ (β₂ t) ∈ γ (α₂ (β₂ t)) at hmem; rwa [hα] at hmem
  refine ⟨c, hc_lip, hc_mem 0, hc_mem 1, ?_, hc_mem⟩
  rw [hc_le le_rfl, hβ₁_s, hc₁_1]

/-- Subspace specialization of component path extraction for `J ⊆ NonemptyCompacts X`. -/
theorem exists_lipschitzPath_mem_of_compacts_subspace {X : Type*} [MetricSpace X]
    {L : ℝ} (hL : 0 ≤ L) {J : Set (NonemptyCompacts X)} (γ : C(I, J))
    (hγ : LipschitzWith L.toNNReal (fun t ↦ (γ t : NonemptyCompacts X)))
    {a : X} (ha : a ∈ (γ 0 : NonemptyCompacts X)) :
    ∃ c : C(I, X), LipschitzWith L.toNNReal c ∧ c 0 = a ∧
      c 1 ∈ (γ 1 : NonemptyCompacts X) ∧ ∀ t : I, c t ∈ (γ t : NonemptyCompacts X) :=
  exists_lipschitzPath_mem_of_nonemptyCompacts hL
    ⟨fun t ↦ (γ t : NonemptyCompacts X), continuous_subtype_val.comp γ.continuous⟩ hγ ha

end ComponentExtraction

/-! ### Representation in `K(X)` and Bridge to `IsLipschitzXConnected` -/

section Representation

/-- Any `L`-Lipschitz path `γ : C(I, J)` from `A` to `B` in a stable covering subspace
`J ⊆ NonemptyCompacts X` admits a maximal family `S` of `L`-Lipschitz component paths in `X`
giving a densely complete endpoint relation in `A ×ˢ B` and recovering `(γ t : Set X)` pointwise
as `closure {c t | c ∈ S}`. -/
theorem exists_maximal_lipschitzPaths_of_nonemptyCompacts {X : Type*} [MetricSpace X]
    {L : ℝ} (hL : 0 ≤ L) {J : Set (NonemptyCompacts X)} (hJ : IsStableCoveringCompacts J)
    {A B : NonemptyCompacts X} {hA : A ∈ J} {hB : B ∈ J} (γ : C(I, J))
    (hγ0 : γ 0 = ⟨A, hA⟩) (hγ1 : γ 1 = ⟨B, hB⟩)
    (hγ : LipschitzWith L.toNNReal (fun t ↦ (γ t : NonemptyCompacts X))) :
    ∃ S : Set C(I, X),
      (∀ c ∈ S, LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) ∧
      IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} (A : Set X) (B : Set X) ∧
      (∀ t : I, closure {c t | c ∈ S} = ((γ t : NonemptyCompacts X) : Set X)) ∧
      (∀ S' : Set C(I, X), S ⊆ S' → (∀ c ∈ S', LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) →
        (∀ t : I, closure {c t | c ∈ S'} ⊆ ((γ t : NonemptyCompacts X) : Set X)) → S' = S) := by
  let γ₀ : C(I, NonemptyCompacts X) :=
    ⟨fun t ↦ (γ t : NonemptyCompacts X), continuous_subtype_val.comp γ.continuous⟩
  have hγ₀0 : γ₀ 0 = A := congrArg Subtype.val hγ0
  have hγ₀1 : γ₀ 1 = B := congrArg Subtype.val hγ1
  let P : Set (Set C(I, X)) := {T : Set C(I, X) |
    T.Nonempty ∧ (∀ c ∈ T, LipschitzWith L.toNNReal c ∧ ∀ t : I, c t ∈ γ₀ t) ∧
    ∀ t : I, ∃ C ∈ J, (C : Set X) = closure {c t | c ∈ T}}
  have hJ_slice : ∀ (T : Set C(I, X)), T.Nonempty → (∀ c ∈ T, ∀ t : I, c t ∈ γ₀ t) →
      ∀ t : I, ∃ C ∈ J, (C : Set X) = closure {c t | c ∈ T} := by
    intro T hTne hTsub t
    have hsub : closure {c t | c ∈ T} ⊆ (γ₀ t : Set X) :=
      closure_minimal (by rintro _ ⟨c, hc, rfl⟩; exact hTsub c hc t) (γ₀ t).isCompact.isClosed
    obtain ⟨c₀, hc₀⟩ := hTne
    let C : NonemptyCompacts X := ⟨⟨closure {c t | c ∈ T},
      (γ₀ t).isCompact.of_isClosed_subset isClosed_closure hsub⟩,
      ⟨c₀ t, subset_closure ⟨c₀, hc₀, rfl⟩⟩⟩
    exact ⟨C, hJ.2 (γ₀ t) (γ t).2 C hsub, rfl⟩
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  obtain ⟨c₀, hc₀_lip, -, -, hc₀_mem⟩ :=
    exists_lipschitzPath_mem_of_nonemptyCompacts hL γ₀ hγ (hγ₀0.symm ▸ ha₀)
  have hT₀ : ({c₀} : Set C(I, X)) ∈ P := by
    refine ⟨singleton_nonempty c₀, fun c hc ↦ (mem_singleton_iff.mp hc) ▸ ⟨hc₀_lip, hc₀_mem⟩,
      fun t ↦ ⟨{c₀ t}, hJ.1 (c₀ t), ?_⟩⟩
    have hslice : {c t | c ∈ ({c₀} : Set C(I, X))} = {c₀ t} := by ext; simp
    rw [hslice, closure_singleton]; rfl
  have hchain : ∀ C ⊆ P, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ P, ∀ T ∈ C, T ⊆ ub := by
    intro C hCP _ hCne
    have hUne : (⋃₀ C).Nonempty := by
      obtain ⟨T, hTC⟩ := hCne; obtain ⟨c, hcT⟩ := (hCP hTC).1
      exact ⟨c, mem_sUnion_of_mem hcT hTC⟩
    refine ⟨⋃₀ C, ⟨hUne, fun c ⟨T, hTC, hcT⟩ ↦ (hCP hTC).2.1 c hcT,
      hJ_slice (⋃₀ C) hUne fun c ⟨T, hTC, hcT⟩ t ↦ ((hCP hTC).2.1 c hcT).2 t⟩,
      fun T hTC ↦ subset_sUnion_of_mem hTC⟩
  obtain ⟨S, -, hS_max⟩ := zorn_subset_nonempty P hchain {c₀} hT₀
  have hS_mem : ∀ c : C(I, X), LipschitzWith L.toNNReal c → (∀ t : I, c t ∈ γ₀ t) → c ∈ S := by
    intro c hclip hcmem
    have hins : insert c S ∈ P := ⟨insert_nonempty c S, ?_, hJ_slice _ (insert_nonempty c S) ?_⟩
    · exact (hS_max.2 hins (subset_insert c S)) (mem_insert c S)
    · rintro c' (rfl | hc')
      · exact ⟨hclip, hcmem⟩
      · exact hS_max.1.2.1 c' hc'
    · rintro c' (rfl | hc') t
      · exact hcmem t
      · exact (hS_max.1.2.1 c' hc').2 t
  refine ⟨S, fun c hc ↦ let h := hS_max.1.2.1 c hc; ⟨h.1, hγ₀0 ▸ h.2 0, hγ₀1 ▸ h.2 1⟩,
    ?_, ?_, fun S' hSS' hLipEnd hSlice ↦ Subset.antisymm
      (fun c hcS' ↦ hS_mem c (hLipEnd c hcS').1 fun t ↦ hSlice t (subset_closure ⟨c, hcS', rfl⟩))
      hSS'⟩
  · rw [isDenselyCompleteRel_iff]
    refine ⟨?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      have h := hS_max.1.2.1 c hc
      exact ⟨hγ₀0 ▸ h.2 0, hγ₀1 ▸ h.2 1⟩
    · obtain ⟨c, hclip, hc0, hc1, hcmem⟩ :=
        exists_lipschitzPath_mem_of_nonemptyCompacts hL γ₀ hγ (hγ₀0.symm ▸ ha)
      exact subset_closure ⟨ha, c 1, hγ₀1 ▸ hc1, c, hS_mem c hclip hcmem, by rw [hc0]⟩
    · obtain ⟨c, hclip, hc0, hc1, hcmem⟩ :=
        exists_lipschitzPath_mem_of_nonemptyCompacts_target hL γ₀ hγ (hγ₀1.symm ▸ hb)
      exact subset_closure ⟨hb, c 0, hγ₀0 ▸ hc0, c, hS_mem c hclip hcmem, by rw [hc1]⟩
  · intro t
    refine Subset.antisymm (closure_minimal ?_ (γ₀ t).isCompact.isClosed) ?_
    · rintro _ ⟨c, hc, rfl⟩; exact (hS_max.1.2.1 c hc).2 t
    · intro x hx
      obtain ⟨c, hclip, -, -, hct, hcmem⟩ :=
        exists_lipschitzPath_mem_of_nonemptyCompacts_at hL γ₀ hγ t hx
      exact subset_closure ⟨c, hS_mem c hclip hcmem, hct⟩

/-- Any `L`-Lipschitz path in a stable covering subspace `J ⊆ NonemptyCompacts X` from `A` to `B`
witnesses `IsLipschitzXConnected` between `A.toClosedBoundeds` and `B.toClosedBoundeds` in
`NonemptyCompacts.toClosedBoundeds '' J`. -/
theorem isLipschitzXConnected_of_nonemptyCompacts_path {X : Type*} [MetricSpace X]
    {L : ℝ} (hL : 0 ≤ L) {J : Set (NonemptyCompacts X)} (hJ : IsStableCoveringCompacts J)
    {A B : NonemptyCompacts X} {hA : A ∈ J} {hB : B ∈ J} (γ : C(I, J))
    (hγ0 : γ 0 = ⟨A, hA⟩) (hγ1 : γ 1 = ⟨B, hB⟩)
    (hγ : LipschitzWith L.toNNReal (fun t ↦ (γ t : NonemptyCompacts X))) :
    IsLipschitzXConnected L (NonemptyCompacts.toClosedBoundeds '' J)
      A.toClosedBoundeds B.toClosedBoundeds := by
  obtain ⟨S, hEnd, hRel, hSlice, -⟩ :=
    exists_maximal_lipschitzPaths_of_nonemptyCompacts hL hJ γ hγ0 hγ1 hγ
  rw [isLipschitzXConnected_iff]
  refine ⟨hL, S, fun c hc ↦ (hEnd c hc).1, fun c hc ↦ ⟨(hEnd c hc).2.1, (hEnd c hc).2.2⟩,
    ?_, fun t ↦ ⟨(γ t : NonemptyCompacts X).toClosedBoundeds,
      ⟨(γ t : NonemptyCompacts X), (γ t).2, rfl⟩, ?_⟩⟩
  · simpa only [NonemptyCompacts.coe_toClosedBoundeds] using hRel
  · rw [NonemptyCompacts.coe_toClosedBoundeds, hSlice t]

end Representation

/-! ### Index-Set Cardinality Separation Witness on `ℝ²` -/

section IndexSetCounterexample

private lemma abs_sub_min_tentHeight_le {u v : I} {y : ℝ} (hyu : y ≤ min (u : ℝ) (1 - (u : ℝ))) :
    |y - min y (min (v : ℝ) (1 - (v : ℝ)))| ≤ |(u : ℝ) - v| := by
  rcases le_total y (min (v : ℝ) (1 - (v : ℝ))) with hyv | hvy
  · simp only [min_eq_left hyv, sub_self, abs_zero, abs_nonneg]
  · rw [min_eq_right hvy, abs_of_nonneg (sub_nonneg.mpr hvy)]
    refine (sub_le_sub_right hyu _).trans ?_
    rcases le_total (v : ℝ) (1 - v) with h | h
    · rw [min_eq_left h]; linarith [min_le_left (u : ℝ) (1 - u), le_abs_self ((u : ℝ) - v)]
    · rw [min_eq_right h]; linarith [min_le_right (u : ℝ) (1 - u), neg_le_abs ((u : ℝ) - v)]

/-- The explicit vertical-segment path `t ↦ {(t, y) | 0 ≤ y ≤ min t (1 - t)}` in
`NonemptyCompacts (EuclideanSpace ℝ (Fin 2))` from `{!₂[0, 0]}` to `{!₂[1, 0]}`. -/
noncomputable def indexSetCounterexamplePath :
    C(I, NonemptyCompacts (EuclideanSpace ℝ (Fin 2))) where
  toFun t :=
    ⟨⟨(fun y : ℝ ↦ (!₂[(t : ℝ), y] : EuclideanSpace ℝ (Fin 2))) ''
        Icc (0 : ℝ) (min (t : ℝ) (1 - (t : ℝ))),
      isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]))⟩,
      ⟨!₂[(t : ℝ), 0], 0, ⟨le_rfl, le_min t.2.1 (sub_nonneg.mpr t.2.2)⟩, rfl⟩⟩
  continuous_toFun := by
    refine (LipschitzWith.of_dist_le' (K := Real.sqrt 2) fun s t ↦ ?_).continuous
    rw [← NonemptyCompacts.isometry_toClosedBoundeds.dist_eq,
      ClosedBoundeds.dist_le_iff_infDist (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)]
    have hstep : ∀ u v : I, ∀ p ∈ ((fun y : ℝ ↦ (!₂[(u : ℝ), y] : EuclideanSpace ℝ (Fin 2))) ''
        Icc (0 : ℝ) (min (u : ℝ) (1 - (u : ℝ)))),
        Metric.infDist p ((fun y : ℝ ↦ (!₂[(v : ℝ), y] : EuclideanSpace ℝ (Fin 2))) ''
          Icc (0 : ℝ) (min (v : ℝ) (1 - (v : ℝ)))) ≤ Real.sqrt 2 * dist u v := by
      rintro u v _ ⟨y, ⟨hy0, hyu⟩, rfl⟩
      let y' : ℝ := min y (min (v : ℝ) (1 - (v : ℝ)))
      have hq_mem : (!₂[(v : ℝ), y'] : EuclideanSpace ℝ (Fin 2)) ∈
          (fun y : ℝ ↦ (!₂[(v : ℝ), y] : EuclideanSpace ℝ (Fin 2))) ''
            Icc (0 : ℝ) (min (v : ℝ) (1 - (v : ℝ))) :=
        ⟨y', ⟨le_min hy0 (le_min v.2.1 (sub_nonneg.mpr v.2.2)), min_le_right _ _⟩, rfl⟩
      have hy_diff : |y - y'| ≤ |(u : ℝ) - v| := by
        rcases le_total y (min (v : ℝ) (1 - (v : ℝ))) with hyv | hvy
        · simp only [y', min_eq_left hyv, sub_self, abs_zero, abs_nonneg]
        · simp only [y', min_eq_right hvy, abs_of_nonneg (sub_nonneg.mpr hvy)]
          refine (sub_le_sub_right hyu _).trans ?_
          rcases le_total (v : ℝ) (1 - v) with h | h
          · rw [min_eq_left h]; linarith [min_le_left (u : ℝ) (1 - u), le_abs_self ((u : ℝ) - v)]
          · rw [min_eq_right h]; linarith [min_le_right (u : ℝ) (1 - u), neg_le_abs ((u : ℝ) - v)]
      have hdist_sq : dist (!₂[(u : ℝ), y] : EuclideanSpace ℝ (Fin 2)) (!₂[(v : ℝ), y']) ^ 2 ≤
          (Real.sqrt 2 * dist u v) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq]
        have h0 : |(u : ℝ) - v| ^ 2 = dist u v ^ 2 := by rw [Subtype.dist_eq, Real.dist_eq]
        have h1 : |y - y'| ^ 2 ≤ dist u v ^ 2 := by
          rw [Subtype.dist_eq, Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) hy_diff 2
        have h2 : (Real.sqrt 2 * dist u v) ^ 2 = 2 * dist u v ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith
      exact (Metric.infDist_le_dist_of_mem hq_mem).trans
        ((sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)).mp hdist_sq)
    exact ⟨fun p hp ↦ hstep s t p hp, fun q hq ↦ by rw [dist_comm s t]; exact hstep t s q hq⟩

/-- Definitional unfolding of `indexSetCounterexamplePath`. -/
theorem indexSetCounterexamplePath_def (t : I) :
    (indexSetCounterexamplePath t : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun y : ℝ ↦ (!₂[(t : ℝ), y] : EuclideanSpace ℝ (Fin 2))) ''
        Icc (0 : ℝ) (min (t : ℝ) (1 - (t : ℝ))) := rfl

/-- Membership characterization for `indexSetCounterexamplePath t`. -/
@[simp, grind =] theorem mem_indexSetCounterexamplePath_iff (t : I)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ indexSetCounterexamplePath t ↔
      p 0 = (t : ℝ) ∧ 0 ≤ p 1 ∧ p 1 ≤ min (t : ℝ) (1 - (t : ℝ)) := by
  change p ∈ (indexSetCounterexamplePath t : Set (EuclideanSpace ℝ (Fin 2))) ↔ _
  rw [indexSetCounterexamplePath_def]
  refine ⟨by rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩; exact ⟨rfl, hy0, hy1⟩, fun ⟨hp0, hp1_0, hp1_1⟩ ↦ ?_⟩
  exact ⟨p 1, ⟨hp1_0, hp1_1⟩, by ext i; fin_cases i <;> [exact hp0.symm; rfl]⟩

/-- At `t = 0`, `indexSetCounterexamplePath 0` is the singleton `{!₂[0, 0]}`. -/
@[simp, grind =] theorem indexSetCounterexamplePath_zero :
    (indexSetCounterexamplePath 0 : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[(0 : ℝ), 0]} := by
  ext p
  simp only [SetLike.mem_coe, mem_indexSetCounterexamplePath_iff, Icc.coe_zero, sub_zero,
    min_eq_left zero_le_one, mem_singleton_iff]
  refine ⟨fun ⟨hp0, hp1_0, hp1_le⟩ ↦ ?_, by rintro rfl; exact ⟨rfl, le_rfl, le_rfl⟩⟩
  ext i; fin_cases i <;> [exact hp0; exact le_antisymm hp1_le hp1_0]

/-- At `t = 1`, `indexSetCounterexamplePath 1` is the singleton `{!₂[1, 0]}`. -/
@[simp, grind =] theorem indexSetCounterexamplePath_one :
    (indexSetCounterexamplePath 1 : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[(1 : ℝ), 0]} := by
  ext p
  simp only [SetLike.mem_coe, mem_indexSetCounterexamplePath_iff, Icc.coe_one, sub_self,
    min_eq_right zero_le_one, mem_singleton_iff]
  refine ⟨fun ⟨hp0, hp1_0, hp1_le⟩ ↦ ?_, by rintro rfl; exact ⟨rfl, le_rfl, le_rfl⟩⟩
  ext i; fin_cases i <;> [exact hp0; exact le_antisymm hp1_le hp1_0]

/-- `indexSetCounterexamplePath` is a `√2`-quasigeodesic path in
`NonemptyCompacts (EuclideanSpace ℝ (Fin 2))`. -/
theorem indexSetCounterexamplePath_isQuasigeodesicPath :
    IsQuasigeodesicPath (Real.sqrt 2) indexSetCounterexamplePath := by
  have hdist01 : dist (indexSetCounterexamplePath 0) (indexSetCounterexamplePath 1) = 1 := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, indexSetCounterexamplePath_zero,
      indexSetCounterexamplePath_one, Metric.hausdorffDist_singleton, EuclideanSpace.dist_eq,
      Fin.sum_univ_two]
    simp [Real.dist_eq]
  refine ⟨Real.one_le_sqrt.mpr (by norm_num), fun s t ↦ ?_⟩
  rw [hdist01, mul_one, ← Real.dist_eq, ← Subtype.dist_eq,
    ← NonemptyCompacts.isometry_toClosedBoundeds.dist_eq,
    ClosedBoundeds.dist_le_iff_infDist (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)]
  have hstep : ∀ u v : I, ∀ p ∈ indexSetCounterexamplePath u,
      Metric.infDist p (indexSetCounterexamplePath v : Set (EuclideanSpace ℝ (Fin 2))) ≤
        Real.sqrt 2 * dist u v := by
    intro u v p hp
    rw [mem_indexSetCounterexamplePath_iff] at hp
    let y' : ℝ := min (p 1) (min (v : ℝ) (1 - (v : ℝ)))
    let q : EuclideanSpace ℝ (Fin 2) := !₂[(v : ℝ), y']
    have hq_mem : q ∈ (indexSetCounterexamplePath v : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [SetLike.mem_coe, mem_indexSetCounterexamplePath_iff]
      exact ⟨rfl, le_min hp.2.1 (le_min v.2.1 (sub_nonneg.mpr v.2.2)), min_le_right _ _⟩
    have hdist_sq : dist p q ^ 2 ≤ (Real.sqrt 2 * dist u v) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hp.1, Real.dist_eq]
      have h0 : |(u : ℝ) - v| ^ 2 = dist u v ^ 2 := by rw [Subtype.dist_eq, Real.dist_eq]
      have h1' : |p 1 - y'| ^ 2 ≤ dist u v ^ 2 := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_min_tentHeight_le (v := v) hp.2.2) 2
      have h2 : (Real.sqrt 2 * dist u v) ^ 2 = 2 * dist u v ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact (Metric.infDist_le_dist_of_mem hq_mem).trans
      ((sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)).mp hdist_sq)
  exact ⟨fun p hp ↦ hstep s t p hp, fun q hq ↦ by rw [dist_comm s t]; exact hstep t s q hq⟩

/-- Under the Euclidean `ℓ²` metric on `EuclideanSpace ℝ (Fin 2)`,
`indexSetCounterexamplePath` is not a `1`-geodesic in
`NonemptyCompacts (EuclideanSpace ℝ (Fin 2))`. -/
theorem indexSetCounterexamplePath_not_mem_geodesicPaths :
    indexSetCounterexamplePath ∉
      TauCeti.geodesicPaths (NonemptyCompacts (EuclideanSpace ℝ (Fin 2))) := by
  intro hmem
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hgeod := TauCeti.mem_geodesicPaths_iff.mp hmem mid 0
  have hdist01 : dist (indexSetCounterexamplePath 0) (indexSetCounterexamplePath 1) = 1 := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, indexSetCounterexamplePath_zero,
      indexSetCounterexamplePath_one, Metric.hausdorffDist_singleton, EuclideanSpace.dist_eq,
      Fin.sum_univ_two]
    simp [Real.dist_eq]
  rw [hdist01, mul_one] at hgeod
  have hmid0 : dist (indexSetCounterexamplePath mid) (indexSetCounterexamplePath 0) = 1 / 2 := by
    simpa only [mid, Icc.coe_zero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      hgeod
  let p : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1 / 2]
  have hp_mem : p ∈ indexSetCounterexamplePath mid := by
    rw [mem_indexSetCounterexamplePath_iff]
    exact ⟨rfl, by simp [p], by simp [p, mid]; norm_num⟩
  have hinf_le : Metric.infDist p (indexSetCounterexamplePath 0 : Set (EuclideanSpace ℝ (Fin 2))) ≤
      1 / 2 := by
    rw [← hmid0, ← NonemptyCompacts.isometry_toClosedBoundeds.dist_eq]
    exact ClosedBoundeds.infDist_le_dist_of_mem
      (s := (indexSetCounterexamplePath mid).toClosedBoundeds)
      (t := (indexSetCounterexamplePath 0).toClosedBoundeds) hp_mem
  rw [indexSetCounterexamplePath_zero, Metric.infDist_singleton] at hinf_le
  have hpdist_sq : dist p (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [p]; norm_num
  have hsq : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 := by
    calc
      (1 / 2 : ℝ) = dist p (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ^ 2 := hpdist_sq.symm
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ dist_nonneg hinf_le 2
  norm_num at hsq

private lemma singleton_rel_and_infinite_of_infinite_slice {X : Type*} [TopologicalSpace X]
    [T1Space X] {γ : C(I, NonemptyCompacts X)} {a b : X} (t₀ : I)
    (ht₀_inf : (γ t₀ : Set X).Infinite) (S : Set C(I, X))
    (h0 : ∀ c ∈ S, c 0 ∈ ({a} : Set X)) (h1 : ∀ c ∈ S, c 1 ∈ ({b} : Set X))
    (hrep : ∀ t : I, closure {c t | c ∈ S} = (γ t : Set X)) :
    {(c 0, c 1) | c ∈ S} = {(a, b)} ∧ S.Infinite := by
  have hS_inf : S.Infinite := fun hS_fin ↦ by
    have hslice_fin : {c t₀ | c ∈ S}.Finite := by
      simpa only [Set.image] using hS_fin.image (fun c : C(I, X) ↦ c t₀)
    exact ht₀_inf (by rw [← hrep t₀, hslice_fin.isClosed.closure_eq]; exact hslice_fin)
  refine ⟨?_, hS_inf⟩
  obtain ⟨c₀, hc₀⟩ := hS_inf.nonempty
  ext p
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact Prod.ext (mem_singleton_iff.mp (h0 c hc)) (mem_singleton_iff.mp (h1 c hc))
  · rintro rfl
    exact ⟨c₀, hc₀, Prod.ext (mem_singleton_iff.mp (h0 c₀ hc₀)) (mem_singleton_iff.mp (h1 c₀ hc₀))⟩

/-- For any family `S : Set C(I, EuclideanSpace ℝ (Fin 2))` representing
`indexSetCounterexamplePath` from `{!₂[0, 0]}` to `{!₂[1, 0]}`, the endpoint relation
`{(c 0, c 1) | c ∈ S}` is a singleton while `S` is infinite (and hence not a subsingleton). -/
theorem indexSetCounterexamplePath_infinite_repr
    (S : Set C(I, EuclideanSpace ℝ (Fin 2)))
    (h0 : ∀ c ∈ S, c 0 ∈ ({!₂[(0 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2))))
    (h1 : ∀ c ∈ S, c 1 ∈ ({!₂[(1 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2))))
    (hrep : ∀ t : I, closure {c t | c ∈ S} = (indexSetCounterexamplePath t : Set _)) :
    {(c 0, c 1) | c ∈ S} = {(!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0])} ∧ S.Infinite := by
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hIcc_sub : (fun y : ℝ ↦ (!₂[(1 / 2 : ℝ), y] : EuclideanSpace ℝ (Fin 2))) ''
      Icc (0 : ℝ) (1 / 2) ⊆ (indexSetCounterexamplePath mid : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
    rw [SetLike.mem_coe, mem_indexSetCounterexamplePath_iff]
    exact ⟨rfl, hy0, by simpa [mid] using le_min hy1 (by linarith)⟩
  have hinj : InjOn (fun y : ℝ ↦ (!₂[(1 / 2 : ℝ), y] : EuclideanSpace ℝ (Fin 2)))
      (Icc (0 : ℝ) (1 / 2)) := fun _ _ _ _ hy ↦ by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hy
  exact singleton_rel_and_infinite_of_infinite_slice mid
    (((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1 / 2)).image hinj).mono hIcc_sub) S h0 h1 hrep

/-- Under the `ℓ^∞` product metric on `ℝ × ℝ`, the vertical-segment path
`t ↦ {(t, y) | 0 ≤ y ≤ min t (1 - t)}` in `NonemptyCompacts (ℝ × ℝ)`. -/
noncomputable def indexSetCounterexamplePathSup : C(I, NonemptyCompacts (ℝ × ℝ)) where
  toFun t :=
    ⟨⟨(fun y : ℝ ↦ ((t : ℝ), y)) '' Icc (0 : ℝ) (min (t : ℝ) (1 - (t : ℝ))),
        isCompact_Icc.image (continuous_const.prodMk continuous_id)⟩,
      ⟨((t : ℝ), 0), 0, ⟨le_rfl, le_min t.2.1 (sub_nonneg.mpr t.2.2)⟩, rfl⟩⟩
  continuous_toFun := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, ← NonemptyCompacts.isometry_toClosedBoundeds.dist_eq,
      ClosedBoundeds.dist_le_iff_infDist dist_nonneg]
    have hstep : ∀ u v : I, ∀ p ∈ ((fun y : ℝ ↦ ((u : ℝ), y)) ''
        Icc (0 : ℝ) (min (u : ℝ) (1 - (u : ℝ)))),
        Metric.infDist p ((fun y : ℝ ↦ ((v : ℝ), y)) ''
          Icc (0 : ℝ) (min (v : ℝ) (1 - (v : ℝ)))) ≤ dist u v := by
      rintro u v _ ⟨y, ⟨hy0, hyu⟩, rfl⟩
      let y' : ℝ := min y (min (v : ℝ) (1 - (v : ℝ)))
      have hq_mem : ((v : ℝ), y') ∈ (fun y : ℝ ↦ ((v : ℝ), y)) ''
          Icc (0 : ℝ) (min (v : ℝ) (1 - (v : ℝ))) :=
        ⟨y', ⟨le_min hy0 (le_min v.2.1 (sub_nonneg.mpr v.2.2)), min_le_right _ _⟩, rfl⟩
      have hy_diff : |y - y'| ≤ |(u : ℝ) - v| := by
        rcases le_total y (min (v : ℝ) (1 - (v : ℝ))) with hyv | hvy
        · simp only [y', min_eq_left hyv, sub_self, abs_zero, abs_nonneg]
        · simp only [y', min_eq_right hvy, abs_of_nonneg (sub_nonneg.mpr hvy)]
          refine (sub_le_sub_right hyu _).trans ?_
          rcases le_total (v : ℝ) (1 - v) with h | h
          · rw [min_eq_left h]; linarith [min_le_left (u : ℝ) (1 - u), le_abs_self ((u : ℝ) - v)]
          · rw [min_eq_right h]; linarith [min_le_right (u : ℝ) (1 - u), neg_le_abs ((u : ℝ) - v)]
      have hdist_le : dist ((u : ℝ), y) ((v : ℝ), y') ≤ dist u v := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_le (by rw [Subtype.dist_eq, Real.dist_eq]) hy_diff
      exact (Metric.infDist_le_dist_of_mem hq_mem).trans hdist_le
    exact ⟨fun p hp ↦ hstep s t p hp, fun q hq ↦ by rw [dist_comm s t]; exact hstep t s q hq⟩

/-- Definitional unfolding of `indexSetCounterexamplePathSup`. -/
theorem indexSetCounterexamplePathSup_def (t : I) :
    (indexSetCounterexamplePathSup t : Set (ℝ × ℝ)) =
      (fun y : ℝ ↦ ((t : ℝ), y)) '' Icc (0 : ℝ) (min (t : ℝ) (1 - (t : ℝ))) := rfl

/-- Membership characterization for `indexSetCounterexamplePathSup t`. -/
@[simp, grind =] theorem mem_indexSetCounterexamplePathSup_iff (t : I) (p : ℝ × ℝ) :
    p ∈ indexSetCounterexamplePathSup t ↔
      p.1 = (t : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ min (t : ℝ) (1 - (t : ℝ)) := by
  change p ∈ (indexSetCounterexamplePathSup t : Set (ℝ × ℝ)) ↔ _
  rw [indexSetCounterexamplePathSup_def]
  exact ⟨by rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩; exact ⟨rfl, hy0, hy1⟩,
    fun ⟨hp1, hp2_0, hp2_1⟩ ↦ ⟨p.2, ⟨hp2_0, hp2_1⟩, Prod.ext hp1.symm rfl⟩⟩

/-- At `t = 0`, `indexSetCounterexamplePathSup 0` is `{((0 : ℝ), 0)}`. -/
@[simp, grind =] theorem indexSetCounterexamplePathSup_zero :
    (indexSetCounterexamplePathSup 0 : Set (ℝ × ℝ)) = {((0 : ℝ), 0)} := by
  ext p
  simp only [SetLike.mem_coe, mem_indexSetCounterexamplePathSup_iff, Icc.coe_zero, sub_zero,
    min_eq_left zero_le_one, mem_singleton_iff]
  exact ⟨fun ⟨hp1, hp2_0, hp2_le⟩ ↦ Prod.ext hp1 (le_antisymm hp2_le hp2_0),
    by rintro rfl; exact ⟨rfl, le_rfl, le_rfl⟩⟩

/-- At `t = 1`, `indexSetCounterexamplePathSup 1` is `{((1 : ℝ), 0)}`. -/
@[simp, grind =] theorem indexSetCounterexamplePathSup_one :
    (indexSetCounterexamplePathSup 1 : Set (ℝ × ℝ)) = {((1 : ℝ), 0)} := by
  ext p
  simp only [SetLike.mem_coe, mem_indexSetCounterexamplePathSup_iff, Icc.coe_one, sub_self,
    min_eq_right zero_le_one, mem_singleton_iff]
  exact ⟨fun ⟨hp1, hp2_0, hp2_le⟩ ↦ Prod.ext hp1 (le_antisymm hp2_le hp2_0),
    by rintro rfl; exact ⟨rfl, le_rfl, le_rfl⟩⟩

/-- Under the `ℓ^∞` metric on `ℝ × ℝ`, `indexSetCounterexamplePathSup` is an exact
geodesic in `NonemptyCompacts (ℝ × ℝ)`. -/
theorem indexSetCounterexamplePathSup_mem_geodesicPaths :
    indexSetCounterexamplePathSup ∈ TauCeti.geodesicPaths (NonemptyCompacts (ℝ × ℝ)) := by
  have hdist01 : dist (indexSetCounterexamplePathSup 0) (indexSetCounterexamplePathSup 1) = 1 := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, indexSetCounterexamplePathSup_zero,
      indexSetCounterexamplePathSup_one, Metric.hausdorffDist_singleton, Prod.dist_eq, Real.dist_eq,
      Real.dist_eq]
    norm_num
  rw [← isQuasigeodesicPath_one_iff_mem_geodesicPaths]
  refine ⟨le_rfl, fun s t ↦ ?_⟩
  rw [hdist01, mul_one, one_mul, ← NonemptyCompacts.isometry_toClosedBoundeds.dist_eq,
    ClosedBoundeds.dist_le_iff_infDist (abs_nonneg _)]
  have hstep : ∀ u v : I, ∀ p ∈ indexSetCounterexamplePathSup u,
      Metric.infDist p (indexSetCounterexamplePathSup v : Set (ℝ × ℝ)) ≤ |(u : ℝ) - v| := by
    intro u v p hp
    rw [mem_indexSetCounterexamplePathSup_iff] at hp
    let q : ℝ × ℝ := ((v : ℝ), min p.2 (min (v : ℝ) (1 - (v : ℝ))))
    have hq_mem : q ∈ (indexSetCounterexamplePathSup v : Set (ℝ × ℝ)) := by
      rw [SetLike.mem_coe, mem_indexSetCounterexamplePathSup_iff]
      exact ⟨rfl, le_min hp.2.1 (le_min v.2.1 (sub_nonneg.mpr v.2.2)), min_le_right _ _⟩
    have hdist_le : dist p q ≤ |(u : ℝ) - v| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp.1]
      exact max_le le_rfl (abs_sub_min_tentHeight_le hp.2.2)
    exact (Metric.infDist_le_dist_of_mem hq_mem).trans hdist_le
  exact ⟨fun p hp ↦ hstep s t p hp, fun q hq ↦ by rw [abs_sub_comm]; exact hstep t s q hq⟩

/-- For any family `S : Set C(I, ℝ × ℝ)` representing `indexSetCounterexamplePathSup` from
`{((0 : ℝ), 0)}` to `{((1 : ℝ), 0)}`, the endpoint relation `{(c 0, c 1) | c ∈ S}` is a
singleton while `S` is infinite. -/
theorem indexSetCounterexamplePathSup_infinite_repr (S : Set C(I, ℝ × ℝ))
    (h0 : ∀ c ∈ S, c 0 ∈ ({((0 : ℝ), 0)} : Set (ℝ × ℝ)))
    (h1 : ∀ c ∈ S, c 1 ∈ ({((1 : ℝ), 0)} : Set (ℝ × ℝ)))
    (hrep : ∀ t : I, closure {c t | c ∈ S} = (indexSetCounterexamplePathSup t : Set (ℝ × ℝ))) :
    {(c 0, c 1) | c ∈ S} = {(((0 : ℝ), 0), ((1 : ℝ), 0))} ∧ S.Infinite := by
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hIcc_sub : (fun y : ℝ ↦ ((1 / 2 : ℝ), y)) '' Icc (0 : ℝ) (1 / 2) ⊆
      (indexSetCounterexamplePathSup mid : Set (ℝ × ℝ)) := by
    rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
    rw [SetLike.mem_coe, mem_indexSetCounterexamplePathSup_iff]
    exact ⟨rfl, hy0, by simpa [mid] using le_min hy1 (by linarith)⟩
  have hinj : InjOn (fun y : ℝ ↦ ((1 / 2 : ℝ), y)) (Icc (0 : ℝ) (1 / 2)) :=
    fun _ _ _ _ hy ↦ congrArg Prod.snd hy
  exact singleton_rel_and_infinite_of_infinite_slice mid
    (((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1 / 2)).image hinj).mono hIcc_sub) S h0 h1 hrep

end IndexSetCounterexample

/-! ### No Nonconstant Rectifiable Paths Corollary -/

section NoRectifiable

/-- If every rectifiable path in `X` is constant, then every rectifiable path in
`NonemptyCompacts X` is constant. -/
theorem no_nonconstant_rectifiable_nonemptyCompacts {X : Type*} [MetricSpace X]
    (hX : ∀ {x y : X} (p : Path x y), BoundedVariationOn p univ → ∀ t : I, p t = x)
    {A B : NonemptyCompacts X} (γ : Path A B) (hγ : BoundedVariationOn γ univ) (t : I) :
    γ t = A := by
  let η : Path A B := γ.constantSpeed hγ
  let L : ℝ := (eVariationOn γ univ).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let ηC : C(I, NonemptyCompacts X) := (η : C(I, NonemptyCompacts X))
  have hη_lip : LipschitzWith L.toNNReal ηC := γ.lipschitzWith_constantSpeed hγ
  have hη_const : ∀ u : I, ηC u = A := fun u ↦ SetLike.coe_injective <| Subset.antisymm
    (fun x hx ↦ by
      obtain ⟨c, hclip, hc0_mem, -, hcu, -⟩ :=
        exists_lipschitzPath_mem_of_nonemptyCompacts_at hL ηC hη_lip u hx
      have hpu : c u = c 0 := hX ⟨c, rfl, rfl⟩ hclip.boundedVariationOn_path u
      rw [← hcu, hpu, ← η.source]; exact hc0_mem)
    (fun a ha ↦ by
      obtain ⟨c, hclip, hc0, -, hcmem⟩ :=
        exists_lipschitzPath_mem_of_nonemptyCompacts hL ηC hη_lip (η.source.symm ▸ ha)
      have hpu : c u = c 0 := hX ⟨c, rfl, rfl⟩ hclip.boundedVariationOn_path u
      rw [← hc0, ← hpu]; exact hcmem u)
  rw [(γ.constantSpeed_normalizedArclength hγ t).symm]
  exact hη_const (γ.normalizedArclength hγ t)

end NoRectifiable

end Papers.arxiv_2308_07725
