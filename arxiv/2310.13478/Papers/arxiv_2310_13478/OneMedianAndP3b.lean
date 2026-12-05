module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis González-De La Fuente, Alicia
   Nieto-Reyes, Pedro Terán, "Statistical depth and support medians for fuzzy data",
   arXiv:2310.13478 (2023-10-20), https://arxiv.org/abs/2310.13478. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2310.13478/README.md.
-/

public import Papers.arxiv_2310_13478.DepthAndMedians

import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Characterization of 1-Medians as Support Medians and Property P3b for $D_1$

This module formalizes Section 4 (lines 431–459) and the corresponding proofs in Section 5
(lines 750–878) of Luis González-De La Fuente, Alicia Nieto-Reyes, and Pedro Terán (*Statistical
depth and support medians for fuzzy data*, `arXiv:2310.13478v1`, 2023-10-20) under standard Lean
axioms:

- **Proposition 4.1 (`oneMedianSet_eq_depthMedianSet_rNaturalDepth_one`)**: For
  every $\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$, the set of 1-medians
  $\Med_1(\mathcal{X})$ coincides with the $D_1$-depth median set $\Med(\mathcal{X}; D_1)$.
- **Theorem 4.2 (`oneMedianSet_eq_supportMedianSet`)**: For every
  $\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$, $\Med_1(\mathcal{X}) = \Med_s(\mathcal{X})$,
  with immediate corollaries `sinovaMedian_mem_oneMedianSet` (Eq. (10)) and
  `grzegorzewskiMedian_mem_oneMedianSet`.
- **Geometric depth property P3b (`SatisfiesP3b`), Lemma 5.2
  (`convex_comb_mem_Icc_min_max`), and Theorem 4.3
  (`rNaturalDepth_one_satisfiesP3b`)**: Every $\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$
  satisfies property P3b for $D_1$ with respect to the $\rho_1$ metric on
  $\mathcal{F}_c(\mathbb{R})$.

## Main declarations

- `oneMedianSet_eq_depthMedianSet_rNaturalDepth_one`: Proposition 4.1.
- `oneMedianSet_eq_supportMedianSet`, `sinovaMedian_mem_oneMedianSet`,
  `grzegorzewskiMedian_mem_oneMedianSet`: Theorem 4.2 and corollaries.
- `SatisfiesP3b`, `satisfiesP3b_def`, `satisfiesP3b_iff`: geometric depth property P3b.
- `convex_comb_mem_Icc_min_max`: Lemma 5.2.
- `rNaturalDepth_one_satisfiesP3b`: Theorem 4.3.

## Source correspondence

- `Median-20231020bis.tex`:
  - Section 4 (lines 431–434): Proposition 4.1 (`oneMedianSet_eq_depthMedianSet_rNaturalDepth_one`).
  - Section 4 (lines 440–442) and Section 5 (lines 750–822): Theorem 4.2
    (`oneMedianSet_eq_supportMedianSet`), `sinovaMedian_mem_oneMedianSet`,
    `grzegorzewskiMedian_mem_oneMedianSet`.
  - Section 4 (lines 447–459) and Section 5 (lines 828–878): `SatisfiesP3b`, Lemma 5.2
    (`convex_comb_mem_Icc_min_max`), and Theorem 4.3 (`rNaturalDepth_one_satisfiesP3b`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_13478

open _root_.ProbabilityTheory ProbabilityTheory

section OneMedianAndSupportMedians

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Proposition 4.1** (lines 431–434): For every
$\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$, the 1-median set $\Med_1(\mathcal{X})$ coincides
with the depth median set $\Med(\mathcal{X}; D_1)$ of the 1-natural depth $D_1$. -/
theorem oneMedianSet_eq_depthMedianSet_rNaturalDepth_one
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemFuzzyLp X P 1) :
    oneMedianSet X P = depthMedianSet (rNaturalDepth 1) X P := by
  ext A
  rw [mem_oneMedianSet_iff, mem_depthMedianSet_iff]
  refine ⟨fun h U ↦ ?_, fun h U ↦ ?_⟩
  · exact (rNaturalDepth_le_iff_integral_ge
      (integrable_rhoMetric_one hX U) (integrable_rhoMetric_one hX A)).mpr (h U)
  · exact (rNaturalDepth_le_iff_integral_ge
      (integrable_rhoMetric_one hX U) (integrable_rhoMetric_one hX A)).mp (h U)

private lemma integrable_integral_abs_supportFun_sub
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemFuzzyLp X P 1) (W : FuzzyConvexBody ℝ) :
    Integrable (fun p : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      ∫ ω, |W.supportFun p.1 p.2 - (X ω).supportFun p.1 p.2| ∂P) (rhoMeasure ℝ) := by
  let f : (Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Ω → ℝ := fun q ↦
    |W.supportFun q.1.1 q.1.2 - (X q.2).supportFun q.1.1 q.1.2|
  have hf_meas : Measurable f :=
    continuous_abs.measurable.comp
      (((measurable_supportFun_pair W).comp measurable_fst).sub
        (measurable_supportFun_prod hX.1))
  have hf_int : Integrable f ((rhoMeasure ℝ).prod P) := by
    have hg : Integrable (fun q : (Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Ω ↦
        W.zeroRadius + (X q.2).zeroRadius) ((rhoMeasure ℝ).prod P) :=
      ((integrable_const W.zeroRadius).add (by simpa [Real.rpow_one] using hX.2)).comp_snd
        (rhoMeasure ℝ)
    refine hg.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards with q
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_supportFun_sub_supportFun_le W (X q.2) q.1.1 q.1.2
  exact hf_int.integral_prod_left

private lemma integral_abs_supportFun_sub_le_of_mem_medianSet
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemFuzzyLp X P 1) {A : FuzzyConvexBody ℝ}
    (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1)
    (hA : A.supportFun u α ∈ medianSet P (fun ω ↦ (X ω).supportFun u α))
    (U : FuzzyConvexBody ℝ) :
    ∫ ω, |A.supportFun u α - (X ω).supportFun u α| ∂P ≤
      ∫ ω, |U.supportFun u α - (X ω).supportFun u α| ∂P := by
  let Z : Ω → ℝ := fun ω ↦ (X ω).supportFun u α
  have hZ_meas : Measurable Z := measurable_supportFun_at hX.1 u α
  have hZ_int : Integrable Z P := integrable_supportFun_at hX α
  have hbdd : BddBelow (Set.range fun z : ℝ ↦ ∫ ω, |Z ω - z| ∂P) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact integral_nonneg fun _ ↦ abs_nonneg _⟩
  have hmin : ∫ ω, |Z ω - A.supportFun u α| ∂P = ⨅ z : ℝ, ∫ ω, |Z ω - z| ∂P :=
    (mem_medianSet_iff_integral_abs_sub_eq_iInf hZ_meas hZ_int (A.supportFun u α)).mp hA
  have hle : ∫ ω, |Z ω - A.supportFun u α| ∂P ≤ ∫ ω, |Z ω - U.supportFun u α| ∂P :=
    hmin.le.trans (ciInf_le hbdd (U.supportFun u α))
  simpa only [Z, abs_sub_comm] using hle

private lemma supportMedianSet_subset_oneMedianSet
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemFuzzyLp X P 1) :
    supportMedianSet X P ⊆ oneMedianSet X P := by
  intro A hA
  rw [mem_supportMedianSet_iff] at hA
  rw [mem_oneMedianSet_iff]
  intro U
  rw [integral_rhoMetric_one_eq hX A, integral_rhoMetric_one_eq hX U]
  refine integral_mono (integrable_integral_abs_supportFun_sub hX A)
    (integrable_integral_abs_supportFun_sub hX U) fun p ↦ ?_
  exact integral_abs_supportFun_sub_le_of_mem_medianSet hX p.1 p.2 (hA p.1 p.2) U

private lemma exists_notMem_Ioo_of_comap_Icc_eq_zero
    {K : Set (Set.Icc (0 : ℝ) 1)}
    (hK : ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) K = 0)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hab : a < b) :
    ∃ β : Set.Icc (0 : ℝ) 1, a < β.1 ∧ β.1 < b ∧ β ∉ K := by
  let νIcc : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
  let J : Set (Set.Icc (0 : ℝ) 1) := {β | a < β.1 ∧ β.1 < b}
  have hJ_val : νIcc J = volume (Set.Ioo a b) := by
    have hemb := MeasurableEmbedding.subtype_coe
      (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
    rw [hemb.comap_apply]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, J, Set.mem_Ioo]
    refine ⟨fun ⟨β, hβ, hEq⟩ ↦ hEq ▸ hβ, fun hx ↦ ?_⟩
    exact ⟨⟨x, ha0.trans hx.1.le, hx.2.le.trans hb1⟩, hx, rfl⟩
  have hJ_pos : 0 < νIcc J := by
    rw [hJ_val, Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  by_contra! hall
  have hsub : J ⊆ K := fun β hβ ↦ hall β hβ.1 hβ.2
  exact hJ_pos.not_ge ((measure_mono hsub).trans_eq hK)

private lemma oneMedianSet_subset_supportMedianSet
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemFuzzyLp X P 1) :
    oneMedianSet X P ⊆ supportMedianSet X P := by
  intro B hB
  let A : FuzzyConvexBody ℝ := grzegorzewskiMedian X P hX.1
  have hA_supp : A ∈ supportMedianSet X P := grzegorzewskiMedian_mem_supportMedianSet X P hX.1
  have hA_one : A ∈ oneMedianSet X P := supportMedianSet_subset_oneMedianSet hX hA_supp
  rw [mem_oneMedianSet_iff] at hB hA_one
  have hint_eq : ∫ ω, B.rhoMetric 1 (X ω) ∂P = ∫ ω, A.rhoMetric 1 (X ω) ∂P :=
    le_antisymm (hB A) (hA_one B)
  rw [integral_rhoMetric_one_eq hX B, integral_rhoMetric_one_eq hX A] at hint_eq
  let gB : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦
    ∫ ω, |B.supportFun p.1 p.2 - (X ω).supportFun p.1 p.2| ∂P
  let gA : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦
    ∫ ω, |A.supportFun p.1 p.2 - (X ω).supportFun p.1 p.2| ∂P
  have hgB_int : Integrable gB (rhoMeasure ℝ) := integrable_integral_abs_supportFun_sub hX B
  have hgA_int : Integrable gA (rhoMeasure ℝ) := integrable_integral_abs_supportFun_sub hX A
  have hdiff_zero : ∫ p, (gB p - gA p) ∂rhoMeasure ℝ = 0 := by
    rw [integral_sub hgB_int hgA_int]
    exact sub_eq_zero.mpr hint_eq
  have hdiff_nonneg : ∀ p, 0 ≤ gB p - gA p := by
    intro p
    rw [mem_supportMedianSet_iff] at hA_supp
    have hle : gA p ≤ gB p :=
      integral_abs_supportFun_sub_le_of_mem_medianSet hX p.1 p.2 (hA_supp p.1 p.2) B
    linarith
  have hae_eq : ∀ᵐ p ∂rhoMeasure ℝ, gB p = gA p := by
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hdiff_nonneg) (hgB_int.sub hgA_int)).mp hdiff_zero
    filter_upwards [hae0] with p hp
    exact sub_eq_zero.mp hp
  let K : Set (Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
    {p | B.supportFun p.1 p.2 ∉ medianSet P (fun ω ↦ (X ω).supportFun p.1 p.2)}
  have hK_null : rhoMeasure ℝ K = 0 := by
    rw [← ae_iff]
    filter_upwards [hae_eq] with p hp
    rw [mem_supportMedianSet_iff] at hA_supp
    let Z : Ω → ℝ := fun ω ↦ (X ω).supportFun p.1 p.2
    have hZ_meas : Measurable Z := measurable_supportFun_at hX.1 p.1 p.2
    have hZ_int : Integrable Z P := integrable_supportFun_at hX p.2
    have hminA : ∫ ω, |Z ω - A.supportFun p.1 p.2| ∂P = ⨅ z : ℝ, ∫ ω, |Z ω - z| ∂P :=
      (mem_medianSet_iff_integral_abs_sub_eq_iInf hZ_meas hZ_int (A.supportFun p.1 p.2)).mp
        (hA_supp p.1 p.2)
    have hminB : ∫ ω, |Z ω - B.supportFun p.1 p.2| ∂P = ⨅ z : ℝ, ∫ ω, |Z ω - z| ∂P := by
      have hp' : ∫ ω, |Z ω - B.supportFun p.1 p.2| ∂P = ∫ ω, |Z ω - A.supportFun p.1 p.2| ∂P := by
        simpa only [gB, gA, Z, abs_sub_comm] using hp
      exact hp'.trans hminA
    exact (mem_medianSet_iff_integral_abs_sub_eq_iInf hZ_meas hZ_int (B.supportFun p.1 p.2)).mpr
      hminB
  rw [mem_supportMedianSet_iff]
  intro u α
  let νIcc : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
  let Ku : Set (Set.Icc (0 : ℝ) 1) := {β | (u, β) ∈ K}
  have hKu_null : νIcc Ku = 0 := by
    have hsub : ({u} : Set (Metric.sphere (0 : ℝ) 1)) ×ˢ Ku ⊆ K := by
      rintro ⟨v, β⟩ ⟨hv, hβ⟩
      rw [Set.mem_singleton_iff] at hv
      subst hv
      exact hβ
    have hprod0 : rhoMeasure ℝ ({u} ×ˢ Ku) = 0 :=
      le_antisymm ((measure_mono hsub).trans_eq hK_null) bot_le
    rw [rhoMeasure_def, Measure.prod_prod] at hprod0
    have hu_pos : (TauCeti.Probability.uniformSphereMeasure ℝ) {u} ≠ 0 := by
      rw [TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one (E := ℝ) (by simp) u]
      simp
    exact (mul_eq_zero.mp hprod0).resolve_left hu_pos
  rcases eq_or_lt_of_le α.2.1 with hα0 | hα_pos
  · have hα_eq : α = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hα0.symm
    subst hα_eq
    have hex0 : ∃ β : Set.Icc (0 : ℝ) 1, 0 < β.1 ∧ β.1 < 1 ∧ β ∉ Ku :=
      exists_notMem_Ioo_of_comap_Icc_eq_zero hKu_null le_rfl le_rfl zero_lt_one
    have hstep : ∀ β : Set.Icc (0 : ℝ) 1, 0 < β.1 → ∀ n : ℕ,
        ∃ γ : Set.Icc (0 : ℝ) 1, 0 < γ.1 ∧ γ.1 < min β.1 (1 / ((n + 2 : ℕ) : ℝ)) ∧ γ ∉ Ku :=
      fun β hβ n ↦ exists_notMem_Ioo_of_comap_Icc_eq_zero hKu_null le_rfl
        ((min_le_right _ _).trans ((div_le_one (by positivity)).mpr
          (by exact_mod_cast Nat.le_add_left 1 (n + 1))))
        (lt_min hβ (by positivity))
    let seq : ℕ → Set.Icc (0 : ℝ) 1 := Nat.rec
      (Classical.choose hex0)
      (fun n prev ↦
        if hprev : 0 < prev.1 then Classical.choose (hstep prev hprev n) else prev)
    have hseq_prop : ∀ n, 0 < (seq n).1 ∧ (seq n).1 < 1 / ((n + 1 : ℕ) : ℝ) ∧ seq n ∉ Ku := by
      intro n
      induction n with
      | zero =>
        obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex0
        refine ⟨h1, ?_, h3⟩
        simpa [seq] using h2
      | succ n ih =>
        have hsucc : seq (n + 1) = Classical.choose (hstep (seq n) ih.1 n) := by
          change (if hprev : 0 < (seq n).1 then Classical.choose (hstep (seq n) hprev n)
            else seq n) = _
          split_ifs with hprev
          · rfl
          · exact absurd ih.1 hprev
        rw [hsucc]
        obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hstep (seq n) ih.1 n)
        refine ⟨h1, h2.trans_le (min_le_right _ _), h3⟩
    have hseq_anti : ∀ n, seq (n + 1) ≤ seq n := by
      intro n
      have hsucc : seq (n + 1) = Classical.choose (hstep (seq n) (hseq_prop n).1 n) := by
        change (if hprev : 0 < (seq n).1 then Classical.choose (hstep (seq n) hprev n)
          else seq n) = _
        split_ifs with hprev
        · rfl
        · exact absurd (hseq_prop n).1 hprev
      change (seq (n + 1)).1 ≤ (seq n).1
      rw [hsucc]
      exact ((Classical.choose_spec (hstep (seq n) (hseq_prop n).1 n)).2.1.trans_le
        (min_le_left _ _)).le
    have hseq_lim : Tendsto seq atTop (nhds ⟨0, le_rfl, zero_le_one⟩) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (seq n).2.1)]
      change (seq n).1 - 0 < ε
      have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have h2 := (hseq_prop n).2.1
      push_cast at h1 h2 hN ⊢
      linarith
    let b : ℝ := B.supportFun u ⟨0, le_rfl, zero_le_one⟩
    have hb_lim : Tendsto (fun n ↦ B.supportFun u (seq n)) atTop (nhds b) :=
      B.tendsto_supportFun_seq_zero (u : ℝ) hseq_lim
    have hb_le : ∀ n, B.supportFun u (seq n) ≤ b := fun n ↦
      B.supportFun_antitone (u : ℝ) (seq n).2.1
    have hP_le : 1 / 2 ≤ P.real {ω | (X ω).supportFun u ⟨0, le_rfl, zero_le_one⟩ ≤ b} := by
      have hlim_lo := tendsto_lowerMedian_of_monotone (P := P)
        (fun n ↦ measurable_supportFun_at hX.1 u (seq n))
        (measurable_supportFun_at hX.1 u ⟨0, le_rfl, zero_le_one⟩)
        (fun n ω ↦ (X ω).supportFun_antitone (u : ℝ) (hseq_anti n))
        (fun n ω ↦ (X ω).supportFun_antitone (u : ℝ) (seq n).2.1)
        (fun ω ↦ (X ω).tendsto_supportFun_seq_zero (u : ℝ) hseq_lim)
      have hlo_le : lowerMedian P (fun ω ↦ (X ω).supportFun u ⟨0, le_rfl, zero_le_one⟩) ≤ b := by
        refine le_of_tendsto hlim_lo (Filter.Eventually.of_forall fun n ↦ ?_)
        have hmem_n :
            B.supportFun u (seq n) ∈ medianSet P (fun ω ↦ (X ω).supportFun u (seq n)) := by
          have hnot := (hseq_prop n).2.2
          simpa [Ku, K] using hnot
        rw [medianSet_eq_Icc (measurable_supportFun_at hX.1 u (seq n)), Set.mem_Icc] at hmem_n
        exact hmem_n.1.trans (hb_le n)
      have hlm := lowerMedian_mem_medianSet
        (measurable_supportFun_at hX.1 u ⟨0, le_rfl, zero_le_one⟩) (P := P)
      rw [mem_medianSet_iff, isMedian_iff] at hlm
      exact hlm.1.trans (measureReal_mono fun ω hω ↦ hω.trans hlo_le)
    have hP_ge : 1 / 2 ≤ P.real {ω | b ≤ (X ω).supportFun u ⟨0, le_rfl, zero_le_one⟩} := by
      let S : ℕ → Set Ω := fun n ↦
        {ω | B.supportFun u (seq n) ≤ (X ω).supportFun u ⟨0, le_rfl, zero_le_one⟩}
      have hS_anti : Antitone S := fun l r hlr ω hω ↦
        (B.supportFun_antitone (u : ℝ) (antitone_nat_of_succ_le hseq_anti hlr)).trans hω
      have hS_inter : (⋂ n, S n) = {ω | b ≤ (X ω).supportFun u ⟨0, le_rfl, zero_le_one⟩} := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
        exact ⟨fun h ↦ le_of_tendsto hb_lim (Filter.Eventually.of_forall h),
          fun h n ↦ (hb_le n).trans h⟩
      have ht := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iInter_atTop
          (fun n ↦ (measurableSet_le measurable_const
            (measurable_supportFun_at hX.1 u ⟨0, le_rfl, zero_le_one⟩)).nullMeasurableSet)
          hS_anti ⟨0, measure_ne_top P _⟩)
      rw [hS_inter] at ht
      refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ ?_)
      have hmem_n : B.supportFun u (seq n) ∈ medianSet P (fun ω ↦ (X ω).supportFun u (seq n)) := by
        have hnot := (hseq_prop n).2.2
        simpa [Ku, K] using hnot
      rw [mem_medianSet_iff, isMedian_iff] at hmem_n
      exact hmem_n.2.trans (measureReal_mono fun ω hω ↦
        hω.trans ((X ω).supportFun_antitone (u : ℝ) (seq n).2.1))
    rw [mem_medianSet_iff, isMedian_iff]
    exact ⟨hP_le, hP_ge⟩
  · have hex0 : ∃ β : Set.Icc (0 : ℝ) 1, max 0 (α.1 - 1) < β.1 ∧ β.1 < α.1 ∧ β ∉ Ku :=
      exists_notMem_Ioo_of_comap_Icc_eq_zero hKu_null (le_max_left _ _) α.2.2
        (max_lt hα_pos (by linarith))
    have hstep : ∀ β : Set.Icc (0 : ℝ) 1, β.1 < α.1 → ∀ n : ℕ,
        ∃ γ : Set.Icc (0 : ℝ) 1,
          max β.1 (α.1 - 1 / ((n + 2 : ℕ) : ℝ)) < γ.1 ∧ γ.1 < α.1 ∧ γ ∉ Ku := by
      intro β hβ n
      have hpos_div : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      exact exists_notMem_Ioo_of_comap_Icc_eq_zero hKu_null
        (le_max_of_le_left β.2.1) α.2.2 (max_lt hβ (by linarith))
    let seq : ℕ → Set.Icc (0 : ℝ) 1 := Nat.rec
      (Classical.choose hex0)
      (fun n prev ↦
        if hprev : prev.1 < α.1 then Classical.choose (hstep prev hprev n) else prev)
    have hseq_prop : ∀ n,
        α.1 - 1 / ((n + 1 : ℕ) : ℝ) ≤ (seq n).1 ∧ (seq n).1 < α.1 ∧ seq n ∉ Ku := by
      intro n
      induction n with
      | zero =>
        obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex0
        refine ⟨?_, h2, h3⟩
        have h1' := (le_max_right (0 : ℝ) (α.1 - 1)).trans h1.le
        simpa [seq] using h1'
      | succ n ih =>
        have hsucc : seq (n + 1) = Classical.choose (hstep (seq n) ih.2.1 n) := by
          change (if hprev : (seq n).1 < α.1 then Classical.choose (hstep (seq n) hprev n)
            else seq n) = _
          split_ifs with hprev
          · rfl
          · exact absurd ih.2.1 hprev
        rw [hsucc]
        obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hstep (seq n) ih.2.1 n)
        refine ⟨(le_max_right _ _).trans h1.le, h2, h3⟩
    have hseq_mono : ∀ n, seq n ≤ seq (n + 1) := by
      intro n
      have hsucc : seq (n + 1) = Classical.choose (hstep (seq n) (hseq_prop n).2.1 n) := by
        change (if hprev : (seq n).1 < α.1 then Classical.choose (hstep (seq n) hprev n)
          else seq n) = _
        split_ifs with hprev
        · rfl
        · exact absurd (hseq_prop n).2.1 hprev
      change (seq n).1 ≤ (seq (n + 1)).1
      rw [hsucc]
      exact ((le_max_left _ _).trans
        (Classical.choose_spec (hstep (seq n) (hseq_prop n).2.1 n)).1.le)
    have hseq_lim : Tendsto seq atTop (nhds α) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (show (seq n).1 ≤ α.1 from (hseq_prop n).2.1.le)), neg_sub]
      have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have h2 := (hseq_prop n).1
      push_cast at h1 h2 hN ⊢
      linarith
    let b : ℝ := B.supportFun u α
    have hb_lim : Tendsto (fun n ↦ B.supportFun u (seq n)) atTop (nhds b) :=
      B.tendsto_supportFun_seq_of_le (u : ℝ) hα_pos (fun n ↦ (hseq_prop n).2.1.le) hseq_lim
    have hb_ge : ∀ n, b ≤ B.supportFun u (seq n) := fun n ↦
      B.supportFun_antitone (u : ℝ) (hseq_prop n).2.1.le
    have hP_ge : 1 / 2 ≤ P.real {ω | b ≤ (X ω).supportFun u α} := by
      have hlim_hi := tendsto_upperMedian_of_antitone (P := P)
        (fun n ↦ measurable_supportFun_at hX.1 u (seq n))
        (measurable_supportFun_at hX.1 u α)
        (fun n ω ↦ (X ω).supportFun_antitone (u : ℝ) (hseq_mono n))
        (fun n ω ↦ (X ω).supportFun_antitone (u : ℝ) (hseq_prop n).2.1.le)
        (fun ω ↦ (X ω).tendsto_supportFun_seq_of_le (u : ℝ) hα_pos
          (fun n ↦ (hseq_prop n).2.1.le) hseq_lim)
      have hb_le_hi : b ≤ upperMedian P (fun ω ↦ (X ω).supportFun u α) := by
        refine ge_of_tendsto hlim_hi (Filter.Eventually.of_forall fun n ↦ ?_)
        have hmem_n :
            B.supportFun u (seq n) ∈ medianSet P (fun ω ↦ (X ω).supportFun u (seq n)) := by
          have hnot := (hseq_prop n).2.2
          simpa [Ku, K] using hnot
        rw [medianSet_eq_Icc (measurable_supportFun_at hX.1 u (seq n)), Set.mem_Icc] at hmem_n
        exact (hb_ge n).trans hmem_n.2
      have hum := upperMedian_mem_medianSet (measurable_supportFun_at hX.1 u α) (P := P)
      rw [mem_medianSet_iff, isMedian_iff] at hum
      exact hum.2.trans (measureReal_mono fun ω hω ↦ hb_le_hi.trans hω)
    have hP_le : 1 / 2 ≤ P.real {ω | (X ω).supportFun u α ≤ b} := by
      let S : ℕ → Set Ω := fun n ↦ {ω | (X ω).supportFun u α ≤ B.supportFun u (seq n)}
      have hS_anti : Antitone S := fun l r hlr ω hω ↦
        hω.trans (B.supportFun_antitone (u : ℝ) (monotone_nat_of_le_succ hseq_mono hlr))
      have hS_inter : (⋂ n, S n) = {ω | (X ω).supportFun u α ≤ b} := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
        exact ⟨fun h ↦ ge_of_tendsto hb_lim (Filter.Eventually.of_forall h),
          fun h n ↦ h.trans (hb_ge n)⟩
      have ht := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iInter_atTop
          (fun n ↦ (measurableSet_le (measurable_supportFun_at hX.1 u α)
            measurable_const).nullMeasurableSet)
          hS_anti ⟨0, measure_ne_top P _⟩)
      rw [hS_inter] at ht
      refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ ?_)
      have hmem_n : B.supportFun u (seq n) ∈ medianSet P (fun ω ↦ (X ω).supportFun u (seq n)) := by
        have hnot := (hseq_prop n).2.2
        simpa [Ku, K] using hnot
      rw [mem_medianSet_iff, isMedian_iff] at hmem_n
      exact hmem_n.1.trans (measureReal_mono fun ω hω ↦
        ((X ω).supportFun_antitone (u : ℝ) (hseq_prop n).2.1.le).trans hω)
    rw [mem_medianSet_iff, isMedian_iff]
    exact ⟨hP_le, hP_ge⟩

/-- **Theorem 4.2** (lines 440–442, proof lines 750–822): For every
$\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$, the set of 1-medians $\Med_1(\mathcal{X})$
coincides with the set of support medians $\Med_s(\mathcal{X})$. -/
theorem oneMedianSet_eq_supportMedianSet
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemFuzzyLp X P 1) :
    oneMedianSet X P = supportMedianSet X P :=
  Set.Subset.antisymm (oneMedianSet_subset_supportMedianSet hX)
    (supportMedianSet_subset_oneMedianSet hX)

/-- **Eq. (10)** (Sinova et al. 2012, Theorem 4.1): Sinova et al.'s
fuzzy median $\med_{Si}(\mathcal{X})$ belongs to $\Med_1(\mathcal{X})$ for every
$\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$. -/
theorem sinovaMedian_mem_oneMedianSet
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemFuzzyLp X P 1) :
    sinovaMedian X P hX.1 ∈ oneMedianSet X P := by
  rw [oneMedianSet_eq_supportMedianSet hX]
  exact sinovaMedian_mem_supportMedianSet X P hX.1

/-- Grzegorzewski's fuzzy median $\med_{Gr}(\mathcal{X})$ belongs to $\Med_1(\mathcal{X})$ for
every $\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$. -/
theorem grzegorzewskiMedian_mem_oneMedianSet
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemFuzzyLp X P 1) :
    grzegorzewskiMedian X P hX.1 ∈ oneMedianSet X P := by
  rw [oneMedianSet_eq_supportMedianSet hX]
  exact grzegorzewskiMedian_mem_supportMedianSet X P hX.1

end OneMedianAndSupportMedians

section PropertyP3b

/-- Geometric fuzzy depth property P3b (Section 4, lines 448–452): for every depth median
`A ∈ depthMedianSetOn J D X P` and all `U, V ∈ J` lying on a metric segment
`d A V = d A U + d U V`, the depth decreases monotonically along the segment:
`D A X P ≥ D U X P ∧ D U X P ≥ D V X P`. -/
def SatisfiesP3b {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : FuzzyConvexBody E → (Ω → FuzzyConvexBody E) → Measure Ω → ℝ)
    (d : FuzzyConvexBody E → FuzzyConvexBody E → ℝ)
    (J : Set (FuzzyConvexBody E))
    (X : Ω → FuzzyConvexBody E) (P : Measure Ω) : Prop :=
  ∀ A ∈ depthMedianSetOn J D X P, ∀ U ∈ J, ∀ V ∈ J,
    d A V = d A U + d U V → D A X P ≥ D U X P ∧ D U X P ≥ D V X P

/-- Definitional unfolding of `SatisfiesP3b`. -/
lemma satisfiesP3b_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : FuzzyConvexBody E → (Ω → FuzzyConvexBody E) → Measure Ω → ℝ)
    (d : FuzzyConvexBody E → FuzzyConvexBody E → ℝ)
    (J : Set (FuzzyConvexBody E))
    (X : Ω → FuzzyConvexBody E) (P : Measure Ω) :
    SatisfiesP3b D d J X P ↔
      ∀ A ∈ depthMedianSetOn J D X P, ∀ U ∈ J, ∀ V ∈ J,
        d A V = d A U + d U V → D A X P ≥ D U X P ∧ D U X P ≥ D V X P :=
  Iff.rfl

/-- Characterization of `SatisfiesP3b`. -/
@[simp, grind =]
lemma satisfiesP3b_iff {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : FuzzyConvexBody E → (Ω → FuzzyConvexBody E) → Measure Ω → ℝ}
    {d : FuzzyConvexBody E → FuzzyConvexBody E → ℝ}
    {J : Set (FuzzyConvexBody E)}
    {X : Ω → FuzzyConvexBody E} {P : Measure Ω} :
    SatisfiesP3b D d J X P ↔
      ∀ A ∈ depthMedianSetOn J D X P, ∀ U ∈ J, ∀ V ∈ J,
        d A V = d A U + d U V → D A X P ≥ D U X P ∧ D U X P ≥ D V X P :=
  Iff.rfl

/-- **Lemma 5.2** (lines 828–831, generalized from $\lambda \in [0, 1]$ to
$\lambda \ge 0$): For any $x, y \in \mathbb{R}$ and $\lambda \ge 0$,
$(1 + \lambda)^{-1} (x + \lambda y) \in [\min\{x, y\}, \max\{x, y\}]$. -/
lemma convex_comb_mem_Icc_min_max {x y lam : ℝ} (h0 : 0 ≤ lam) :
    (1 / (1 + lam)) * (x + lam * y) ∈ Set.Icc (min x y) (max x y) := by
  have hpos : 0 < 1 + lam := by linarith
  rw [Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
    nlinarith [min_le_left x y, min_le_right x y]
  · rw [one_div, inv_mul_eq_div, div_le_iff₀ hpos]
    nlinarith [le_max_left x y, le_max_right x y]

private lemma exists_convex_comb_of_abs_sub_eq_add {a u v : ℝ}
    (heq : |a - u| + |u - v| = |a - v|) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, u = r * a + (1 - r) * v := by
  by_cases hav : a = v
  · subst hav
    simp only [sub_self, abs_zero] at heq
    have hnn1 : 0 ≤ |a - u| := abs_nonneg _
    have hnn2 : 0 ≤ |u - a| := abs_nonneg _
    have hau : |a - u| = 0 := by linarith
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    linarith [sub_eq_zero.mp (abs_eq_zero.mp hau)]
  · have hva : v - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hav)
    let r : ℝ := (v - u) / (v - a)
    have h1r : 1 - r = (u - a) / (v - a) := by
      dsimp only [r]
      field_simp
      ring
    have hsq : |a - u| * |u - v| = (a - u) * (u - v) := by
      have h1 : (|a - u| + |u - v|) ^ 2 = |a - v| ^ 2 := by rw [heq]
      rw [sq_abs] at h1
      have h2 : (|a - u| + |u - v|) ^ 2 =
          (a - u) ^ 2 + (u - v) ^ 2 + 2 * (|a - u| * |u - v|) := by
        rw [add_sq, sq_abs, sq_abs]
        ring
      linarith [show (a - v) ^ 2 = (a - u) ^ 2 + (u - v) ^ 2 + 2 * ((a - u) * (u - v)) by ring]
    have hprod_nn : 0 ≤ (u - a) * (v - u) := by
      have hnn : 0 ≤ |a - u| * |u - v| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith [show (u - a) * (v - u) = (a - u) * (u - v) by ring]
    have hr_prod : 0 ≤ r * (1 - r) := by
      rw [h1r]
      have hquot : r * ((u - a) / (v - a)) = ((u - a) * (v - u)) / (v - a) ^ 2 := by
        dsimp only [r]
        field_simp
      rw [hquot]
      exact div_nonneg hprod_nn (sq_nonneg _)
    refine ⟨r, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [h1r]
    dsimp only [r]
    field_simp
    ring

/-- **Theorem 4.3** (lines 457–459, proof lines 833–878): For every
$\mathcal{X} \in L^1[\mathcal{F}_c(\mathbb{R})]$, the 1-natural depth $D_1$ satisfies property P3b
with respect to the $\rho_1$ metric on $\mathcal{F}_c(\mathbb{R})$. -/
theorem rNaturalDepth_one_satisfiesP3b
    {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → FuzzyConvexBody ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemFuzzyLp X P 1) :
    SatisfiesP3b (rNaturalDepth 1) (FuzzyConvexBody.rhoMetric 1) Set.univ X P := by
  intro A hA U _ V _ hd
  refine ⟨hA.2 U (Set.mem_univ U), ?_⟩
  rw [ge_iff_le,
    rNaturalDepth_le_iff_integral_ge
      (integrable_rhoMetric_one hX V) (integrable_rhoMetric_one hX U),
    integral_rhoMetric_one_eq hX U, integral_rhoMetric_one_eq hX V]
  have hA_med : A ∈ depthMedianSet (rNaturalDepth 1) X P := hA
  rw [← oneMedianSet_eq_depthMedianSet_rNaturalDepth_one hX,
    oneMedianSet_eq_supportMedianSet hX, mem_supportMedianSet_iff] at hA_med
  let fAU : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦
    |A.supportFun p.1 p.2 - U.supportFun p.1 p.2|
  let fUV : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦
    |U.supportFun p.1 p.2 - V.supportFun p.1 p.2|
  let fAV : Metric.sphere (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦
    |A.supportFun p.1 p.2 - V.supportFun p.1 p.2|
  have hAU_int : Integrable fAU (rhoMeasure ℝ) :=
    by simpa [fAU, Real.rpow_one] using integrable_abs_supportFun_sub_rpow A U zero_le_one
  have hUV_int : Integrable fUV (rhoMeasure ℝ) :=
    by simpa [fUV, Real.rpow_one] using integrable_abs_supportFun_sub_rpow U V zero_le_one
  have hAV_int : Integrable fAV (rhoMeasure ℝ) :=
    by simpa [fAV, Real.rpow_one] using integrable_abs_supportFun_sub_rpow A V zero_le_one
  have hsum_int : Integrable (fun p ↦ fAU p + fUV p) (rhoMeasure ℝ) := hAU_int.add hUV_int
  have hd_int : ∫ p, (fAU p + fUV p - fAV p) ∂rhoMeasure ℝ = 0 := by
    rw [integral_sub hsum_int hAV_int, integral_add hAU_int hUV_int]
    have hd' : ∫ p, fAV p ∂rhoMeasure ℝ =
        ∫ p, fAU p ∂rhoMeasure ℝ + ∫ p, fUV p ∂rhoMeasure ℝ := by
      simpa only [FuzzyConvexBody.rhoMetric_def, div_one, Real.rpow_one, fAU, fUV, fAV] using hd
    linarith
  have hd_nn : ∀ p, 0 ≤ fAU p + fUV p - fAV p := fun p ↦ by
    have htri : fAV p ≤ fAU p + fUV p := by
      simpa only [fAU, fUV, fAV] using
        abs_sub_le (A.supportFun p.1 p.2) (U.supportFun p.1 p.2) (V.supportFun p.1 p.2)
    linarith
  have hae_tri : ∀ᵐ p ∂rhoMeasure ℝ, fAU p + fUV p = fAV p := by
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hd_nn) ((hAU_int.add hUV_int).sub hAV_int)).mp hd_int
    filter_upwards [hae0] with p hp
    exact sub_eq_zero.mp hp
  refine integral_mono_ae (integrable_integral_abs_supportFun_sub hX U)
    (integrable_integral_abs_supportFun_sub hX V) ?_
  filter_upwards [hae_tri] with p hp
  obtain ⟨r, ⟨hr0, hr1⟩, hu_eq⟩ := exists_convex_comb_of_abs_sub_eq_add hp
  have h1r0 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  let Z : Ω → ℝ := fun ω ↦ (X ω).supportFun p.1 p.2
  have hAV_le : ∫ ω, |A.supportFun p.1 p.2 - Z ω| ∂P ≤ ∫ ω, |V.supportFun p.1 p.2 - Z ω| ∂P :=
    integral_abs_supportFun_sub_le_of_mem_medianSet hX p.1 p.2 (hA_med p.1 p.2) V
  have hpt : ∀ ω, |U.supportFun p.1 p.2 - Z ω| ≤
      r * |A.supportFun p.1 p.2 - Z ω| + (1 - r) * |V.supportFun p.1 p.2 - Z ω| := fun ω ↦ by
    have hsplit : U.supportFun p.1 p.2 - Z ω =
        r * (A.supportFun p.1 p.2 - Z ω) + (1 - r) * (V.supportFun p.1 p.2 - Z ω) := by
      rw [hu_eq]
      ring
    rw [hsplit]
    calc |r * (A.supportFun p.1 p.2 - Z ω) + (1 - r) * (V.supportFun p.1 p.2 - Z ω)|
        ≤ |r * (A.supportFun p.1 p.2 - Z ω)| + |(1 - r) * (V.supportFun p.1 p.2 - Z ω)| :=
          abs_add_le _ _
      _ = r * |A.supportFun p.1 p.2 - Z ω| + (1 - r) * |V.supportFun p.1 p.2 - Z ω| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg h1r0]
  have hint_U : Integrable (fun ω ↦ |U.supportFun p.1 p.2 - Z ω|) P :=
    integrable_abs_supportFun_sub hX U p.1 p.2
  have hint_A : Integrable (fun ω ↦ |A.supportFun p.1 p.2 - Z ω|) P :=
    integrable_abs_supportFun_sub hX A p.1 p.2
  have hint_V : Integrable (fun ω ↦ |V.supportFun p.1 p.2 - Z ω|) P :=
    integrable_abs_supportFun_sub hX V p.1 p.2
  have hmono_int : ∫ ω, |U.supportFun p.1 p.2 - Z ω| ∂P ≤
      ∫ ω, (r * |A.supportFun p.1 p.2 - Z ω| + (1 - r) * |V.supportFun p.1 p.2 - Z ω|) ∂P :=
    integral_mono hint_U ((hint_A.const_mul r).add (hint_V.const_mul (1 - r))) hpt
  rw [integral_add (hint_A.const_mul r) (hint_V.const_mul (1 - r)),
    integral_const_mul, integral_const_mul] at hmono_int
  calc ∫ ω, |U.supportFun p.1 p.2 - Z ω| ∂P
      ≤ r * ∫ ω, |A.supportFun p.1 p.2 - Z ω| ∂P +
          (1 - r) * ∫ ω, |V.supportFun p.1 p.2 - Z ω| ∂P := hmono_int
    _ ≤ r * ∫ ω, |V.supportFun p.1 p.2 - Z ω| ∂P +
          (1 - r) * ∫ ω, |V.supportFun p.1 p.2 - Z ω| ∂P := by
        nlinarith
    _ = ∫ ω, |V.supportFun p.1 p.2 - Z ω| ∂P := by ring

end PropertyP3b

end Papers.arxiv_2310_13478
