module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Hamdi, Deniz Gündüz, "The
   Rate-Distortion-Perception Trade-off with Side Information", arXiv:2305.13116 (v1),
   https://arxiv.org/abs/2305.13116. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13116.MainResult
public import Papers.arxiv_2305_13116.GaussianSingleLetter

/-!
# Operational Infimal Gaussian Rates and Repaired Theorem 14

This module completes Section VI (`\label{sec:gaussian}`, `\label{theorem:gaussian}`) of
`arXiv:2305.13116v1` using standard Lean axioms:

1. **Operational infimal rate**: `opInfRate A Δ := sInf {R : ℝ | (R, Δ) ∈ A}` and `opInfRate_def`.
2. **Upward monotonicity and inclusions**: `achievableSetDInfPerfect_mono_right`,
   `achievableSetDInf_mono_right`, `achievableSetEDInfPerfect_mono_right`,
   `achievableSetEDInf_mono_right`, `closure_achievableSetEDInf_mono_right`,
   `achievableSetDInfPerfect_subset_EDInfPerfect`, `achievableSetDInf_subset_EDInf`, and
   `mem_achievableSetDInfPerfect_of_mem_closure_of_lt`.
3. **Six-way Gaussian operational infimal rate equality** (`gaussianInfRate_eq`): for all
   `η ∈ (-1, 1)` and `Δ > 0`, all six operational infimal rates (D / E-D, perfect / near-perfect
   realism, original / closed regions) equal `gaussianInfRate η Δ`.
4. **Repaired Theorem 14** (`theorem_gaussian_repaired`) on `Δ ∈ (0, 2 - 2|η|]` and nonnegative
   correlation corollary (`theorem_gaussian_nonneg_corr`) on `0 ≤ η < 1`, `Δ ∈ (0, 2 - 2η]`.
5. **Counterexample to unguarded `theorem:gaussian`** (`theorem_gaussian_neg_corr_counterexample`)
   at `η = -1/2`, `Δ = 7/4`, and **non-vacuity witness** (`exists_gaussian_witness`) at
   `η = 1/2`, `Δ = 1/2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_13116

universe u

section OperationalRate

/-- Operational infimal rate $R(\Delta) = \inf \{R : (R, \Delta) \in A\}$ at distortion
level `Δ`. -/
def opInfRate (A : Set (ℝ × ℝ)) (Δ : ℝ) : ℝ :=
  sInf {R : ℝ | (R, Δ) ∈ A}

theorem opInfRate_def :
    opInfRate = fun A Δ ↦ sInf {R : ℝ | (R, Δ) ∈ A} := (rfl)

@[simp] theorem opInfRate_apply (A : Set (ℝ × ℝ)) (Δ : ℝ) :
    opInfRate A Δ = sInf {R : ℝ | (R, Δ) ∈ A} := (rfl)

end OperationalRate

section RegionMonotonicity

private lemma codeJointLaw_castRate_map_XY {𝓧 𝓩 𝓙 : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (pJ : Measure 𝓙) [IsProbabilityMeasure pJ]
    {n : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂)
    (enc : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × 𝓙) (Fin (msgCard n R₁))) [IsMarkovKernel enc]
    (dec : Kernel ((Fin n → 𝓩) × 𝓙 × Fin (msgCard n R₁)) (Fin n → 𝓧)) [IsMarkovKernel dec] :
    let k₁ := msgCard n R₁
    let k₂ := msgCard n R₂
    let emb : Fin k₁ → Fin k₂ := Fin.castLE (msgCard_mono n hle)
    let proj : Fin k₂ → Fin k₁ :=
      fun m ↦ if h : m.val < k₁ then ⟨m.val, h⟩ else ⟨0, pos_msgCard n hR₁⟩
    (codeJointLaw pXZ pJ n (enc.map emb)
        (dec.comap (fun q ↦ (q.1, q.2.1, proj q.2.2))
          (measurable_fst.prodMk (measurable_snd.fst.prodMk
            ((Measurable.of_discrete (f := proj)).comp measurable_snd.snd))))).map
        (fun ω ↦ (codeX ω, codeY ω)) =
      (codeJointLaw pXZ pJ n enc dec).map (fun ω ↦ (codeX ω, codeY ω)) := by
  intro k₁ k₂ emb proj
  have : IsProbabilityMeasure (srcProdLaw pXZ n) := isProbabilityMeasure_srcProdLaw pXZ n
  have hproj_emb : ∀ m : Fin k₁, proj (emb m) = m := fun m ↦
    Fin.ext (by simp [proj, emb, m.isLt])
  let φ₁ : ((((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × Fin k₁) →
      ((((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × Fin k₂) :=
    Prod.map id emb
  have hφ₁ : Measurable φ₁ :=
    measurable_fst.prodMk ((Measurable.of_discrete (f := emb)).comp measurable_snd)
  let η₁ : Kernel (((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) (Fin k₁) :=
    enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let η₂ : Kernel ((((Fin n → 𝓧) × (Fin n → 𝓩)) × 𝓙) × Fin k₂) (Fin n → 𝓧) :=
    (dec.comap (fun q ↦ (q.1, q.2.1, proj q.2.2))
      (measurable_fst.prodMk (measurable_snd.fst.prodMk
        ((Measurable.of_discrete (f := proj)).comp measurable_snd.snd)))).comap
      (fun q ↦ (q.1.1.2, q.1.2, q.2))
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have henc_eq : ((enc.map emb).comap (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))) =
      η₁.map emb := by
    ext p s hs
    rw [Kernel.comap_apply, Kernel.map_apply _ Measurable.of_discrete,
      Kernel.map_apply _ Measurable.of_discrete, Kernel.comap_apply]
  have hcomap_η₂ : η₂.comap φ₁ hφ₁ =
      dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
        (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)) := by
    ext q s hs
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply]
    exact congrArg (fun m ↦ (dec (q.1.1.2, q.1.2, m)) s) (hproj_emb q.2)
  have hμ_map : (((srcProdLaw pXZ n).prod pJ) ⊗ₘ (η₁.map emb)) =
      (((srcProdLaw pXZ n).prod pJ) ⊗ₘ η₁).map φ₁ := by
    ext s hs
    rw [Measure.map_apply hφ₁ hs, Measure.compProd_apply hs, Measure.compProd_apply (hφ₁ hs)]
    refine lintegral_congr fun a ↦ ?_
    rw [Kernel.map_apply _ Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurable_prodMk_left hs)]
    rfl
  have hd1 : codeJointLaw pXZ pJ n (enc.map emb)
      (dec.comap (fun q ↦ (q.1, q.2.1, proj q.2.2))
        (measurable_fst.prodMk (measurable_snd.fst.prodMk
          ((Measurable.of_discrete (f := proj)).comp measurable_snd.snd)))) =
      ((((srcProdLaw pXZ n).prod pJ) ⊗ₘ η₁).map φ₁) ⊗ₘ η₂ := by
    rw [codeJointLaw_def, henc_eq, hμ_map]
  have hd2 : codeJointLaw pXZ pJ n (enc.map emb)
      (dec.comap (fun q ↦ (q.1, q.2.1, proj q.2.2))
        (measurable_fst.prodMk (measurable_snd.fst.prodMk
          ((Measurable.of_discrete (f := proj)).comp measurable_snd.snd)))) =
      (codeJointLaw pXZ pJ n enc dec).map (Prod.map φ₁ id) := by
    symm
    rw [codeJointLaw_def, ← hcomap_η₂, map_prodMap_compProd_comap_id, ← hd1]
  rw [hd2, Measure.map_map (measurable_codeX.prodMk measurable_codeY) (hφ₁.prodMap measurable_id)]
  refine Measure.map_congr (.of_forall fun ω ↦ ?_)
  simp [φ₁, codeX_apply, codeY_apply]

private abbrev castRateDCodeInf {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {n : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂) (c₀ : DCodeInf 𝓧 𝓩 n R₁) :
    DCodeInf 𝓧 𝓩 n R₂ :=
  let k₁ := msgCard n R₁
  let k₂ := msgCard n R₂
  let emb : Fin k₁ → Fin k₂ := Fin.castLE (msgCard_mono n hle)
  let proj : Fin k₂ → Fin k₁ :=
    fun m ↦ if h : m.val < k₁ then ⟨m.val, h⟩ else ⟨0, pos_msgCard n hR₁⟩
  { 𝓙 := c₀.𝓙
    topJ := c₀.topJ
    measJ := c₀.measJ
    borelJ := c₀.borelJ
    polishJ := c₀.polishJ
    pJ := c₀.pJ
    probJ := c₀.probJ
    enc := c₀.enc.map emb
    dec := c₀.dec.comap (fun q ↦ (q.1, q.2.1, proj q.2.2))
      (measurable_fst.prodMk (measurable_snd.fst.prodMk
        ((Measurable.of_discrete (f := proj)).comp measurable_snd.snd)))
    isMarkov_enc := Kernel.IsMarkovKernel.map _ Measurable.of_discrete
    isMarkov_dec := inferInstance }

private abbrev castRateEDCodeInf {𝓧 𝓩 : Type u} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {n : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂) (c₀ : EDCodeInf 𝓧 𝓩 n R₁) :
    EDCodeInf 𝓧 𝓩 n R₂ :=
  let k₁ := msgCard n R₁
  let k₂ := msgCard n R₂
  let emb : Fin k₁ → Fin k₂ := Fin.castLE (msgCard_mono n hle)
  let proj : Fin k₂ → Fin k₁ :=
    fun m ↦ if h : m.val < k₁ then ⟨m.val, h⟩ else ⟨0, pos_msgCard n hR₁⟩
  { 𝓙 := c₀.𝓙
    topJ := c₀.topJ
    measJ := c₀.measJ
    borelJ := c₀.borelJ
    polishJ := c₀.polishJ
    pJ := c₀.pJ
    probJ := c₀.probJ
    enc := c₀.enc.map emb
    dec := c₀.dec.comap (fun q ↦ (q.1, q.2.1, proj q.2.2))
      (measurable_fst.prodMk (measurable_snd.fst.prodMk
        ((Measurable.of_discrete (f := proj)).comp measurable_snd.snd)))
    isMarkov_enc := Kernel.IsMarkovKernel.map _ Measurable.of_discrete
    isMarkov_dec := inferInstance }

private lemma dCodeInfLaw_castRateDCodeInf_map_XY {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] {n : ℕ} {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂) (c₀ : DCodeInf 𝓧 𝓩 n R₁) :
    (dCodeInfLaw pXZ (castRateDCodeInf hR₁ hle c₀)).map (fun ω ↦ (codeX ω, codeY ω)) =
      (dCodeInfLaw pXZ c₀).map (fun ω ↦ (codeX ω, codeY ω)) := by
  let emb : Fin (msgCard n R₁) → Fin (msgCard n R₂) := Fin.castLE (msgCard_mono n hle)
  let enc₀ : Kernel ((Fin n → 𝓧) × (Fin n → 𝓩) × c₀.𝓙) (Fin (msgCard n R₁)) :=
    c₀.enc.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd)
  have henc : ((c₀.enc.map emb).comap (fun p ↦ (p.1, p.2.2))
      (measurable_fst.prodMk measurable_snd.snd)) = enc₀.map emb := by
    ext p s hs
    rw [Kernel.comap_apply, Kernel.map_apply _ Measurable.of_discrete,
      Kernel.map_apply _ Measurable.of_discrete, Kernel.comap_apply]
  rw [dCodeInfLaw_eq_codeJointLaw, dCodeInfLaw_eq_codeJointLaw]
  change (codeJointLaw pXZ c₀.pJ n
      ((c₀.enc.map emb).comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd))
      _).map (fun ω ↦ (codeX ω, codeY ω)) = _
  rw [henc]
  exact codeJointLaw_castRate_map_XY pXZ c₀.pJ hR₁ hle enc₀ c₀.dec

private lemma edCodeInfLaw_castRateEDCodeInf_map_XY {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] {n : ℕ} {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂) (c₀ : EDCodeInf 𝓧 𝓩 n R₁) :
    (edCodeInfLaw pXZ (castRateEDCodeInf hR₁ hle c₀)).map (fun ω ↦ (codeX ω, codeY ω)) =
      (edCodeInfLaw pXZ c₀).map (fun ω ↦ (codeX ω, codeY ω)) := by
  rw [edCodeInfLaw_def, edCodeInfLaw_def]
  exact codeJointLaw_castRate_map_XY pXZ c₀.pJ hR₁ hle c₀.enc c₀.dec

private lemma map_codeY_eq_snd_map_XY {𝓧 𝓩 𝓙 M : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙] [MeasurableSpace M]
    {n : ℕ} (μ : Measure (CodeSample 𝓧 𝓩 𝓙 n M)) :
    μ.map codeY = (μ.map fun ω ↦ (codeX ω, codeY ω)).map Prod.snd := by
  rw [Measure.map_map measurable_snd (measurable_codeX.prodMk measurable_codeY)]
  rfl

private lemma lintegral_seqDistortion_eq_map_XY {𝓧 𝓩 𝓙 M : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝓙] [MeasurableSpace M]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (n : ℕ)
    (μ : Measure (CodeSample 𝓧 𝓩 𝓙 n M)) :
    ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω)) ∂μ =
      ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2)
        ∂(μ.map fun ω ↦ (codeX ω, codeY ω)) := by
  have hm : Measurable fun q : (Fin n → 𝓧) × (Fin n → 𝓧) ↦
      ENNReal.ofReal (seqDistortion d n q.1 q.2) :=
    ENNReal.measurable_ofReal.comp (measurable_seqDistortion hd n)
  rw [lintegral_map hm (measurable_codeX.prodMk measurable_codeY)]

/-- Upward monotonicity of `achievableSetDInfPerfect` in both rate and distortion. -/
theorem achievableSetDInfPerfect_mono_right {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {pXZ : Measure (𝓧 × 𝓩)} [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {R Δ R' Δ' : ℝ}
    (hmem : (R, Δ) ∈ achievableSetDInfPerfect pXZ d) (hR : R ≤ R') (hΔ : Δ ≤ Δ') :
    (R', Δ') ∈ achievableSetDInfPerfect pXZ d := by
  rw [mem_achievableSetDInfPerfect_iff, isDInfAchievablePerfect_iff] at hmem ⊢
  rcases hmem with ⟨hR0, hΔ0, c, hdist, N, hperf⟩
  refine ⟨hR0.trans hR, hΔ0.trans hΔ, fun n ↦ castRateDCodeInf hR0 hR (c n), ?_, N, fun n hn ↦ ?_⟩
  · have hlaw : ∀ n, ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(dCodeInfLaw pXZ (castRateDCodeInf hR0 hR (c n))) =
        ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(dCodeInfLaw pXZ (c n)) := fun n ↦ by
      rw [lintegral_seqDistortion_eq_map_XY hd n (dCodeInfLaw pXZ _),
        lintegral_seqDistortion_eq_map_XY hd n (dCodeInfLaw pXZ (c n)),
        dCodeInfLaw_castRateDCodeInf_map_XY]
    simp_rw [hlaw]
    exact hdist.trans (ENNReal.ofReal_le_ofReal hΔ)
  · rw [map_codeY_eq_snd_map_XY, dCodeInfLaw_castRateDCodeInf_map_XY,
      ← map_codeY_eq_snd_map_XY, hperf n hn]

/-- Upward monotonicity of `achievableSetDInf` in both rate and distortion. -/
theorem achievableSetDInf_mono_right {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {pXZ : Measure (𝓧 × 𝓩)} [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {R Δ R' Δ' : ℝ}
    (hmem : (R, Δ) ∈ achievableSetDInf pXZ d) (hR : R ≤ R') (hΔ : Δ ≤ Δ') :
    (R', Δ') ∈ achievableSetDInf pXZ d := by
  rw [mem_achievableSetDInf_iff, isDInfAchievableNearPerfect_iff] at hmem ⊢
  rcases hmem with ⟨hR0, hΔ0, c, hdist, htv⟩
  refine ⟨hR0.trans hR, hΔ0.trans hΔ, fun n ↦ castRateDCodeInf hR0 hR (c n), ?_, ?_⟩
  · have hlaw : ∀ n, ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(dCodeInfLaw pXZ (castRateDCodeInf hR0 hR (c n))) =
        ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(dCodeInfLaw pXZ (c n)) := fun n ↦ by
      rw [lintegral_seqDistortion_eq_map_XY hd n (dCodeInfLaw pXZ _),
        lintegral_seqDistortion_eq_map_XY hd n (dCodeInfLaw pXZ (c n)),
        dCodeInfLaw_castRateDCodeInf_map_XY]
    simp_rw [hlaw]
    exact hdist.trans (ENNReal.ofReal_le_ofReal hΔ)
  · have hY : ∀ n, (dCodeInfLaw pXZ (castRateDCodeInf hR0 hR (c n))).map codeY =
        (dCodeInfLaw pXZ (c n)).map codeY := fun n ↦ by
      rw [map_codeY_eq_snd_map_XY, dCodeInfLaw_castRateDCodeInf_map_XY, ← map_codeY_eq_snd_map_XY]
    simpa only [hY] using htv

/-- Upward monotonicity of `achievableSetEDInfPerfect` in both rate and distortion. -/
theorem achievableSetEDInfPerfect_mono_right {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {pXZ : Measure (𝓧 × 𝓩)} [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {R Δ R' Δ' : ℝ}
    (hmem : (R, Δ) ∈ achievableSetEDInfPerfect pXZ d) (hR : R ≤ R') (hΔ : Δ ≤ Δ') :
    (R', Δ') ∈ achievableSetEDInfPerfect pXZ d := by
  rw [mem_achievableSetEDInfPerfect_iff, isEDInfAchievablePerfect_iff] at hmem ⊢
  rcases hmem with ⟨hR0, hΔ0, c, hdist, N, hperf⟩
  refine ⟨hR0.trans hR, hΔ0.trans hΔ, fun n ↦ castRateEDCodeInf hR0 hR (c n), ?_, N, fun n hn ↦ ?_⟩
  · have hlaw : ∀ n, ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(edCodeInfLaw pXZ (castRateEDCodeInf hR0 hR (c n))) =
        ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(edCodeInfLaw pXZ (c n)) := fun n ↦ by
      rw [lintegral_seqDistortion_eq_map_XY hd n (edCodeInfLaw pXZ _),
        lintegral_seqDistortion_eq_map_XY hd n (edCodeInfLaw pXZ (c n)),
        edCodeInfLaw_castRateEDCodeInf_map_XY]
    simp_rw [hlaw]
    exact hdist.trans (ENNReal.ofReal_le_ofReal hΔ)
  · rw [map_codeY_eq_snd_map_XY, edCodeInfLaw_castRateEDCodeInf_map_XY,
      ← map_codeY_eq_snd_map_XY, hperf n hn]

/-- Upward monotonicity of `achievableSetEDInf` in both rate and distortion. -/
theorem achievableSetEDInf_mono_right {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {pXZ : Measure (𝓧 × 𝓩)} [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {R Δ R' Δ' : ℝ}
    (hmem : (R, Δ) ∈ achievableSetEDInf pXZ d) (hR : R ≤ R') (hΔ : Δ ≤ Δ') :
    (R', Δ') ∈ achievableSetEDInf pXZ d := by
  rw [mem_achievableSetEDInf_iff, isEDInfAchievableNearPerfect_iff] at hmem ⊢
  rcases hmem with ⟨hR0, hΔ0, c, hdist, htv⟩
  refine ⟨hR0.trans hR, hΔ0.trans hΔ, fun n ↦ castRateEDCodeInf hR0 hR (c n), ?_, ?_⟩
  · have hlaw : ∀ n, ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(edCodeInfLaw pXZ (castRateEDCodeInf hR0 hR (c n))) =
        ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (codeX ω) (codeY ω))
          ∂(edCodeInfLaw pXZ (c n)) := fun n ↦ by
      rw [lintegral_seqDistortion_eq_map_XY hd n (edCodeInfLaw pXZ _),
        lintegral_seqDistortion_eq_map_XY hd n (edCodeInfLaw pXZ (c n)),
        edCodeInfLaw_castRateEDCodeInf_map_XY]
    simp_rw [hlaw]
    exact hdist.trans (ENNReal.ofReal_le_ofReal hΔ)
  · have hY : ∀ n, (edCodeInfLaw pXZ (castRateEDCodeInf hR0 hR (c n))).map codeY =
        (edCodeInfLaw pXZ (c n)).map codeY := fun n ↦ by
      rw [map_codeY_eq_snd_map_XY, edCodeInfLaw_castRateEDCodeInf_map_XY,
        ← map_codeY_eq_snd_map_XY]
    simpa only [hY] using htv

/-- Every perfect-realism infinite-CR D-achievable pair is E-D-achievable. -/
theorem achievableSetDInfPerfect_subset_EDInfPerfect {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) :
    achievableSetDInfPerfect pXZ d ⊆ achievableSetEDInfPerfect pXZ d :=
  fun _ h ↦
    mem_achievableSetEDInfPerfect_iff.mpr (mem_achievableSetDInfPerfect_iff.mp h).edAchievable

/-- Every near-perfect-realism infinite-CR D-achievable pair is E-D-achievable. -/
theorem achievableSetDInf_subset_EDInf {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) (d : 𝓧 → 𝓧 → ℝ) :
    achievableSetDInf pXZ d ⊆ achievableSetEDInf pXZ d :=
  fun _ h ↦ mem_achievableSetEDInf_iff.mpr (mem_achievableSetDInf_iff.mp h).edAchievable

private lemma closure_mono_right_of_mono_right {A : Set (ℝ × ℝ)}
    (hmono : ∀ {R Δ R' Δ' : ℝ}, (R, Δ) ∈ A → R ≤ R' → Δ ≤ Δ' → (R', Δ') ∈ A)
    {R Δ R' Δ' : ℝ} (hmem : (R, Δ) ∈ closure A) (hR : R ≤ R') (hΔ : Δ ≤ Δ') :
    (R', Δ') ∈ closure A := by
  rw [Metric.mem_closure_iff] at hmem ⊢
  intro ε hε
  obtain ⟨⟨R₀, Δ₀⟩, hA₀, hdist⟩ := hmem ε hε
  refine ⟨(R₀ + (R' - R), Δ₀ + (Δ' - Δ)), hmono hA₀ (by linarith) (by linarith), ?_⟩
  simpa only [Prod.dist_eq, Real.dist_eq, show R' - (R₀ + (R' - R)) = R - R₀ by ring,
    show Δ' - (Δ₀ + (Δ' - Δ)) = Δ - Δ₀ by ring] using hdist

private lemma mem_of_mem_closure_of_lt_of_mono_right {A : Set (ℝ × ℝ)}
    (hmono : ∀ {R Δ R' Δ' : ℝ}, (R, Δ) ∈ A → R ≤ R' → Δ ≤ Δ' → (R', Δ') ∈ A)
    {R Δ R' Δ' : ℝ} (hmem : (R', Δ') ∈ closure A) (hR : R' < R) (hΔ : Δ' < Δ) :
    (R, Δ) ∈ A := by
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨⟨R₀, Δ₀⟩, hA₀, hdist⟩ :=
    hmem (min (R - R') (Δ - Δ')) (lt_min (sub_pos.mpr hR) (sub_pos.mpr hΔ))
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : |R' - R₀| < R - R' := by simpa [Real.dist_eq] using hdist.1.trans_le (min_le_left _ _)
  have h2 : |Δ' - Δ₀| < Δ - Δ' := by simpa [Real.dist_eq] using hdist.2.trans_le (min_le_right _ _)
  rw [abs_sub_lt_iff] at h1 h2
  exact hmono hA₀ (by linarith) (by linarith)

/-- Upward monotonicity of `closure (achievableSetEDInf pXZ d)` in both rate and distortion. -/
theorem closure_achievableSetEDInf_mono_right {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {pXZ : Measure (𝓧 × 𝓩)} [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {R Δ R' Δ' : ℝ}
    (hmem : (R, Δ) ∈ closure (achievableSetEDInf pXZ d)) (hR : R ≤ R') (hΔ : Δ ≤ Δ') :
    (R', Δ') ∈ closure (achievableSetEDInf pXZ d) :=
  closure_mono_right_of_mono_right (achievableSetEDInf_mono_right hd) hmem hR hΔ

/-- Any strict interior upper-right neighbor of `closure (achievableSetDInfPerfect pXZ d)` lies
in `achievableSetDInfPerfect pXZ d`. -/
theorem mem_achievableSetDInfPerfect_of_mem_closure_of_lt {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {pXZ : Measure (𝓧 × 𝓩)} [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {R Δ R' Δ' : ℝ}
    (hmem : (R', Δ') ∈ closure (achievableSetDInfPerfect pXZ d)) (hR : R' < R) (hΔ : Δ' < Δ) :
    (R, Δ) ∈ achievableSetDInfPerfect pXZ d :=
  mem_of_mem_closure_of_lt_of_mono_right (achievableSetDInfPerfect_mono_right hd) hmem hR hΔ

end RegionMonotonicity

section GaussianOperationalRate

private lemma isUniformlyIntegrable_sqDist_bivariateGaussianLaw {η : ℝ}
    (hη : η ∈ Set.Ioo (-1) 1) :
    IsUniformlyIntegrable sqDist (bivariateGaussianLaw η).fst := by
  rw [fst_bivariateGaussianLaw hη]
  exact isUniformlyIntegrable_sqDist_gaussianReal

private lemma nonneg_of_mem_closure_achievableSetEDInf {𝓧 𝓩 : Type u}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {pXZ : Measure (𝓧 × 𝓩)} {d : 𝓧 → 𝓧 → ℝ} {R Δ : ℝ}
    (hmem : (R, Δ) ∈ closure (achievableSetEDInf pXZ d)) :
    0 ≤ R ∧ 0 ≤ Δ := by
  have hsub : achievableSetEDInf pXZ d ⊆ (Set.Ici (0 : ℝ)) ×ˢ (Set.Ici (0 : ℝ)) := by
    rintro ⟨a, b⟩ hab
    rw [mem_achievableSetEDInf_iff, isEDInfAchievableNearPerfect_iff] at hab
    exact ⟨hab.1, hab.2.1⟩
  have hcl : closure (achievableSetEDInf pXZ d) ⊆ (Set.Ici (0 : ℝ)) ×ˢ (Set.Ici (0 : ℝ)) :=
    closure_minimal hsub (isClosed_Ici.prod isClosed_Ici)
  exact hcl hmem

private lemma gaussianInfRate_le_of_mem_closure_achievableSetEDInf {η R Δ : ℝ}
    (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ)
    (hmem : (R, Δ) ∈ closure (achievableSetEDInf (bivariateGaussianLaw η) sqDist)) :
    gaussianInfRate η Δ ≤ R := by
  have hR0 : 0 ≤ R := (nonneg_of_mem_closure_achievableSetEDInf hmem).1
  by_cases hlt : Δ < 2 - 2 * |η|
  · have hcl_eq : closure (achievableSetEDInf (bivariateGaussianLaw η) sqDist) =
        closure (singleLetterRegionEDInf (bivariateGaussianLaw η) sqDist) :=
      closure_achievableSetEDInf_eq_closure_singleLetterRegionEDInf (bivariateGaussianLaw η)
        isDistortionMeasure_sqDist (isUniformlyIntegrable_sqDist_bivariateGaussianLaw hη)
    rw [hcl_eq, Metric.mem_closure_iff] at hmem
    let gap : ℝ := 2 - 2 * |η| - Δ
    have hgap : 0 < gap := sub_pos.mpr hlt
    let δ : ℕ → ℝ := fun k ↦ gap / ((k : ℝ) + 2)
    have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ div_pos hgap (by positivity)
    have hδ_lt : ∀ k : ℕ, δ k < gap := fun k ↦ by
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_lt_self hgap hk
    have hbound : ∀ k : ℕ, gaussianRateFormula η (Δ + δ k) ≤ R + δ k := by
      intro k
      obtain ⟨⟨R', Δ'⟩, hS', hdist⟩ := hmem (δ k) (hδ_pos k)
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_lt_iff,
        abs_sub_lt_iff] at hdist
      have hS_shift : (R + δ k, Δ + δ k) ∈
          singleLetterRegionEDInf (bivariateGaussianLaw η) sqDist := by
        rw [mem_singleLetterRegionEDInf_iff] at hS' ⊢
        rcases hS' with ⟨hR', _, 𝒱, htop, hmeas, hborel, hpolish, p, hp, hcmi, hDp⟩
        refine ⟨by linarith, by linarith [hδ_pos k], 𝒱, htop, hmeas, hborel, hpolish, p, hp, ?_, ?_⟩
        · refine hcmi.trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le
        · exact hDp.trans (ENNReal.ofReal_le_ofReal (by linarith))
      exact gaussianRateFormula_le_of_mem_singleLetterRegionEDInf hη
        (add_pos hΔ0 (hδ_pos k)) (by dsimp only [gap] at hδ_lt; linarith [hδ_lt k]) hS_shift
    have hδ_ten : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have hΔδ_ten : Tendsto (fun k : ℕ ↦ Δ + δ k) atTop (𝓝 Δ) := by
      simpa only [add_zero] using tendsto_const_nhds.add hδ_ten
    have hf_ten : Tendsto (fun k : ℕ ↦ gaussianRateFormula η (Δ + δ k)) atTop
        (𝓝 (gaussianRateFormula η Δ)) :=
      (continuousAt_gaussianRateFormula hη hΔ0 hlt.le).tendsto.comp hΔδ_ten
    have hRδ_ten : Tendsto (fun k : ℕ ↦ R + δ k) atTop (𝓝 R) := by
      simpa only [add_zero] using tendsto_const_nhds.add hδ_ten
    rw [gaussianInfRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact le_of_tendsto_of_tendsto' hf_ten hRδ_ten hbound
  · rw [gaussianInfRate_eq_zero_of_ge (not_lt.mp hlt)]
    exact hR0

private lemma add_pos_mem_achievableSetDInfPerfect_of_lt {η Δ ε : ℝ}
    (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ) (hΔ : Δ < 2 - 2 * |η|) (hε : 0 < ε) :
    (gaussianRateFormula η Δ + ε, Δ) ∈
      achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist := by
  have hcont := (continuousAt_gaussianRateFormula hη hΔ0 hΔ.le).tendsto
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont (Iio_mem_nhds (show gaussianRateFormula η Δ < gaussianRateFormula η Δ + ε by linarith)))
  let Δ' : ℝ := max (Δ / 2) (Δ - δ / 2)
  have hΔ'0 : 0 < Δ' := lt_of_lt_of_le (half_pos hΔ0) (le_max_left _ _)
  have hΔ'lt : Δ' < Δ := max_lt (half_lt_self hΔ0) (by linarith)
  have hdist : dist Δ' Δ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hΔ'lt), neg_sub]
    have : Δ - δ / 2 ≤ Δ' := le_max_right _ _
    linarith
  have hf' : gaussianRateFormula η Δ' < gaussianRateFormula η Δ + ε := hball hdist
  have hS' : (gaussianRateFormula η Δ', Δ') ∈
      singleLetterRegionDInf (bivariateGaussianLaw η) sqDist :=
    exists_gaussian_singleLetter_witness hη hΔ'0 (hΔ'lt.trans hΔ)
  have hcl_eq : closure (achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist) =
      closure (singleLetterRegionDInf (bivariateGaussianLaw η) sqDist) :=
    closure_achievableSetDInfPerfect_eq_closure_singleLetterRegionDInf (bivariateGaussianLaw η)
      isDistortionMeasure_sqDist (isUniformlyIntegrable_sqDist_bivariateGaussianLaw hη)
  have hcl' : (gaussianRateFormula η Δ', Δ') ∈
      closure (achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist) := by
    rw [hcl_eq]
    exact subset_closure hS'
  exact mem_achievableSetDInfPerfect_of_mem_closure_of_lt isDistortionMeasure_sqDist hcl'
    hf' hΔ'lt

private lemma opInfRate_achievableSetDInfPerfect_le {η Δ : ℝ}
    (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ) :
    opInfRate (achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist) Δ ≤
      gaussianInfRate η Δ ∧
    {R : ℝ | (R, Δ) ∈ achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist}.Nonempty := by
  have hbdd : BddBelow {R : ℝ | (R,
    Δ) ∈ achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist} :=
    ⟨0, fun _ hmem ↦ (isDInfAchievablePerfect_iff.mp (mem_achievableSetDInfPerfect_iff.mp hmem)).1⟩
  by_cases hlt : Δ < 2 - 2 * |η|
  · have hne : {R : ℝ | (R,
    Δ) ∈ achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist}.Nonempty :=
      ⟨gaussianRateFormula η Δ + 1, add_pos_mem_achievableSetDInfPerfect_of_lt hη hΔ0 hlt one_pos⟩
    refine ⟨?_, hne⟩
    rw [gaussianInfRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, opInfRate_apply]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact csInf_le hbdd (add_pos_mem_achievableSetDInfPerfect_of_lt hη hΔ0 hlt hε)
  · have h0 : (0, Δ) ∈ achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist :=
      zero_mem_achievableSetDInfPerfect_of_ge hη (not_lt.mp hlt)
    refine ⟨?_, ⟨0, h0⟩⟩
    rw [gaussianInfRate_eq_zero_of_ge (not_lt.mp hlt), opInfRate_apply]
    exact csInf_le hbdd h0

private lemma opInfRate_eq_of_subset_sandwich {A₁ A A₆ : Set (ℝ × ℝ)} {Δ v : ℝ}
    (h₁ : A₁ ⊆ A) (h₆ : A ⊆ A₆)
    (hne₁ : {R : ℝ | (R, Δ) ∈ A₁}.Nonempty)
    (hbdd₆ : BddBelow {R : ℝ | (R, Δ) ∈ A₆})
    (hlow : v ≤ opInfRate A₆ Δ) (hup : opInfRate A₁ Δ ≤ v) :
    opInfRate A Δ = v := by
  have hne : {R : ℝ | (R, Δ) ∈ A}.Nonempty := hne₁.mono fun _ h ↦ h₁ h
  have hbdd : BddBelow {R : ℝ | (R, Δ) ∈ A} := hbdd₆.mono fun _ h ↦ h₆ h
  exact le_antisymm
    ((csInf_le_csInf hbdd hne₁ fun _ h ↦ h₁ h).trans hup)
    (hlow.trans (csInf_le_csInf hbdd₆ hne fun _ h ↦ h₆ h))

/-- **Six-way Gaussian operational infimal rate equality** (`\label{sec:gaussian}`): for every
correlation `η ∈ (-1, 1)` and distortion threshold `Δ > 0`, all six operational infimal rates
equal `gaussianInfRate η Δ`. -/
theorem gaussianInfRate_eq {η Δ : ℝ} (hη : η ∈ Set.Ioo (-1) 1) (hΔ0 : 0 < Δ) :
    opInfRate (achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist) Δ = gaussianInfRate η Δ ∧
    opInfRate (achievableSetDInf (bivariateGaussianLaw η) sqDist) Δ = gaussianInfRate η Δ ∧
    opInfRate (achievableSetEDInfPerfect (bivariateGaussianLaw η) sqDist) Δ = gaussianInfRate η Δ ∧
    opInfRate (achievableSetEDInf (bivariateGaussianLaw η) sqDist) Δ = gaussianInfRate η Δ ∧
    opInfRate (closure (achievableSetDInf (bivariateGaussianLaw η) sqDist)) Δ =
      gaussianInfRate η Δ ∧
    opInfRate (closure (achievableSetEDInf (bivariateGaussianLaw η) sqDist)) Δ =
      gaussianInfRate η Δ := by
  let A₁ := achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist
  let A₂ := achievableSetDInf (bivariateGaussianLaw η) sqDist
  let A₃ := achievableSetEDInfPerfect (bivariateGaussianLaw η) sqDist
  let A₄ := achievableSetEDInf (bivariateGaussianLaw η) sqDist
  let A₅ := closure (achievableSetDInf (bivariateGaussianLaw η) sqDist)
  let A₆ := closure (achievableSetEDInf (bivariateGaussianLaw η) sqDist)
  have h12 : A₁ ⊆ A₂ := fun _ h ↦
    mem_achievableSetDInf_iff.mpr (mem_achievableSetDInfPerfect_iff.mp h).nearPerfect
  have h13 : A₁ ⊆ A₃ := achievableSetDInfPerfect_subset_EDInfPerfect _ _
  have h24 : A₂ ⊆ A₄ := achievableSetDInf_subset_EDInf _ _
  have h34 : A₃ ⊆ A₄ := fun _ h ↦
    mem_achievableSetEDInf_iff.mpr (mem_achievableSetEDInfPerfect_iff.mp h).nearPerfect
  have h25 : A₂ ⊆ A₅ := subset_closure
  have h46 : A₄ ⊆ A₆ := subset_closure
  have h56 : A₅ ⊆ A₆ := closure_mono h24
  have h14 : A₁ ⊆ A₄ := h12.trans h24
  have h15 : A₁ ⊆ A₅ := h12.trans h25
  have h16 : A₁ ⊆ A₆ := h14.trans h46
  have h36 : A₃ ⊆ A₆ := h34.trans h46
  obtain ⟨hup, hne₁⟩ := opInfRate_achievableSetDInfPerfect_le hη hΔ0
  have hne₆ : {R : ℝ | (R, Δ) ∈ A₆}.Nonempty := hne₁.mono fun _ h ↦ h16 h
  have hbdd₆ : BddBelow {R : ℝ | (R, Δ) ∈ A₆} :=
    ⟨0, fun _ hmem ↦ (nonneg_of_mem_closure_achievableSetEDInf hmem).1⟩
  have hlow : gaussianInfRate η Δ ≤ opInfRate A₆ Δ :=
    le_csInf hne₆ fun _ hmem ↦ gaussianInfRate_le_of_mem_closure_achievableSetEDInf hη hΔ0 hmem
  exact
    ⟨opInfRate_eq_of_subset_sandwich Subset.rfl h16 hne₁ hbdd₆ hlow hup,
     opInfRate_eq_of_subset_sandwich h12 (h24.trans h46) hne₁ hbdd₆ hlow hup,
     opInfRate_eq_of_subset_sandwich h13 h36 hne₁ hbdd₆ hlow hup,
     opInfRate_eq_of_subset_sandwich h14 h46 hne₁ hbdd₆ hlow hup,
     opInfRate_eq_of_subset_sandwich h15 h56 hne₁ hbdd₆ hlow hup,
     opInfRate_eq_of_subset_sandwich h16 Subset.rfl hne₁ hbdd₆ hlow hup⟩

/-- **Repaired Theorem 14** (`\label{theorem:gaussian}`): for `η ∈ (-1, 1)` and
`Δ ∈ (0, 2 - 2|η|]`, all six operational infimal rates equal `gaussianRateFormula η Δ`. -/
theorem theorem_gaussian_repaired {η Δ : ℝ} (hη : η ∈ Set.Ioo (-1) 1)
    (hΔ : Δ ∈ Set.Ioc 0 (2 - 2 * |η|)) :
    opInfRate (achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist) Δ =
      gaussianRateFormula η Δ ∧
    opInfRate (achievableSetDInf (bivariateGaussianLaw η) sqDist) Δ =
      gaussianRateFormula η Δ ∧
    opInfRate (achievableSetEDInfPerfect (bivariateGaussianLaw η) sqDist) Δ =
      gaussianRateFormula η Δ ∧
    opInfRate (achievableSetEDInf (bivariateGaussianLaw η) sqDist) Δ =
      gaussianRateFormula η Δ ∧
    opInfRate (closure (achievableSetDInf (bivariateGaussianLaw η) sqDist)) Δ =
      gaussianRateFormula η Δ ∧
    opInfRate (closure (achievableSetEDInf (bivariateGaussianLaw η) sqDist)) Δ =
      gaussianRateFormula η Δ := by
  have heq_inf : gaussianInfRate η Δ = gaussianRateFormula η Δ := by
    rcases lt_or_eq_of_le hΔ.2 with hlt | rfl
    · rw [gaussianInfRate_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    · rw [gaussianInfRate_eq_zero_of_ge le_rfl, gaussianRateFormula_at_threshold]
  simpa only [heq_inf] using gaussianInfRate_eq hη hΔ.1

/-- Nonnegative-correlation special case of `theorem:gaussian`: for `0 ≤ η < 1` and
`Δ ∈ (0, 2 - 2η]`, all six operational infimal rates equal `gaussianRateFormula η Δ`. -/
theorem theorem_gaussian_nonneg_corr {η Δ : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hΔ : Δ ∈ Set.Ioc 0 (2 - 2 * η)) :
    opInfRate (achievableSetDInfPerfect (bivariateGaussianLaw η) sqDist) Δ =
      gaussianRateFormula η Δ ∧
    opInfRate (achievableSetDInf (bivariateGaussianLaw η) sqDist) Δ =
      gaussianRateFormula η Δ ∧
    opInfRate (achievableSetEDInfPerfect (bivariateGaussianLaw η) sqDist) Δ =
      gaussianRateFormula η Δ ∧
    opInfRate (achievableSetEDInf (bivariateGaussianLaw η) sqDist) Δ =
      gaussianRateFormula η Δ ∧
    opInfRate (closure (achievableSetDInf (bivariateGaussianLaw η) sqDist)) Δ =
      gaussianRateFormula η Δ ∧
    opInfRate (closure (achievableSetEDInf (bivariateGaussianLaw η) sqDist)) Δ =
      gaussianRateFormula η Δ := by
  have hη : η ∈ Set.Ioo (-1) 1 := ⟨by linarith, hη1⟩
  have hΔ' : Δ ∈ Set.Ioc 0 (2 - 2 * |η|) := by rwa [abs_of_nonneg hη0]
  exact theorem_gaussian_repaired hη hΔ'

end GaussianOperationalRate

section CounterexampleAndWitness

/-- **Counterexample to unguarded `theorem:gaussian`**: at `η = -1/2` and `Δ = 7/4`,
`Δ ∈ (0, 2 - 2η]`, yet `gaussianRateFormula (-1/2) (7/4) < 0` while both operational infimal
rates equal `0`. -/
theorem theorem_gaussian_neg_corr_counterexample :
    (-1 / 2 : ℝ) ∈ Set.Ioo (-1) 1 ∧
    (7 / 4 : ℝ) ∈ Set.Ioc 0 (2 - 2 * (-1 / 2 : ℝ)) ∧
    gaussianRateFormula (-1 / 2) (7 / 4) < 0 ∧
    opInfRate (achievableSetDInf (bivariateGaussianLaw (-1 / 2)) sqDist) (7 / 4) = 0 ∧
    opInfRate (achievableSetEDInf (bivariateGaussianLaw (-1 / 2)) sqDist) (7 / 4) = 0 := by
  have hη : (-1 / 2 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
  have hΔ0 : (0 : ℝ) < 7 / 4 := by norm_num
  have hΔ_mem : (7 / 4 : ℝ) ∈ Set.Ioc 0 (2 - 2 * (-1 / 2 : ℝ)) := by norm_num
  have hneg : gaussianRateFormula (-1 / 2) (7 / 4) < 0 := by
    rw [gaussianRateFormula_apply]
    have hratio : (1 - (-1 / 2 : ℝ) ^ 2) / (1 - (1 - (7 / 4 : ℝ) / 2) ^ 2) = 16 / 21 := by
      norm_num
    rw [hratio]
    have hlog_neg : Real.log (16 / 21) < 0 := Real.log_neg (by norm_num) (by norm_num)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hlog_neg)
      (Real.log_pos one_lt_two)
  have hrate := gaussianInfRate_eq hη hΔ0
  have hzero : gaussianInfRate (-1 / 2) (7 / 4) = 0 :=
    gaussianInfRate_eq_zero_of_ge (by norm_num)
  refine ⟨hη, hΔ_mem, hneg, ?_, ?_⟩
  · rw [hrate.2.1, hzero]
  · rw [hrate.2.2.2.1, hzero]

/-- **Non-vacuity witness for repaired Theorem 14**: at `η = 1/2` and `Δ = 1/2`, the Gaussian
infimal rate is strictly positive and all six operational infimal rates equal
`1/2 * log(12/7) / log 2`. -/
theorem exists_gaussian_witness :
    0 < gaussianInfRate (1 / 2) (1 / 2) ∧
    opInfRate (achievableSetDInfPerfect (bivariateGaussianLaw (1 / 2)) sqDist) (1 / 2) =
      (1 / 2 : ℝ) * Real.log (12 / 7) / Real.log 2 ∧
    opInfRate (achievableSetDInf (bivariateGaussianLaw (1 / 2)) sqDist) (1 / 2) =
      (1 / 2 : ℝ) * Real.log (12 / 7) / Real.log 2 ∧
    opInfRate (achievableSetEDInfPerfect (bivariateGaussianLaw (1 / 2)) sqDist) (1 / 2) =
      (1 / 2 : ℝ) * Real.log (12 / 7) / Real.log 2 ∧
    opInfRate (achievableSetEDInf (bivariateGaussianLaw (1 / 2)) sqDist) (1 / 2) =
      (1 / 2 : ℝ) * Real.log (12 / 7) / Real.log 2 ∧
    opInfRate (closure (achievableSetDInf (bivariateGaussianLaw (1 / 2)) sqDist)) (1 / 2) =
      (1 / 2 : ℝ) * Real.log (12 / 7) / Real.log 2 ∧
    opInfRate (closure (achievableSetEDInf (bivariateGaussianLaw (1 / 2)) sqDist)) (1 / 2) =
      (1 / 2 : ℝ) * Real.log (12 / 7) / Real.log 2 := by
  have hη : (1 / 2 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
  have hΔ : (1 / 2 : ℝ) ∈ Set.Ioc 0 (2 - 2 * |(1 / 2 : ℝ)|) := by norm_num
  have hformula : gaussianRateFormula (1 / 2) (1 / 2) =
      (1 / 2 : ℝ) * Real.log (12 / 7) / Real.log 2 := by
    rw [gaussianRateFormula_apply]
    have hratio : (1 - (1 / 2 : ℝ) ^ 2) / (1 - (1 - (1 / 2 : ℝ) / 2) ^ 2) = 12 / 7 := by norm_num
    rw [hratio]
  have hinf : gaussianInfRate (1 / 2) (1 / 2) = (1 / 2 : ℝ) * Real.log (12 / 7) / Real.log 2 := by
    rw [gaussianInfRate_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / 2 : ℝ) < 2 - 2 * |(1 / 2 : ℝ)|) h,
      hformula]
  have hpos : 0 < gaussianInfRate (1 / 2) (1 / 2) := by
    rw [hinf]
    have hlog1 : 0 < Real.log (12 / 7) := Real.log_pos (by norm_num)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hrep := theorem_gaussian_repaired hη hΔ
  rw [hformula] at hrep
  exact ⟨hpos, hrep⟩

end CounterexampleAndWitness

end Papers.arxiv_2305_13116
