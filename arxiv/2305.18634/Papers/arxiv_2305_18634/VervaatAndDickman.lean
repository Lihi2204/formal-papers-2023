module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.RealExponentialMoments
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2305_18634.AlphaStarCgf
public import Papers.arxiv_2305_18634.AlphaStarProperties
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.MomentsAndSelfDecomp
public import Papers.arxiv_2305_18634.ShotNoise
public import Papers.arxiv_2305_18634.SpectralDiscretization
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multivariate Vervaat Perpetuities and Multivariate / Generalized Dickman Laws

Formalization of Section 3 (`\label{sec: MD}`) of Grabchak and Zhang (`arXiv:2305.18634`,
`GrabchakZhangArXiv.tex` lines 213–263) using standard Lean axioms:

- **Multivariate Vervaat perpetuity infinite sum** (`mvpSeries`, `ae_tendsto_mvpSeries`,
  `hasLaw_mvpSeries`, `isMultivariateVervaatPerpetuity_iff_hasLaw_mvpSeries`):
  $X \stackrel{d}{=} \sum_{i=1}^\infty (U_1 \cdots U_i)^{1/\theta} Z_i$ (`eq: main sum for MVP`),
  including the atom-at-zero reduction `hasLaw_mvpSeries` to
  $L^*_1(\theta \mathbf{1}_{\{\|x\|>0\}}\nu_1, 0)$ and existence/uniqueness
  (`existsUnique_multivariateVervaatPerpetuity`).
- **Theorem 4** (`IsMVPLaw`, `thrm_mvp_iff_alphaStarLaw`): $\mu$ is an MVP law if and only if
  $\mu = L^*_1(\nu, 0)$ for some finite BDLM $\nu$.
- **Theorem 5** (`\label{thrm: char MD}`, `thrm_char_md_of_spectral`,
  `existsUnique_multivariateDickman`, `thrm_char_md`): $\mu$ is $\mathrm{MD}$ if and only if
  $\mu = L^*_1(\nu, 0)$ for a finite nonzero measure $\nu$ supported on $\mathbb{S}^{d-1}$.
- **Generalized Dickman $\mathrm{GD}(\theta)$ and $d = 1$ remarks**
  (`isGeneralizedDickman_iff_map_realEquivEuc1`, `isGeneralizedDickman_iff_eq_alphaStarLaw`,
  `existsUnique_generalizedDickman`, `charFun_generalizedDickman`,
  `integral_id_generalizedDickman`, `variance_id_generalizedDickman`,
  `ae_nonneg_generalizedDickman`, `mem_unitSphere_one_iff`,
  `isMultivariateDickman_one_dim_pos`, `isMultivariateDickman_one_dim_diff`).
- **Non-vacuity witnesses** for $\mathrm{GD}(1)$, $\mathrm{MD}(\delta_1)$, and $\mathrm{MVP}$.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 215–230 (`eq: dickman equation`, Definition 3,
  `eq: relation for MD`, $d = 1$ remarks).
- `GrabchakZhangArXiv.tex` lines 231–263 (`eq: MVP defn`, `eq: finite for MVP`, Definition 4,
  `eq: main sum for MVP`, Theorem 4, Theorem 5 `\label{thrm: char MD}`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 0. Internal infinite-product and measure-transport helpers -/

private lemma iIndepFun_comp_measurePreserving {ι Ω Ω' : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} {π : Ω → Ω'}
    (hπ : MeasurePreserving π P P') {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun f P') :
    iIndepFun (fun i ω ↦ f i (π ω)) P := by
  have _ : IsProbabilityMeasure P' := hind.isProbabilityMeasure
  rw [iIndepFun_iff_finset]
  intro S
  have hm : ∀ i : S, AEMeasurable (fun ω ↦ f i.1 (π ω)) P := fun i ↦
    ((hf i.1).comp hπ.measurable).aemeasurable
  change iIndepFun (fun (i : S) ω ↦ f i.1 (π ω)) P
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have hmap1 : P.map (fun ω (i : S) ↦ f i.1 (π ω)) = P'.map (fun ω' (i : S) ↦ f i.1 ω') := by
    rw [← hπ.map_eq, Measure.map_map (measurable_pi_iff.mpr fun i ↦ hf i.1) hπ.measurable]
    rfl
  have hmap2 : ∀ i : S, P.map (fun ω ↦ f i.1 (π ω)) = P'.map (f i.1) := fun i ↦ by
    rw [← hπ.map_eq, Measure.map_map (hf i.1) hπ.measurable]; rfl
  simp_rw [hmap1, hmap2]
  exact ((iIndepFun_iff_finset.mp hind) S).map_fun_eq_pi_map fun i ↦ (hf i.1).aemeasurable

private lemma measurePreserving_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] :
    MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
  ⟨measurable_swap, Measure.prod_swap⟩

private lemma measurePreserving_mid_to_right {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] :
    MeasurePreserving (fun p : α × β × γ ↦ ((p.1, p.2.2), p.2.1))
      (μ₁.prod (μ₂.prod μ₃)) ((μ₁.prod μ₃).prod μ₂) :=
  ((measurePreserving_swap μ₂ (μ₁.prod μ₃)).comp (measurePreserving_prodAssoc μ₂ μ₁ μ₃)).comp
    (((measurePreserving_swap μ₁ μ₂).prod (MeasurePreserving.id μ₃)).comp
      ((measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm MeasurableEquiv.prodAssoc))

private lemma indepFun_fst_comp_prod_pair {Ω₁ Ω₂ α β γ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : Ω₁ → α} {g : Ω₁ → β} {h : Ω₂ → γ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hind : IndepFun f g P₁) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ f p.1) (fun p : Ω₁ × Ω₂ ↦ (h p.2, g p.1)) (P₁.prod P₂) := by
  have hm_L : Measurable (fun p : Ω₁ × Ω₂ ↦ f p.1) := hf.comp measurable_fst
  have hm_R : Measurable (fun p : Ω₁ × Ω₂ ↦ (h p.2, g p.1)) :=
    (hh.comp measurable_snd).prodMk (hg.comp measurable_fst)
  rw [indepFun_iff_map_prod_eq_prod_map_map hm_L.aemeasurable hm_R.aemeasurable]
  have hfst : (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ f p.1) = P₁.map f := by
    change (P₁.prod P₂).map (f ∘ Prod.fst) = P₁.map f
    rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ (h p.2, g p.1)) =
      (P₂.map h).prod (P₁.map g) := by
    change (P₁.prod P₂).map (Prod.swap ∘ Prod.map g h) = (P₂.map h).prod (P₁.map g)
    rw [← Measure.map_map measurable_swap (hg.prodMap hh), ← Measure.map_prod_map P₁ P₂ hg hh,
      Measure.prod_swap]
  have hmp1 : MeasurePreserving (fun p : Ω₁ × Ω₂ ↦ ((f p.1, g p.1), h p.2))
      (P₁.prod P₂) (((P₁.map f).prod (P₁.map g)).prod (P₂.map h)) := by
    refine ⟨((hf.prodMk hg).comp measurable_fst).prodMk (hh.comp measurable_snd), ?_⟩
    change (P₁.prod P₂).map (Prod.map (fun ω ↦ (f ω, g ω)) h) = _
    rw [← Measure.map_prod_map P₁ P₂ (hf.prodMk hg) hh,
      hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  have hmp2 : MeasurePreserving (fun q : (α × β) × γ ↦ (q.1.1, (q.2, q.1.2)))
      (((P₁.map f).prod (P₁.map g)).prod (P₂.map h))
      ((P₁.map f).prod ((P₂.map h).prod (P₁.map g))) :=
    ((MeasurePreserving.id _).prod (measurePreserving_swap _ _)).comp
      (measurePreserving_prodAssoc _ _ _)
  have hmap : (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ (f p.1, (h p.2, g p.1))) =
      (P₁.map f).prod ((P₂.map h).prod (P₁.map g)) := (hmp2.comp hmp1).map_eq
  rw [hfst, hsnd, hmap]

private lemma map_pair_head_tail_infinitePi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun u : ℕ → α ↦ (u 0, fun k : ℕ ↦ u (k + 1))) =
      μ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  let P_inf : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hcomp := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ μ)
    (e := fun _ : Unit ↦ (0 : ℕ)) (g := Nat.succ) Nat.succ_injective
    (Set.disjoint_left.mpr fun _ ⟨_, he⟩ ⟨_, hg⟩ ↦ Nat.succ_ne_zero _ (hg.trans he.symm))
  let π : (Unit → α) → α := fun f ↦ f ()
  have hm_π : Measurable π := measurable_pi_apply ()
  have hm_hd : Measurable (fun u : ℕ → α ↦ fun _ : Unit ↦ u 0) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0
  have hm_tl : Measurable (fun u : ℕ → α ↦ fun k : ℕ ↦ u (k + 1)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  have he_map : (P_inf.map fun u (_ : Unit) ↦ u 0).map π = μ := by
    rw [Measure.map_map hm_π hm_hd]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
  have hpair : (fun u : ℕ → α ↦ (u 0, fun k : ℕ ↦ u (k + 1))) =
      Prod.map π id ∘ fun u : ℕ → α ↦ (fun _ : Unit ↦ u 0, fun k ↦ u (k + 1)) := rfl
  rw [hpair, ← Measure.map_map (hm_π.prodMap measurable_id) (hm_hd.prodMk hm_tl), hcomp,
    ← Measure.map_prod_map _ _ hm_π measurable_id, Measure.map_id, he_map]

private lemma map_prod_seq_eq_infinitePi_prod {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν₁ : Measure (Vec d)}
    {U : ℕ → Ω → ℝ} {Z : ℕ → Ω → Vec d}
    (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) ν₁ P)
    (hUZ_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ Z i ω) P) :
    P.map (fun ω ↦ (fun i ↦ U i ω, fun i ↦ Z i ω)) =
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.infinitePi fun _ : ℕ ↦ ν₁) := by
  have _ : IsProbabilityMeasure P := hU_indep.isProbabilityMeasure
  have hPU := hU_indep.hasLaw_infinitePi hU_law (measurable_pi_iff.mpr hU_meas).aemeasurable
  have hPZ := hZ_indep.hasLaw_infinitePi hZ_law (measurable_pi_iff.mpr hZ_meas).aemeasurable
  rw [hUZ_indep.map_prod_eq_prod_map_map (measurable_pi_iff.mpr hU_meas).aemeasurable
    (measurable_pi_iff.mpr hZ_meas).aemeasurable, hPU.map_eq, hPZ.map_eq]

/-! ### 1. Multivariate Vervaat Perpetuity Infinite Sum (`eq: main sum for MVP`) -/

/-- The multivariate Vervaat perpetuity infinite sum
`∑' i, ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ θ⁻¹) • Z i ω`
(`GrabchakZhangArXiv.tex` equation `eq: main sum for MVP`). -/
noncomputable def mvpSeries {d : ℕ} {Ω : Type*} (θ : ℝ) (U : ℕ → Ω → ℝ)
    (Z : ℕ → Ω → Vec d) (ω : Ω) : Vec d :=
  ∑' i : ℕ, ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ θ⁻¹) • Z i ω

/-- Definitional unfolding of `mvpSeries`. -/
theorem mvpSeries_def {d : ℕ} {Ω : Type*} (θ : ℝ) (U : ℕ → Ω → ℝ)
    (Z : ℕ → Ω → Vec d) (ω : Ω) :
    mvpSeries θ U Z ω =
      ∑' i : ℕ, ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ θ⁻¹) • Z i ω := (rfl)

/-- Measurability of `mvpSeries θ U Z`. -/
@[fun_prop]
theorem measurable_mvpSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ)
    {U : ℕ → Ω → ℝ} {Z : ℕ → Ω → Vec d}
    (hU : ∀ k, Measurable (U k)) (hZ : ∀ i, Measurable (Z i)) :
    Measurable (mvpSeries θ U Z) := by
  refine Measurable.tsum fun i ↦ ?_
  have hwt : Measurable fun ω ↦ ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ θ⁻¹) :=
    (Finset.measurable_prod _ fun k _ ↦ measurable_const.max (hU k)).pow_const θ⁻¹
  exact hwt.smul (hZ i)

/-- Almost-sure absolute summability of the multivariate Vervaat perpetuity series. -/
theorem ae_summable_norm_mvpSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ} (hθ : 0 < θ) {ν₁ : Measure (Vec d)}
    (hfin : (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞)
    {U : ℕ → Ω → ℝ} {Z : ℕ → Ω → Vec d}
    (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hZ_law : ∀ i, HasLaw (Z i) ν₁ P) :
    ∀ᵐ ω ∂P, Summable fun i : ℕ ↦
      ‖((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ θ⁻¹) • Z i ω‖ := by
  let E : ℕ → Ω → ℝ := fun k ω ↦ -Real.log (U k ω)
  have hE_meas : ∀ k, Measurable (E k) := fun k ↦ (Real.measurable_log.comp (hU_meas k)).neg
  have hE_indep : iIndepFun E P :=
    hU_indep.comp (fun _ u ↦ -Real.log u) fun _ ↦ Real.measurable_log.neg
  have hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P := fun k ↦
    hasLaw_neg_log_of_hasLaw_uniformMeasure (hU_law k)
  have hfin1 : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ (1 : ℝ)) ∂ν₁) <
      ∞ := by simpa only [Real.rpow_one] using hfin
  have hU_mem : ∀ᵐ ω ∂P, ∀ k : ℕ, U k ω ∈ Ioc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    exact (hU_law k).ae_iff measurableSet_Ioc.mem |>.mpr
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  filter_upwards [ae_summable_norm_shotNoiseTerm zero_lt_one zero_lt_one zero_lt_one hθ hfin1
      hE_meas hE_indep hE_law hZ_law, hU_mem] with ω hsum hω
  refine hsum.congr fun i ↦ ?_
  have hpos : ∀ k, 0 < U k ω := fun k ↦ (hω k).1
  have hle1 : ∀ k, U k ω ≤ 1 := fun k ↦ (hω k).2
  have hnn_sum : 0 ≤ partialSumSeq E i ω := by
    rw [partialSumSeq_def]
    exact Finset.sum_nonneg fun k _ ↦ neg_nonneg.mpr (Real.log_nonpos (hpos k).le (hle1 k))
  have hprod_pos : 0 < ∏ k ∈ Finset.range (i + 1), U k ω := Finset.prod_pos fun k _ ↦ hpos k
  have hprod_max : ∏ k ∈ Finset.range (i + 1), max 0 (U k ω) =
      ∏ k ∈ Finset.range (i + 1), U k ω :=
    Finset.prod_congr rfl fun k _ ↦ max_eq_right (hpos k).le
  have hlog_prod : partialSumSeq E i ω = -Real.log (∏ k ∈ Finset.range (i + 1), U k ω) := by
    rw [partialSumSeq_def, Finset.sum_neg_distrib, Real.log_prod fun k _ ↦ (hpos k).ne']
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg
    (Finset.prod_nonneg fun _ _ ↦ le_max_left _ _) _), hprod_max, max_eq_right hnn_sum,
    hlog_prod, one_mul, inv_one, Real.rpow_one, Real.rpow_def_of_pos hprod_pos, neg_div, neg_neg,
    div_eq_mul_inv, one_mul]

/-- Almost-sure convergence of partial sums of the multivariate Vervaat perpetuity series
(`GrabchakZhangArXiv.tex` equation `eq: main sum for MVP`). -/
theorem ae_tendsto_mvpSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ} (hθ : 0 < θ) {ν₁ : Measure (Vec d)}
    (hfin : (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞)
    {U : ℕ → Ω → ℝ} {Z : ℕ → Ω → Vec d}
    (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hZ_law : ∀ i, HasLaw (Z i) ν₁ P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ ∑ i ∈ Finset.range N, ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ θ⁻¹) • Z i ω)
      atTop (𝓝 (mvpSeries θ U Z ω)) := by
  filter_upwards [ae_summable_norm_mvpSeries hθ hfin hU_meas hU_indep hU_law hZ_law] with ω hsum
  simpa [mvpSeries_def] using hsum.of_norm.hasSum.tendsto_sum_nat

/-- Distributional identification of `mvpSeries θ U Z` as
$L^*_1(\theta \mathbf{1}_{\{\|x\| > 0\}} \nu_1, 0)$ for any probability measure $\nu_1$ satisfying
`∫_{2 < ‖x‖} log ‖x‖ ∂ν₁ < ∞` (including when $\nu_1(\{0\}) > 0$). -/
theorem hasLaw_mvpSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ} (hθ : 0 < θ) {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hfin : (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞)
    {U : ℕ → Ω → ℝ} {Z : ℕ → Ω → Vec d}
    (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) ν₁ P)
    (hUZ_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ Z i ω) P) :
    HasLaw (mvpSeries θ U Z)
      (alphaStarLaw 1 (ENNReal.ofReal θ • ν₁.restrict {x : Vec d | 0 < ‖x‖})
        (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one
          (isFiniteBDLM_smul_restrict_pos_of_lintegral θ
            (by simpa only [Real.rpow_one] using hfin)))
        0) P := by
  have hP := hU_indep.isProbabilityMeasure
  let P_V : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let Ω' := Ω × (ℕ → ℝ)
  let P' : Measure Ω' := P.prod P_V
  let U' : ℕ → Ω' → ℝ := fun k p ↦ U k p.1
  let V' : ℕ → Ω' → ℝ := fun k p ↦ p.2 k
  let Z' : ℕ → Ω' → Vec d := fun k p ↦ Z k p.1
  let E' : ℕ → Ω' → ℝ := fun k p ↦ -Real.log (U k p.1)
  have hmp_fst : MeasurePreserving Prod.fst P' P := measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd P' P_V := measurePreserving_snd
  have hU'_meas : ∀ k, Measurable (U' k) := fun k ↦ (hU_meas k).comp measurable_fst
  have hV'_meas : ∀ k, Measurable (V' k) := fun k ↦ (measurable_pi_apply k).comp measurable_snd
  have hZ'_meas : ∀ k, Measurable (Z' k) := fun k ↦ (hZ_meas k).comp measurable_fst
  have hE'_meas : ∀ k, Measurable (E' k) := fun k ↦ (Real.measurable_log.comp (hU'_meas k)).neg
  have hE_indep_P : iIndepFun (fun k ω ↦ -Real.log (U k ω)) P :=
    hU_indep.comp (fun _ u ↦ -Real.log u) fun _ ↦ Real.measurable_log.neg
  have hE'_indep : iIndepFun E' P' :=
    iIndepFun_comp_measurePreserving hmp_fst (fun k ↦ (Real.measurable_log.comp (hU_meas k)).neg)
      hE_indep_P
  have hE'_law : ∀ k, HasLaw (E' k) (expMeasure 1) P' := fun k ↦
    (hasLaw_neg_log_of_hasLaw_uniformMeasure (hU_law k)).fun_comp hmp_fst.hasLaw
  have hV'_indep : iIndepFun V' P' := iIndepFun_comp_measurePreserving hmp_snd measurable_pi_apply
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hV'_law : ∀ i, HasLaw (V' i) (TauCeti.Probability.uniformMeasure 0 1) P' := fun i ↦
    (measurePreserving_eval_infinitePi _ i).hasLaw.fun_comp hmp_snd.hasLaw
  have hZ'_indep : iIndepFun Z' P' := iIndepFun_comp_measurePreserving hmp_fst hZ_meas hZ_indep
  have hZ'_law : ∀ i, HasLaw (Z' i) ν₁ P' := fun i ↦ (hZ_law i).fun_comp hmp_fst.hasLaw
  have hV'Z'_indep : IndepFun (fun p i ↦ V' i p) (fun p i ↦ Z' i p) P' :=
    (indepFun_prod (measurable_pi_iff.mpr hZ_meas)
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k)).symm
  have hE_Z_indep : IndepFun (fun ω i ↦ -Real.log (U i ω)) (fun ω i ↦ Z i ω) P :=
    hUZ_indep.comp
      (measurable_pi_iff.mpr fun _ ↦ Real.measurable_log.neg.comp (measurable_pi_apply _))
      measurable_id
  have hE'_V'Z'_indep : IndepFun (fun p i ↦ E' i p) (fun p i ↦ (V' i p, Z' i p)) P' := by
    let ψ : (ℕ → ℝ) × (ℕ → Vec d) → ℕ → ℝ × Vec d := fun q i ↦ (q.1 i, q.2 i)
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    have hind := indepFun_fst_comp_prod_pair (P₁ := P) (P₂ := P_V)
      (measurable_pi_iff.mpr fun k ↦ (Real.measurable_log.comp (hU_meas k)).neg)
      (measurable_pi_iff.mpr hZ_meas) measurable_id hE_Z_indep
    exact hind.comp measurable_id hψ
  have hfin1 : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ (1 : ℝ)) ∂ν₁) <
      ∞ := by simpa only [Real.rpow_one] using hfin
  have hshot := (shotNoiseSeries_with_atom_zero zero_lt_one zero_lt_one zero_lt_one hθ (0 : Vec d)
    hfin1 hE'_meas hE'_indep hE'_law hV'_meas hV'_indep hV'_law hZ'_meas hZ'_indep hZ'_law
    hV'Z'_indep hE'_V'Z'_indep).2.2 1 ⟨zero_le_one, le_rfl⟩
  have hU'_law : ∀ k, HasLaw (U' k) (TauCeti.Probability.uniformMeasure 0 1) P' := fun k ↦
    (hU_law k).fun_comp hmp_fst.hasLaw
  have hV'_mem : ∀ᵐ p ∂P', ∀ i : ℕ, V' i p ∈ Icc (0 : ℝ) (1 / 1) := by
    rw [ae_all_iff]; intro i
    filter_upwards [(hV'_law i).ae_iff measurableSet_Ioc.mem |>.mpr
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with p hp
    exact ⟨hp.1.le, by simpa using hp.2⟩
  have hae_eq : shotNoiseSeries 1 1 1 θ 0 (partialSumSeq E') V' Z' 1 =ᵐ[P']
      fun p ↦ mvpSeries θ U Z p.1 := by
    filter_upwards [ae_prodUniformShotNoiseSeries_eq_shotNoiseSeries 1 θ zero_lt_one hθ 0 Z'
        hU'_law, hV'_mem] with p hp hV
    rw [← hp 1, prodUniformShotNoiseSeries_def, mvpSeries_def]
    simp only [smul_zero, zero_add, one_mul, hV, ↓reduceIte, U', Z']
  have hlaw' := hshot.congr hae_eq.symm
  refine ⟨(measurable_mvpSeries θ hU_meas hZ_meas).aemeasurable, ?_⟩
  have hmap_eq : P'.map (fun p : Ω' ↦ mvpSeries θ U Z p.1) = P.map (mvpSeries θ U Z) := by
    change P'.map (mvpSeries θ U Z ∘ Prod.fst) = P.map (mvpSeries θ U Z)
    rw [← Measure.map_map (measurable_mvpSeries θ hU_meas hZ_meas) measurable_fst, hmp_fst.map_eq]
  rw [← hmap_eq, hlaw'.map_eq]
  simp only [div_one, mul_one, ENNReal.ofReal_one, one_smul, smul_zero, alphaStarLaw_def]

private noncomputable def mvpStepState {d : ℕ} (θ : ℝ) (N : ℕ)
    (p : (ℕ → ℝ) × (ℕ → Vec d) × Vec d) : Vec d :=
  (∑ i ∈ Finset.range N, ((∏ k ∈ Finset.range (i + 1), max 0 (p.1 k)) ^ θ⁻¹) • p.2.1 i) +
    ((∏ k ∈ Finset.range N, max 0 (p.1 k)) ^ θ⁻¹) • p.2.2

private lemma mvpStepState_def {d : ℕ} (θ : ℝ) (N : ℕ) (p : (ℕ → ℝ) × (ℕ → Vec d) × Vec d) :
    mvpStepState θ N p =
      (∑ i ∈ Finset.range N, ((∏ k ∈ Finset.range (i + 1), max 0 (p.1 k)) ^ θ⁻¹) • p.2.1 i) +
        ((∏ k ∈ Finset.range N, max 0 (p.1 k)) ^ θ⁻¹) • p.2.2 := (rfl)

private lemma measurable_mvpStepState {d : ℕ} (θ : ℝ) (N : ℕ) :
    Measurable (mvpStepState (d := d) θ N) := by
  simp_rw [funext (mvpStepState_def θ N)]
  have hm1 : Measurable fun p : (ℕ → ℝ) × (ℕ → Vec d) × Vec d ↦
      ∑ i ∈ Finset.range N, ((∏ k ∈ Finset.range (i + 1), max 0 (p.1 k)) ^ θ⁻¹) • p.2.1 i :=
    Finset.measurable_sum _ fun i _ ↦
      ((Finset.measurable_prod _ fun k _ ↦
        measurable_const.max ((measurable_pi_apply k).comp measurable_fst)).pow_const θ⁻¹).smul
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hm2 : Measurable fun p : (ℕ → ℝ) × (ℕ → Vec d) × Vec d ↦
      ((∏ k ∈ Finset.range N, max 0 (p.1 k)) ^ θ⁻¹) • p.2.2 :=
    ((Finset.measurable_prod _ fun k _ ↦
      measurable_const.max ((measurable_pi_apply k).comp measurable_fst)).pow_const θ⁻¹).smul
      (measurable_snd.comp measurable_snd)
  exact hm1.add hm2

private lemma mvpStepState_succ {d : ℕ} (θ : ℝ) (N : ℕ)
    (p : (ℕ → ℝ) × (ℕ → Vec d) × Vec d) :
    mvpStepState θ (N + 1) p =
      ((max 0 (p.1 0)) ^ θ⁻¹) •
        (mvpStepState θ N (fun k ↦ p.1 (k + 1), fun k ↦ p.2.1 (k + 1), p.2.2) + p.2.1 0) := by
  simp_rw [mvpStepState_def]
  have hprod_split : ∀ m : ℕ, ∏ k ∈ Finset.range (m + 1), max 0 (p.1 k) =
      max 0 (p.1 0) * ∏ k ∈ Finset.range m, max 0 (p.1 (k + 1)) := fun m ↦ by
    rw [Finset.prod_range_succ' (fun k ↦ max 0 (p.1 k)) m, mul_comm]
  have hrpow_split : ∀ m : ℕ,
      (∏ k ∈ Finset.range (m + 1), max 0 (p.1 k)) ^ θ⁻¹ =
        (max 0 (p.1 0)) ^ θ⁻¹ * (∏ k ∈ Finset.range m, max 0 (p.1 (k + 1))) ^ θ⁻¹ := fun m ↦ by
    rw [hprod_split m, Real.mul_rpow (le_max_left _ _)
      (Finset.prod_nonneg fun _ _ ↦ le_max_left _ _)]
  rw [Finset.sum_range_succ']
  have hsum_shift :
      ∑ j ∈ Finset.range N,
          ((∏ k ∈ Finset.range (j + 1 + 1), max 0 (p.1 k)) ^ θ⁻¹) • p.2.1 (j + 1) =
        ((max 0 (p.1 0)) ^ θ⁻¹) • ∑ j ∈ Finset.range N,
          ((∏ k ∈ Finset.range (j + 1), max 0 (p.1 (k + 1))) ^ θ⁻¹) • p.2.1 (j + 1) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrpow_split (j + 1), smul_smul]
  have h0 : ((∏ k ∈ Finset.range 1, max 0 (p.1 k)) ^ θ⁻¹) • p.2.1 0 =
      ((max 0 (p.1 0)) ^ θ⁻¹) • p.2.1 0 := by simp
  have hrem : ((∏ k ∈ Finset.range (N + 1), max 0 (p.1 k)) ^ θ⁻¹) • p.2.2 =
      ((max 0 (p.1 0)) ^ θ⁻¹) •
        (((∏ k ∈ Finset.range N, max 0 (p.1 (k + 1))) ^ θ⁻¹) • p.2.2) := by
    rw [hrpow_split N, smul_smul]
  rw [hsum_shift, h0, hrem, smul_add, smul_add]
  abel

private lemma map_mvpStepState_eq_of_step {d : ℕ} {θ : ℝ} {ν₁ μ : Measure (Vec d)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ]
    (hstep : μ = perpetuityStepMeasure θ ν₁ μ) (N : ℕ) :
    let P_U : Measure (ℕ → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
    let P_Z : Measure (ℕ → Vec d) := Measure.infinitePi fun _ : ℕ ↦ ν₁
    (P_U.prod (P_Z.prod μ)).map (mvpStepState θ N) = μ := by
  intro P_U P_Z
  let P₀ : Measure ((ℕ → ℝ) × (ℕ → Vec d) × Vec d) := P_U.prod (P_Z.prod μ)
  have _ : IsProbabilityMeasure P₀ := inferInstance
  induction N with
  | zero =>
    have heq : mvpStepState (d := d) θ 0 = fun p ↦ p.2.2 := by
      ext p; simp [mvpStepState_def]
    rw [heq]
    exact ((measurePreserving_snd (μ := P_Z) (ν := μ)).comp
      (measurePreserving_snd (μ := P_U) (ν := P_Z.prod μ))).map_eq
  | succ N ih =>
    let U01 := TauCeti.Probability.uniformMeasure 0 1
    let shift : ((ℕ → ℝ) × (ℕ → Vec d) × Vec d) → ((ℕ → ℝ) × (ℕ → Vec d) × Vec d) :=
      fun p ↦ (fun k ↦ p.1 (k + 1), fun k ↦ p.2.1 (k + 1), p.2.2)
    let Φ : ((ℕ → ℝ) × (ℕ → Vec d) × Vec d) → ℝ × ((ℕ → ℝ) × (ℕ → Vec d) × Vec d) × Vec d :=
      fun p ↦ (p.1 0, (shift p, p.2.1 0))
    have hm_u : Measurable fun u : ℕ → ℝ ↦ (u 0, fun k ↦ u (k + 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
    have hm_z : Measurable fun z : ℕ → Vec d ↦ (z 0, fun k ↦ z (k + 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
    have hmp_u : MeasurePreserving (fun u : ℕ → ℝ ↦ (u 0, fun k ↦ u (k + 1))) P_U (U01.prod P_U) :=
      ⟨hm_u, map_pair_head_tail_infinitePi _⟩
    have hmp_z : MeasurePreserving (fun z : ℕ → Vec d ↦ (z 0, fun k ↦ z (k + 1))) P_Z
        (ν₁.prod P_Z) :=
      ⟨hm_z, map_pair_head_tail_infinitePi _⟩
    have hmp1 := hmp_u.prod (hmp_z.prod (MeasurePreserving.id μ))
    have hmp2 := (MeasurePreserving.id (U01.prod P_U)).prod (measurePreserving_prodAssoc ν₁ P_Z μ)
    have hmp3 := ((MeasurePreserving.id U01).prod
      (measurePreserving_mid_to_right P_U ν₁ (P_Z.prod μ))).comp
      (measurePreserving_prodAssoc U01 P_U (ν₁.prod (P_Z.prod μ)))
    have hmp_Φ : MeasurePreserving Φ P₀ (U01.prod (P₀.prod ν₁)) := (hmp3.comp hmp2).comp hmp1
    have hstep_map : P₀.map (fun p ↦ (p.1 0, (mvpStepState θ N (shift p), p.2.1 0))) =
        U01.prod (μ.prod ν₁) := by
      have hg : MeasurePreserving (Prod.map id (Prod.map (mvpStepState θ N) id))
          (U01.prod (P₀.prod ν₁)) (U01.prod (μ.prod ν₁)) :=
        (MeasurePreserving.id _).prod
          ((⟨measurable_mvpStepState θ N, ih⟩ : MeasurePreserving (mvpStepState θ N) P₀ μ).prod
            (MeasurePreserving.id _))
      exact (hg.comp hmp_Φ).map_eq
    let f_step : ℝ × Vec d × Vec d → Vec d := fun q ↦ (max 0 q.1 ^ θ⁻¹) • (q.2.1 + q.2.2)
    have hm_f : Measurable f_step :=
      ((measurable_const.max measurable_fst).pow_const θ⁻¹).smul
        ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))
    have hm_shift : Measurable shift :=
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_fst).prodMk
        ((measurable_pi_iff.mpr fun k ↦
          (measurable_pi_apply (k + 1)).comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    have hm_inner : Measurable fun p : (ℕ → ℝ) × (ℕ → Vec d) × Vec d ↦
        (p.1 0, (mvpStepState θ N (shift p), p.2.1 0)) :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk
        (((measurable_mvpStepState θ N).comp hm_shift).prodMk
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)))
    have hsucc_eq : mvpStepState θ (N + 1) =
        f_step ∘ fun p ↦ (p.1 0, (mvpStepState θ N (shift p), p.2.1 0)) := by
      funext p; exact mvpStepState_succ θ N p
    rw [hsucc_eq, ← Measure.map_map hm_f hm_inner, hstep_map]
    have hae_nonneg : ∀ᵐ q ∂(U01.prod (μ.prod ν₁)), f_step q = (q.1 ^ θ⁻¹) • (q.2.1 + q.2.2) := by
      have hae_fst : ∀ᵐ q ∂(U01.prod (μ.prod ν₁)), 0 ≤ q.1 :=
        measurePreserving_fst.quasiMeasurePreserving.ae
          (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hu ↦ hu.1.le)
      filter_upwards [hae_fst] with q hq
      simp [f_step, max_eq_right hq]
    rw [Measure.map_congr hae_nonneg, ← perpetuityStepMeasure_def, ← hstep]

/-- **Main series characterization of multivariate Vervaat perpetuities**
(`GrabchakZhangArXiv.tex` lines 245–248, `eq: main sum for MVP`):
for `θ > 0` and `ν₁` with `∫_{2 < ‖x‖} log ‖x‖ ∂ν₁ < ∞`, a measure `μ` is an MVP with parameters
`(θ, ν₁)` if and only if `mvpSeries θ U Z` has law `μ`. -/
theorem isMultivariateVervaatPerpetuity_iff_hasLaw_mvpSeries {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {θ : ℝ} (hθ : 0 < θ)
    {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hfin : (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞)
    {U : ℕ → Ω → ℝ} {Z : ℕ → Ω → Vec d}
    (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) ν₁ P)
    (hUZ_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ Z i ω) P) (μ : Measure (Vec d)) :
    IsMultivariateVervaatPerpetuity θ ν₁ μ ↔ HasLaw (mvpSeries θ U Z) μ P := by
  have hP := hU_indep.isProbabilityMeasure
  let U01 := TauCeti.Probability.uniformMeasure 0 1
  let P_U : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ U01
  let P_Z : Measure (ℕ → Vec d) := Measure.infinitePi fun _ : ℕ ↦ ν₁
  let mvpCanon : (ℕ → ℝ) × (ℕ → Vec d) → Vec d :=
    fun p ↦ mvpSeries θ (fun k _ ↦ p.1 k) (fun k _ ↦ p.2 k) ()
  have hm_canon : Measurable mvpCanon :=
    measurable_mvpSeries θ (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp measurable_snd)
  have hmap_canon : P.map (mvpSeries θ U Z) = (P_U.prod P_Z).map mvpCanon := by
    have hcomp : mvpSeries θ U Z = mvpCanon ∘ fun ω ↦ (fun i ↦ U i ω, fun i ↦ Z i ω) := rfl
    rw [hcomp, ← Measure.map_map hm_canon
      ((measurable_pi_iff.mpr hU_meas).prodMk (measurable_pi_iff.mpr hZ_meas)),
      map_prod_seq_eq_infinitePi_prod hU_meas hU_indep hU_law hZ_meas hZ_indep hZ_law hUZ_indep]
  rw [isMultivariateVervaatPerpetuity_iff]
  constructor
  · rintro ⟨_, _, _, hμ_prob, hstep⟩
    let P₀ : Measure ((ℕ → ℝ) × (ℕ → Vec d) × Vec d) := P_U.prod (P_Z.prod μ)
    have _ : IsProbabilityMeasure P₀ := inferInstance
    let U₀ : ℕ → ((ℕ → ℝ) × (ℕ → Vec d) × Vec d) → ℝ := fun k p ↦ p.1 k
    let Z₀ : ℕ → ((ℕ → ℝ) × (ℕ → Vec d) × Vec d) → Vec d := fun k p ↦ p.2.1 k
    have hmp_U : MeasurePreserving Prod.fst P₀ P_U := measurePreserving_fst
    have hmp_Z : MeasurePreserving (fun p : (ℕ → ℝ) × (ℕ → Vec d) × Vec d ↦ p.2.1) P₀ P_Z :=
      measurePreserving_fst.comp measurePreserving_snd
    have hU₀_meas : ∀ k, Measurable (U₀ k) := fun k ↦ (measurable_pi_apply k).comp measurable_fst
    have hU₀_indep : iIndepFun U₀ P₀ := iIndepFun_comp_measurePreserving hmp_U measurable_pi_apply
      (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    have hU₀_law : ∀ k, HasLaw (U₀ k) U01 P₀ := fun k ↦ by
      simpa only [U₀, Function.eval] using
        ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ U01) k).hasLaw.fun_comp hmp_U.hasLaw)
    have hZ₀_law : ∀ i, HasLaw (Z₀ i) ν₁ P₀ := fun i ↦ by
      simpa only [Z₀, Function.eval] using
        ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν₁) i).hasLaw.fun_comp hmp_Z.hasLaw)
    let E₀ : ℕ → ((ℕ → ℝ) × (ℕ → Vec d) × Vec d) → ℝ := fun k p ↦ -Real.log (U₀ k p)
    have hE₀_meas : ∀ k, Measurable (E₀ k) := fun k ↦ (Real.measurable_log.comp (hU₀_meas k)).neg
    have hE₀_indep : iIndepFun E₀ P₀ :=
      hU₀_indep.comp (fun _ u ↦ -Real.log u) fun _ ↦ Real.measurable_log.neg
    have hE₀_law : ∀ k, HasLaw (E₀ k) (expMeasure 1) P₀ := fun k ↦
      hasLaw_neg_log_of_hasLaw_uniformMeasure (hU₀_law k)
    have hU₀_mem : ∀ᵐ p ∂P₀, ∀ k : ℕ, U₀ k p ∈ Ioc (0 : ℝ) 1 := by
      rw [ae_all_iff]; intro k
      exact (hU₀_law k).ae_iff measurableSet_Ioc.mem |>.mpr
        TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hae_prod_zero : ∀ᵐ p ∂P₀,
        Tendsto (fun N : ℕ ↦ ((∏ k ∈ Finset.range N, max 0 (U₀ k p)) ^ θ⁻¹) • p.2.2)
          atTop (𝓝 (0 : Vec d)) := by
      filter_upwards [ae_eventually_half_lt_partialSumSeq hE₀_meas hE₀_indep hE₀_law, hU₀_mem]
        with p hΓ hmem
      have hpos : ∀ k, 0 < U₀ k p := fun k ↦ (hmem k).1
      have hle1 : ∀ k, U₀ k p ≤ 1 := fun k ↦ (hmem k).2
      obtain ⟨M, hM⟩ := eventually_atTop.mp hΓ
      have hsc : Tendsto (fun N : ℕ ↦ (∏ k ∈ Finset.range N, max 0 (U₀ k p)) ^ θ⁻¹)
          atTop (𝓝 (0 : ℝ)) := by
        have hupper : Tendsto (fun N : ℕ ↦ Real.exp (-((N : ℝ) / (2 * θ)))) atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          have hlin : Tendsto (fun N : ℕ ↦ ((N : ℝ) * (2 * θ)⁻¹)) atTop atTop :=
            Tendsto.atTop_mul_const (inv_pos.mpr (by positivity)) tendsto_natCast_atTop_atTop
          have hneg : Tendsto (fun N : ℕ ↦ -((N : ℝ) * (2 * θ)⁻¹)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp hlin
          simpa only [div_eq_mul_inv] using hneg
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg
            (Finset.prod_nonneg fun _ _ ↦ le_max_left _ _) _) ?_
        filter_upwards [eventually_ge_atTop (M + 1)] with N hN
        obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel (by omega)).symm⟩
        have hΓm : ((m : ℝ) + 1) / 2 < partialSumSeq E₀ m p := hM m (by omega)
        have hprod_pos : 0 < ∏ k ∈ Finset.range (m + 1), U₀ k p :=
          Finset.prod_pos fun k _ ↦ hpos k
        have hprod_max : ∏ k ∈ Finset.range (m + 1), max 0 (U₀ k p) =
            ∏ k ∈ Finset.range (m + 1), U₀ k p :=
          Finset.prod_congr rfl fun k _ ↦ max_eq_right (hpos k).le
        have hlog_prod : partialSumSeq E₀ m p =
            -Real.log (∏ k ∈ Finset.range (m + 1), U₀ k p) := by
          rw [partialSumSeq_def, Finset.sum_neg_distrib, Real.log_prod fun k _ ↦ (hpos k).ne']
        rw [hprod_max, Real.rpow_def_of_pos hprod_pos, ← neg_neg (Real.log _), ← hlog_prod]
        refine Real.exp_le_exp.mpr ?_
        have h1 : ((m + 1 : ℕ) : ℝ) / (2 * θ) ≤ partialSumSeq E₀ m p * θ⁻¹ := by
          have := mul_le_mul_of_nonneg_right hΓm.le (inv_pos.mpr hθ).le
          push_cast at this ⊢
          linarith [show (((m : ℝ) + 1) / 2) * θ⁻¹ = ((m : ℝ) + 1) / (2 * θ) by ring]
        linarith
      simpa only [zero_smul] using hsc.smul (tendsto_const_nhds (x := p.2.2))
    have hae_lim : ∀ᵐ p ∂P₀,
        Tendsto (fun N ↦ mvpStepState θ N p) atTop (𝓝 (mvpSeries θ U₀ Z₀ p)) := by
      filter_upwards [ae_tendsto_mvpSeries hθ hfin hU₀_meas hU₀_indep hU₀_law hZ₀_law,
        hae_prod_zero] with p hp1 hp2
      simpa only [mvpStepState_def, add_zero] using hp1.add hp2
    have hdist1 : TendstoInDistribution (mvpStepState (d := d) θ) atTop (mvpSeries θ U₀ Z₀)
        (fun _ ↦ P₀) P₀ :=
      tendstoInDistribution_of_ae_tendsto (fun N ↦ (measurable_mvpStepState θ N).aemeasurable)
        (measurable_mvpSeries θ hU₀_meas (fun k ↦ (measurable_pi_apply k).comp
          (measurable_fst.comp measurable_snd))).aemeasurable hae_lim
    have hdist2 : TendstoInDistribution (mvpStepState (d := d) θ) atTop id (fun _ ↦ P₀) μ :=
      tendstoInDistribution_of_identDistrib 0
        (fun j ↦ ⟨(measurable_mvpStepState θ 0).aemeasurable,
          (measurable_mvpStepState θ j).aemeasurable, by
          rw [map_mvpStepState_eq_of_step hstep 0, map_mvpStepState_eq_of_step hstep j]⟩)
        ⟨(measurable_mvpStepState θ 0).aemeasurable, measurable_id.aemeasurable, by
          rw [map_mvpStepState_eq_of_step hstep 0, Measure.map_id]⟩
    have huniq := tendstoInDistribution_unique (mvpStepState (d := d) θ) hdist1 hdist2
    rw [Measure.map_id] at huniq
    have hP₀_canon : P₀.map (mvpSeries θ U₀ Z₀) = (P_U.prod P_Z).map mvpCanon := by
      have hcomp : mvpSeries θ U₀ Z₀ = mvpCanon ∘ fun p ↦ (p.1, p.2.1) := rfl
      have hmp : MeasurePreserving (fun p : (ℕ → ℝ) × (ℕ → Vec d) × Vec d ↦ (p.1, p.2.1)) P₀
          (P_U.prod P_Z) := by
        refine ⟨measurable_fst.prodMk (measurable_fst.comp measurable_snd), ?_⟩
        change (P_U.prod (P_Z.prod μ)).map (Prod.map id Prod.fst) = P_U.prod P_Z
        rw [← Measure.map_prod_map P_U (P_Z.prod μ) measurable_id measurable_fst, Measure.map_id,
          Measure.map_fst_prod, measure_univ, one_smul]
      rw [hcomp, ← Measure.map_map hm_canon hmp.measurable, hmp.map_eq]
    refine ⟨(measurable_mvpSeries θ hU_meas hZ_meas).aemeasurable, ?_⟩
    rw [hmap_canon, ← hP₀_canon, huniq]
  · intro hlaw
    have _ : IsProbabilityMeasure μ := hlaw.map_eq ▸
      ((Measure.isProbabilityMeasure_map_iff hlaw.aemeasurable).mpr hP)
    refine ⟨hθ, ‹_›, hfin, ‹_›, ?_⟩
    let S' : Ω → Vec d :=
      mvpSeries θ (fun k ω ↦ U (k + 1) ω) (fun k ω ↦ Z (k + 1) ω)
    have hm_S' : Measurable S' :=
      measurable_mvpSeries θ (fun k ↦ hU_meas (k + 1)) (fun k ↦ hZ_meas (k + 1))
    have hU_mem : ∀ᵐ ω ∂P, ∀ k : ℕ, U k ω ∈ Ioc (0 : ℝ) 1 := by
      rw [ae_all_iff]; intro k
      exact (hU_law k).ae_iff measurableSet_Ioc.mem |>.mpr
        TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hae_shift : mvpSeries θ U Z =ᵐ[P] fun ω ↦ (U 0 ω ^ θ⁻¹) • (S' ω + Z 0 ω) := by
      filter_upwards [ae_summable_norm_mvpSeries hθ hfin hU_meas hU_indep hU_law hZ_law, hU_mem]
        with ω hsum hmem
      have hsumm : Summable fun i : ℕ ↦
          ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ θ⁻¹) • Z i ω := hsum.of_norm
      have hU0_pos : 0 < U 0 ω := (hmem 0).1
      have hfac : ∀ j : ℕ,
          ((∏ k ∈ Finset.range (j + 1 + 1), max 0 (U k ω)) ^ θ⁻¹) • Z (j + 1) ω =
            (U 0 ω ^ θ⁻¹) • (((∏ k ∈ Finset.range (j + 1),
              max 0 (U (k + 1) ω)) ^ θ⁻¹) • Z (j + 1) ω) := fun j ↦ by
        rw [Finset.prod_range_succ' (fun k ↦ max 0 (U k ω)) (j + 1), mul_comm,
          Real.mul_rpow (le_max_left _ _) (Finset.prod_nonneg fun _ _ ↦ le_max_left _ _),
          max_eq_right hU0_pos.le, smul_smul]
      have hsumm_shift : Summable fun j : ℕ ↦
          ((∏ k ∈ Finset.range (j + 1), max 0 (U (k + 1) ω)) ^ θ⁻¹) • Z (j + 1) ω := by
        have h1 : Summable fun j : ℕ ↦
            ((∏ k ∈ Finset.range (j + 1 + 1), max 0 (U k ω)) ^ θ⁻¹) • Z (j + 1) ω :=
          (summable_nat_add_iff 1).mpr hsumm
        refine (h1.const_smul (U 0 ω ^ θ⁻¹)⁻¹).congr fun j ↦ ?_
        rw [hfac j, smul_smul, inv_mul_cancel₀ (Real.rpow_pos_of_pos hU0_pos _).ne', one_smul]
      have hsum0 : ((∏ k ∈ Finset.range (0 + 1), max 0 (U k ω)) ^ θ⁻¹) • Z 0 ω =
          (U 0 ω ^ θ⁻¹) • Z 0 ω := by simp [max_eq_right hU0_pos.le]
      rw [mvpSeries_def, hsumm.tsum_eq_zero_add, hsum0, tsum_congr hfac,
        (hsumm_shift.hasSum.const_smul (U 0 ω ^ θ⁻¹)).tsum_eq, ← smul_add, add_comm]
      rfl
    have hjoint : P.map (fun ω ↦ (U 0 ω, (S' ω, Z 0 ω))) = U01.prod (μ.prod ν₁) := by
      have hm_u : Measurable fun u : ℕ → ℝ ↦ (u 0, fun k ↦ u (k + 1)) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
      have hm_z : Measurable fun z : ℕ → Vec d ↦ (z 0, fun k ↦ z (k + 1)) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
      have hmp_seq : MeasurePreserving (fun ω ↦ (fun i ↦ U i ω, fun i ↦ Z i ω)) P
          (P_U.prod P_Z) :=
        ⟨(measurable_pi_iff.mpr hU_meas).prodMk (measurable_pi_iff.mpr hZ_meas),
          map_prod_seq_eq_infinitePi_prod hU_meas hU_indep hU_law hZ_meas hZ_indep hZ_law
            hUZ_indep⟩
      have hmp_u : MeasurePreserving (fun u : ℕ → ℝ ↦ (u 0, fun k ↦ u (k + 1))) P_U
          (U01.prod P_U) := ⟨hm_u, map_pair_head_tail_infinitePi _⟩
      have hmp_z : MeasurePreserving (fun z : ℕ → Vec d ↦ (z 0, fun k ↦ z (k + 1))) P_Z
          (ν₁.prod P_Z) := ⟨hm_z, map_pair_head_tail_infinitePi _⟩
      have hmp_perm := ((MeasurePreserving.id U01).prod
        (measurePreserving_mid_to_right P_U ν₁ P_Z)).comp
        (measurePreserving_prodAssoc U01 P_U (ν₁.prod P_Z))
      have hmp_canon : MeasurePreserving mvpCanon (P_U.prod P_Z) μ :=
        ⟨hm_canon, by rw [← hmap_canon, hlaw.map_eq]⟩
      have hmp_eval :=
        (MeasurePreserving.id U01).prod (hmp_canon.prod (MeasurePreserving.id ν₁))
      exact ((hmp_eval.comp hmp_perm).comp ((hmp_u.prod hmp_z).comp hmp_seq)).map_eq
    conv_lhs => rw [← hlaw.map_eq, Measure.map_congr hae_shift]
    rw [perpetuityStepMeasure_def, ← hjoint,
      Measure.map_map (by fun_prop) ((hU_meas 0).prodMk (hm_S'.prodMk (hZ_meas 0)))]
    rfl

/-- Characterization of multivariate Vervaat perpetuities as $L^*_1$ laws
(`GrabchakZhangArXiv.tex` lines 249–250). -/
theorem isMultivariateVervaatPerpetuity_iff_eq_alphaStarLaw {d : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hfin : (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞)
    (μ : Measure (Vec d)) :
    IsMultivariateVervaatPerpetuity θ ν₁ μ ↔
      μ = alphaStarLaw 1 (ENNReal.ofReal θ • ν₁.restrict {x : Vec d | 0 < ‖x‖})
        (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one
          (isFiniteBDLM_smul_restrict_pos_of_lintegral θ
            (by simpa only [Real.rpow_one] using hfin)))
        0 := by
  let Ω := (ℕ → ℝ) × (ℕ → Vec d)
  let U01 := TauCeti.Probability.uniformMeasure 0 1
  let P_U : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ U01
  let P_Z : Measure (ℕ → Vec d) := Measure.infinitePi fun _ : ℕ ↦ ν₁
  let P : Measure Ω := P_U.prod P_Z
  have _ : IsProbabilityMeasure P := inferInstance
  let U : ℕ → Ω → ℝ := fun k p ↦ p.1 k
  let Z : ℕ → Ω → Vec d := fun k p ↦ p.2 k
  have hU_meas : ∀ k, Measurable (U k) := fun k ↦ (measurable_pi_apply k).comp measurable_fst
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ (measurable_pi_apply k).comp measurable_snd
  have hU_indep : iIndepFun U P := iIndepFun_comp_measurePreserving measurePreserving_fst
    measurable_pi_apply (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hZ_indep : iIndepFun Z P := iIndepFun_comp_measurePreserving measurePreserving_snd
    measurable_pi_apply (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hU_law : ∀ k, HasLaw (U k) U01 P := fun k ↦ by
    simpa only [U, Function.eval] using
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ U01) k).hasLaw.fun_comp
        measurePreserving_fst.hasLaw)
  have hZ_law : ∀ i, HasLaw (Z i) ν₁ P := fun i ↦ by
    simpa only [Z, Function.eval] using
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν₁) i).hasLaw.fun_comp
        measurePreserving_snd.hasLaw)
  have hUZ_indep : IndepFun (fun p i ↦ U i p) (fun p i ↦ Z i p) P :=
    indepFun_prod (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k)
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k)
  have hlaw := hasLaw_mvpSeries hθ hfin hU_meas hU_indep hU_law hZ_meas hZ_indep hZ_law hUZ_indep
  rw [isMultivariateVervaatPerpetuity_iff_hasLaw_mvpSeries hθ hfin hU_meas hU_indep hU_law
    hZ_meas hZ_indep hZ_law hUZ_indep μ]
  exact ⟨fun h ↦ h.map_eq.symm.trans hlaw.map_eq, fun h ↦ by rw [h]; exact hlaw⟩

/-- Existence and uniqueness of the multivariate Vervaat perpetuity distribution for any
$\theta > 0$ and admissible $\nu_1$. -/
theorem existsUnique_multivariateVervaatPerpetuity {d : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hfin : (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞) :
    ∃! μ : Measure (Vec d), IsMultivariateVervaatPerpetuity θ ν₁ μ := by
  refine ⟨alphaStarLaw 1 (ENNReal.ofReal θ • ν₁.restrict {x : Vec d | 0 < ‖x‖})
      (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one
        (isFiniteBDLM_smul_restrict_pos_of_lintegral θ (by simpa only [Real.rpow_one] using hfin)))
      0, ?_, fun μ hμ ↦ ?_⟩
  · exact (isMultivariateVervaatPerpetuity_iff_eq_alphaStarLaw hθ hfin _).mpr rfl
  · exact (isMultivariateVervaatPerpetuity_iff_eq_alphaStarLaw hθ hfin μ).mp hμ

/-! ### 2. Theorem 4: Characterization of MVP Laws as $L^*_1(\nu, 0)$ -/

/-- Class predicate for multivariate Vervaat perpetuity distributions ($\mathrm{MVP}$):
$\mu$ is $\mathrm{MVP}$ iff $\mu$ satisfies `IsMultivariateVervaatPerpetuity θ ν₁ μ` for some
$\theta > 0$ and admissible probability measure $\nu_1$. -/
def IsMVPLaw {d : ℕ} (μ : Measure (Vec d)) : Prop :=
  ∃ (θ : ℝ) (ν₁ : Measure (Vec d)), IsMultivariateVervaatPerpetuity θ ν₁ μ

/-- Definitional characterization of `IsMVPLaw`. -/
@[simp, grind =]
theorem isMVPLaw_iff {d : ℕ} {μ : Measure (Vec d)} :
    IsMVPLaw μ ↔ ∃ (θ : ℝ) (ν₁ : Measure (Vec d)), IsMultivariateVervaatPerpetuity θ ν₁ μ :=
  Iff.rfl

/-- **Theorem 4** (`GrabchakZhangArXiv.tex` lines 252–254):
a distribution $\mu$ on $\mathbb{R}^d$ is a multivariate Vervaat perpetuity ($\mathrm{MVP}$)
if and only if $\mu = L^*_1(\nu, 0)$ for some finite BDLM $\nu$. -/
theorem thrm_mvp_iff_alphaStarLaw {d : ℕ} {μ : Measure (Vec d)} :
    IsMVPLaw μ ↔
      ∃ (ν : Measure (Vec d)) (_ : IsFiniteBDLM 1 ν)
        (hM : HasFiniteVarLevyMeasure (bdlmMeasure 1 ν)), μ = alphaStarLaw 1 ν hM 0 := by
  constructor
  · rintro ⟨θ, ν₁, hmvp⟩
    obtain ⟨hθ, hν₁, hfin, _, _⟩ := isMultivariateVervaatPerpetuity_iff.mp hmvp
    let ν := ENNReal.ofReal θ • ν₁.restrict {x : Vec d | 0 < ‖x‖}
    have hν : IsFiniteBDLM 1 ν :=
      isFiniteBDLM_smul_restrict_pos_of_lintegral θ (by simpa only [Real.rpow_one] using hfin)
    exact ⟨ν, hν, hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one hν,
      (isMultivariateVervaatPerpetuity_iff_eq_alphaStarLaw hθ hfin μ).mp hmvp⟩
  · rintro ⟨ν, hν, hM, rfl⟩
    by_cases hν_zero : ν = 0
    · subst hν_zero
      let ν₁ : Measure (Vec d) := Measure.dirac 0
      have hfin : (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞ := by
        rw [restrict_dirac' (measurableSet_lt measurable_const measurable_norm)]
        have hnot : ¬ ((2 : ℝ) < 0) := by norm_num
        simp [hnot]
      have hrest : ENNReal.ofReal 1 • ν₁.restrict {x : Vec d | 0 < ‖x‖} = 0 := by
        rw [restrict_dirac' (measurableSet_lt measurable_const measurable_norm)]
        simp
      refine ⟨1, ν₁,
        (isMultivariateVervaatPerpetuity_iff_eq_alphaStarLaw zero_lt_one hfin _).mpr ?_⟩
      simp_rw [alphaStarLaw_def, hrest]
    · have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
      let θ : ℝ := ν.real Set.univ
      have hθ : 0 < θ := by
        dsimp [θ]
        rw [Measure.real_def]
        exact ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hν_zero)
          (measure_ne_top ν Set.univ)
      let ν₁ : Measure (Vec d) := (ENNReal.ofReal θ)⁻¹ • ν
      have _ : IsProbabilityMeasure ν₁ := ⟨by
        dsimp [ν₁, θ]
        rw [smul_apply, smul_eq_mul, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν _),
          ENNReal.inv_mul_cancel (Measure.measure_univ_eq_zero.not.mpr hν_zero)
            (measure_ne_top ν Set.univ)]⟩
      have h0 : ν {0} = 0 := (isBDLM_iff.mp (isFiniteBDLM_iff.mp hν).2).1
      have hrest_ν : ν.restrict {x : Vec d | 0 < ‖x‖} = ν :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
          have hcomp : {x : Vec d | x ∉ {x : Vec d | 0 < ‖x‖}} = {0} := by
            ext x; simp [norm_pos_iff]
          rw [hcomp, h0]))
      have hν_eq : ENNReal.ofReal θ • ν₁.restrict {x : Vec d | 0 < ‖x‖} = ν := by
        dsimp [ν₁]
        rw [Measure.restrict_smul, smul_smul,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top,
          one_smul, hrest_ν]
      have hν₁_bdlm : IsFiniteBDLM 1 (ENNReal.ofReal θ • ν₁.restrict {x : Vec d | 0 < ‖x‖}) := by
        rw [hν_eq]; exact hν
      have hfin : (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞ := by
        simpa only [Real.rpow_one] using
          lintegral_log_rpow_lt_top_of_isFiniteBDLM_smul_restrict_pos hθ hν₁_bdlm
      refine ⟨θ, ν₁, (isMultivariateVervaatPerpetuity_iff_eq_alphaStarLaw hθ hfin _).mpr ?_⟩
      simp_rw [alphaStarLaw_def, hν_eq]

/-! ### 3. Theorem 5: Characterization of Multivariate Dickman Distributions (`thrm: char MD`) -/

/-- Spectral characterization of multivariate Dickman distributions for a given nonzero finite
spectral measure `σ` on `unitSphere d`. -/
theorem thrm_char_md_of_spectral {d : ℕ} {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ : σ (unitSphere d)ᶜ = 0) (hσ_ne : σ ≠ 0) (μ : Measure (Vec d)) :
    IsMultivariateDickman σ μ ↔
      μ = alphaStarLaw 1 σ
        (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one
          (isFiniteBDLM_one_of_unitSphere hσ)) 0 := by
  let θ : ℝ := σ.real Set.univ
  have hθ : 0 < θ := by
    dsimp [θ]
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hσ_ne)
      (measure_ne_top σ Set.univ)
  let σ₁ : Measure (Vec d) := (ENNReal.ofReal θ)⁻¹ • σ
  have _ : IsProbabilityMeasure σ₁ := ⟨by
    dsimp [σ₁, θ]
    rw [smul_apply, smul_eq_mul, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top σ _),
      ENNReal.inv_mul_cancel (Measure.measure_univ_eq_zero.not.mpr hσ_ne)
        (measure_ne_top σ Set.univ)]⟩
  have hsub2 : {x : Vec d | 2 < ‖x‖} ⊆ (unitSphere d)ᶜ := by
    intro x hx hs; change 2 < ‖x‖ at hx; rw [mem_unitSphere_iff] at hs; linarith
  have hnull2 : σ {x : Vec d | 2 < ‖x‖} = 0 :=
    le_antisymm ((measure_mono hsub2).trans_eq hσ) bot_le
  have hfin : (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂σ₁) < ∞ := by
    have hnull1 : σ₁ {x : Vec d | 2 < ‖x‖} = 0 := by
      dsimp [σ₁]; rw [smul_apply, hnull2, smul_zero]
    rw [Measure.restrict_eq_zero.mpr hnull1, lintegral_zero_measure]
    exact ENNReal.zero_lt_top
  have h0 : σ {0} = 0 := (isBDLM_iff.mp (isFiniteBDLM_iff.mp
    (isFiniteBDLM_one_of_unitSphere hσ)).2).1
  have hrest_σ : σ.restrict {x : Vec d | 0 < ‖x‖} = σ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
      have hcomp : {x : Vec d | x ∉ {x : Vec d | 0 < ‖x‖}} = {0} := by
        ext x; simp [norm_pos_iff]
      rw [hcomp, h0]))
  have hσ_eq : ENNReal.ofReal θ • σ₁.restrict {x : Vec d | 0 < ‖x‖} = σ := by
    dsimp [σ₁]
    rw [Measure.restrict_smul, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top,
      one_smul, hrest_σ]
  have hmvp_iff : IsMultivariateDickman σ μ ↔ IsMultivariateVervaatPerpetuity θ σ₁ μ := by
    rw [isMultivariateDickman_iff, isMultivariateVervaatPerpetuity_iff]
    constructor
    · rintro ⟨_, _, _, hμ, hstep⟩; exact ⟨hθ, ‹_›, hfin, hμ, hstep⟩
    · rintro ⟨_, _, _, hμ, hstep⟩; exact ⟨‹_›, hσ, hσ_ne, hμ, hstep⟩
  rw [hmvp_iff, isMultivariateVervaatPerpetuity_iff_eq_alphaStarLaw hθ hfin μ]
  simp_rw [alphaStarLaw_def, hσ_eq]

/-- Existence and uniqueness of the multivariate Dickman distribution `MD(σ)` for any nonzero
finite spectral measure `σ` on `unitSphere d`. -/
theorem existsUnique_multivariateDickman {d : ℕ} {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ : σ (unitSphere d)ᶜ = 0) (hσ_ne : σ ≠ 0) :
    ∃! μ : Measure (Vec d), IsMultivariateDickman σ μ := by
  refine ⟨alphaStarLaw 1 σ
      (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one (isFiniteBDLM_one_of_unitSphere hσ)) 0,
    (thrm_char_md_of_spectral hσ hσ_ne _).mpr rfl, fun μ hμ ↦
      (thrm_char_md_of_spectral hσ hσ_ne μ).mp hμ⟩

/-- **Theorem 5** (`GrabchakZhangArXiv.tex` lines 258–260, `\label{thrm: char MD}`):
a distribution $\mu$ on $\mathbb{R}^d$ is multivariate Dickman ($\mathrm{MD}$) if and only if
$\mu = L^*_1(\nu, 0)$ for some nonzero finite BDLM $\nu$ supported on $\mathbb{S}^{d-1}$. -/
theorem thrm_char_md {d : ℕ} {μ : Measure (Vec d)} :
    (∃ σ : Measure (Vec d), IsMultivariateDickman σ μ) ↔
      ∃ (ν : Measure (Vec d)) (_ : IsFiniteBDLM 1 ν)
        (hM : HasFiniteVarLevyMeasure (bdlmMeasure 1 ν)),
        ν ≠ 0 ∧ ν (unitSphere d)ᶜ = 0 ∧ μ = alphaStarLaw 1 ν hM 0 := by
  constructor
  · rintro ⟨σ, hmd⟩
    obtain ⟨hσ_fin, hσ, hσ_ne, _, _⟩ := isMultivariateDickman_iff.mp hmd
    exact ⟨σ, isFiniteBDLM_one_of_unitSphere hσ,
      hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one (isFiniteBDLM_one_of_unitSphere hσ),
      hσ_ne, hσ, (thrm_char_md_of_spectral hσ hσ_ne μ).mp hmd⟩
  · rintro ⟨ν, hν, hM, hν_ne, hsupp, rfl⟩
    have _ : IsFiniteMeasure ν := (isFiniteBDLM_iff.mp hν).1
    exact ⟨ν, (thrm_char_md_of_spectral hsupp hν_ne _).mpr rfl⟩

/-! ### 4. Generalized Dickman `GD(θ)` and 1D Remarks (`GrabchakZhangArXiv.tex` lines 215–230) -/

private lemma dirac_realEquivEuc1_compl_unitSphere (c : ℝ) (hc : |c| = 1) :
    (Measure.dirac (realEquivEuc1 c)) (unitSphere 1)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_unitSphere 1).compl]
  have hmem : realEquivEuc1 c ∈ unitSphere 1 := by
    rw [mem_unitSphere_iff, realEquivEuc1.norm_map, Real.norm_eq_abs, hc]
  simp [hmem]

private lemma isFiniteMeasure_smul_dirac (θ c : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 c)) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

private lemma smul_dirac_compl_unitSphere (θ : ℝ) {c : ℝ} (hc : |c| = 1) :
    (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 c)) (unitSphere 1)ᶜ = 0 := by
  rw [smul_apply, dirac_realEquivEuc1_compl_unitSphere c hc, smul_zero]

private lemma smul_dirac_ne_zero {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 c) ≠ 0 := fun h0 ↦ by
  have hu := congrArg (fun m : Measure (Vec 1) ↦ m Set.univ) h0
  rw [smul_apply, smul_eq_mul, measure_univ, mul_one, FunLike.coe_zero, Pi.zero_apply] at hu
  exact (ENNReal.ofReal_pos.mpr hθ).ne' hu

/-- Bridge between univariate generalized Dickman $\mathrm{GD}(\theta)$ and 1D multivariate
Dickman $\mathrm{MD}(\theta \delta_1)$ via `realEquivEuc1`
(`GrabchakZhangArXiv.tex` line 229). -/
theorem isGeneralizedDickman_iff_map_realEquivEuc1 {θ : ℝ} {μ : Measure ℝ} :
    IsGeneralizedDickman θ μ ↔
      0 < θ ∧ IsMultivariateDickman (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1))
        (μ.map realEquivEuc1) := by
  have hσ_fin : IsFiniteMeasure (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1)) :=
    isFiniteMeasure_smul_dirac θ 1
  have hσ_supp : (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1)) (unitSphere 1)ᶜ = 0 :=
    smul_dirac_compl_unitSphere θ abs_one
  have hσ_real : 0 < θ →
      (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1)).real Set.univ = θ := fun hθ ↦ by
    rw [Measure.real_def, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.toReal_ofReal hθ.le]
  have hσ_norm : 0 < θ →
      (ENNReal.ofReal θ)⁻¹ • (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1)) =
        Measure.dirac (realEquivEuc1 1) := fun hθ ↦ by
    rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hstep_eq : ∀ [IsProbabilityMeasure μ],
      perpetuityStepMeasure θ (Measure.dirac (realEquivEuc1 1)) (μ.map realEquivEuc1) =
        (((TauCeti.Probability.uniformMeasure 0 1).prod μ).map
          (fun p : ℝ × ℝ ↦ p.1 ^ θ⁻¹ * (p.2 + 1))).map realEquivEuc1 := by
    intro _
    let U01 := TauCeti.Probability.uniformMeasure 0 1
    let e : ℝ × ℝ → ℝ × Vec 1 × Vec 1 := fun p ↦ (p.1, (realEquivEuc1 p.2, realEquivEuc1 1))
    have hm_e : Measurable e :=
      measurable_fst.prodMk
        ((realEquivEuc1.continuous.measurable.comp measurable_snd).prodMk measurable_const)
    have he_map : (U01.prod μ).map e =
        U01.prod ((μ.map realEquivEuc1).prod (Measure.dirac (realEquivEuc1 1))) := by
      have hm_pair : Measurable (fun x : ℝ ↦ (realEquivEuc1 x, realEquivEuc1 1)) :=
        realEquivEuc1.continuous.measurable.prodMk measurable_const
      have hdir : (μ.map realEquivEuc1).prod (Measure.dirac (realEquivEuc1 1)) =
          μ.map (fun x : ℝ ↦ (realEquivEuc1 x, realEquivEuc1 1)) := by
        have hm1 : Measurable (fun x : Vec 1 ↦ (x, realEquivEuc1 1)) :=
          measurable_id.prodMk measurable_const
        rw [Measure.prod_dirac, Measure.map_map hm1 realEquivEuc1.continuous.measurable]
        rfl
      have hprod : e = Prod.map id (fun x : ℝ ↦ (realEquivEuc1 x, realEquivEuc1 1)) := rfl
      rw [hdir, hprod, ← Measure.map_prod_map U01 μ measurable_id hm_pair, Measure.map_id]
    rw [perpetuityStepMeasure_def, ← he_map, Measure.map_map (by fun_prop) hm_e,
      Measure.map_map realEquivEuc1.continuous.measurable (by fun_prop)]
    congr 1
  rw [isGeneralizedDickman_iff, isMultivariateDickman_iff]
  constructor
  · rintro ⟨hθ, hμ, heq⟩
    refine ⟨hθ, hσ_fin, hσ_supp, smul_dirac_ne_zero hθ 1,
      (Measure.isProbabilityMeasure_map_iff realEquivEuc1.continuous.measurable.aemeasurable).mpr
        hμ, ?_⟩
    rw [hσ_real hθ, hσ_norm hθ, hstep_eq]
    conv_lhs => rw [heq]
  · rintro ⟨hθ, _, _, _, hmap_prob, hstep⟩
    have hμ_prob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff realEquivEuc1.continuous.measurable.aemeasurable).mp
        hmap_prob
    refine ⟨hθ, hμ_prob, ?_⟩
    rw [hσ_real hθ, hσ_norm hθ, hstep_eq] at hstep
    have hinj := congrArg (Measure.map realEquivEuc1.symm) hstep
    rw [Measure.map_map realEquivEuc1.symm.continuous.measurable
        realEquivEuc1.continuous.measurable,
      Measure.map_map realEquivEuc1.symm.continuous.measurable
        realEquivEuc1.continuous.measurable,
      realEquivEuc1.symm_comp_self, Measure.map_id, Measure.map_id] at hinj
    exact hinj

/-- $L^*_1$ characterization of the generalized Dickman distribution $\mathrm{GD}(\theta)$
for $\theta > 0$. -/
theorem isGeneralizedDickman_iff_eq_alphaStarLaw {θ : ℝ} (hθ : 0 < θ) {μ : Measure ℝ} :
    IsGeneralizedDickman θ μ ↔
      μ = (alphaStarLaw 1 (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1))
        (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one
          (@isFiniteBDLM_one_of_unitSphere 1 (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1))
            (Measure.smul_finite _ ENNReal.ofReal_ne_top) (by
              rw [smul_apply, Measure.dirac_apply' _ (measurableSet_unitSphere 1).compl]
              have hm : realEquivEuc1 (1 : ℝ) ∈ unitSphere 1 := by
                rw [mem_unitSphere_iff, realEquivEuc1.norm_map]; norm_num
              simp [hm]))) 0).map
          realEquivEuc1.symm := by
  have _ := isFiniteMeasure_smul_dirac θ 1
  rw [isGeneralizedDickman_iff_map_realEquivEuc1, and_iff_right hθ,
    thrm_char_md_of_spectral (smul_dirac_compl_unitSphere θ abs_one) (smul_dirac_ne_zero hθ 1)]
  constructor
  · intro h
    have hinj := congrArg (Measure.map realEquivEuc1.symm) h
    rw [Measure.map_map realEquivEuc1.symm.continuous.measurable
      realEquivEuc1.continuous.measurable, realEquivEuc1.symm_comp_self, Measure.map_id] at hinj
    exact hinj
  · intro h
    have hm := congrArg (Measure.map realEquivEuc1) h
    rw [Measure.map_map realEquivEuc1.continuous.measurable
      realEquivEuc1.symm.continuous.measurable, realEquivEuc1.self_comp_symm, Measure.map_id] at hm
    exact hm

private lemma map_realEquivEuc1_eq_alphaStarLaw_of_gd {θ : ℝ} {μ : Measure ℝ}
    (hμ : IsGeneralizedDickman θ μ) :
    0 < θ ∧ IsProbabilityMeasure μ ∧
      μ.map realEquivEuc1 = alphaStarLaw 1 (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1))
        (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one
          (@isFiniteBDLM_one_of_unitSphere 1 (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1))
            (isFiniteMeasure_smul_dirac θ 1) (smul_dirac_compl_unitSphere θ abs_one))) 0 := by
  obtain ⟨hθ, hprob, _⟩ := isGeneralizedDickman_iff.mp hμ
  have _ := isFiniteMeasure_smul_dirac θ 1
  have hmd := (isGeneralizedDickman_iff_map_realEquivEuc1.mp hμ).2
  exact ⟨hθ, hprob,
    (thrm_char_md_of_spectral (smul_dirac_compl_unitSphere θ abs_one)
      (smul_dirac_ne_zero hθ 1) _).mp hmd⟩

/-- Existence and uniqueness of the generalized Dickman distribution $\mathrm{GD}(\theta)$
for every $\theta > 0$. -/
theorem existsUnique_generalizedDickman {θ : ℝ} (hθ : 0 < θ) :
    ∃! μ : Measure ℝ, IsGeneralizedDickman θ μ := by
  refine ⟨_, (isGeneralizedDickman_iff_eq_alphaStarLaw hθ).mpr rfl,
    fun μ hμ ↦ (isGeneralizedDickman_iff_eq_alphaStarLaw hθ).mp hμ⟩

/-- Characteristic function of $\mathrm{GD}(\theta)$:
$\widehat{\mu}(t) = \exp\!\left(\theta \int_0^1 \frac{e^{itr} - 1}{r}\,\mathrm{d}r\right)$. -/
theorem charFun_generalizedDickman {θ : ℝ} {μ : Measure ℝ} (hμ : IsGeneralizedDickman θ μ)
    (t : ℝ) :
    charFun μ t = Complex.exp ((θ : ℂ) *
      ∫ r in Ioo (0 : ℝ) 1,
        (Complex.exp (((r * t : ℝ) : ℂ) * Complex.I) - 1) / (r : ℂ) ∂volume) := by
  obtain ⟨hθ, _, hmap⟩ := map_realEquivEuc1_eq_alphaStarLaw_of_gd hμ
  let σ : Measure (Vec 1) := ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1)
  have _ := isFiniteMeasure_smul_dirac θ 1
  have hσ_supp : σ (unitSphere 1)ᶜ = 0 := smul_dirac_compl_unitSphere θ abs_one
  have hchar_eq : charFun μ t = charFun (μ.map realEquivEuc1) (realEquivEuc1 t) := by
    rw [charFun_apply_real, charFun_apply,
      integral_map realEquivEuc1.continuous.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [realEquivEuc1_inner, mul_comm x t, Complex.ofReal_mul, mul_comm (t : ℂ) (x : ℂ)]
  rw [hchar_eq, hmap, charFun_alphaStarLaw zero_lt_one (isFiniteBDLM_one_of_unitSphere hσ_supp)
    (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one (isFiniteBDLM_one_of_unitSphere hσ_supp)) 0
    (realEquivEuc1 t)]
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, zero_add, sub_self, Real.rpow_zero,
    one_mul]
  have hdirac :
      ∫ y : Vec 1, ∫ r in Ioo (0 : ℝ) 1,
          (Complex.exp (((r * ⟪realEquivEuc1 t, y⟫ : ℝ) : ℂ) * Complex.I) - 1) *
            ((r⁻¹ : ℝ) : ℂ) ∂volume ∂σ =
        (θ : ℂ) * ∫ r in Ioo (0 : ℝ) 1,
          (Complex.exp (((r * t : ℝ) : ℂ) * Complex.I) - 1) / (r : ℂ) ∂volume := by
    dsimp [σ]
    rw [integral_smul_measure, integral_dirac _ (realEquivEuc1 1), ENNReal.toReal_ofReal hθ.le,
      Complex.real_smul, realEquivEuc1_inner, mul_one]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [Complex.ofReal_inv, div_eq_mul_inv]
  rw [hdirac]

/-- Mean of the generalized Dickman distribution $\mathrm{GD}(\theta)$:
$\mathbb{E}[X] = \theta$. -/
theorem integral_id_generalizedDickman {θ : ℝ} {μ : Measure ℝ} (hμ : IsGeneralizedDickman θ μ) :
    ∫ x, x ∂μ = θ := by
  obtain ⟨hθ, _, hmap⟩ := map_realEquivEuc1_eq_alphaStarLaw_of_gd hμ
  let σ : Measure (Vec 1) := ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1)
  have _ := isFiniteMeasure_smul_dirac θ 1
  have hσ_supp : σ (unitSphere 1)ᶜ = 0 := smul_dirac_compl_unitSphere θ abs_one
  have hσ_bdlm : IsFiniteBDLM 1 σ := isFiniteBDLM_one_of_unitSphere hσ_supp
  have hM : HasFiniteVarLevyMeasure (bdlmMeasure 1 σ) :=
    hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one hσ_bdlm
  have hσ1 : Integrable id σ := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_vec := integral_id_alphaStarLaw zero_lt_one hσ_bdlm hM 0 hσ1
  rw [← hmap] at hint_vec
  have heval := congrArg (fun v : Vec 1 ↦ v 0) hint_vec
  have hint_map : ∫ x, x ∂μ = (∫ y : Vec 1, y ∂(μ.map realEquivEuc1)) 0 := by
    have hint_id : Integrable (fun y : Vec 1 ↦ y) (μ.map realEquivEuc1) := by
      rw [hmap]
      exact integrable_id_alphaStarLaw zero_lt_one hσ_bdlm hM 0 hσ1
    have hL :=
      (realEquivEuc1.symm.toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm
        hint_id
    rw [← realEquivEuc1_symm_apply]
    change _ = (realEquivEuc1.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (∫ y : Vec 1, y ∂(μ.map realEquivEuc1))
    rw [← hL]
    change _ = ∫ y : Vec 1, realEquivEuc1.symm y ∂(μ.map realEquivEuc1)
    rw [integral_map realEquivEuc1.continuous.measurable.aemeasurable
      realEquivEuc1.symm.continuous.aestronglyMeasurable]
    simp
  rw [hint_map, heval]
  dsimp [σ]
  rw [zero_add, Real.Gamma_one, one_mul, integral_smul_measure,
    integral_dirac (fun y : Vec 1 ↦ y) (realEquivEuc1 1), ENNReal.toReal_ofReal hθ.le]
  simp

/-- Variance of the generalized Dickman distribution $\mathrm{GD}(\theta)$:
$\mathrm{Var}(X) = \theta / 2$. -/
theorem variance_id_generalizedDickman {θ : ℝ} {μ : Measure ℝ} (hμ : IsGeneralizedDickman θ μ) :
    variance id μ = θ / 2 := by
  obtain ⟨hθ, _, hmap⟩ := map_realEquivEuc1_eq_alphaStarLaw_of_gd hμ
  let σ : Measure (Vec 1) := ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1)
  have _ := isFiniteMeasure_smul_dirac θ 1
  have hσ_supp : σ (unitSphere 1)ᶜ = 0 := smul_dirac_compl_unitSphere θ abs_one
  have hσ_bdlm : IsFiniteBDLM 1 σ := isFiniteBDLM_one_of_unitSphere hσ_supp
  have hM : HasFiniteVarLevyMeasure (bdlmMeasure 1 σ) :=
    hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one hσ_bdlm
  have hσ2 : MemLp id 2 σ := by
    dsimp [σ]
    rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hcov := cov_coord_alphaStarLaw zero_lt_one hσ_bdlm hM 0 hσ2 0 0
  rw [← hmap] at hcov
  have hcov_id : cov[fun y : Vec 1 ↦ y 0, fun y : Vec 1 ↦ y 0; μ.map realEquivEuc1] =
      variance id μ := by
    change cov[realEquivEuc1.symm, realEquivEuc1.symm; μ.map realEquivEuc1] = variance id μ
    rw [covariance_self realEquivEuc1.symm.continuous.measurable.aemeasurable,
      variance_map realEquivEuc1.symm.continuous.measurable.aemeasurable
        realEquivEuc1.continuous.measurable.aemeasurable]
    rfl
  rw [hcov_id] at hcov
  rw [hcov]
  dsimp [σ]
  rw [Real.Gamma_one, Real.rpow_one, integral_smul_measure,
    integral_dirac (fun y : Vec 1 ↦ y 0 * y 0) (realEquivEuc1 1), ENNReal.toReal_ofReal hθ.le]
  simp [div_eq_mul_inv, mul_comm]

/-- A generalized Dickman random variable is almost surely nonnegative
(`GrabchakZhangArXiv.tex` line 215). -/
theorem ae_nonneg_generalizedDickman {θ : ℝ} {μ : Measure ℝ} (hμ : IsGeneralizedDickman θ μ) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hθ : 0 < θ := (isGeneralizedDickman_iff.mp hμ).1
  let ν₁ : Measure (Vec 1) := Measure.dirac (realEquivEuc1 1)
  have hfin : (∫⁻ x in {x : Vec 1 | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞ := by
    rw [restrict_dirac' (measurableSet_lt measurable_const measurable_norm)]
    norm_num [realEquivEuc1.norm_map]
  let Ω := (ℕ → ℝ) × (ℕ → Vec 1)
  let U01 := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure Ω :=
    (Measure.infinitePi fun _ : ℕ ↦ U01).prod (Measure.infinitePi fun _ : ℕ ↦ ν₁)
  have _ : IsProbabilityMeasure P := inferInstance
  let U : ℕ → Ω → ℝ := fun k p ↦ p.1 k
  let Z : ℕ → Ω → Vec 1 := fun k p ↦ p.2 k
  have hU_meas : ∀ k, Measurable (U k) := fun k ↦ (measurable_pi_apply k).comp measurable_fst
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ (measurable_pi_apply k).comp measurable_snd
  have hU_indep : iIndepFun U P := iIndepFun_comp_measurePreserving measurePreserving_fst
    measurable_pi_apply (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hZ_indep : iIndepFun Z P := iIndepFun_comp_measurePreserving measurePreserving_snd
    measurable_pi_apply (TauCeti.Probability.iIndepFun_eval_infinitePi _)
  have hU_law : ∀ k, HasLaw (U k) U01 P := fun k ↦ by
    simpa only [U, Function.eval] using
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ U01) k).hasLaw.fun_comp
        measurePreserving_fst.hasLaw)
  have hZ_law : ∀ i, HasLaw (Z i) ν₁ P := fun i ↦ by
    simpa only [Z, Function.eval] using
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν₁) i).hasLaw.fun_comp
        measurePreserving_snd.hasLaw)
  have hUZ_indep : IndepFun (fun p i ↦ U i p) (fun p i ↦ Z i p) P :=
    indepFun_prod (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k)
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k)
  have hlaw := hasLaw_mvpSeries hθ hfin hU_meas hU_indep hU_law hZ_meas hZ_indep hZ_law hUZ_indep
  have hrest : (Measure.dirac (realEquivEuc1 1)).restrict {x : Vec 1 | 0 < ‖x‖} =
      Measure.dirac (realEquivEuc1 1) := by
    rw [restrict_dirac' (measurableSet_lt measurable_const measurable_norm)]
    simp
  have hμ_eq : μ = P.map (realEquivEuc1.symm ∘ mvpSeries θ U Z) := by
    dsimp only [ν₁] at hlaw
    simp_rw [alphaStarLaw_def, hrest] at hlaw
    rw [(isGeneralizedDickman_iff_eq_alphaStarLaw hθ).mp hμ]
    simp_rw [alphaStarLaw_def]
    rw [← hlaw.map_eq, Measure.map_map realEquivEuc1.symm.continuous.measurable
      (measurable_mvpSeries θ hU_meas hZ_meas)]
  have hZ_eq : ∀ᵐ p ∂P, ∀ i : ℕ, Z i p = realEquivEuc1 1 := by
    rw [ae_all_iff]; intro i
    have hmem : ∀ᵐ x ∂ν₁, x = realEquivEuc1 1 := by simp [ν₁]
    exact (hZ_law i).ae_iff (measurableSet_eq_fun measurable_id measurable_const).mem |>.mpr hmem
  have hae_P : ∀ᵐ p ∂P, 0 ≤ realEquivEuc1.symm (mvpSeries θ U Z p) := by
    filter_upwards [ae_tendsto_mvpSeries hθ hfin hU_meas hU_indep hU_law hZ_law, hZ_eq]
      with p hlim hZ1
    have hlim0 : Tendsto (fun N : ℕ ↦ realEquivEuc1.symm (∑ i ∈ Finset.range N,
        ((∏ k ∈ Finset.range (i + 1), max 0 (U k p)) ^ θ⁻¹) • Z i p))
        atTop (𝓝 (realEquivEuc1.symm (mvpSeries θ U Z p))) :=
      (realEquivEuc1.symm.continuous.tendsto _).comp hlim
    refine ge_of_tendsto hlim0 (Eventually.of_forall fun N ↦ ?_)
    rw [map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [map_smul, hZ1 i, realEquivEuc1.symm_apply_apply, smul_eq_mul, mul_one]
    exact Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ le_max_left _ _) _
  rw [hμ_eq, ae_iff, show {a : ℝ | ¬ 0 ≤ a} = {a : ℝ | 0 ≤ id a}ᶜ from rfl,
    Measure.map_apply (realEquivEuc1.symm.continuous.measurable.comp
      (measurable_mvpSeries θ hU_meas hZ_meas))
      (measurableSet_le measurable_const measurable_id).compl]
  exact ae_iff.mp hae_P

/-- On $\mathbb{R}^1$, the unit sphere $\mathbb{S}^0$ consists of `realEquivEuc1 1` and
`realEquivEuc1 (-1)`. -/
theorem mem_unitSphere_one_iff (x : Vec 1) :
    x ∈ unitSphere 1 ↔ x = realEquivEuc1 1 ∨ x = realEquivEuc1 (-1) := by
  rw [mem_unitSphere_iff, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_eq zero_le_one]
  have hiff : ∀ c : ℝ, x 0 = c ↔ x = realEquivEuc1 c := fun c ↦
    ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ by rw [h, realEquivEuc1_apply]⟩
  rw [hiff 1, hiff (-1)]

/-- **1D Remark 1** (`GrabchakZhangArXiv.tex` lines 229–230):
for `0 < θ` and `σ = θ • δ_{realEquivEuc1 1}`, `MD(σ)` coincides with the pushforward of `GD(θ)`
under `realEquivEuc1`. -/
theorem isMultivariateDickman_one_dim_pos {θ : ℝ} (hθ : 0 < θ) (μ : Measure (Vec 1)) :
    IsMultivariateDickman (ENNReal.ofReal θ • Measure.dirac (realEquivEuc1 1)) μ ↔
      IsGeneralizedDickman θ (μ.map realEquivEuc1.symm) := by
  rw [isGeneralizedDickman_iff_map_realEquivEuc1, and_iff_right hθ,
    Measure.map_map realEquivEuc1.continuous.measurable realEquivEuc1.symm.continuous.measurable,
    realEquivEuc1.self_comp_symm, Measure.map_id]

private theorem alphaStarLaw_map_smul_of_ne_zero {d : ℕ} {α c : ℝ} (hc : c ≠ 0)
    {ν : Measure (Vec d)} (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d) :
    (alphaStarLaw α ν hM γ).map (c • ·) =
      alphaStarLaw α (ν.map (c • ·)) (hasFiniteVarLevyMeasure_bdlmMeasure_map_smul hc hM)
        (c • γ) := by
  have hsmul : Measurable (fun x : Vec d ↦ c • x) := measurable_const_smul c
  have _ : IsProbabilityMeasure ((alphaStarLaw α ν hM γ).map (c • ·)) :=
    (Measure.isProbabilityMeasure_map_iff hsmul.aemeasurable).mpr inferInstance
  conv_rhs => rw [alphaStarLaw_def]
  apply finVarInfDivDist_eq_of_charFun (hasFiniteVarLevyMeasure_bdlmMeasure_map_smul hc hM)
  intro z
  rw [charFun_map_smul, charFun_alphaStarLaw_eq_exp]
  congr 1
  simp only [finVarInfDivCgf_def, ← bdlmMeasure_map_smul]
  have hf_meas : AEStronglyMeasurable (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1)
      ((bdlmMeasure α ν).map (c • ·)) := by fun_prop
  rw [integral_map hsmul.aemeasurable hf_meas]
  simp only [real_inner_smul_left, real_inner_smul_right]

/-- **1D Remark 2** (`GrabchakZhangArXiv.tex` lines 229–230):
for `θ₁, θ₂ > 0`, `X₁ ~ GD(θ₁)`, `X₂ ~ GD(θ₂)` independent, the difference `X₁ - X₂`
(embedded into `Vec 1` via `realEquivEuc1`) has distribution
`MD(θ₁ δ_{realEquivEuc1 1} + θ₂ δ_{realEquivEuc1 (-1)})`. -/
theorem isMultivariateDickman_one_dim_diff {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {μ₁ μ₂ : Measure ℝ} (h₁ : IsGeneralizedDickman θ₁ μ₁) (h₂ : IsGeneralizedDickman θ₂ μ₂) :
    IsMultivariateDickman
      (ENNReal.ofReal θ₁ • Measure.dirac (realEquivEuc1 1) +
        ENNReal.ofReal θ₂ • Measure.dirac (realEquivEuc1 (-1)))
      ((μ₁.prod μ₂).map (fun p : ℝ × ℝ ↦ realEquivEuc1 (p.1 - p.2))) := by
  let σ₁ : Measure (Vec 1) := ENNReal.ofReal θ₁ • Measure.dirac (realEquivEuc1 1)
  let σ₂ : Measure (Vec 1) := ENNReal.ofReal θ₂ • Measure.dirac (realEquivEuc1 1)
  let σ₂' : Measure (Vec 1) := ENNReal.ofReal θ₂ • Measure.dirac (realEquivEuc1 (-1))
  let σ : Measure (Vec 1) := σ₁ + σ₂'
  have _ := isFiniteMeasure_smul_dirac θ₁ 1
  have _ := isFiniteMeasure_smul_dirac θ₂ 1
  have _ := isFiniteMeasure_smul_dirac θ₂ (-1)
  have _ : IsFiniteMeasure σ := inferInstance
  have hσ₁_supp : σ₁ (unitSphere 1)ᶜ = 0 := smul_dirac_compl_unitSphere θ₁ abs_one
  have hσ₂'_supp : σ₂' (unitSphere 1)ᶜ = 0 :=
    smul_dirac_compl_unitSphere θ₂ (by norm_num : |(-1 : ℝ)| = 1)
  have hσ_supp : σ (unitSphere 1)ᶜ = 0 := by
    dsimp [σ]; rw [add_apply, hσ₁_supp, hσ₂'_supp, zero_add]
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by
    have hu := congrArg (fun m : Measure (Vec 1) ↦ m Set.univ) h0
    rw [FunLike.coe_zero, Pi.zero_apply] at hu
    have hpos : 0 < σ Set.univ := by
      dsimp [σ, σ₁, σ₂']
      rw [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact add_pos_of_pos_of_nonneg (ENNReal.ofReal_pos.mpr hθ₁) bot_le
    exact hpos.ne' hu
  have hmap₁ := (map_realEquivEuc1_eq_alphaStarLaw_of_gd h₁).2.2
  have hσ₂_supp : σ₂ (unitSphere 1)ᶜ = 0 := smul_dirac_compl_unitSphere θ₂ abs_one
  have hmap₂ : μ₂.map realEquivEuc1 = alphaStarLaw 1 σ₂
      (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one
        (isFiniteBDLM_one_of_unitSphere hσ₂_supp)) 0 :=
    (thrm_char_md_of_spectral hσ₂_supp (smul_dirac_ne_zero hθ₂ 1) _).mp
      (isGeneralizedDickman_iff_map_realEquivEuc1.mp h₂).2
  have hneg_σ₂ : σ₂.map ((-1 : ℝ) • ·) = σ₂' := by
    dsimp [σ₂, σ₂']
    rw [Measure.map_smul _ (measurable_const_smul (-1)).aemeasurable,
      Measure.map_dirac (realEquivEuc1 1), ← map_smul]
    simp
  have hneg_map₂ : (μ₂.map realEquivEuc1).map ((-1 : ℝ) • ·) =
      alphaStarLaw 1 σ₂'
        (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one (isFiniteBDLM_one_of_unitSphere hσ₂'_supp))
        0 := by
    rw [hmap₂, alphaStarLaw_map_smul_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0)]
    simp_rw [alphaStarLaw_def, hneg_σ₂, smul_zero]
  have _ : IsProbabilityMeasure μ₁ := (isGeneralizedDickman_iff.mp h₁).2.1
  have _ : IsProbabilityMeasure μ₂ := (isGeneralizedDickman_iff.mp h₂).2.1
  have hconv_eq : (μ₁.prod μ₂).map (fun p : ℝ × ℝ ↦ realEquivEuc1 (p.1 - p.2)) =
      (μ₁.map realEquivEuc1) ∗ ((μ₂.map realEquivEuc1).map ((-1 : ℝ) • ·)) := by
    have hm1 : Measurable (fun x : ℝ ↦ realEquivEuc1 x) := realEquivEuc1.continuous.measurable
    have hm2 : Measurable (fun x : ℝ ↦ (-1 : ℝ) • realEquivEuc1 x) :=
      (measurable_const_smul (-1)).comp hm1
    have hcomp1 : (fun p : ℝ × ℝ ↦ realEquivEuc1 (p.1 - p.2)) =
        (fun q : Vec 1 × Vec 1 ↦ q.1 + q.2) ∘ Prod.map (fun x ↦ realEquivEuc1 x)
          (fun x ↦ (-1 : ℝ) • realEquivEuc1 x) := by
      ext p i; simp [sub_eq_add_neg]
    rw [hcomp1, ← Measure.map_map (by fun_prop) (hm1.prodMap hm2),
      ← Measure.map_prod_map μ₁ μ₂ hm1 hm2,
      Measure.map_map (measurable_const_smul (-1)) hm1]
    rfl
  rw [thrm_char_md_of_spectral hσ_supp hσ_ne, hconv_eq, hmap₁, hneg_map₂,
    alphaStarLaw_conv_alphaStarLaw]
  simp_rw [alphaStarLaw_def, add_zero]
  rfl

/-! ### 5. Non-vacuity witnesses -/

/-- Concrete non-vacuity witness for the classical Dickman distribution $\mathrm{GD}(1)$. -/
theorem exists_generalizedDickman_one : ∃ μ : Measure ℝ, IsGeneralizedDickman 1 μ :=
  (existsUnique_generalizedDickman zero_lt_one).exists

/-- Concrete non-vacuity witness for the multivariate Dickman distribution
$\mathrm{MD}(\delta_{e_1})$ on $\mathbb{R}^1$. -/
theorem exists_multivariateDickman_dirac :
    ∃ μ : Measure (Vec 1), IsMultivariateDickman (Measure.dirac (realEquivEuc1 1)) μ := by
  have hsupp : (Measure.dirac (realEquivEuc1 1)) (unitSphere 1)ᶜ = 0 :=
    dirac_realEquivEuc1_compl_unitSphere 1 abs_one
  exact (existsUnique_multivariateDickman hsupp (by simp)).exists

/-- Concrete non-vacuity witness for `IsMVPLaw`. -/
theorem exists_mvpLaw_witness : ∃ μ : Measure (Vec 1), IsMVPLaw μ := by
  obtain ⟨μ, hmd⟩ := exists_multivariateDickman_dirac
  obtain ⟨ν, hν, hM, _, _, heq⟩ := thrm_char_md.mp ⟨_, hmd⟩
  exact ⟨μ, thrm_mvp_iff_alphaStarLaw.mpr ⟨ν, hν, hM, heq⟩⟩

end

end Papers.arxiv_2305_18634
