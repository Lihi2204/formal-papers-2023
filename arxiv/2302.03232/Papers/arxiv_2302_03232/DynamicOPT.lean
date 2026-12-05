module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Bai, Ivan Medri, Rocio Diaz Martin,
   Rana Muhammad Shahroz Khan, Soheil Kolouri, "Linear Optimal Partial Transport Embedding",
   arXiv:2302.03232 (v5), https://arxiv.org/abs/2302.03232. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03232.Defs
public import PaperLib.MeasureTheory.OptimalTransport.OptimalSubCoupling
public import PaperLib.MeasureTheory.OptimalTransport.DynamicUnbalancedTransport
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Disjointed
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.MeasureTheory.Function.Lusin
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.OptimalTransport.Cost.NoCrossing
import TauCeti.Topology.Separation.InvFunOn

/-!
# Dynamic Optimal Partial Transport and Appendix D

Formalizes Sections 3.1–3.2 and Appendix D of `arXiv:2302.03232v5` (`arxiv.tex` lines 361–425,
1076–1311), proved under standard Lean axioms:

- **Section 3.1**: `sub_marginals_real_univ_add_eq`, `ofReal_optPlanCost_eq_unbalancedPlanCost`,
  `optCost_le_optPlanCost`, `optPlanCost_eq_optCost_of_isOptimalSubCoupling`,
  `exists_isOptimalSubCoupling_optCost`, `mem_support_norm_sub_sq_le_two_mul`,
  `ae_norm_sub_sq_le_two_mul`, `exists_isOptimalSubCoupling_restrict_lt_two_mul`.
- **Appendix D (Lemmas D.1–D.5)**: `opt_optimal_implies_marginal_and_ot_optimal`,
  `sqrt_two_mul_le_dist_of_mem_support_residuals`, `sqrt_two_mul_le_sInf_dist_residuals`,
  `mutuallySingular_residuals_of_pos`, `optDynamicVelocity`, `optDynamicVelocity_zero`,
  `measurable_optDynamicVelocity`, `optDynamicVelocity_ae_eq_zero_residuals`,
  `mutuallySingular_interp_restrict_residuals`, `optDynamicVelocity_ae_eq_disp`,
  `isContinuityEquationWithSignedSource_affine_residuals`.
- **Section 3.2 & Proposition 3.1**: `optDynamicCurve`, `optDynamicCurve_def`,
  `optDynamicCurve_zero`, `optDynamicCurve_one`, `isFiniteMeasure_optDynamicCurve`,
  `continuousOn_optDynamicCurve`, `optDynamicCurve_compl_eq_zero_of_convex`,
  `optDynamicCurve_isContinuityEquationWithSignedSource`, `optDynamicCurve_action_eq`,
  `optDynamic_isLeast`, `optCost_eq_truncTangentNormSq_add_residuals`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03232

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Static OPT bridges & attainment (Section 3.1, eq: OPT, eq: OPT cost) -/

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma two_mul_ofReal (r : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
  rw [ENNReal.ofReal_mul zero_le_two]; norm_num
/-- Mass-domination identity (`arxiv.tex:L1087`). -/
theorem sub_marginals_real_univ_add_eq {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ]
    (hsub : MeasureTheory.IsSubCoupling γ μ₀ μⱼ) :
    (μ₀ - γ.fst).real Set.univ + (μⱼ - γ.snd).real Set.univ =
      μ₀.real Set.univ + μⱼ.real Set.univ - 2 * γ.real Set.univ := by
  have := isFiniteMeasure_of_le μ₀ hsub.fst_le; have := isFiniteMeasure_of_le μⱼ hsub.snd_le
  rw [measureReal_def, measureReal_def, Measure.sub_apply .univ hsub.fst_le, Measure.sub_apply
    .univ hsub.snd_le, ENNReal.toReal_sub_of_le (hsub.fst_le _) (measure_ne_top μ₀ _),
    ENNReal.toReal_sub_of_le (hsub.snd_le _) (measure_ne_top μⱼ _), Measure.fst_univ,
    Measure.snd_univ]; change (μ₀.real univ - γ.real univ) + (μⱼ.real univ - γ.real univ) = _
  linarith
/-- Bridge between `ENNReal.ofReal (optPlanCost lam γ μ₀ μⱼ)` and `unbalancedPlanCost`. -/
theorem ofReal_optPlanCost_eq_unbalancedPlanCost {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ]
    (hsub : MeasureTheory.IsSubCoupling γ μ₀ μⱼ) (hint : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.1 - z.2‖ ^ 2) γ) :
    ENNReal.ofReal (optPlanCost lam γ μ₀ μⱼ) =
      MeasureTheory.unbalancedPlanCost sqDistCost (ENNReal.ofReal lam) γ μ₀ μⱼ := by
  rw [MeasureTheory.unbalancedPlanCost_def]; exact ofReal_optPlanCost hlam hsub hint
/-- Any integrable sub-coupling `γ` upper-bounds `optCost lam μ₀ μⱼ` by `optPlanCost`. -/
theorem optCost_le_optPlanCost {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ]
    (hsub : MeasureTheory.IsSubCoupling γ μ₀ μⱼ) (hint : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.1 - z.2‖ ^ 2) γ) :
    optCost lam μ₀ μⱼ ≤ optPlanCost lam γ μ₀ μⱼ := by
  rw [optCost_apply, ← ENNReal.toReal_ofReal (optPlanCost_nonneg hlam γ μ₀ μⱼ)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (ofReal_optPlanCost_eq_unbalancedPlanCost hlam
    hsub hint ▸ MeasureTheory.unbalancedTransportCost_le_unbalancedPlanCost hsub)
/-- An optimal sub-coupling attains `optCost lam μ₀ μⱼ` via `optPlanCost`. -/
theorem optPlanCost_eq_optCost_of_isOptimalSubCoupling {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ]
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μⱼ) :
    optPlanCost lam γ μ₀ μⱼ = optCost lam μ₀ μⱼ := by
  have hint : Integrable (fun z : E d × E d ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    ⟨((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]; exact (show (fun z : E d × E d ↦ ‖‖z.1 - z.2‖ ^ 2‖ₑ) =
        sqDistCost from funext fun z ↦ by simp [sqDistCost_apply]) ▸
        hopt.lintegral_lt_top ENNReal.ofReal_ne_top⟩
  rw [optCost_apply, ← hopt.cost_eq, ← ofReal_optPlanCost_eq_unbalancedPlanCost hlam
    hopt.toIsSubCoupling hint, ENNReal.toReal_ofReal (optPlanCost_nonneg hlam γ μ₀ μⱼ)]
/-- Primal attainment for static OPT (`arxiv.tex:L376`). -/
theorem exists_isOptimalSubCoupling_optCost {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ] :
    ∃ γ, MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μⱼ ∧
      optPlanCost lam γ μ₀ μⱼ = optCost lam μ₀ μⱼ :=
  let ⟨γ, hopt⟩ := MeasureTheory.exists_isOptimalSubCoupling (continuous_sqDistCost
    (d := d)).lowerSemicontinuous (ENNReal.ofReal lam) μ₀ μⱼ
  ⟨γ, hopt, optPlanCost_eq_optCost_of_isOptimalSubCoupling hlam hopt⟩
/-- Support truncation (`arxiv.tex:L376, L1292`): `(x, y) ∈ γ.support → ‖x - y‖ ^ 2 ≤ 2 * lam`.
-/
theorem mem_support_norm_sub_sq_le_two_mul {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ]
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μⱼ)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hz : z ∈ γ.support) :
    ‖z.1 - z.2‖ ^ 2 ≤ 2 * lam := by
  simpa only [sqDistCost_apply, two_mul_ofReal, ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two
    hlam)] using hopt.mem_support_le_two_mul continuous_sqDistCost ENNReal.ofReal_ne_top hz
/-- Almost-everywhere cost truncation: `‖z.1 - z.2‖ ^ 2 ≤ 2 * lam` for `γ`-a.e. `z`. -/
theorem ae_norm_sub_sq_le_two_mul {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μⱼ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μⱼ]
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μⱼ) :
    ∀ᵐ z ∂γ, ‖z.1 - z.2‖ ^ 2 ≤ 2 * lam :=
  (hopt.ae_cost_le_two_mul measurable_sqDistCost ENNReal.ofReal_ne_top).mono fun _ hz ↦ by
    rwa [sqDistCost_apply, two_mul_ofReal, ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two
      hlam)] at hz
/-- Strict support restriction (`arxiv.tex:L376`): restricting an optimal sub-coupling `γ` to
`{z | ‖z.1 - z.2‖ ^ 2 < 2 * lam}` preserves optimality while vanishing on `2 * lam ≤
  ‖z.1 - z.2‖ ^ 2`. -/
theorem exists_isOptimalSubCoupling_restrict_lt_two_mul {d : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁) :
    ∃ γ' : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      γ' ≤ γ ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ' μ₀ μ₁ ∧
      γ' {z | 2 * lam ≤ ‖z.1 - z.2‖ ^ 2} = 0 := by
  let U : Set (E d × E d) := {z | ‖z.1 - z.2‖ ^ 2 < 2 * lam}
  have hUm : MeasurableSet U :=
    (isOpen_lt ((continuous_fst.sub continuous_snd).norm.pow 2) continuous_const).measurableSet
  have hUc : Uᶜ = {z | 2 * lam ≤ ‖z.1 - z.2‖ ^ 2} := by ext z; simp [U]
  let γ' := γ.restrict U
  have hle : γ' ≤ γ := Measure.restrict_le_self
  have hsub' : MeasureTheory.IsSubCoupling γ' μ₀ μ₁ :=
    ⟨(Measure.map_mono hle measurable_fst).trans hγ.fst_le,
     (Measure.map_mono hle measurable_snd).trans hγ.snd_le⟩
  have hsplit : γ' + γ.restrict Uᶜ = γ := Measure.restrict_add_restrict_compl hUm
  have huniv_split : γ' univ + γ Uᶜ = γ univ := by
    have h := congrArg (fun m : Measure (E d × E d) ↦ m univ) hsplit
    simpa [Measure.restrict_apply_univ] using h
  have hγ_fin : γ univ ≠ ∞ := by
    rw [← Measure.fst_univ]; exact ((hγ.fst_le univ).trans_lt (measure_lt_top μ₀ univ)).ne
  have hγ'_fin : γ' univ ≠ ∞ := ((hle univ).trans_lt (lt_top_iff_ne_top.2 hγ_fin)).ne
  have hsub_u0 : μ₀ univ - γ' univ = (μ₀ univ - γ univ) + γ Uᶜ := by
    refine (ENNReal.eq_sub_of_add_eq hγ'_fin ?_).symm
    rw [add_assoc, add_comm (γ Uᶜ), huniv_split,
      tsub_add_cancel_of_le (Measure.fst_univ (ρ := γ) ▸ hγ.fst_le univ)]
  have hsub_u1 : μ₁ univ - γ' univ = (μ₁ univ - γ univ) + γ Uᶜ := by
    refine (ENNReal.eq_sub_of_add_eq hγ'_fin ?_).symm
    rw [add_assoc, add_comm (γ Uᶜ), huniv_split,
      tsub_add_cancel_of_le (Measure.snd_univ (ρ := γ) ▸ hγ.snd_le univ)]
  have hae_eq : ∀ᵐ z ∂(γ.restrict Uᶜ), sqDistCost z = 2 * ENNReal.ofReal lam := by
    filter_upwards [ae_restrict_of_ae (ae_norm_sub_sq_le_two_mul hlam hγ),
      ae_restrict_mem hUm.compl] with z hle2 hge2
    have heq : ‖z.1 - z.2‖ ^ 2 = 2 * lam := le_antisymm hle2 (by simpa [U] using hge2)
    rw [sqDistCost_apply, heq, two_mul_ofReal]
  have hlint_split : ∫⁻ z, sqDistCost z ∂γ =
      (∫⁻ z, sqDistCost z ∂γ') + 2 * ENNReal.ofReal lam * γ Uᶜ := by
    conv_lhs => rw [← hsplit, lintegral_add_measure]
    rw [lintegral_congr_ae hae_eq, lintegral_const, Measure.restrict_apply_univ]
  have hcost_eq : MeasureTheory.unbalancedPlanCost sqDistCost (ENNReal.ofReal lam) γ' μ₀ μ₁ =
      MeasureTheory.unbalancedPlanCost sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁ := by
    rw [MeasureTheory.unbalancedPlanCost_def, MeasureTheory.unbalancedPlanCost_def,
      hlint_split, hsub_u0, hsub_u1]
    ring
  refine ⟨γ', hle, MeasureTheory.isOptimalSubCoupling_iff.2 ⟨hsub', fun σ hσ ↦ ?_⟩, ?_⟩
  · rw [hcost_eq]; exact hγ.unbalancedPlanCost_le hσ
  · rw [← hUc, Measure.restrict_apply hUm.compl, compl_inter_self, measure_empty]

/-! ### 2. Appendix D Lemmas (Lemmas D.1–D.2) -/

/-- **Lemma D.1 (`\label{lem: opt solve solves ot}`)**: optimality of `γ*` passes to marginal
OPT subproblems and the balanced OT problem between `γ*.fst` and `γ*.snd`. -/
theorem opt_optimal_implies_marginal_and_ot_optimal {d : ℕ} (lam : ℝ)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁) :
    MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ γ.snd ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ γ.fst μ₁ ∧
      TauCeti.IsOptimalCoupling sqDistCost γ γ.fst γ.snd :=
  ⟨hγ.to_snd ENNReal.ofReal_ne_top, hγ.to_fst ENNReal.ofReal_ne_top,
    hγ.isOptimalCoupling ENNReal.ofReal_ne_top⟩
/-- **Lemma D.2 (`\label{lem: disjoint nu_0,nu_1}`, pointwise)**: residual supports are separated
by Euclidean distance at least `√(2λ)`. -/
theorem sqrt_two_mul_le_dist_of_mem_support_residuals {d : ℕ} (lam : ℝ)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (μ₀ - γ.fst).support)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ (μ₁ - γ.snd).support) :
    Real.sqrt (2 * lam) ≤ dist x y := by
  rcases le_total lam 0 with hlam | _
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]; exact dist_nonneg
  · have h := hγ.two_mul_le_cost_of_mem_support_sub continuous_sqDistCost
      ENNReal.ofReal_ne_top hx hy
    rw [sqDistCost_mk, two_mul_ofReal, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h
    exact Real.sqrt_le_iff.2 ⟨dist_nonneg, by simpa only [dist_eq_norm] using h⟩
/-- **Lemma D.2 (`\label{lem: disjoint nu_0,nu_1}`, infimal distance)**: when both residual
supports are nonempty, `√(2λ) ≤ sInf (Set.image2 dist ν₀.support ν₁.support)`. -/
theorem sqrt_two_mul_le_sInf_dist_residuals {d : ℕ} (lam : ℝ)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁)
    (hx : (μ₀ - γ.fst).support.Nonempty) (hy : (μ₁ - γ.snd).support.Nonempty) :
    Real.sqrt (2 * lam) ≤ sInf (Set.image2 dist (μ₀ - γ.fst).support (μ₁ - γ.snd).support) :=
  let ⟨x₀, hx₀⟩ := hx; let ⟨y₀, hy₀⟩ := hy
  le_csInf ⟨dist x₀ y₀, x₀, hx₀, y₀, hy₀, rfl⟩ fun _ ⟨_, hxm, _, hym, hxy⟩ ↦
    hxy ▸ sqrt_two_mul_le_dist_of_mem_support_residuals lam hγ hxm hym
/-- **Lemma D.2 (`\label{lem: disjoint nu_0,nu_1}`, mutual singularity)**: for `0 < lam`,
`μ₀ - γ*.fst` and `μ₁ - γ*.snd` are mutually singular. -/
theorem mutuallySingular_residuals_of_pos {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁) :
    (μ₀ - γ.fst) ⟂ₘ (μ₁ - γ.snd) := by
  refine ⟨_, Measure.isClosed_support.measurableSet.compl, Measure.measure_compl_support, ?_⟩
  rw [compl_compl]; exact nonpos_iff_eq_zero.1 ((measure_mono (t := (μ₁ - γ.snd).supportᶜ)
    fun x hx0 hx1 ↦ by
      have h := sqrt_two_mul_le_dist_of_mem_support_residuals lam hγ hx0 hx1; rw [dist_self] at h
      exact (Real.sqrt_pos.mpr (by linarith)).not_ge h).trans_eq Measure.measure_compl_support)

/-! ### 3. Canonical Eulerian Velocity Field and Lemmas D.3–D.5 -/

private def optGoodVel {d : ℕ} (γ : Measure (E d × E d)) (T : E d → E d) : Prop :=
  IsFiniteMeasure γ.fst ∧ IsPlanInducedByMap γ T ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, InjOn (interpMap T t) {x | (x, T x) ∈ γ.support}
private lemma optGoodVel_of_optimal {d : ℕ} (lam : ℝ) {γ : Measure (E d × E d)}
    {μ₀ μ₁ : Measure (E d)} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁)
    {T : E d → E d} (hT : IsPlanInducedByMap γ T) : optGoodVel γ T := by
  have := isFiniteMeasure_of_le μ₀ hγ.fst_le; have := isFiniteMeasure_of_le μ₁ hγ.snd_le
  refine ⟨‹_›, hT, fun t ht x₁ hx₁ x₂ hx₂ heq ↦ ?_⟩
  have hb := hγ.isOptimalCoupling ENNReal.ofReal_ne_top
  have hcyc : TauCeti.IsCyclicallyMonotone (fun z : E d × E d ↦ edist z.1 z.2 ^ (2 : ℝ))
      γ.support := by
    simpa only [funext sqDistCost_eq_edist_rpow_two] using hb.isCyclicallyMonotone_support
      continuous_sqDistCost (hb.lintegral_eq ▸ (hγ.lintegral_lt_top ENNReal.ofReal_ne_top).ne)
  exact congrArg Prod.fst ((hcyc.injOn_smul_add_smul one_lt_two ht) hx₁ hx₂
    (by simpa only [interpMap_apply] using heq))
private structure RawVelPack {d : ℕ} (γ : Measure (E d × E d)) (T : E d → E d) where
  inv : ℝ × E d → E d
  vel : ℝ → E d → E d
  good : Set (E d)
  ae_good : ∀ᵐ x ∂γ.fst, x ∈ good
  inv_meas : Measurable inv
  vel_meas : Measurable (uncurry vel)
  inv_interp : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ good,
    inv (t, interpMap T t x) = x ∧ vel t (interpMap T t x) = T x - x
  vel_nz : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y, vel t y ≠ 0 →
    inv (t, y) ∈ good ∧ interpMap T t (inv (t, y)) = y ∧ T (inv (t, y)) ≠ inv (t, y)
  map_inv_le : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ σ ≤ γ.fst.map (interpMap T t),
    σ.map (fun y ↦ inv (t, y)) ≤ γ.fst
private lemma nonempty_rawVelPack {d : ℕ} {γ : Measure (E d × E d)} {T : E d → E d}
    (hg : optGoodVel γ T) : Nonempty (RawVelPack γ T) := by
  classical
  have hfin := hg.1; have hT := hg.2.1; have hTm := hT.measurable
  let S₀ : Set (E d) := {x | (x, T x) ∈ γ.support}
  have hlusin (k j : ℕ) : ∃ F ⊆ S₀ ∩ Metric.closedBall 0 (k + 1), IsClosed F ∧
      γ.fst ((S₀ ∩ Metric.closedBall 0 (k + 1)) \ F) < ((j : ℝ≥0∞) + 1)⁻¹ ∧ ContinuousOn T F :=
    hTm.exists_isClosed_measure_sdiff_lt_continuousOn
      (((Measure.isClosed_support.measurableSet.preimage (measurable_id.prodMk hTm)).inter
        Metric.isClosed_closedBall.measurableSet).nullMeasurableSet) (measure_ne_top _ _)
      (ENNReal.inv_ne_zero.2 (by finiteness))
  let K (m : ℕ) := (hlusin (Nat.unpair m).1 (Nat.unpair m).2).choose; let S := ⋃ m, K m
  have hK_sp (m : ℕ) := (hlusin (Nat.unpair m).1 (Nat.unpair m).2).choose_spec
  have hK_comp (m : ℕ) : IsCompact (K m) := (isCompact_closedBall 0 _).of_isClosed_subset
    (hK_sp m).2.1 ((hK_sp m).1.trans inter_subset_right)
  have hS_null : γ.fst (S₀ \ S) = 0 := by
    rw [show S₀ = ⋃ k : ℕ, S₀ ∩ Metric.closedBall 0 (k + 1) from Subset.antisymm (fun x hx ↦
      let ⟨k, _⟩ := exists_nat_ge ‖x‖; mem_iUnion.2 ⟨k, hx, Metric.mem_closedBall.2 (by
        rw [dist_zero_right]; linarith)⟩) (iUnion_subset fun _ ↦ inter_subset_left), iUnion_sdiff]
    refine measure_iUnion_null fun k ↦ by_contra fun hne ↦ by
      obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hne
      exact (hj.trans ((measure_mono (sdiff_subset_sdiff_right (by
        simpa only [K, Nat.unpair_pair] using subset_iUnion K (Nat.pair k j)))).trans_lt
        ((hlusin k j).choose_spec.2.2.1.trans_le (ENNReal.inv_le_inv.2 le_self_add)))).false
  have hS_ae : ∀ᵐ x ∂γ.fst, x ∈ S := ae_iff.2 (measure_mono_null (fun x hx ↦
    if hx0 : x ∈ S₀ then Or.inr ⟨hx0, hx⟩ else Or.inl hx0) (measure_union_null (ae_iff.1
      (TauCeti.ae_of_ae_graphPlan hTm.aemeasurable (by
        rw [← hT.eq_graphPlan, ae_iff]; exact Measure.measure_compl_support))) hS_null))
  let I (j : ℕ) : Set ℝ := Icc (1 / ((j : ℝ) + 2)) (1 - 1 / ((j : ℝ) + 2))
  have hI_sub (j : ℕ) : I j ⊆ Ioo 0 1 := fun _ ht ↦
    ⟨lt_of_lt_of_le (by positivity) ht.1, lt_of_le_of_lt ht.2 (sub_lt_self 1 (by positivity))⟩
  have hI_cov : (⋃ j, I j) = Ioo (0 : ℝ) 1 := Subset.antisymm (iUnion_subset hI_sub) fun t ht ↦ by
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
    have hj2 : 1 / ((j : ℝ) + 2) ≤ min t (1 - t) := le_trans (by gcongr; linarith) hj.le
    exact mem_iUnion.2 ⟨j, hj2.trans (min_le_left _ _), by linarith [hj2.trans (min_le_right _ _)]⟩
  let G (p : ℝ × E d) := (p.1, interpMap T p.1 p.2)
  let L (n : ℕ) := I (Nat.unpair n).1 ×ˢ K (Nat.unpair n).2; let B (n : ℕ) := G '' L n
  have hG_cont (n : ℕ) : ContinuousOn G (L n) := continuousOn_fst.prodMk (by
    simp_rw [interpMap_apply]; exact ((continuousOn_const.sub continuousOn_fst).smul
      continuousOn_snd).add (continuousOn_fst.smul ((hK_sp _).2.2.2.comp continuousOn_snd
        fun _ hp ↦ hp.2)))
  have hB_comp (n : ℕ) : IsCompact (B n) :=
    (isCompact_Icc.prod (hK_comp _)).image_of_continuousOn (hG_cont n)
  have hG_inj (n : ℕ) : InjOn G (L n) := fun ⟨t₁, _⟩ h₁ ⟨t₂, _⟩ h₂ heq ↦ by
    cases congrArg Prod.fst heq; cases hg.2.2 t₁ (hI_sub _ h₁.1) ((hK_sp _).1.trans
      inter_subset_left h₁.2) ((hK_sp _).1.trans inter_subset_left h₂.2)
      (congrArg Prod.snd heq); rfl
  let D := disjointed B; let piece (n : ℕ) := (B n).piecewise (fun q ↦ (invFunOn G (L n) q).2) 0
  have hpiece (n : ℕ) : Measurable (piece n) := ContinuousOn.measurable_piecewise
    (continuousOn_snd.comp (ContinuousOn.continuousOn_invFunOn_image_of_isCompact (hG_cont n)
      (isCompact_Icc.prod (hK_comp _)) Subset.rfl (hG_inj n) (by simp)) (mapsTo_univ _ _))
    continuousOn_const (hB_comp n).isClosed.measurableSet
  let inv (q : ℝ × E d) := if hq : ∃ n, q ∈ D n then piece (Classical.choose hq) q else 0
  have hDm (n : ℕ) := (MeasurableSet.disjointed fun m ↦ (hB_comp m).isClosed.measurableSet) n
  have hinv_m : Measurable inv := fun U hU ↦ by
    rw [show inv ⁻¹' U = (⋃ n, D n ∩ piece n ⁻¹' U) ∪ ((⋃ n, D n)ᶜ ∩ ((fun _ ↦ (0 : E d)) ⁻¹' U))
        by ext q; simp only [mem_preimage, inv, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
           by_cases hq : ∃ n, q ∈ D n
           · simp only [hq, ↓reduceDIte, not_true_eq_false, false_and, or_false]
             exact ⟨fun hm ↦ ⟨_, Classical.choose_spec hq, hm⟩, fun ⟨n, hqn, hm⟩ ↦ (by_contra fun
               hne ↦ disjoint_left.1 (disjoint_disjointed B hne) (Classical.choose_spec hq)
                 hqn : Classical.choose hq = n) ▸ hm⟩
           · simp [not_exists.1 hq]]
    exact (MeasurableSet.iUnion fun n ↦ (hDm n).inter (hpiece n hU)).union
      ((MeasurableSet.iUnion hDm).compl.inter (measurable_const hU))
  let v : ℝ → E d → E d := fun t y ↦ if (t, y) ∈ ⋃ n, B n then T (inv (t, y)) - inv (t, y) else 0
  have hv_m : Measurable (uncurry v) := Measurable.ite (MeasurableSet.iUnion fun n ↦
    (hB_comp n).isClosed.measurableSet) ((hTm.comp hinv_m).sub hinv_m) measurable_const
  have hU_inv {t y} (hU : (t, y) ∈ ⋃ n, B n) :
      ∃ k, inv (t, y) ∈ K (Nat.unpair k).2 ∧ interpMap T t (inv (t, y)) = y := by
    have hD : ∃ k, (t, y) ∈ D k := mem_iUnion.1 ((iUnion_disjointed (f := B)).symm ▸ hU)
    have hkB := disjointed_subset B _ (Classical.choose_spec hD); have hpe := invFunOn_eq hkB
    have hi : inv (t, y) = (invFunOn G (L (Classical.choose hD)) (t, y)).2 := by
      simp only [inv, hD, ↓reduceDIte, piece, Set.piecewise, hkB, ↓reduceIte]
    have hp2 := congrArg Prod.snd hpe; dsimp only [G] at hp2; rw [congrArg Prod.fst hpe] at hp2
    exact ⟨Classical.choose hD, hi ▸ (invFunOn_mem hkB).2, hi ▸ hp2⟩
  have hinv_eq_of : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ S,
      inv (t, interpMap T t x) = x ∧ v t (interpMap T t x) = T x - x := fun t ht x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hI_cov.symm ▸ ht); obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    have hU : (t, interpMap T t x) ∈ ⋃ n, B n := mem_iUnion.2 ⟨Nat.pair j m, (t, x),
      ⟨by simpa [Nat.unpair_pair] using hj, by simpa [Nat.unpair_pair] using hm⟩, rfl⟩
    obtain ⟨_, hk2, hp2⟩ := hU_inv hU
    have heq := hg.2.2 t ht ((hK_sp _).1.trans inter_subset_left hk2)
      ((hK_sp _).1.trans inter_subset_left hm) hp2
    exact ⟨heq, by simp only [v, hU, ↓reduceIte, heq]⟩
  refine ⟨⟨inv, v, S, hS_ae, hinv_m, hv_m, hinv_eq_of, fun t _ y hy ↦ ?_, fun t ht σ hσ ↦ ?_⟩⟩
  · obtain ⟨_, hk2, hp2⟩ := hU_inv (by_contra fun hn ↦ hy (ite_eq_right_iff.2 (absurd · hn)))
    exact ⟨mem_iUnion.2 ⟨_, hk2⟩, hp2, fun hTx ↦ hy (by simp [v, hTx])⟩
  · have him : Measurable fun y ↦ inv (t, y) := hinv_m.comp (measurable_const.prodMk measurable_id)
    refine Measure.le_iff.2 fun A hA ↦ ?_; rw [Measure.map_apply him hA]
    refine (hσ _).trans ((Measure.map_apply (measurable_interpMap hTm t) (him hA)).le.trans ?_)
    exact (measure_mono (t := A ∪ Sᶜ) fun x hx ↦ if hxS : x ∈ S then Or.inl (by
      change inv (t, interpMap T t x) ∈ A at hx; rwa [(hinv_eq_of t ht x hxS).1] at hx)
      else Or.inr hxS).trans ((measure_union_le _ _).trans_eq (by
        rw [show γ.fst Sᶜ = 0 from ae_iff.1 hS_ae, add_zero]))
private def optRawVel {d : ℕ} (γ : Measure (E d × E d)) (T : E d → E d) (t : ℝ) (y : E d) : E d :=
  have := Classical.propDecidable (optGoodVel γ T)
  if h : optGoodVel γ T then (Classical.choice (nonempty_rawVelPack h)).vel t y else 0
private lemma measurable_optRawVel {d : ℕ} (γ : Measure (E d × E d)) (T : E d → E d) :
    Measurable (uncurry (optRawVel γ T)) := by
  by_cases h : optGoodVel γ T
  · exact (funext fun ⟨t, y⟩ ↦ by simp [optRawVel, h] : uncurry (optRawVel γ T) = uncurry
      (Classical.choice (nonempty_rawVelPack h)).vel) ▸
      (Classical.choice (nonempty_rawVelPack h)).vel_meas
  · exact (funext fun ⟨t, y⟩ ↦ by simp [optRawVel, h] : uncurry (optRawVel γ T) = 0) ▸
      measurable_const
private lemma lintegral_lt_of_ae_lt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (hν0 : 0 < ν univ) {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hlt : ∀ᵐ y ∂ν, f y < g y) (hgtop : ∫⁻ y, g y ∂ν < ∞) : ∫⁻ y, f y ∂ν < ∫⁻ y, g y ∂ν := by
  have hle := hlt.mono fun _ hy ↦ hy.le
  have hdiff : 0 < ∫⁻ y, (g - f) y ∂ν := (lintegral_pos_iff_support (hg.sub hf)).2 <| by
    have hc := measure_mono_null (show (Function.support (g - f))ᶜ ⊆ {y | ¬ f y < g y} from
      fun _ hy hlt ↦ hy (tsub_pos_of_lt hlt).ne') (ae_iff.1 hlt)
    rwa [← measure_add_measure_compl (measurableSet_support (hg.sub hf)) (μ := ν), hc,
      add_zero] at hν0
  rw [(lintegral_congr_ae (hle.mono fun _ hy ↦ (add_tsub_cancel_of_le hy).symm)).trans
    (lintegral_add_left hf _)]
  exact ENNReal.lt_add_right ((lintegral_mono_ae hle).trans_lt hgtop).ne hdiff.ne'
private lemma mutuallySingular_interp_restrict_residuals_raw {d : ℕ} {lam : ℝ}
    {γ : Measure (E d × E d)} {μ₀ μ₁ : Measure (E d)} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁)
    {T : E d → E d} (hT : IsPlanInducedByMap γ T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let D := {y | optRawVel γ T t y ≠ 0}; let γt := γ.fst.map (interpMap T t)
    (γt.restrict D ⟂ₘ (μ₀ - γ.fst)) ∧ (γt.restrict D ⟂ₘ (μ₁ - γ.snd)) ∧
      (γt ⊓ (μ₀ - γ.fst)) D = 0 ∧ (γt ⊓ (μ₁ - γ.snd)) D = 0 := by
  have hg := optGoodVel_of_optimal lam hγ hT; have := hg.1
  have := isFiniteMeasure_of_le μ₁ hγ.snd_le; have hTm := hT.measurable
  let P := Classical.choice (nonempty_rawVelPack hg); let γt := γ.fst.map (interpMap T t)
  let D := {y | optRawVel γ T t y ≠ 0}; let inv_t : E d → E d := fun y ↦ P.inv (t, y)
  have hD : MeasurableSet D := ((measurable_optRawVel γ T).comp
    (measurable_const.prodMk measurable_id)) (measurableSet_singleton 0).compl
  have hinv_m : Measurable inv_t := P.inv_meas.comp (measurable_const.prodMk measurable_id)
  have hprop_D (y) (hy : y ∈ D) := P.vel_nz t ht y (by simpa [D, optRawVel, hg, P] using hy)
  have hsing_of (ν : Measure (E d)) (h0 : (γt ⊓ ν) D = 0) : γt.restrict D ⟂ₘ ν :=
    Measure.mutuallySingular_iff_disjoint.2 <| disjoint_iff.2 <| Measure.measure_univ_eq_zero.1 <|
      by rw [← measure_add_measure_compl hD, nonpos_iff_eq_zero.1 ((inf_le_inf_right ν
        Measure.restrict_le_self D).trans_eq h0), nonpos_iff_eq_zero.1 ((inf_le_left
          (a := γt.restrict D) (b := ν) Dᶜ).trans_eq (by simp [hD.compl])), add_zero]
  have hbase_of (νt : Measure (E d)) (hle : νt ≤ γt) : γ.fst - νt.map inv_t + νt.map inv_t =
      γ.fst := have := isFiniteMeasure_of_le γ.fst (P.map_inv_le t ht νt hle)
    Measure.sub_add_cancel_of_le (P.map_inv_le t ht νt hle)
  have hkill (ν : Measure (E d)) (F : E d → E d × E d) (hFm : Measurable F)
      (hsub : ∀ νt : Measure (E d), νt ≤ γt → νt ≤ ν →
        MeasureTheory.IsSubCoupling (TauCeti.graphPlan T (γ.fst - νt.map inv_t) + νt.map F) μ₀ μ₁)
      (hlt_pt : ∀ y ∈ D, sqDistCost (F y) < sqDistCost (inv_t y, T (inv_t y))) :
      (γt ⊓ ν) D = 0 := by_contra fun hne ↦ by
    let νt := (γt ⊓ ν).restrict D; have hleγ : νt ≤ γt := Measure.restrict_le_self.trans inf_le_left
    let base := γ.fst - νt.map inv_t
    have hcost_γ : ∫⁻ z, sqDistCost z ∂γ = (∫⁻ z, sqDistCost z ∂TauCeti.graphPlan T base) +
        ∫⁻ y, sqDistCost (inv_t y, T (inv_t y)) ∂νt := by
      conv_lhs => rw [hT.eq_graphPlan, ← hbase_of νt hleγ,
        TauCeti.graphPlan_add hTm.aemeasurable hTm.aemeasurable]
      rw [lintegral_add_measure]; congr 1
      rw [TauCeti.lintegral_graphPlan hTm.aemeasurable measurable_sqDistCost.aemeasurable]
      exact lintegral_map (measurable_sqDistCost.comp (measurable_id.prodMk hTm)) hinv_m
    have hγ_top := hγ.lintegral_lt_top ENNReal.ofReal_ne_top
    have hlt_int := lintegral_lt_of_ae_lt (pos_iff_ne_zero.2 (by simpa [νt,
      Measure.restrict_apply_univ] using hne)) (measurable_sqDistCost.comp hFm)
      (measurable_sqDistCost.comp (hinv_m.prodMk (hTm.comp hinv_m))) ((ae_restrict_mem hD).mono
        hlt_pt) ((hcost_γ ▸ (le_add_self : _ ≤ _)).trans_lt hγ_top)
    have huniv : (TauCeti.graphPlan T base + νt.map F) univ = γ univ := by
      rw [add_apply, ← Measure.fst_univ (ρ := TauCeti.graphPlan T base), TauCeti.fst_graphPlan
        hTm.aemeasurable, Measure.map_apply hFm .univ, preimage_univ, show νt univ =
          (νt.map inv_t) univ by rw [Measure.map_apply hinv_m .univ, preimage_univ], ← add_apply,
        hbase_of νt hleγ, Measure.fst_univ]
    refine absurd (hγ.unbalancedPlanCost_le (hsub νt hleγ
      (Measure.restrict_le_self.trans inf_le_right))) (not_le.2 ?_)
    rw [unbalancedPlanCost_def, unbalancedPlanCost_def, huniv, lintegral_add_measure,
      lintegral_map measurable_sqDistCost hFm, hcost_γ]
    exact ENNReal.add_lt_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨(tsub_le_self.trans_lt (measure_lt_top μ₀ _)).ne, (tsub_le_self.trans_lt (measure_lt_top
        μ₁ _)).ne⟩)) (ENNReal.add_lt_add_left ((hcost_γ ▸ (le_self_add : _ ≤ _)).trans_lt
          hγ_top).ne hlt_int)
  have hlt_c {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {a b y : E d} (hy : y ∈ D)
      (hd : a - b = c • (inv_t y - T (inv_t y))) :
      sqDistCost (a, b) < sqDistCost (inv_t y, T (inv_t y)) := by
    have hpos : 0 < ‖inv_t y - T (inv_t y)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hprop_D y hy).2.2.symm))
    rw [sqDistCost_mk, sqDistCost_mk, ENNReal.ofReal_lt_ofReal_iff hpos, hd, norm_smul,
      Real.norm_of_nonneg hc0, mul_pow]; nlinarith [hpos, show c ^ 2 < 1 by nlinarith]
  have h0 : (γt ⊓ (μ₀ - γ.fst)) D = 0 := hkill _ (fun y ↦ (id y, (T ∘ inv_t) y))
    (measurable_id.prodMk (hTm.comp hinv_m)) (fun νt _ hleν ↦ ⟨by
      rw [Measure.fst_add, TauCeti.fst_graphPlan hTm.aemeasurable, Measure.fst_map_prodMk₀
        aemeasurable_id (hTm.comp hinv_m).aemeasurable, Measure.map_id]
      exact (add_le_add Measure.sub_le hleν).trans_eq (by
        rw [add_comm γ.fst, Measure.sub_add_cancel_of_le hγ.fst_le]), by
      rw [Measure.snd_add, TauCeti.snd_graphPlan hTm.aemeasurable, Measure.snd_map_prodMk₀
        aemeasurable_id (hTm.comp hinv_m).aemeasurable, ← Measure.map_map hTm hinv_m, ←
        Measure.map_add _ _ hTm, hbase_of νt ‹_›, ← TauCeti.snd_graphPlan hTm.aemeasurable,
        ← hT.eq_graphPlan]; exact hγ.snd_le⟩) fun y hy ↦ hlt_c (sub_nonneg.2 ht.2.le)
    (sub_lt_self 1 ht.1) hy (by rw [id_eq, comp_apply, (show y - T (inv_t y) =
      interpMap T t (inv_t y) - T (inv_t y) by rw [(hprop_D y hy).2.1]), interpMap_apply]; module)
  have h1 : (γt ⊓ (μ₁ - γ.snd)) D = 0 := hkill _ (fun y ↦ (inv_t y, id y))
    (hinv_m.prodMk measurable_id) (fun νt _ hleν ↦ ⟨by
      rw [Measure.fst_add, TauCeti.fst_graphPlan hTm.aemeasurable, Measure.fst_map_prodMk₀
        hinv_m.aemeasurable aemeasurable_id, hbase_of νt ‹_›]; exact hγ.fst_le, by
      rw [Measure.snd_add, TauCeti.snd_graphPlan hTm.aemeasurable, Measure.snd_map_prodMk₀
        hinv_m.aemeasurable aemeasurable_id, Measure.map_id]
      exact (add_le_add ((hT.eq_graphPlan ▸ TauCeti.snd_graphPlan hTm.aemeasurable) ▸
        Measure.map_mono Measure.sub_le hTm) hleν).trans_eq (by
        rw [add_comm γ.snd, Measure.sub_add_cancel_of_le hγ.snd_le])⟩) fun y hy ↦ hlt_c
    ht.1.le ht.2 hy (by rw [id_eq, (show inv_t y - y = inv_t y - interpMap T t (inv_t y) by
      rw [(hprop_D y hy).2.1]), interpMap_apply]; module)
  exact ⟨hsing_of (μ₀ - γ.fst) h0, hsing_of (μ₁ - γ.snd) h1, h0, h1⟩
private def optTransportKernel {d : ℕ} (γ : Measure (E d × E d)) (T : E d → E d)
    (hT : Measurable T) (_ : IsFiniteMeasure γ.fst) : Kernel ℝ (E d) :=
  ⟨fun t ↦ γ.fst.map (interpMap T t), TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry (by
    simp only [uncurry_def, interpMap_apply]; exact ((measurable_const.sub measurable_fst).smul
      measurable_snd).add (measurable_fst.smul (hT.comp measurable_snd)))⟩
private lemma isFiniteKernel_optTransportKernel {d : ℕ} (γ : Measure (E d × E d)) (T : E d → E d)
    (hT : Measurable T) (hfin : IsFiniteMeasure γ.fst) :
    IsFiniteKernel (optTransportKernel γ T hT hfin) :=
  ⟨γ.fst univ, measure_lt_top _ _, fun t ↦ by
    change (γ.fst.map (interpMap T t)) univ ≤ _
    rw [Measure.map_apply (measurable_interpMap hT t) .univ, preimage_univ]⟩
private abbrev optResK {d : ℕ} (μ₀ μ₁ : Measure (E d)) (γ : Measure (E d × E d)) : Kernel ℝ (E d) :=
  Kernel.const ℝ ((μ₀ - γ.fst) + (μ₁ - γ.snd))
private def optVelOk {d : ℕ} (μ₀ μ₁ : Measure (E d)) (γ : Measure (E d × E d)) (T : E d → E d) :
    Prop := optGoodVel γ T ∧ IsFiniteMeasure ((μ₀ - γ.fst) + (μ₁ - γ.snd))
private abbrev optSingK {d : ℕ} (μ₀ μ₁ : Measure (E d)) (γ : Measure (E d × E d)) (T : E d → E d)
    (h : optVelOk μ₀ μ₁ γ T) : Set (ℝ × E d) :=
  Kernel.mutuallySingularSet (optTransportKernel γ T h.1.2.1.measurable h.1.1) (optResK μ₀ μ₁ γ)
/-- Canonical jointly measurable Eulerian velocity field for Proposition 3.1: equal to
`lotEmbeddingMap T` at `t = 0`, and restricted for `t ≠ 0` to the kernel mutually singular set
between `t ↦ (interpMap T t)_# γ*.fst` and `ν₀ + ν₁`. -/
def optDynamicVelocity {d : ℕ} (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  have := Classical.propDecidable (optVelOk μ₀ μ₁ γ T)
  if t = 0 then T y - y else if h : optVelOk μ₀ μ₁ γ T then
    have := Classical.propDecidable ((t, y) ∈ optSingK μ₀ μ₁ γ T h)
    if (t, y) ∈ optSingK μ₀ μ₁ γ T h then optRawVel γ T t y else 0 else 0
/-- At `t = 0`, `optDynamicVelocity` equals `lotEmbeddingMap T`. -/
@[simp, grind =]
theorem optDynamicVelocity_zero {d : ℕ} (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    optDynamicVelocity μ₀ μ₁ γ T 0 = lotEmbeddingMap T := by
  ext y; simp [optDynamicVelocity, lotEmbeddingMap_apply]
/-- **Lemma D.4(a) (`\label{lem: null vector field}`)**: `optDynamicVelocity` is jointly
measurable when `T` is measurable. -/
theorem measurable_optDynamicVelocity {d : ℕ} (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : Measurable T) :
    Measurable (uncurry (optDynamicVelocity μ₀ μ₁ γ T)) := by
  classical
  have ht0 : MeasurableSet {p : ℝ × E d | p.1 = 0} :=
    (measurableSet_singleton 0).preimage measurable_fst
  have hz : Measurable fun p : ℝ × E d ↦ T p.2 - p.2 := (hT.comp measurable_snd).sub measurable_snd
  by_cases h : optVelOk μ₀ μ₁ γ T
  · have hM := Kernel.measurableSet_mutuallySingularSet
      (optTransportKernel γ T h.1.2.1.measurable h.1.1) (optResK μ₀ μ₁ γ)
    exact (funext fun ⟨t, y⟩ ↦ by by_cases ht : t = 0 <;> simp [optDynamicVelocity, h, ht] :
        uncurry (optDynamicVelocity μ₀ μ₁ γ T) = fun p : ℝ × E d ↦ if p.1 = 0 then T p.2 - p.2
          else if p ∈ optSingK μ₀ μ₁ γ T h then optRawVel γ T p.1 p.2 else 0) ▸
      Measurable.ite ht0 hz (Measurable.ite hM (measurable_optRawVel γ T) measurable_const)
  · exact (funext fun ⟨t, y⟩ ↦ by by_cases ht : t = 0 <;> simp [optDynamicVelocity, h, ht] :
        uncurry (optDynamicVelocity μ₀ μ₁ γ T) = fun p : ℝ × E d ↦
          if p.1 = 0 then T p.2 - p.2 else 0) ▸ Measurable.ite ht0 hz measurable_const
/-- **Lemma D.4(b) (`\label{lem: null vector field}`)**: for `t ≠ 0`, `optDynamicVelocity`
vanishes almost everywhere with respect to `μ₀ - γ.fst` and `μ₁ - γ.snd`. -/
theorem optDynamicVelocity_ae_eq_zero_residuals {d : ℕ}
    (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ≠ 0) :
    optDynamicVelocity μ₀ μ₁ γ T t =ᵐ[μ₀ - γ.fst] 0 ∧
      optDynamicVelocity μ₀ μ₁ γ T t =ᵐ[μ₁ - γ.snd] 0 := by
  by_cases h : optVelOk μ₀ μ₁ γ T
  · have := h.2; have := isFiniteKernel_optTransportKernel γ T h.1.2.1.measurable h.1.1
    let κ := optTransportKernel γ T h.1.2.1.measurable h.1.1; let η := optResK μ₀ μ₁ γ
    have hs := Kernel.measure_mutuallySingularSetSlice κ η t
    simp only [η, optResK, Kernel.const_apply, add_apply, add_eq_zero] at hs
    have h0 (ν : Measure _) (hν : ν (Kernel.mutuallySingularSetSlice κ η t) = 0) :
        optDynamicVelocity μ₀ μ₁ γ T t =ᵐ[ν] 0 := ae_iff.2 (measure_mono_null (fun y hy ↦ by_contra
      fun hn ↦ hy (by simp [optDynamicVelocity, ht, h,
        show (t, y) ∉ optSingK μ₀ μ₁ γ T h from hn])) hν)
    exact ⟨h0 _ hs.1, h0 _ hs.2⟩
  · rw [show optDynamicVelocity μ₀ μ₁ γ T t = 0 by ext y; simp [optDynamicVelocity, ht, h]]
    exact ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩
/-- **Lemma D.3 (`\label{lem: gamma_t wedge nu}`)**: for `t ∈ (0, 1)`, `(interpMap T t)_# γ*.fst`
restricted to `{y | optDynamicVelocity ... t y ≠ 0}` is mutually singular with both residuals. -/
theorem mutuallySingular_interp_restrict_residuals {d : ℕ} {lam : ℝ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : IsPlanInducedByMap γ T)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let D := {y | optDynamicVelocity μ₀ μ₁ γ T t y ≠ 0}; let γt := γ.fst.map (interpMap T t)
    (γt.restrict D ⟂ₘ (μ₀ - γ.fst)) ∧ (γt.restrict D ⟂ₘ (μ₁ - γ.snd)) ∧
      (γt ⊓ (μ₀ - γ.fst)) D = 0 ∧ (γt ⊓ (μ₁ - γ.snd)) D = 0 := by
  have hraw := mutuallySingular_interp_restrict_residuals_raw hγ hT ht
  have hok : optVelOk μ₀ μ₁ γ T := ⟨optGoodVel_of_optimal lam hγ hT,
    ⟨ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_lt_top _ _⟩⟩⟩
  have hsub : {y | optDynamicVelocity μ₀ μ₁ γ T t y ≠ 0} ⊆ {y | optRawVel γ T t y ≠ 0} :=
    fun y hy ↦ by simp only [mem_ofPred_eq, optDynamicVelocity, ht.1.ne', ↓reduceIte, hok,
      ↓reduceDIte] at hy; split_ifs at hy <;> [exact hy; exact (hy rfl).elim]
  exact ⟨hraw.1.mono (Measure.restrict_mono hsub le_rfl) le_rfl,
    hraw.2.1.mono (Measure.restrict_mono hsub le_rfl) le_rfl,
    nonpos_iff_eq_zero.1 ((measure_mono hsub).trans_eq hraw.2.2.1),
    nonpos_iff_eq_zero.1 ((measure_mono hsub).trans_eq hraw.2.2.2)⟩
/-- Almost-everywhere Lagrangian velocity identity (`\eqref{eq: opt v}`, `arxiv.tex:L407-408`):
for `t ∈ (0, 1)` and `γ.fst`-a.e. `x`,
`optDynamicVelocity μ₀ μ₁ γ T t (interpMap T t x) = T x - x`. -/
theorem optDynamicVelocity_ae_eq_disp {d : ℕ} {lam : ℝ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : IsPlanInducedByMap γ T)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ x ∂γ.fst, optDynamicVelocity μ₀ μ₁ γ T t (interpMap T t x) = T x - x := by
  have hg := optGoodVel_of_optimal lam hγ hT; have := hg.1
  have hok : optVelOk μ₀ μ₁ γ T :=
    ⟨hg, ⟨ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_lt_top _ _⟩⟩⟩
  let κ := optTransportKernel γ T hT.measurable hg.1; let η := optResK μ₀ μ₁ γ
  have := isFiniteKernel_optTransportKernel γ T hT.measurable hg.1
  have hraw := mutuallySingular_interp_restrict_residuals_raw hγ hT ht
  have hsing := hraw.1.add_right hraw.2.1
  let A := {y | optRawVel γ T t y ≠ 0} ∩ (Kernel.mutuallySingularSetSlice κ η t)ᶜ
  have hsp_eq := congrFun (congrArg DFunLike.coe (Kernel.rnDeriv_add_singularPart κ η)) t
  have hκ_A : (γ.fst.map (interpMap T t)) A = 0 := by
    have hA : MeasurableSet A := (((measurable_optRawVel γ T).comp (measurable_const.prodMk
      measurable_id)) (measurableSet_singleton 0).compl).inter
      (Kernel.measurableSet_mutuallySingularSetSlice κ η t).compl
    have hρ_le : Kernel.withDensity η (Kernel.rnDeriv κ η) t ≤ κ t := Measure.le_iff.2 fun _ _ ↦ by
      rw [← hsp_eq, add_apply]; exact le_self_add
    have hρ_ac : Kernel.withDensity η (Kernel.rnDeriv κ η) t ≪ (μ₀ - γ.fst) + (μ₁ - γ.snd) :=
      (Kernel.withDensity_apply η (Kernel.measurable_rnDeriv κ η) t).symm ▸
        withDensity_absolutelyContinuous _ _
    have hρ_A : Kernel.withDensity η (Kernel.rnDeriv κ η) t A = 0 := by
      rw [← inter_union_compl A hsing.nullSet, measure_union (Disjoint.mono inter_subset_right
        inter_subset_right disjoint_compl_right) (hA.inter hsing.measurableSet_nullSet.compl),
        nonpos_iff_eq_zero.1 ((hρ_le _).trans (by
          change (γ.fst.map (interpMap T t)) (A ∩ hsing.nullSet) ≤ 0; rw [inter_comm]
          exact (measure_mono (inter_subset_inter_right _ inter_subset_left)).trans_eq
            ((Measure.restrict_apply hsing.measurableSet_nullSet).symm.trans
              hsing.measure_nullSet))),
        hρ_ac (measure_mono_null inter_subset_right hsing.measure_compl_nullSet), add_zero]
    change κ t A = 0; rw [← hsp_eq, add_apply, add_apply, hρ_A,
      Kernel.singularPart_of_subset_compl_mutuallySingularSetSlice inter_subset_right, zero_add]
  have hae_raw : optDynamicVelocity μ₀ μ₁ γ T t =ᵐ[γ.fst.map (interpMap T t)] optRawVel γ T t :=
    ae_iff.2 (measure_mono_null (fun y hy ↦ by_contra fun hnot ↦ hy (by
      have hmemD : y ∈ {y | optRawVel γ T t y ≠ 0} := fun hy0 ↦ by
        simp only [mem_ofPred_eq, optDynamicVelocity, ht.1.ne', ↓reduceIte, hok, ↓reduceDIte] at hy
        rw [hy0, ite_self] at hy; exact hy rfl
      have hmemM : (t, y) ∈ optSingK μ₀ μ₁ γ T hok := by_contra (hnot ⟨hmemD, ·⟩)
      simp [optDynamicVelocity, ht.1.ne', hok, hmemM])) hκ_A)
  let P := Classical.choice (nonempty_rawVelPack hg)
  filter_upwards [ae_of_ae_map (measurable_interpMap hT.measurable t).aemeasurable hae_raw,
    P.ae_good] with x hx1 hx2; exact hx1.trans (by simpa [optRawVel, hg, P] using
      (P.inv_interp t ht x hx2).2)
/-- **Lemma D.5 (`\label{lem: particular solution}`)**: the affine residual curve solves
`IsContinuityEquationWithSignedSource` on `(0, 1)` with velocity `optDynamicVelocity`. -/
theorem isContinuityEquationWithSignedSource_affine_residuals {d : ℕ}
    (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : Measurable T) :
    IsContinuityEquationWithSignedSource
      (fun t ↦ ENNReal.ofReal (1 - t) • (μ₀ - γ.fst) + ENNReal.ofReal t • (μ₁ - γ.snd))
      (optDynamicVelocity μ₀ μ₁ γ T)
      (fun _ ↦ (μ₁ - γ.snd).toSignedMeasure - (μ₀ - γ.fst).toSignedMeasure) 0 1 :=
  MeasureTheory.isContinuityEquationWithSignedSource_affine (μ₀ - γ.fst) (μ₁ - γ.snd)
    (measurable_optDynamicVelocity μ₀ μ₁ γ hT)
    (ae_of_all _ fun _ ht ↦ optDynamicVelocity_ae_eq_zero_residuals μ₀ μ₁ γ T ht.1.ne')

/-! ### 4. Proposition 3.1 (`pro: opt dynamic`, `eq: opt dynamic`, `eq: opt dynamic solution`) -/

/-- Three-part dynamic OPT interpolating curve (`\eqref{eq: opt rho}`). -/
def optDynamicCurve {d : ℕ} (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  γ.fst.map (interpMap T t) + ENNReal.ofReal (1 - t) • (μ₀ - γ.fst) +
    ENNReal.ofReal t • (μ₁ - γ.snd)
/-- Unapplied formula for `optDynamicCurve`. -/
theorem optDynamicCurve_def {d : ℕ} (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    optDynamicCurve μ₀ μ₁ γ T t = γ.fst.map (interpMap T t) +
      ENNReal.ofReal (1 - t) • (μ₀ - γ.fst) + ENNReal.ofReal t • (μ₁ - γ.snd) := by rfl
/-- Left endpoint `optDynamicCurve ... 0 = μ₀`. -/
theorem optDynamicCurve_zero {d : ℕ} {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ₀]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hsub : MeasureTheory.IsSubCoupling γ μ₀ μ₁)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    optDynamicCurve μ₀ μ₁ γ T 0 = μ₀ := by
  have : IsFiniteMeasure γ.fst := isFiniteMeasure_of_le μ₀ hsub.fst_le
  simp only [optDynamicCurve_def, interpMap_zero, Measure.map_id, sub_zero, ENNReal.ofReal_one,
    one_smul, ENNReal.ofReal_zero, zero_smul, add_zero]
  rw [add_comm, Measure.sub_add_cancel_of_le hsub.fst_le]
/-- Right endpoint `optDynamicCurve ... 1 = μ₁`. -/
theorem optDynamicCurve_one {d : ℕ} {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ₁]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hsub : MeasureTheory.IsSubCoupling γ μ₀ μ₁)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : IsPlanInducedByMap γ T) :
    optDynamicCurve μ₀ μ₁ γ T 1 = μ₁ := by
  have := isFiniteMeasure_of_le μ₁ hsub.snd_le
  simp only [optDynamicCurve_def, interpMap_one, ← TauCeti.snd_graphPlan
    hT.measurable.aemeasurable, ← hT.eq_graphPlan, sub_self, ENNReal.ofReal_zero, zero_smul,
    add_zero, ENNReal.ofReal_one, one_smul]; rw [add_comm, Measure.sub_add_cancel_of_le hsub.snd_le]
/-- Each time slice `optDynamicCurve μ₀ μ₁ γ T t` is a finite measure. -/
theorem isFiniteMeasure_optDynamicCurve {d : ℕ} (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hsub : MeasureTheory.IsSubCoupling γ μ₀ μ₁)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsFiniteMeasure (optDynamicCurve μ₀ μ₁ γ T t) := by
  have := isFiniteMeasure_of_le μ₀ hsub.fst_le
  exact ⟨by simp only [optDynamicCurve_def, add_apply, smul_apply, smul_eq_mul]; finiteness⟩
/-- Narrow continuity on `[0, 1]` of `optDynamicCurve` in `FiniteMeasure`. -/
theorem continuousOn_optDynamicCurve {d : ℕ} {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hsub : MeasureTheory.IsSubCoupling γ μ₀ μ₁)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : Measurable T) :
    ContinuousOn (show ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d)) from fun t ↦
      ⟨optDynamicCurve μ₀ μ₁ γ T t, isFiniteMeasure_optDynamicCurve μ₀ μ₁ γ hsub T t⟩)
      (Icc 0 1) := by
  have : IsFiniteMeasure γ.fst := isFiniteMeasure_of_le μ₀ hsub.fst_le
  intro t₀ _; refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  have hrew (t : ℝ) : ∫ x, f x ∂optDynamicCurve μ₀ μ₁ γ T t = (∫ x, f (interpMap T t x) ∂γ.fst) +
      max (1 - t) 0 * (∫ x, f x ∂(μ₀ - γ.fst)) + max t 0 * (∫ x, f x ∂(μ₁ - γ.snd)) := by
    have : IsFiniteMeasure (γ.fst.map (interpMap T t)) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (ENNReal.ofReal (1 - t) • (μ₀ - γ.fst)) := ⟨by simp [ENNReal.mul_lt_top]⟩
    have : IsFiniteMeasure (ENNReal.ofReal t • (μ₁ - γ.snd)) := ⟨by simp [ENNReal.mul_lt_top]⟩
    rw [optDynamicCurve_def, integral_add_measure (f.integrable _) (f.integrable _),
      integral_add_measure (f.integrable _) (f.integrable _), integral_map (measurable_interpMap
        hT t).aemeasurable f.continuous.aestronglyMeasurable, integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', smul_eq_mul,
      smul_eq_mul]
  have h1 : Tendsto (fun t ↦ ∫ x, f (interpMap T t x) ∂γ.fst) (𝓝[Icc 0 1] t₀)
      (𝓝 (∫ x, f (interpMap T t₀ x) ∂γ.fst)) := tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ ‖f‖) (.of_forall fun t ↦ (f.continuous.measurable.comp
      (measurable_interpMap hT t)).aestronglyMeasurable) (.of_forall fun _ ↦ ae_of_all _ fun _ ↦
      f.norm_coe_le_norm _) (integrable_const _) (ae_of_all _ fun x ↦ (f.continuous.comp
        (by simp_rw [interpMap_apply]; fun_prop : Continuous fun t : ℝ ↦
          interpMap T t x)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : Continuous fun t : ℝ ↦ max (1 - t) 0 * (∫ x, f x ∂(μ₀ - γ.fst)) +
      max t 0 * (∫ x, f x ∂(μ₁ - γ.snd)) := by fun_prop
  change Tendsto (fun t ↦ ∫ x, f x ∂optDynamicCurve μ₀ μ₁ γ T t) (𝓝[Icc 0 1] t₀)
    (𝓝 (∫ x, f x ∂optDynamicCurve μ₀ μ₁ γ T t₀))
  simpa only [hrew, add_assoc] using h1.add (h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
/-- Convex domain invariance (`arxiv.tex:L184, L363, L398`): if `μ₀` and `μ₁` are concentrated on
a measurable convex set `Ω` preserved by `T`, then `optDynamicCurve μ₀ μ₁ γ T t` assigns zero mass
to `Ωᶜ` for all `t ∈ [0, 1]`. -/
theorem optDynamicCurve_compl_eq_zero_of_convex {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω) (hΩm : MeasurableSet Ω)
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} (hμ₀ : μ₀ Ωᶜ = 0) (hμ₁ : μ₁ Ωᶜ = 0)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hsub : MeasureTheory.IsSubCoupling γ μ₀ μ₁)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hTm : Measurable T) (hTΩ : ∀ x ∈ Ω, T x ∈ Ω)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    optDynamicCurve μ₀ μ₁ γ T t Ωᶜ = 0 := by
  have hγ0 : γ.fst Ωᶜ = 0 := nonpos_iff_eq_zero.1 ((hsub.fst_le Ωᶜ).trans_eq hμ₀)
  have hres0 : (μ₀ - γ.fst) Ωᶜ = 0 := nonpos_iff_eq_zero.1 ((Measure.sub_le Ωᶜ).trans_eq hμ₀)
  have hres1 : (μ₁ - γ.snd) Ωᶜ = 0 := nonpos_iff_eq_zero.1 ((Measure.sub_le Ωᶜ).trans_eq hμ₁)
  have hpre : (interpMap T t) ⁻¹' Ωᶜ ⊆ Ωᶜ := fun x hx hmem ↦ hx <| by
    rw [interpMap_apply]
    exact hΩ hmem (hTΩ x hmem) (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
  have hmap : (γ.fst.map (interpMap T t)) Ωᶜ = 0 := by
    rw [Measure.map_apply (measurable_interpMap hTm t) hΩm.compl]
    exact measure_mono_null hpre hγ0
  simp only [optDynamicCurve_def, add_apply, smul_apply, smul_eq_mul, hmap, hres0, hres1,
    mul_zero, add_zero]
/-- **Proposition 3.1 (continuity equation)**: `(optDynamicCurve, optDynamicVelocity, ν₁ - ν₀)`
solves `IsContinuityEquationWithSignedSource` on `(0, 1)`. -/
theorem optDynamicCurve_isContinuityEquationWithSignedSource {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : IsPlanInducedByMap γ T) :
    IsContinuityEquationWithSignedSource (optDynamicCurve μ₀ μ₁ γ T) (optDynamicVelocity μ₀ μ₁ γ T)
      (fun _ ↦ (μ₁ - γ.snd).toSignedMeasure - (μ₀ - γ.fst).toSignedMeasure) 0 1 := by
  have : IsFiniteMeasure γ.fst := isFiniteMeasure_of_le μ₀ hγ.fst_le
  rw [show optDynamicCurve μ₀ μ₁ γ T = (fun t ↦ γ.fst.map (interpMap T t)) +
      (fun t ↦ ENNReal.ofReal (1 - t) • (μ₀ - γ.fst) + ENNReal.ofReal t • (μ₁ - γ.snd)) from
    funext fun t ↦ by simp [optDynamicCurve_def, add_assoc]]
  have hv_meas := measurable_optDynamicVelocity μ₀ μ₁ γ hT.measurable
  have hγ_meas : Measurable (uncurry fun x (t : ℝ) ↦ interpMap T t x) := by
    simp only [interpMap_apply]; exact ((measurable_const.sub measurable_snd).smul
      measurable_fst).add (measurable_snd.smul (hT.measurable.comp measurable_fst))
  have hmatch : ∀ᵐ x ∂γ.fst, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      optDynamicVelocity μ₀ μ₁ γ T t (interpMap T t x) = T x - x := by
    have hset2 : MeasurableSet {p : E d × ℝ | optDynamicVelocity μ₀ μ₁ γ T p.2
        (interpMap T p.2 p.1) = T p.1 - p.1} := measurableSet_eq_fun (hv_meas.comp
      (measurable_snd.prodMk hγ_meas)) ((hT.measurable.comp measurable_fst).sub measurable_fst)
    rw [Measure.ae_ae_comm hset2, ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun _ ht ↦ optDynamicVelocity_ae_eq_disp hγ hT ht
  have hint : ∫⁻ x, (∫⁻ t in Ioo 0 1,
      ‖optDynamicVelocity μ₀ μ₁ γ T t (interpMap T t x)‖ₑ) ∂γ.fst < ∞ := by
    rw [lintegral_congr_ae (g := fun x ↦ ‖T x - x‖ₑ) (hmatch.mono fun x hx ↦ by
      rw [ae_restrict_iff' measurableSet_Ioo] at hx; rw [setLIntegral_congr_fun_ae
        measurableSet_Ioo (hx.mono fun s hs hsm ↦ by rw [hs hsm])]; simp)]
    have hbound : ∀ᵐ x ∂γ.fst, ‖T x - x‖ₑ ≤ ENNReal.ofReal (Real.sqrt (2 * lam)) :=
      (TauCeti.ae_of_ae_graphPlan hT.measurable.aemeasurable (hT.eq_graphPlan ▸
        ae_norm_sub_sq_le_two_mul hlam hγ)).mono fun x hx ↦ by
        rw [← ofReal_norm, norm_sub_rev]; exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hx)
    exact (lintegral_mono_ae hbound).trans_lt (by rw [lintegral_const]; finiteness)
  have h_cont := TauCeti.isContinuityEquation_map γ.fst hγ_meas hv_meas (.of_forall fun x ↦ by
    simpa [interpMap_apply] using (by fun_prop :
      ContDiff ℝ 1 fun t : ℝ ↦ (1 - t) • x + t • T x).contDiffOn.absolutelyContinuousOnInterval)
    (hmatch.mono fun x hx ↦ by
      rw [ae_restrict_iff' measurableSet_Ioo] at hx; filter_upwards [hx] with t ht htm
      rw [ht htm]; simpa [interpMap_apply, Pi.add_def] using ((((hasDerivAt_id'
        t).const_sub 1).smul_const x).add ((hasDerivAt_id' t).smul_const (T x))).congr_deriv
        (by simp [neg_add_eq_sub])) hint
  simpa only [zero_add] using (isContinuityEquationWithSignedSource_zero_iff.2 h_cont).add
    (isContinuityEquationWithSignedSource_affine_residuals μ₀ μ₁ γ hT.measurable)
/-- **Proposition 3.1 (exact action attainment)**: `(optDynamicCurve, optDynamicVelocity, ν₁ - ν₀)`
attains `ENNReal.ofReal (optCost lam μ₀ μ₁)`. -/
theorem optDynamicCurve_action_eq {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : IsPlanInducedByMap γ T) :
    (∫⁻ t in Ioo 0 1,
        ∫⁻ x, ‖optDynamicVelocity μ₀ μ₁ γ T t x‖ₑ ^ (2 : ℝ) ∂optDynamicCurve μ₀ μ₁ γ T t) +
      ENNReal.ofReal lam * ∫⁻ _ in Ioo (0 : ℝ) 1,
        ((μ₁ - γ.snd).toSignedMeasure - (μ₀ - γ.fst).toSignedMeasure).totalVariation Set.univ =
      ENNReal.ofReal (optCost lam μ₀ μ₁) := by
  have := isFiniteMeasure_of_le μ₀ hγ.fst_le; have := isFiniteMeasure_of_le μ₁ hγ.snd_le
  have hv_meas := measurable_optDynamicVelocity μ₀ μ₁ γ hT.measurable
  have hkin : ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖optDynamicVelocity μ₀ μ₁ γ T t x‖ₑ ^ (2 : ℝ)
      ∂optDynamicCurve μ₀ μ₁ γ T t = ∫⁻ z, sqDistCost z ∂γ := by
    have hslice : ∀ t ∈ Ioo (0 : ℝ) 1, (∫⁻ x, ‖optDynamicVelocity μ₀ μ₁ γ T t x‖ₑ ^ (2 : ℝ)
        ∂optDynamicCurve μ₀ μ₁ γ T t) = ∫⁻ z, sqDistCost z ∂γ := fun t ht ↦ by
      have hnull := optDynamicVelocity_ae_eq_zero_residuals μ₀ μ₁ γ T ht.1.ne'
      have hres (ν : Measure _) (hν : optDynamicVelocity μ₀ μ₁ γ T t =ᵐ[ν] 0) : ∫⁻ x,
          ‖optDynamicVelocity μ₀ μ₁ γ T t x‖ₑ ^ (2 : ℝ) ∂ν = 0 := by
        rw [lintegral_congr_ae (g := fun _ ↦ 0) (hν.mono fun _ hx ↦ by simp [hx]), lintegral_zero]
      have h0 : ∫⁻ x, ‖optDynamicVelocity μ₀ μ₁ γ T t x‖ₑ ^ (2 : ℝ) ∂(γ.fst.map (interpMap T t)) =
          ∫⁻ z, sqDistCost z ∂γ := by
        rw [lintegral_map (f := fun x ↦ ‖optDynamicVelocity μ₀ μ₁ γ T t x‖ₑ ^ (2 : ℝ))
          ((hv_meas.comp measurable_prodMk_left).eNorm.pow_const 2) (measurable_interpMap
            hT.measurable t), lintegral_congr_ae (g := fun x ↦ sqDistCost (x, T x))
          ((optDynamicVelocity_ae_eq_disp hγ hT ht).mono fun x hx ↦ by dsimp only; rw [hx,
            sqDistCost_eq_edist_rpow_two, edist_dist, dist_eq_norm, ← norm_sub_rev, ofReal_norm]),
          ← TauCeti.lintegral_graphPlan hT.measurable.aemeasurable
            measurable_sqDistCost.aemeasurable, ← hT.eq_graphPlan]
      rw [optDynamicCurve_def, lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, h0, hres _ hnull.1, hres _ hnull.2]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioo hslice, setLIntegral_const]; simp
  have hsrc : ENNReal.ofReal lam * ∫⁻ _ in Ioo (0 : ℝ) 1,
      ((μ₁ - γ.snd).toSignedMeasure - (μ₀ - γ.fst).toSignedMeasure).totalVariation Set.univ =
      ENNReal.ofReal lam * ((μ₀ - γ.fst) univ + (μ₁ - γ.snd) univ) := by
    rcases eq_or_lt_of_le hlam with rfl | hpos
    · simp
    · have hj : ((μ₁ - γ.snd).toSignedMeasure -
          (μ₀ - γ.fst).toSignedMeasure).toJordanDecomposition =
          ⟨μ₁ - γ.snd, μ₀ - γ.fst, (mutuallySingular_residuals_of_pos hpos hγ).symm⟩ :=
        SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      simp [SignedMeasure.totalVariation, hj, add_comm]
  rw [hkin, hsrc, ← unbalancedPlanCost_eq_sub_marginals hγ.toIsSubCoupling, hγ.cost_eq,
    ofReal_optCost]
/-- **Proposition 3.1 (`\label{pro: opt dynamic}`, `\eqref{eq: opt dynamic}`)**: the triple
`(optDynamicCurve, optDynamicVelocity, ν₁ - ν₀)` attains `ENNReal.ofReal (optCost lam μ₀ μ₁)`
as the minimum dynamic unbalanced transport action. -/
theorem optDynamic_isLeast {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : IsPlanInducedByMap γ T) :
    IsLeast
      {val : ℝ≥0∞ | ∃ (ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
          (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (ζ : ℝ → SignedMeasure (EuclideanSpace ℝ (Fin d))),
        ContinuousOn ν (Icc 0 1) ∧ (ν 0 : Measure _) = μ₀ ∧ (ν 1 : Measure _) = μ₁ ∧
        IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure _)) w ζ 0 1 ∧
        val = (∫⁻ t in Ioo 0 1, ∫⁻ x, ‖w t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure _)) +
          ENNReal.ofReal lam * ∫⁻ t in Ioo 0 1, (ζ t).totalVariation univ}
      (ENNReal.ofReal (optCost lam μ₀ μ₁)) := by
  let lam_nn : ℝ≥0 := ⟨lam, hlam⟩
  have hlam_nn : (lam_nn : ℝ≥0∞) = ENNReal.ofReal lam := (ENNReal.ofReal_eq_coe_nnreal hlam).symm
  refine ⟨⟨fun t ↦ ⟨optDynamicCurve μ₀ μ₁ γ T t, isFiniteMeasure_optDynamicCurve μ₀ μ₁ γ
      hγ.toIsSubCoupling T t⟩, optDynamicVelocity μ₀ μ₁ γ T, fun _ ↦ (μ₁ - γ.snd).toSignedMeasure -
      (μ₀ - γ.fst).toSignedMeasure, continuousOn_optDynamicCurve hγ.toIsSubCoupling hT.measurable,
    optDynamicCurve_zero hγ.toIsSubCoupling T, optDynamicCurve_one hγ.toIsSubCoupling hT,
    optDynamicCurve_isContinuityEquationWithSignedSource hlam hγ hT,
    (optDynamicCurve_action_eq hlam hγ hT).symm⟩, fun _ ⟨ν, w, ζ, hcont, h0, h1, hce, heq⟩ ↦ ?_⟩
  have hlb := hce.unbalancedTransportCost_rpow_le_totalVariation hcont (by norm_num : (1 : ℝ) ≤ 2)
    lam_nn
  rwa [hlam_nn, ← heq, h0, h1, show (fun z : E d × E d ↦ edist z.1 z.2 ^ (2 : ℝ)) = sqDistCost from
    (funext sqDistCost_eq_edist_rpow_two).symm, ← ofReal_optCost] at hlb
/-- **Proposition 3.1 (`\eqref{eq: opt dynamic solution}`)**:
`optCost lam μ₀ μ₁ = truncTangentNormSq lam γ.fst (lotEmbeddingMap T) +
lam * ((μ₀ - γ.fst).real univ + (μ₁ - γ.snd).real univ)`. -/
theorem optCost_eq_truncTangentNormSq_add_residuals {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam) γ μ₀ μ₁)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : IsPlanInducedByMap γ T) :
    optCost lam μ₀ μ₁ = truncTangentNormSq lam γ.fst (lotEmbeddingMap T) +
      lam * ((μ₀ - γ.fst).real Set.univ + (μ₁ - γ.snd).real Set.univ) := by
  have := isFiniteMeasure_of_le μ₀ hγ.fst_le
  have hae : ∀ᵐ x ∂γ.fst, ‖T x - x‖ ^ 2 ≤ 2 * lam := (TauCeti.ae_of_ae_graphPlan
    hT.measurable.aemeasurable (hT.eq_graphPlan ▸ ae_norm_sub_sq_le_two_mul hlam hγ)).mono
    fun _ hx ↦ by rwa [norm_sub_rev]
  have htrunc : truncTangentNormSq lam γ.fst (lotEmbeddingMap T) = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by
    rw [truncTangentNormSq_apply, integral_congr_ae (g := fun x ↦ ‖x - T x‖ ^ 2) (hae.mono
      fun _ hx ↦ by dsimp only; rw [lotEmbeddingMap_apply, min_eq_left hx, norm_sub_rev])]
    conv_rhs => rw [hT.eq_graphPlan]
    exact (TauCeti.integral_graphPlan hT.measurable.aemeasurable
      (((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable)).symm
  rw [← optPlanCost_eq_optCost_of_isOptimalSubCoupling hlam hγ, optPlanCost_apply, htrunc]

end Papers.arxiv_2302_03232
