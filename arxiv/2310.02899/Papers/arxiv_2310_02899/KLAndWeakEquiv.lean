module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v2),
   https://arxiv.org/abs/2310.02899v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2310_02899.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.TietzeExtension
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Weak Convergence Equivalence, Generalized Convergence, and Relative Entropy

Equivalence between local weak convergence and weak convergence in `ProbabilityMeasure (ℕ → ℝ)`,
generalized dominated convergence on Polish spaces, and relative entropy properties
(nonnegativity, Case-1 Pinsker counterexample and repair, supermodularity, and disjoint-block
reduction) for `arXiv:2310.02899v2` (`main.tex`:
`sec:Heuristics` L104–118, `thm:general convergence` L270–275 / L799–824,
`thm:relative entropy properties` L835–853 and L894–901, including `integral_llr_nonneg_of_prob`).

At `main.tex:844` (and `L892, 905`), Pinsker's inequality for `‖f‖_∞ ≤ 1` was stated with
`√(ℋ(μ ‖ ν) / 2)` instead of `√(2 * ℋ(μ ‖ ν))`; `literal_pinsker_844_false` refutes the literal
factor on `Bool` and `integral_sub_le_sqrt_two_mul_klDiv` proves the sharp bound.
-/

public section

open Filter InformationTheory MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2310_02899

/-! ### Weak Convergence Equivalence on `ℕ → ℝ` -/

section WeakEquiv

/-- Zero-padded probability measure on `ℕ → ℝ` obtained by pushing `μ n` forward along
`spinZeroPad n`. -/
noncomputable def zeroPaddedProb (μ : (n : ℕ) → Measure (Fin n → ℝ)) (n : ℕ)
    (hμ : IsProbabilityMeasure (μ n)) : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨(μ n).map (spinZeroPad n),
    (Measure.isProbabilityMeasure_map_iff (measurable_spinZeroPad n).aemeasurable).mpr hμ⟩

/-- Underlying measure of `zeroPaddedProb`. -/
@[simp]
theorem coe_zeroPaddedProb (μ : (n : ℕ) → Measure (Fin n → ℝ)) (n : ℕ)
    (hμ : IsProbabilityMeasure (μ n)) :
    (zeroPaddedProb μ n hμ : Measure (ℕ → ℝ)) = (μ n).map (spinZeroPad n) := by rfl

/-- Integral against `zeroPaddedProb` pulls back along `spinZeroPad`. -/
theorem integral_zeroPaddedProb (μ : (n : ℕ) → Measure (Fin n → ℝ)) (n : ℕ)
    (hμ : IsProbabilityMeasure (μ n)) (f : (ℕ → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂(zeroPaddedProb μ n hμ : Measure (ℕ → ℝ)) =
      ∫ ϕ, f (spinZeroPad n ϕ) ∂(μ n) := by
  rw [coe_zeroPaddedProb,
    integral_map (measurable_spinZeroPad n).aemeasurable f.continuous.aestronglyMeasurable]

private lemma projNat_eq_restrict (I : Finset ℕ) :
    projNat I = fun x : ℕ → ℝ ↦ I.restrict x :=
  funext fun x ↦ funext fun i ↦ projNat_apply I x i

private lemma integral_projNat_zeroPaddedProb (μ : (n : ℕ) → Measure (Fin n → ℝ))
    (n : ℕ) (hμ : IsProbabilityMeasure (μ n)) (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ) :
    ∫ x, f (projNat I x) ∂(zeroPaddedProb μ n hμ : Measure (ℕ → ℝ)) =
      ∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(μ n) := by
  simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using
    integral_zeroPaddedProb μ n hμ (f.compContinuous ⟨projNat I, continuous_projNat I⟩)

private lemma tendsto_eval_of_forall_projNat_integral
    {ν : ℕ → ProbabilityMeasure (ℕ → ℝ)} {μ_inf : ProbabilityMeasure (ℕ → ℝ)}
    (h : ∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
      Tendsto (fun n ↦ ∫ x, f (projNat I x) ∂(ν n : Measure (ℕ → ℝ)))
        atTop (𝓝 (∫ x, f (projNat I x) ∂(μ_inf : Measure (ℕ → ℝ))))) (k : ℕ) :
    Tendsto (fun n ↦ (ν n).map (Function.eval k)) atTop (𝓝 (μ_inf.map (Function.eval k))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  let f : (({k} : Finset ℕ) → ℝ) →ᵇ ℝ :=
    g.compContinuous ⟨fun y ↦ y ⟨k, Finset.mem_singleton_self k⟩, continuous_apply _⟩
  have hrew : ∀ P : ProbabilityMeasure (ℕ → ℝ),
      ∫ r, g r ∂((P.map (Function.eval k) : ProbabilityMeasure ℝ) : Measure ℝ) =
        ∫ x, f (projNat {k} x) ∂(P : Measure (ℕ → ℝ)) := fun P ↦ by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_pi_apply k).aemeasurable g.continuous.aestronglyMeasurable]
    congr 1; funext x; change g (x k) = g (projNat {k} x ⟨k, _⟩); rw [projNat_apply]
  simpa only [hrew] using h {k} f

private lemma isTightMeasureSet_range_of_forall_projNat_integral
    {ν : ℕ → ProbabilityMeasure (ℕ → ℝ)} {μ_inf : ProbabilityMeasure (ℕ → ℝ)}
    (h : ∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
      Tendsto (fun n ↦ ∫ x, f (projNat I x) ∂(ν n : Measure (ℕ → ℝ)))
        atTop (𝓝 (∫ x, f (projNat I x) ∂(μ_inf : Measure (ℕ → ℝ))))) :
    IsTightMeasureSet
      {((P : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) | P ∈ Set.range ν} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let δ : ℝ≥0∞ := min ε 1
  have htight_k : ∀ k : ℕ, ∃ K : Set ℝ, IsCompact K ∧
      ∀ n : ℕ, (ν n : Measure (ℕ → ℝ)) ((Function.eval k) ⁻¹' Kᶜ) ≤
        δ * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := fun k ↦ by
    have ht := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le).mp
      (TauCeti.isTightMeasureSet_range_of_tendsto (tendsto_eval_of_forall_projNat_integral h k))
    rcases ht (δ * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1))
      (ENNReal.mul_pos (lt_min hε zero_lt_one).ne' (pow_ne_zero _ (by simp))) with
      ⟨K, hK, hK_bound⟩
    refine ⟨K, hK, fun n ↦ ?_⟩
    have hle := hK_bound _ ⟨n, rfl⟩; dsimp only at hle
    rwa [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_pi_apply k) hK.isClosed.isOpen_compl.measurableSet] at hle
  choose K hK_comp hK_bound using htight_k
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK_comp, ?_⟩
  rintro _ ⟨P, ⟨n, rfl⟩, rfl⟩
  have hcompl : (Set.univ.pi K)ᶜ ⊆ ⋃ k : ℕ, (Function.eval k) ⁻¹' (K k)ᶜ := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hx
    rcases hx with ⟨k, hk⟩; exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hgeo : ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) = 1 := by
    rw [show (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) = (2 : ℝ≥0∞)⁻¹ * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ pow_succ' _ k,
      ENNReal.tsum_geometric, ENNReal.sub_eq_of_eq_add (by simp)
        (by rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]),
      inv_inv, ENNReal.inv_mul_cancel (by simp) (by simp)]
  exact ((measure_mono hcompl).trans (measure_iUnion_le _)).trans
    ((tsum_le_tsum fun k ↦ hK_bound k n).trans (by
      rw [ENNReal.tsum_mul_left, hgeo, mul_one]; exact min_le_left ε 1))

private lemma eq_of_forall_projNat_integral_eq {ρ μ_inf : ProbabilityMeasure (ℕ → ℝ)}
    (heq : ∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
      ∫ x, f (projNat I x) ∂(ρ : Measure (ℕ → ℝ)) =
        ∫ x, f (projNat I x) ∂(μ_inf : Measure (ℕ → ℝ))) :
    ρ = μ_inf := by
  have hmap : ∀ I : Finset ℕ, (ρ : Measure (ℕ → ℝ)).map I.restrict =
      (μ_inf : Measure (ℕ → ℝ)).map I.restrict := fun I ↦ by
    have hconst : Tendsto (fun _ : ℕ ↦ ρ.map I.restrict) atTop (𝓝 (μ_inf.map I.restrict)) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
      have hrew : ∀ P : ProbabilityMeasure (ℕ → ℝ),
          ∫ y, f y ∂((P.map I.restrict : ProbabilityMeasure (I → ℝ)) : Measure (I → ℝ)) =
            ∫ x, f (projNat I x) ∂(P : Measure (ℕ → ℝ)) := fun P ↦ by
        rw [ProbabilityMeasure.toMeasure_map,
          integral_map (Finset.measurable_restrict I).aemeasurable
            f.continuous.aestronglyMeasurable, projNat_eq_restrict]
      rw [hrew ρ, hrew μ_inf, heq I f]; exact tendsto_const_nhds
    exact congrArg (fun P : ProbabilityMeasure (I → ℝ) ↦ (P : Measure (I → ℝ)))
      (tendsto_nhds_unique tendsto_const_nhds hconst)
  have _ : ∀ I : Finset ℕ, IsFiniteMeasure ((μ_inf : Measure (ℕ → ℝ)).map I.restrict) :=
    fun I ↦ Measure.isFiniteMeasure_map (μ_inf : Measure (ℕ → ℝ)) I.restrict
  exact Subtype.ext (IsProjectiveLimit.unique (P := fun I : Finset ℕ ↦
    (μ_inf : Measure (ℕ → ℝ)).map I.restrict) hmap fun _ ↦ rfl)

private lemma tendsto_probabilityMeasure_of_forall_projNat_integral
    {ν : ℕ → ProbabilityMeasure (ℕ → ℝ)} {μ_inf : ProbabilityMeasure (ℕ → ℝ)}
    (h : ∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
      Tendsto (fun n ↦ ∫ x, f (projNat I x) ∂(ν n : Measure (ℕ → ℝ)))
        atTop (𝓝 (∫ x, f (projNat I x) ∂(μ_inf : Measure (ℕ → ℝ))))) :
    Tendsto ν atTop (𝓝 μ_inf) := by
  refine (isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_range_of_forall_projNat_integral h)).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩) fun ρ _ hρ ↦
    eq_of_forall_projNat_integral_eq fun I f ↦ ?_
  let F : (ℕ → ℝ) →ᵇ ℝ := f.compContinuous ⟨projNat I, continuous_projNat I⟩
  exact eq_of_nhds_neBot (ClusterPt.mono
    (hρ.tendsto_comp ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      F).continuousAt (x := ρ))) (h I f))

private lemma tendsto_zeroPaddedProb_iff (μ : (n : ℕ) → Measure (Fin n → ℝ))
    [hμ : ∀ n, IsProbabilityMeasure (μ n)] (ns : ℕ → ℕ) (ν : ProbabilityMeasure (ℕ → ℝ)) :
    (∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
        Tendsto (fun k ↦ ∫ ϕ, f (projNat I (spinZeroPad (ns k) ϕ)) ∂(μ (ns k)))
          atTop (𝓝 (∫ x, f (projNat I x) ∂(ν : Measure (ℕ → ℝ))))) ↔
      Tendsto (fun k ↦ zeroPaddedProb μ (ns k) (hμ (ns k))) atTop (𝓝 ν) := by
  refine ⟨fun h ↦ tendsto_probabilityMeasure_of_forall_projNat_integral fun I f ↦ by
      simpa only [integral_projNat_zeroPaddedProb μ (ns _) (hμ (ns _)) I f] using h I f,
    fun htend I f ↦ ?_⟩
  let F : (ℕ → ℝ) →ᵇ ℝ := f.compContinuous ⟨projNat I, continuous_projNat I⟩
  simpa only [F, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    integral_projNat_zeroPaddedProb μ (ns _) (hμ (ns _)) I f] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) F

/-- Local weak convergence of finite-volume measures `μ n` on `Fin n → ℝ` to `μ_inf` is equivalent
to weak convergence of their zero-padded pushforwards in `ProbabilityMeasure (ℕ → ℝ)`. -/
theorem locallyWeaklyConverges_iff_tendsto_probabilityMeasure
    (μ : (n : ℕ) → Measure (Fin n → ℝ)) [hμ : ∀ n, IsProbabilityMeasure (μ n)]
    (μ_inf : ProbabilityMeasure (ℕ → ℝ)) :
    LocallyWeaklyConverges μ (μ_inf : Measure (ℕ → ℝ)) ↔
      Tendsto (fun n ↦ zeroPaddedProb μ n (hμ n)) atTop (𝓝 μ_inf) := by
  rw [locallyWeaklyConverges_def]
  exact tendsto_zeroPaddedProb_iff μ id μ_inf

/-- A probability measure `ν` belongs to `limitingStates μ` if and only if some strictly
increasing subsequence of `zeroPaddedProb μ n` converges weakly to `ν`. -/
theorem mem_limitingStates_iff_exists_subseq_tendsto
    (μ : (n : ℕ) → Measure (Fin n → ℝ)) [hμ : ∀ n, IsProbabilityMeasure (μ n)]
    (ν : ProbabilityMeasure (ℕ → ℝ)) :
    ν ∈ limitingStates μ ↔
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ zeroPaddedProb μ (ns k) (hμ (ns k))) atTop (𝓝 ν) := by
  rw [mem_limitingStates_iff]
  exact exists_congr fun ns ↦ and_congr_right fun _ ↦ tendsto_zeroPaddedProb_iff μ ns ν

end WeakEquiv

/-! ### Generalized Dominated Convergence on Polish Spaces -/

section GeneralizedConvergence

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Generalized dominated convergence for weakly convergent probability measures on a Polish
space with uniformly bounded integrands converging uniformly on a compact continuity support. -/
theorem tendsto_integral_of_tendsto_probabilityMeasure_of_tendstoUniformlyOn
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {K : Set X} (hK : IsCompact K)
    (hK_front : (μ : Measure X) (frontier K) = 0) (hK_supp : (μ : Measure X) Kᶜ = 0)
    {f_n : ℕ → X → ℝ} {f : X → ℝ} (hf_bdd : ∃ M : ℝ, ∀ n x, |f_n n x| ≤ M)
    (hf_meas : ∀ n, AEStronglyMeasurable (f_n n) (μs n : Measure X))
    (hf_cont : ContinuousOn f K) (hf_unif : TendstoUniformlyOn f_n f atTop K) :
    Tendsto (fun n ↦ ∫ x, f_n n x ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x in K, f x ∂(μ : Measure X))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rcases BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ f x.1, continuousOn_iff_continuous_domRestrict.mp hf_cont⟩) hK.isClosed with
    ⟨F, _, hF_rest⟩
  have hF_eq : ∀ x ∈ K, F x = f x := fun x hx ↦ congrArg (fun g : K →ᵇ ℝ ↦ g ⟨x, hx⟩) hF_rest
  rw [setIntegral_congr_fun hK.isClosed.measurableSet fun x hx ↦ (hF_eq x hx).symm,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hK_supp)]
  have hcompl_tendsto : Tendsto (fun n ↦ (μs n : Measure X).real Kᶜ) atTop (𝓝 0) := by
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hμ (E := Kᶜ)
      (by rw [ProbabilityMeasure.null_iff_toMeasure_null, frontier_compl]; exact hK_front)
    rw [(ProbabilityMeasure.null_iff_toMeasure_null μ Kᶜ).mpr hK_supp] at ht
    simpa only [Function.comp_def, NNReal.coe_zero, Measure.real,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] using
      (NNReal.continuous_coe.tendsto 0).comp ht
  rcases hf_bdd with ⟨M, hM⟩
  let C : ℝ := max M 0 + ‖F‖
  have hdiff_zero : Tendsto
      (fun n ↦ ∫ x, f_n n x ∂(μs n : Measure X) - ∫ x, F x ∂(μs n : Measure X)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hunif_ev : ∀ᶠ n in atTop, ∀ x ∈ K, |f_n n x - f x| < ε / 2 := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hf_unif) (ε / 2) hε2] with n hn x hx
      simpa [Real.dist_eq, abs_sub_comm] using hn x hx
    have hcompl_ev : ∀ᶠ n in atTop, (C + 1) * (μs n : Measure X).real Kᶜ < ε / 2 :=
      (by simpa using hcompl_tendsto.const_mul (C + 1) :
        Tendsto (fun n ↦ (C + 1) * (μs n : Measure X).real Kᶜ) atTop (𝓝 0)).eventually
        (gt_mem_nhds hε2)
    rcases Filter.eventually_atTop.mp (hunif_ev.and hcompl_ev) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hK_unif, hKc_small⟩
    let P : Measure X := (μs n : Measure X)
    have hf_int : Integrable (f_n n) P :=
      Integrable.of_bound (hf_meas n) (max M 0) (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using (hM n x).trans (le_max_left M 0))
    have hF_int : Integrable F P := Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun x ↦ F.norm_coe_le_norm x)
    have hsplit : ∫ x, f_n n x ∂P - ∫ x, F x ∂P =
        (∫ x in K, (f_n n x - F x) ∂P) + ∫ x in Kᶜ, (f_n n x - F x) ∂P := by
      rw [← integral_sub hf_int hF_int]
      exact (integral_add_compl hK.isClosed.measurableSet (hf_int.sub hF_int)).symm
    have hbd_K : |∫ x in K, (f_n n x - F x) ∂P| ≤ ε / 2 := by
      have hle : ‖∫ x in K, (f_n n x - F x) ∂P‖ ≤ (ε / 2) * P.real K :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top P K) fun x hx ↦ by
          rw [Real.norm_eq_abs, hF_eq x hx]; exact (hK_unif x hx).le
      have hPK : P.real K ≤ 1 :=
        (measureReal_mono (Set.subset_univ K)).trans_eq (by simp [Measure.real, P])
      rw [Real.norm_eq_abs] at hle; nlinarith
    have hbd_Kc : |∫ x in Kᶜ, (f_n n x - F x) ∂P| ≤ C * P.real Kᶜ := by
      have hle : ‖∫ x in Kᶜ, (f_n n x - F x) ∂P‖ ≤ C * P.real Kᶜ :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top P Kᶜ) fun x _ ↦ by
          rw [Real.norm_eq_abs]
          have h2 : |F x| ≤ ‖F‖ := by simpa [Real.norm_eq_abs] using F.norm_coe_le_norm x
          exact (abs_sub _ _).trans (add_le_add ((hM n x).trans (le_max_left M 0)) h2)
      rwa [Real.norm_eq_abs] at hle
    rw [Real.dist_eq, sub_zero]; change |∫ x, f_n n x ∂P - ∫ x, F x ∂P| < ε; rw [hsplit]
    have hnn : 0 ≤ P.real Kᶜ := measureReal_nonneg
    nlinarith [abs_add_le (∫ x in K, (f_n n x - F x) ∂P) (∫ x in Kᶜ, (f_n n x - F x) ∂P)]
  simpa only [sub_add_cancel, zero_add] using
    hdiff_zero.add ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) F)

/-- Corollary writing the limiting integral over the full space `X` when `μ Kᶜ = 0`. -/
theorem tendsto_integral_of_tendsto_probabilityMeasure_of_tendstoUniformlyOn_eq_integral
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {K : Set X} (hK : IsCompact K)
    (hK_front : (μ : Measure X) (frontier K) = 0) (hK_supp : (μ : Measure X) Kᶜ = 0)
    {f_n : ℕ → X → ℝ} {f : X → ℝ} (hf_bdd : ∃ M : ℝ, ∀ n x, |f_n n x| ≤ M)
    (hf_meas : ∀ n, AEStronglyMeasurable (f_n n) (μs n : Measure X))
    (hf_cont : ContinuousOn f K) (hf_unif : TendstoUniformlyOn f_n f atTop K) :
    Tendsto (fun n ↦ ∫ x, f_n n x ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  simpa only [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hK_supp)] using
    tendsto_integral_of_tendsto_probabilityMeasure_of_tendstoUniformlyOn
      hμ hK hK_front hK_supp hf_bdd hf_meas hf_cont hf_unif

end GeneralizedConvergence

/-! ### Relative Entropy Properties and Disjoint-Block Reduction -/

section RelativeEntropy

/-- Nonnegativity of Kullback-Leibler divergence for probability measures. -/
theorem klDiv_nonneg_of_prob {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) :
    0 ≤ klDiv μ ν :=
  zero_le

/-- Nonnegativity of the real-valued relative entropy integral `∫ ln(dμ/dν) dμ` for probability
measures with `μ ≪ ν` and integrable log-likelihood ratio. -/
theorem integral_llr_nonneg_of_prob {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (h_int : Integrable (llr μ ν) μ) :
    0 ≤ ∫ x, llr μ ν x ∂μ := by
  simpa [Measure.real] using integral_llr_add_sub_measure_univ_nonneg hμν h_int

/-- Counterexample refuting the literal factor `√(ℋ(μ ‖ ν) / 2)` for bounded observables with
`‖f‖_∞ ≤ 1`: taking `μ = (3/4) δ_true + (1/4) δ_false`, `ν = (1/2) δ_true + (1/2) δ_false`, and
`f = ±1` on `Bool` gives `|∫ f dμ - ∫ f dν| = 1/2 > √(ℋ(μ ‖ ν) / 2)`. -/
theorem literal_pinsker_844_false :
    ∃ (μ ν : Measure Bool) (f : Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≪ ν ∧
      klDiv μ ν ≠ ⊤ ∧ Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
      Real.sqrt ((klDiv μ ν).toReal / 2) < |∫ x, f x ∂μ - ∫ x, f x ∂ν| := by
  let ν : Measure Bool :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)
  let d : Bool → ℝ≥0∞ := fun b ↦ if b then 3 / 2 else 1 / 2
  let μ : Measure Bool := ν.withDensity d
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hν_b : ∀ b : Bool, ν {b} = 1 / 2 := fun b ↦ by cases b <;> simp [ν, Measure.dirac_apply']
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem, Set.mem_univ,
      mul_one, ← ENNReal.add_div]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]; exact ENNReal.div_self (by simp) (by simp)⟩
  have hμ_t : μ {true} = 3 / 4 := by
    rw [withDensity_apply _ (measurableSet_singleton true), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, hν_b true]
    simp only [d, ↓reduceIte, smul_eq_mul, div_eq_mul_inv, one_mul]
    rw [mul_left_comm, ← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  have hμ_f : μ {false} = 1 / 4 := by
    rw [withDensity_apply _ (measurableSet_singleton false), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, hν_b false]
    simp only [d, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, div_eq_mul_inv, one_mul]
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [show (Set.univ : Set Bool) = {true} ∪ {false} by ext b; cases b <;> simp,
      measure_union (by simp) (measurableSet_singleton false), hμ_t, hμ_f,
      ← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
    exact ENNReal.div_self (by simp) (by simp)⟩
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous ν d
  have hkl_lt : (klDiv μ ν).toReal < 1 / 4 := by
    have hval : (klDiv μ ν).toReal =
        (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := by
      rw [toReal_klDiv_eq_integral_klFun hμν,
        integral_congr_ae (show (fun x ↦ klFun (μ.rnDeriv ν x).toReal) =ᵐ[ν]
            fun x ↦ klFun (d x).toReal from
          (Measure.rnDeriv_withDensity ν (measurable_of_finite d)).mono
            fun x hx ↦ by dsimp only [μ]; rw [hx]),
        integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp only [Measure.real, hν_b, d, ↓reduceIte, Bool.false_eq_true, klFun_apply]
      norm_num [ENNReal.toReal_div]; ring
    rw [hval]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hint_μ : ∫ x, f x ∂μ = 1 / 2 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, hμ_t, hμ_f, f, ↓reduceIte, Bool.false_eq_true]
    norm_num [ENNReal.toReal_div]
  have hint_ν : ∫ x, f x ∂ν = 0 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, hν_b, f, ↓reduceIte, Bool.false_eq_true]
    norm_num [ENNReal.toReal_div]
  refine ⟨μ, ν, f, hμ_prob, hν_prob, hμν, klDiv_ne_top hμν Integrable.of_finite,
    measurable_of_finite f, fun x ↦ by cases x <;> norm_num [f], ?_⟩
  rw [hint_μ, hint_ν, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)]; linarith

/-- Repaired sharp Pinsker inequality for bounded measurable observables with `|f x| ≤ 1`:
`|∫ f dμ - ∫ f dν| ≤ √(2 * ℋ(μ ‖ ν))`. -/
theorem integral_sub_le_sqrt_two_mul_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) {f : α → ℝ} (hf_meas : Measurable f)
    (hf_bound : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := by
  let g : α → ℝ := fun x ↦ f x + 1
  have hg_meas : Measurable g := hf_meas.add_const 1
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by linarith [(abs_le.mp (hf_bound x)).1]
  have hg_le : ∀ x, g x ≤ 2 := fun x ↦ by linarith [(abs_le.mp (hf_bound x)).2]
  have hshift_one : ∀ P : Measure α, [IsProbabilityMeasure P] →
      ∫ x, g x ∂P = (∫ x, f x ∂P) + 1 := fun P _ ↦ by
    have hf_int : Integrable f P := Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bound x)
    dsimp [g]; rw [integral_add hf_int (integrable_const 1), integral_const]; simp [Measure.real]
  have hlc : ∀ P : Measure α, [IsProbabilityMeasure P] →
      ∫ x, g x ∂P = ∫ t in Set.Ioc (0 : ℝ) 2, P.real {a | t < g a} := fun P _ ↦ by
    have hg_int : Integrable g P := Integrable.of_bound hg_meas.aestronglyMeasurable 2
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]; exact hg_le x)
    rw [hg_int.integral_eq_integral_meas_lt (Eventually.of_forall hg_nn)]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Set.Ioc_subset_Ioi_self (Eventually.of_forall fun t ht ↦ ?_)
    have hemp : {a | t < g a} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      not_lt_of_ge (hg_le a) (lt_trans (lt_of_not_ge fun hle ↦ ht.2 ⟨ht.1, hle⟩) ha)
    simp [hemp]
  have hint_tail : ∀ P : Measure α, [IsProbabilityMeasure P] →
      IntegrableOn (fun t : ℝ ↦ P.real {a | t < g a}) (Set.Ioc 0 2) volume := fun P _ ↦ by
    have ha : Antitone fun t : ℝ ↦ P.real {a | t < g a} :=
      fun _ _ hst ↦ measureReal_mono fun _ ha ↦ lt_of_le_of_lt hst ha
    exact Integrable.of_bound ha.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real]))
  have hpoint : ∀ t : ℝ,
      |μ.real {a | t < g a} - ν.real {a | t < g a}| ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := by
    intro t
    have htr := ENNReal.toReal_mono hfin (TauCeti.two_mul_sq_measureReal_sub_le_klDiv
      (μ := μ) (ν := ν) (s := {a | t < g a}) (measurableSet_lt measurable_const hg_meas))
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  rw [show ∫ x, f x ∂μ - ∫ x, f x ∂ν =
        ∫ t in Set.Ioc (0 : ℝ) 2, (μ.real {a | t < g a} - ν.real {a | t < g a}) by
      rw [show ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, g x ∂μ - ∫ x, g x ∂ν by
          rw [hshift_one μ, hshift_one ν]; ring,
        hlc μ, hlc ν, ← integral_sub (hint_tail μ) (hint_tail ν)]]
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (0 : ℝ) 2)
    (C := Real.sqrt ((klDiv μ ν).toReal / 2)) (by simp)
    (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hpoint t)
  rw [Real.norm_eq_abs, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at hnorm
  refine hnorm.trans_eq ?_
  have hnn : 0 ≤ (klDiv μ ν).toReal := ENNReal.toReal_nonneg
  rw [show Real.sqrt ((klDiv μ ν).toReal / 2) * 2 =
        Real.sqrt ((klDiv μ ν).toReal / 2) * Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by linarith)]; congr 1; ring

section MarginalKL

variable {n : ℕ} {α : Type*} [MeasurableSpace α]

/-- Marginal pushforward of a measure on `Fin n → α` onto a coordinate subset `S`. -/
noncomputable def projMarginal (S : Finset (Fin n)) (m : Measure (Fin n → α)) :
    Measure (S → α) :=
  m.map S.restrict

/-- Definitional expansion of `projMarginal`. -/
theorem projMarginal_def (S : Finset (Fin n)) (m : Measure (Fin n → α)) :
    projMarginal S m = m.map S.restrict := by rfl

/-- Marginal of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureProjMarginal (S : Finset (Fin n)) (m : Measure (Fin n → α))
    [hm : IsProbabilityMeasure m] : IsProbabilityMeasure (projMarginal S m) := by
  rw [projMarginal_def]
  exact (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict S).aemeasurable).mpr hm

/-- Marginal of a product probability measure on `Fin n → α` is the product measure on `S → α`. -/
theorem projMarginal_pi_const (S : Finset (Fin n)) (lam : Measure α) [IsProbabilityMeasure lam] :
    projMarginal S (Measure.pi fun _ : Fin n ↦ lam) = Measure.pi fun _ : S ↦ lam := by
  rw [projMarginal_def, ← Measure.infinitePi_eq_pi, Measure.infinitePi_map_restrict]

private lemma projMarginal_map_restrict {I R : Finset (Fin n)} (hIR : I ⊆ R)
    (m : Measure (Fin n → α)) :
    (projMarginal R m).map (fun x (i : I) ↦ x ⟨i.1, hIR i.2⟩) = projMarginal I m := by
  have hm : Measurable (fun (x : R → α) (i : I) ↦ x ⟨i.1, hIR i.2⟩) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  rw [projMarginal_def, projMarginal_def, Measure.map_map hm (Finset.measurable_restrict R)]; rfl

private lemma ac_projMarginal_of_subset (μ : Measure (Fin n → α)) (lam : Measure α)
    [IsProbabilityMeasure lam] {I R : Finset (Fin n)} (hIR : I ⊆ R)
    (h : projMarginal R μ ≪ Measure.pi fun _ : R ↦ lam) :
    projMarginal I μ ≪ Measure.pi fun _ : I ↦ lam := by
  have hac := h.map (f := fun (x : R → α) (i : I) ↦ x ⟨i.1, hIR i.2⟩)
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
  rwa [← projMarginal_pi_const R lam, projMarginal_map_restrict hIR,
    projMarginal_map_restrict hIR, projMarginal_pi_const] at hac

private lemma klDiv_map_measurableEquiv {β : Type*} [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, MeasurableEquiv.symm_comp_self,
    Measure.map_id, Measure.map_id] at h

private def finsetUnionMeasurableEquiv {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (↥(A ∪ B) → α) ≃ᵐ (A → α) × (B → α) where
  toFun x := (fun i ↦ x ⟨i.1, Finset.mem_union_left B i.2⟩,
    fun j ↦ x ⟨j.1, Finset.mem_union_right A j.2⟩)
  invFun p k := if hk : k.1 ∈ A then p.1 ⟨k.1, hk⟩
    else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
  left_inv x := by funext k; dsimp only; split_ifs <;> rfl
  right_inv p := Prod.ext (by funext i; simp [i.2])
    (by funext j; simp [Finset.disjoint_right.mp hAB j.2])
  measurable_toFun := (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    change Measurable fun p : (A → α) × (B → α) ↦ if hk : k.1 ∈ A then p.1 ⟨k.1, hk⟩
      else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

private lemma map_finsetUnionMeasurableEquiv_pi {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (lam : Measure α) [IsProbabilityMeasure lam] :
    (Measure.pi fun _ : ↥(A ∪ B) ↦ lam).map (finsetUnionMeasurableEquiv hAB) =
      (Measure.pi fun _ : A ↦ lam).prod (Measure.pi fun _ : B ↦ lam) := by
  let e := finsetUnionMeasurableEquiv (α := α) hAB
  have hsymm : ((Measure.pi fun _ : A ↦ lam).prod (Measure.pi fun _ : B ↦ lam)).map e.symm =
      Measure.pi fun _ : ↥(A ∪ B) ↦ lam := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs),
      show e.symm ⁻¹' (Set.univ.pi s) =
          (Set.univ.pi fun i : A ↦ s ⟨i.1, Finset.mem_union_left B i.2⟩) ×ˢ
            (Set.univ.pi fun j : B ↦ s ⟨j.1, Finset.mem_union_right A j.2⟩) by
        ext ⟨p, q⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        refine ⟨fun hpq ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hp, hq⟩ k ↦ ?_⟩
        · simpa [e, finsetUnionMeasurableEquiv, i.2] using hpq ⟨i.1, Finset.mem_union_left B i.2⟩
        · simpa [e, finsetUnionMeasurableEquiv, Finset.disjoint_right.mp hAB j.2] using
            hpq ⟨j.1, Finset.mem_union_right A j.2⟩
        · change (if hk : k.1 ∈ A then p ⟨k.1, hk⟩
            else q ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩) ∈ s k
          split_ifs with hk
          · exact hp ⟨k.1, hk⟩
          · exact hq ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩,
      Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    let g : Fin n → ℝ≥0∞ := fun k ↦ if hk : k ∈ A ∪ B then lam (s ⟨k, hk⟩) else 1
    have hsub : ∀ (T : Finset (Fin n)) (hT : T ⊆ A ∪ B),
        ∏ i : T, lam (s ⟨i.1, hT i.2⟩) = ∏ k ∈ T, g k := fun T hT ↦ by
      rw [← Finset.prod_coe_sort T g]
      refine Finset.prod_congr rfl fun i _ ↦ by
        dsimp only [g]; split_ifs <;> first | rfl | exact absurd (hT i.2) ‹_›
    rw [hsub (A ∪ B) Subset.rfl, hsub A Finset.subset_union_left,
      hsub B Finset.subset_union_right, Finset.prod_union hAB]
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

private lemma klDiv_projMarginal_union_eq (μ : Measure (Fin n → α)) [IsProbabilityMeasure μ]
    (lam : Measure α) [IsProbabilityMeasure lam] {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (hA_ac : projMarginal A μ ≪ Measure.pi fun _ : A ↦ lam) :
    klDiv (projMarginal (A ∪ B) μ) (Measure.pi fun _ : ↥(A ∪ B) ↦ lam) =
      klDiv (projMarginal A μ) (Measure.pi fun _ : A ↦ lam) +
      klDiv ((projMarginal (A ∪ B) μ).map (finsetUnionMeasurableEquiv hAB))
        ((projMarginal A μ).prod (Measure.pi fun _ : B ↦ lam)) := by
  let e := finsetUnionMeasurableEquiv (α := α) hAB
  let πA : Measure (A → α) := Measure.pi fun _ : A ↦ lam
  let πB : Measure (B → α) := Measure.pi fun _ : B ↦ lam
  have _ : IsProbabilityMeasure ((projMarginal (A ∪ B) μ).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hfst : ((projMarginal (A ∪ B) μ).map e).map Prod.fst = projMarginal A μ := by
    rw [Measure.map_map measurable_fst e.measurable, projMarginal_def,
      Measure.map_map (measurable_fst.comp e.measurable) (Finset.measurable_restrict _)]; rfl
  have hpi_fst : (πA.prod πB).map Prod.fst = πA := by change (πA.prod πB).fst = πA; simp
  have hfit : (πA.prod πB).fitLaw Prod.fst (projMarginal A μ) = (projMarginal A μ).prod πB := by
    rw [Measure.fitLaw_def, hpi_fst,
      ← MeasureTheory.prod_withDensity_left (Measure.measurable_rnDeriv (projMarginal A μ) πA),
      Measure.withDensity_rnDeriv_eq (projMarginal A μ) πA hA_ac]
  rw [← klDiv_map_measurableEquiv _ _ e, map_finsetUnionMeasurableEquiv_pi hAB lam]
  have hproj := TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw (π := πA.prod πB)
    (σ := (projMarginal (A ∪ B) μ).map e) measurable_fst hfst
  rwa [hpi_fst, hfit] at hproj

/-- Supermodularity of marginal relative entropy with respect to a product reference measure. -/
theorem klDiv_marginal_supermodular (μ : Measure (Fin n → α)) [IsProbabilityMeasure μ]
    (lam : Measure α) [IsProbabilityMeasure lam] (I J : Finset (Fin n)) :
    klDiv (projMarginal I μ) (projMarginal I (Measure.pi fun _ : Fin n ↦ lam)) +
      klDiv (projMarginal J μ) (projMarginal J (Measure.pi fun _ : Fin n ↦ lam)) ≤
      klDiv (projMarginal (I ∪ J) μ) (projMarginal (I ∪ J) (Measure.pi fun _ : Fin n ↦ lam)) +
      klDiv (projMarginal (I ∩ J) μ) (projMarginal (I ∩ J) (Measure.pi fun _ : Fin n ↦ lam)) := by
  classical
  by_cases htop :
      klDiv (projMarginal (I ∪ J) μ) (projMarginal (I ∪ J) (Measure.pi fun _ : Fin n ↦ lam)) = ⊤
  · rw [htop, top_add]; exact le_top
  have hU_eq : I ∪ (J \ I) = I ∪ J := Finset.union_sdiff_self_eq_union
  have hJ_eq : (I ∩ J) ∪ (J \ I) = J := by
    rw [Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter]
  have hdisj1 : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have hdisj2 : Disjoint (I ∩ J) (J \ I) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_left
  let e1 := finsetUnionMeasurableEquiv (α := α) hdisj1
  let e2 := finsetUnionMeasurableEquiv (α := α) hdisj2
  let ρ1 := (projMarginal (I ∪ (J \ I)) μ).map e1
  let ρ2 := (projMarginal ((I ∩ J) ∪ (J \ I)) μ).map e2
  let πJI : Measure (↥(J \ I) → α) := Measure.pi fun _ : ↥(J \ I) ↦ lam
  let rIJ : (I → α) → (↥(I ∩ J) → α) := fun x i ↦ x ⟨i.1, Finset.inter_subset_left i.2⟩
  have hrest_meas : Measurable rIJ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hpm_meas : Measurable (Prod.map rIJ (id : (↥(J \ I) → α) → _)) :=
    hrest_meas.prodMap measurable_id
  have hU_ac : projMarginal (I ∪ J) μ ≪ Measure.pi fun _ : ↥(I ∪ J) ↦ lam := by
    rw [projMarginal_pi_const] at htop; exact (klDiv_ne_top_iff.mp htop).1
  have hI_ac := ac_projMarginal_of_subset μ lam Finset.subset_union_left hU_ac
  have hIJ_ac := ac_projMarginal_of_subset μ lam (Finset.inter_subset_left (s₂ := J)) hI_ac
  have hρ2_eq : ρ2 = ρ1.map (Prod.map rIJ id) := by
    dsimp [ρ1, ρ2]
    rw [projMarginal_def, projMarginal_def, Measure.map_map e2.measurable
        (Finset.measurable_restrict _), Measure.map_map e1.measurable
        (Finset.measurable_restrict _), Measure.map_map hpm_meas
        (e1.measurable.comp (Finset.measurable_restrict _))]
    rfl
  have hprod_map : ((projMarginal I μ).prod πJI).map (Prod.map rIJ id) =
      (projMarginal (I ∩ J) μ).prod πJI := by
    rw [← Measure.map_prod_map _ _ hrest_meas measurable_id,
      projMarginal_map_restrict Finset.inter_subset_left, Measure.map_id]
  have _ : IsProbabilityMeasure ρ1 :=
    (Measure.isProbabilityMeasure_map_iff e1.measurable.aemeasurable).mpr inferInstance
  have hdpi : klDiv ρ2 ((projMarginal (I ∩ J) μ).prod πJI) ≤
      klDiv ρ1 ((projMarginal I μ).prod πJI) := by
    rw [hρ2_eq, ← hprod_map]; exact klDiv_map_le ρ1 ((projMarginal I μ).prod πJI) hpm_meas
  simp only [projMarginal_pi_const]
  rw [← hU_eq, klDiv_projMarginal_union_eq μ lam hdisj1 hI_ac]
  conv_lhs => rw [← hJ_eq]
  rw [klDiv_projMarginal_union_eq μ lam hdisj2 hIJ_ac]
  convert add_le_add_right hdpi (klDiv (projMarginal I μ) (Measure.pi fun _ : I ↦ lam) +
      klDiv (projMarginal (I ∩ J) μ) (Measure.pi fun _ : ↥(I ∩ J) ↦ lam)) using 1 <;> ac_rfl

private lemma klDiv_projMarginal_empty (μ : Measure (Fin n → α)) [IsProbabilityMeasure μ]
    (lam : Measure α) [IsProbabilityMeasure lam] :
    klDiv (projMarginal (∅ : Finset (Fin n)) μ)
      (projMarginal (∅ : Finset (Fin n)) (Measure.pi fun _ : Fin n ↦ lam)) = 0 := by
  have heq : projMarginal (∅ : Finset (Fin n)) μ =
      projMarginal (∅ : Finset (Fin n)) (Measure.pi fun _ : Fin n ↦ lam) := by
    ext s _
    by_cases hne : s.Nonempty
    · rw [show s = Set.univ from Set.eq_univ_of_forall fun x ↦ by
        rcases hne with ⟨y, hy⟩
        rwa [show x = y from funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim],
        measure_univ, measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty]
  rw [heq, klDiv_self]

/-- Superadditivity of marginal relative entropy across pairwise disjoint coordinate blocks inside
a region `R`. -/
theorem sum_klDiv_projMarginal_le_of_pairwiseDisjoint {k : ℕ}
    (μ : Measure (Fin n → α)) [IsProbabilityMeasure μ]
    (lam : Measure α) [IsProbabilityMeasure lam]
    (R : Finset (Fin n)) (S : Fin k → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) (hsub : ∀ i, S i ⊆ R) :
    ∑ i : Fin k, klDiv (projMarginal (S i) μ)
        (projMarginal (S i) (Measure.pi fun _ : Fin n ↦ lam)) ≤
      klDiv (projMarginal R μ) (projMarginal R (Measure.pi fun _ : Fin n ↦ lam)) := by
  classical
  let H : Finset (Fin n) → ℝ≥0∞ := fun T ↦
    klDiv (projMarginal T μ) (projMarginal T (Measure.pi fun _ : Fin n ↦ lam))
  have hbi : ∀ t : Finset (Fin k), ∑ i ∈ t, H (S i) ≤ H (t.biUnion S) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Finset.biUnion_empty]; exact zero_le
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.biUnion_insert]
      have hda : Disjoint (S a) (t.biUnion S) := by
        rw [Finset.disjoint_biUnion_right]; exact fun b hb ↦ hdisj (fun hab ↦ hat (hab ▸ hb))
      have hsup : H (S a) + H (t.biUnion S) ≤ H (S a ∪ t.biUnion S) := by
        have h := klDiv_marginal_supermodular μ lam (S a) (t.biUnion S)
        rwa [Finset.disjoint_iff_inter_eq_empty.mp hda,
          klDiv_projMarginal_empty μ lam, add_zero] at h
      exact (add_le_add_right ih (H (S a))).trans hsup
  have hUR : Finset.univ.biUnion S ⊆ R := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact hsub i hxi
  refine (hbi Finset.univ).trans ?_; dsimp only [H]
  rw [← projMarginal_map_restrict hUR μ, ← projMarginal_map_restrict hUR _]
  exact klDiv_map_le (projMarginal R μ) (projMarginal R (Measure.pi fun _ : Fin n ↦ lam))
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)

/-- Equal-cardinality marginals of a permutation-invariant measure have equal relative entropy
against a constant product measure. -/
theorem klDiv_projMarginal_eq_of_perm (μ : Measure (Fin n → α)) [IsProbabilityMeasure μ]
    (lam : Measure α) [IsProbabilityMeasure lam]
    (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x i ↦ x (σ i)) = μ)
    {I J : Finset (Fin n)} (hcard : I.card = J.card) :
    klDiv (projMarginal I μ) (projMarginal I (Measure.pi fun _ : Fin n ↦ lam)) =
      klDiv (projMarginal J μ) (projMarginal J (Measure.pi fun _ : Fin n ↦ lam)) := by
  classical
  let e : I ≃ J := Fintype.equivOfCardEq (by simpa using hcard)
  let σ : Equiv.Perm (Fin n) := Equiv.extendSubtype e
  let eMeas : (J → α) ≃ᵐ (I → α) :=
    ⟨⟨fun y i ↦ y (e i), fun z j ↦ z (e.symm j), fun _ ↦ funext fun _ ↦ by simp,
      fun _ ↦ funext fun _ ↦ by simp⟩,
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i),
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e.symm j)⟩
  have hμ_map : projMarginal I μ = (projMarginal J μ).map eMeas := by
    have hσ_m : Measurable (fun (x : Fin n → α) i ↦ x (σ i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
    rw [projMarginal_def, projMarginal_def]; conv_lhs => rw [← hperm σ]
    rw [Measure.map_map (Finset.measurable_restrict I) hσ_m,
      Measure.map_map eMeas.measurable (Finset.measurable_restrict J)]
    congr 1; funext x i; change x (σ i.1) = x (e i).1
    rw [show σ i.1 = (e i).1 from Equiv.extendSubtype_apply_of_mem e i.1 i.2]
  have hpi_map : (Measure.pi fun _ : I ↦ lam) = (Measure.pi fun _ : J ↦ lam).map eMeas := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply eMeas.measurable (MeasurableSet.univ_pi hs),
      show eMeas ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun j : J ↦ s (e.symm j)) by
        ext y; simp only [Set.mem_preimage, Set.mem_univ_pi]
        exact ⟨fun hy j ↦ by simpa [eMeas] using hy (e.symm j),
          fun hy i ↦ by simpa [eMeas] using hy (e i)⟩,
      Measure.pi_pi]
    exact Equiv.prod_comp e.symm fun i : I ↦ lam (s i)
  rw [projMarginal_pi_const, projMarginal_pi_const, hμ_map, hpi_map]
  exact klDiv_map_measurableEquiv _ _ eMeas

/-- Disjoint-block relative entropy bound: if `μ` is permutation-invariant on `Fin n` and
`1 ≤ I.card < R.card`, then packing `⌊R.card / I.card⌋` disjoint copies of `I` inside `R` yields
`ℋ_I(μ ‖ λ^⊗n) ≤ (|I| / (|R| - |I|)) * ℋ_R(μ ‖ λ^⊗n)`. -/
theorem klDiv_marginal_le_of_disjoint_blocks (μ : Measure (Fin n → α)) [IsProbabilityMeasure μ]
    (lam : Measure α) [IsProbabilityMeasure lam]
    (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x i ↦ x (σ i)) = μ)
    {I R : Finset (Fin n)} (hI_pos : 1 ≤ I.card) (hIR : I.card < R.card)
    (hfin : klDiv (projMarginal R μ) (projMarginal R (Measure.pi fun _ : Fin n ↦ lam)) ≠ ⊤) :
    (klDiv (projMarginal I μ) (projMarginal I (Measure.pi fun _ : Fin n ↦ lam))).toReal ≤
      (I.card : ℝ) / ((R.card : ℝ) - (I.card : ℝ)) *
        (klDiv (projMarginal R μ) (projMarginal R (Measure.pi fun _ : Fin n ↦ lam))).toReal := by
  classical
  let H : Finset (Fin n) → ℝ≥0∞ := fun T ↦
    klDiv (projMarginal T μ) (projMarginal T (Measure.pi fun _ : Fin n ↦ lam))
  let m : ℕ := I.card; let r : ℕ := R.card; let k : ℕ := r / m
  have hk_pos : 0 < k := Nat.div_pos hIR.le hI_pos
  let eR : Fin r ≃ R := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let S : Fin k → Finset (Fin n) := fun j ↦ Finset.univ.image fun t : Fin m ↦
    (eR ⟨j.1 * m + t.1, by
      have h1 : (j.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m j.2
      have h2 : k * m ≤ r := Nat.div_mul_le_self r m; nlinarith [t.2]⟩).1
  have hS_card : ∀ j : Fin k, (S j).card = m := fun j ↦ by
    rw [Finset.card_image_of_injective _ fun t₁ t₂ ht ↦ by
      have hval := congrArg Fin.val (eR.injective (Subtype.ext ht))
      dsimp only at hval; exact Fin.ext (by omega)]; simp
  have hS_disj : Pairwise fun j₁ j₂ : Fin k ↦ Disjoint (S j₁) (S j₂) := fun j₁ j₂ hne ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨t₂, _, hEq⟩
    have hidx := congrArg Fin.val (eR.injective (Subtype.ext hEq)); dsimp only at hidx
    refine hne (Fin.ext ?_)
    rcases lt_trichotomy j₁.1 j₂.1 with h | h | h <;> nlinarith [t₁.2, t₂.2]
  have hsum : (k : ℝ≥0∞) * H I ≤ H R := by
    have h := sum_klDiv_projMarginal_le_of_pairwiseDisjoint μ lam R S hS_disj fun j x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact (eR _).2
    have hterm : ∀ j : Fin k, H (S j) = H I := fun j ↦
      klDiv_projMarginal_eq_of_perm μ lam hperm (hS_card j)
    simpa only [H, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using h
  have hreal : (k : ℝ) * (H I).toReal ≤ (H R).toReal := by
    have htr := ENNReal.toReal_mono hfin hsum
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
  have hk_rp : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hrm_p : (0 : ℝ) < (r : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < r := Nat.cast_lt.mpr hIR; linarith
  have hcoef : (1 : ℝ) / (k : ℝ) ≤ (m : ℝ) / ((r : ℝ) - (m : ℝ)) := by
    rw [div_le_div_iff₀ hk_rp hrm_p]
    have hdiv_lt : (r : ℝ) < ((k : ℝ) + 1) * (m : ℝ) := by
      exact_mod_cast (by
        have hmod := Nat.mod_lt r hI_pos; have heq : m * k + r % m = r := Nat.div_add_mod r m
        nlinarith : r < (k + 1) * m)
    nlinarith
  exact (by rw [one_div, inv_mul_eq_div]; exact (le_div_iff₀' hk_rp).mpr hreal :
      (H I).toReal ≤ ((1 : ℝ) / (k : ℝ)) * (H R).toReal).trans
    (mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg)

/-- Specialization of `klDiv_marginal_le_of_disjoint_blocks` to the prefix block
`R = {i : Fin n | i.1 < r}` of cardinality `r ≤ n`. -/
theorem klDiv_marginal_le_of_first_coords {r : ℕ}
    (μ : Measure (Fin n → α)) [IsProbabilityMeasure μ]
    (lam : Measure α) [IsProbabilityMeasure lam]
    (hperm : ∀ σ : Equiv.Perm (Fin n), μ.map (fun x i ↦ x (σ i)) = μ)
    (hr : r ≤ n) {I : Finset (Fin n)} (hI_pos : 1 ≤ I.card) (hIr : I.card < r)
    (hfin : klDiv (projMarginal (Finset.univ.filter fun i : Fin n ↦ i.1 < r) μ)
      (projMarginal (Finset.univ.filter fun i : Fin n ↦ i.1 < r)
        (Measure.pi fun _ : Fin n ↦ lam)) ≠ ⊤) :
    (klDiv (projMarginal I μ) (projMarginal I (Measure.pi fun _ : Fin n ↦ lam))).toReal ≤
      (I.card : ℝ) / ((r : ℝ) - (I.card : ℝ)) *
        (klDiv (projMarginal (Finset.univ.filter fun i : Fin n ↦ i.1 < r) μ)
          (projMarginal (Finset.univ.filter fun i : Fin n ↦ i.1 < r)
            (Measure.pi fun _ : Fin n ↦ lam))).toReal := by
  have hR_card : (Finset.univ.filter fun i : Fin n ↦ i.1 < r).card = r := by
    let f : Fin r → Fin n := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hr⟩
    rw [show (Finset.univ.filter fun i : Fin n ↦ i.1 < r) = Finset.univ.image f by
        ext i; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩,
      Finset.card_image_of_injective Finset.univ
        fun _ _ hab ↦ Fin.ext (by simpa [f] using congrArg Fin.val hab)]; simp
  simpa only [hR_card] using
    klDiv_marginal_le_of_disjoint_blocks μ lam hperm hI_pos (by rwa [hR_card]) hfin

end MarginalKL

end RelativeEntropy

end Papers.arxiv_2310_02899
