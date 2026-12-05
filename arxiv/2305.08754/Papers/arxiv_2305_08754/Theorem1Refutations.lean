module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Qua Nguyen, Taejoon Kim, "On the
   Stability of Approximate Message Passing with Independent Measurement Ensembles",
   arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2305_08754.AMPAlgorithm
public import Papers.arxiv_2305_08754.ControlledFunctions
public import Papers.arxiv_2305_08754.EmpiricalStatistics
public import Papers.arxiv_2305_08754.GaussianControlled
public import Papers.arxiv_2305_08754.MeasurementMatrix
public import Papers.arxiv_2305_08754.SingleMatrixSE
public import Papers.arxiv_2305_08754.SubspaceConditioning
public import Papers.arxiv_2305_08754.TriangularArraySLLN
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexamples to Literal Theorem 1 (Discontinuous, Non-i.i.d., and Conditioning Collapse)

This module formalizes three counterexamples showing that literal Theorem 1 (`MainResult.tex`
lines 157–220) fails across parts (a)–(d) under all Sections I–III standing
hypotheses (`arXiv:2305.08754v4`) — see `ParetoCounterexample` for the smooth controlled Pareto
counterexample (`theorem1_pareto_smooth_controlled_counterexample`) and joint non-vacuity witness
(`exists_standing_hypotheses_joint_inhabited`):

1. `theorem1_rademacher_discontinuous_counterexample`: refutes Theorem 1(d) (`b:b`) for a
   discontinuous Borel measurable controlled test function $\phi_b = \mathbf{1}_S$ at $t = 0$, even
   for i.i.d. Rademacher $\mathbf{A} \in \mathcal{I}$ and $\sigma_0 = 1$.
2. `theorem1_gaussian_noniid_step1_counterexample`: refutes Theorem 1(d) (`b:b`, `MainResult.tex`
   line 219) i.i.d. $(\widetilde{Z}_0, \widetilde{Z}_1)$ claim at $t = 1$ even for i.i.d. Gaussian
   $\mathbf{A} \in \mathcal{I} \cap \mathcal{R}$ and order-2 pseudo-Lipschitz $\phi_b(b_0,b_1,w)
   = b_0 b_1$.
3. `theorem1_rademacher_cond_F10_collapse_counterexample`: refutes Theorem 1(a) (`eq:h1`, Step 2a)
   conditioning on $\mathcal{F}_{1,0}$ for i.i.d. Rademacher $\mathbf{A} \in \mathcal{I}$ with
   ternary-unique $\mathbf{q}^0$.
-/

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure rademacherMeasure_eq rademacherMeasure_singleton
  integral_rademacherMeasure integrable_rademacherMeasure integral_id_rademacherMeasure
  integral_sq_gaussianReal integral_withDensity_ofReal)
open scoped ENNReal Matrix NNReal Topology

public section

/-! ### Shared Infinite-Product Probability Infrastructure -/

/-- Coordinate evaluation `Function.eval i` preserves `Measure.infinitePi μ`. -/
theorem measurePreserving_eval_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) :
    MeasurePreserving (Function.eval i) (Measure.infinitePi μ) (μ i) := by
  refine ⟨measurable_pi_apply i, ?_⟩
  have h1 : (Function.eval i : ((k : ι) → X k) → X i) =
      (fun g : (k : ({i} : Finset ι)) → X k.1 ↦ g ⟨i, Finset.mem_singleton_self i⟩) ∘
        ({i} : Finset ι).restrict := by
    ext f; rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply _) (Finset.measurable_restrict {i}),
    Measure.infinitePi_map_restrict μ]
  exact (measurePreserving_eval (fun k : ({i} : Finset ι) ↦ μ k.1)
    ⟨i, Finset.mem_singleton_self i⟩).map_eq

/-- Preimages of measurable sets under mutually independent random variables form an `iIndepSet`
family. -/
theorem iIndepFun.iIndepSet_preimage {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : (i : ι) → Ω → β i}
    (hf : iIndepFun f P) {A : (i : ι) → Set (β i)} (hA : ∀ i, MeasurableSet (A i)) :
    iIndepSet (fun i ↦ f i ⁻¹' A i) P := by
  rw [iIndepSet_iff_iIndep]
  simp_rw [Set.preimage, MeasurableSpace.generateFrom_singleton]
  rw [← @iIndepFun_iff_iIndep _ _ _ _ (fun _ ↦ ⊤)]
  refine hf.comp (mγ := fun _ ↦ ⊤) (fun i x ↦ x ∈ A i) fun i s _ ↦ ?_
  by_cases hT : True ∈ s <;> by_cases hF : False ∈ s
  · convert MeasurableSet.univ; ext x; by_cases hx : x ∈ A i <;> simp [hx, hT, hF]
  · convert hA i; ext x; by_cases hx : x ∈ A i <;> simp [hx, hT, hF]
  · convert (hA i).compl; ext x; by_cases hx : x ∈ A i <;> simp [hx, hT, hF]
  · convert MeasurableSet.empty; ext x; by_cases hx : x ∈ A i <;> simp [hx, hT, hF]

/-- Shared probability space carrying independent Rademacher signal `x₀(N)` and noise `w(N)`
arrays across all dimensions `N : ℕ`. -/
abbrev RadXWOmega : Type := (N : ℕ) → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)

private noncomputable def radP (N : ℕ) : Measure (Fin (N + 1) → ℝ) :=
  Measure.pi fun _ : Fin (N + 1) ↦ rademacherMeasure

private instance instIsProbabilityMeasure_radP (N : ℕ) : IsProbabilityMeasure (radP N) := by
  dsimp [radP]; infer_instance

/-- Shared infinite-product Rademacher probability measure on `RadXWOmega`. -/
noncomputable def radXWP : Measure RadXWOmega :=
  Measure.infinitePi fun N ↦ (radP N).prod (radP N)

private instance instIsProbabilityMeasure_radXWP : IsProbabilityMeasure radXWP := by
  dsimp [radXWP]; infer_instance

/-- `radXWP` is a probability measure on `RadXWOmega`. -/
theorem isProbabilityMeasure_radXWP : IsProbabilityMeasure radXWP := instIsProbabilityMeasure_radXWP

private lemma radP_iIndep_and_laws {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (N : ℕ) {f : Ω₀ → Fin (N + 1) → ℝ}
    (hmp : MeasurePreserving f P₀ (radP N)) :
    iIndepFun (fun j : Fin (N + 1) ↦ fun ω ↦ f ω j) P₀ ∧
    (∀ j : Fin (N + 1), HasLaw (fun ω ↦ f ω j) rademacherMeasure P₀) := by
  have hm (j : Fin (N + 1)) : AEMeasurable (fun ω ↦ f ω j) P₀ :=
    ((measurable_pi_apply j).comp hmp.measurable).aemeasurable
  have hlaw (j : Fin (N + 1)) : HasLaw (fun ω ↦ f ω j) rademacherMeasure P₀ := by
    refine ⟨hm j, ?_⟩
    rw [show (fun ω ↦ f ω j) = (fun x : Fin (N + 1) → ℝ ↦ x j) ∘ f from rfl,
      ← Measure.map_map (measurable_pi_apply j) hmp.measurable, hmp.map_eq]
    dsimp only [radP]
    exact (measurePreserving_eval _ j).map_eq
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map hm).mpr ?_, hlaw⟩
  rw [show (fun ω (j : Fin (N + 1)) ↦ f ω j) = f from rfl, hmp.map_eq]
  exact congrArg Measure.pi (funext fun j ↦ (hlaw j).map_eq.symm)

private lemma radP_ae_pm_and_empirical {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (f : (N : ℕ) → Ω₀ → Fin (N + 1) → ℝ)
    (hmp : ∀ N, MeasurePreserving (f N) P₀ (radP N)) :
    ∀ᵐ ω ∂P₀,
      (∀ N j, f N ω j = -1 ∨ f N ω j = 1) ∧
      (∀ ψ : ℝ → ℝ, Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ j : Fin (N + 1), ψ (f N ω j))
        atTop (𝓝 (∫ x : ℝ, ψ x ∂rademacherMeasure))) ∧
      (∀ ψ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun N : ℕ ↦ ∫ x : ℝ, ψ x ∂empiricalDist (f N ω))
          atTop (𝓝 (∫ x : ℝ, ψ x ∂rademacherMeasure))) := by
  have hlaws (N : ℕ) := radP_iIndep_and_laws N (hmp N)
  have hcoord_mp (N : ℕ) (j : Fin (N + 1)) :
      MeasurePreserving (fun ω ↦ f N ω j) P₀ rademacherMeasure :=
    (measurePreserving_eval (fun _ : Fin (N + 1) ↦ rademacherMeasure) j).comp (hmp N)
  have hae_pm_single (N : ℕ) (j : Fin (N + 1)) : ∀ᵐ ω ∂P₀, f N ω j = -1 ∨ f N ω j = 1 := by
    have hr : ∀ᵐ x ∂rademacherMeasure, x = -1 ∨ x = 1 := by
      rw [ae_iff, rademacherMeasure_eq]; simp
    exact (hcoord_mp N j).quasiMeasurePreserving.ae hr
  have hae_pm : ∀ᵐ ω ∂P₀, ∀ N j, f N ω j = -1 ∨ f N ω j = 1 :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun j ↦ hae_pm_single N j
  let X (n m : ℕ) (ω : Ω₀) : ℝ :=
    if h : 0 < n ∧ m < n then
      f (n - 1) ω ⟨m, by omega⟩
    else 0
  have hind (n : ℕ) : iIndepFun ((Finset.range n).restrict (X n)) P₀ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.range_zero]
      refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s sets _ ↦ ?_
      rcases Finset.eq_empty_or_nonempty s with rfl | ⟨⟨x, hx⟩, _⟩
      · simp
      · simp at hx
    · let g : {m // m ∈ Finset.range n} → Fin (n - 1 + 1) :=
        fun m ↦ ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩
      have hinj : Function.Injective g := fun a b h ↦ Subtype.ext (Fin.mk.inj h)
      exact ((hlaws (n - 1)).1.precomp hinj).congr fun m ↦ .of_forall fun ω ↦ by
        have hm : m.1 < n := Finset.mem_range.mp m.2
        simp [X, g, hn, hm]
  have hmeas (n m : ℕ) (hm : m < n) : AEStronglyMeasurable (X n m) P₀ := by
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hm
    have heq : X n m = fun ω ↦ f (n - 1) ω ⟨m, by omega⟩ := funext fun ω ↦ by simp [X, hn, hm]
    rw [heq]
    exact ((hlaws (n - 1)).2 ⟨m, by omega⟩).aemeasurable.aestronglyMeasurable
  have hmean (n m : ℕ) (hm : m < n) : ∫ ω, X n m ω ∂P₀ = 0 := by
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hm
    have heq : X n m = fun ω ↦ f (n - 1) ω ⟨m, by omega⟩ := funext fun ω ↦ by simp [X, hn, hm]
    have hmp := hcoord_mp (n - 1) ⟨m, by omega⟩
    have hc : Continuous (fun x : ℝ ↦ x) := continuous_id
    rw [heq]
    have h1 : ∫ ω, f (n - 1) ω ⟨m, by omega⟩ ∂P₀ = ∫ x : ℝ, x ∂rademacherMeasure := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
    exact h1.trans integral_id_rademacherMeasure
  have hint (n m : ℕ) (hm : m < n) : Integrable (fun ω ↦ |X n m ω| ^ (2 + (1 / 2 : ℝ))) P₀ := by
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hm
    have heq : X n m = fun ω ↦ f (n - 1) ω ⟨m, by omega⟩ := funext fun ω ↦ by simp [X, hn, hm]
    simp_rw [heq]
    exact (hcoord_mp (n - 1) ⟨m, by omega⟩).integrable_comp_of_integrable
      (g := fun x : ℝ ↦ |x| ^ (2 + (1 / 2 : ℝ))) (integrable_rademacherMeasure _)
  have hmom : ∀ᶠ (n : ℕ) in atTop,
      (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n,
        ∫ ω, |X n m ω| ^ (2 + (1 / 2 : ℝ)) ∂P₀ ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn : 0 < n := hn1
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hterm (m : ℕ) (hm : m ∈ Finset.range n) :
        ∫ ω, |X n m ω| ^ (2 + (1 / 2 : ℝ)) ∂P₀ = 1 := by
      have hml : m < n := Finset.mem_range.mp hm
      have heq : X n m = fun ω ↦ f (n - 1) ω ⟨m, by omega⟩ := funext fun ω ↦ by simp [X, hn, hml]
      have hmp := hcoord_mp (n - 1) ⟨m, by omega⟩
      have hc : Continuous (fun x : ℝ ↦ |x| ^ (2 + (1 / 2 : ℝ))) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
      simp_rw [heq]
      rw [show (∫ ω, |f (n - 1) ω ⟨m, by omega⟩| ^ (2 + (1 / 2 : ℝ)) ∂P₀) =
          ∫ x : ℝ, |x| ^ (2 + (1 / 2 : ℝ)) ∂rademacherMeasure by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable],
        integral_rademacherMeasure]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hnp.ne']
  have hslln := ae_tendsto_inv_mul_sum_zero_of_avg_moment_le_const (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hind hmeas hmean hint hmom
  filter_upwards [hae_pm, hslln] with ω hpm hmean0
  have hvec_mean : Tendsto (fun N : ℕ ↦ vecMean (f N ω)) atTop (𝓝 0) := by
    refine (hmean0.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [vecMean_def, ← Fin.sum_univ_eq_sum_range (fun m ↦ X (N + 1) m ω) (N + 1)]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [X, j.isLt]
  have hψ : ∀ ψ : ℝ → ℝ, Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ j : Fin (N + 1), ψ (f N ω j))
      atTop (𝓝 (∫ x : ℝ, ψ x ∂rademacherMeasure)) := fun ψ ↦ by
    have hlin (N : ℕ) (j : Fin (N + 1)) :
        ψ (f N ω j) = (ψ 1 + ψ (-1)) / 2 + ((ψ 1 - ψ (-1)) / 2) * f N ω j := by
      rcases hpm N j with h | h <;> rw [h] <;> ring
    have hrew (N : ℕ) : (N + 1 : ℝ)⁻¹ * ∑ j : Fin (N + 1), ψ (f N ω j) =
        (ψ 1 + ψ (-1)) / 2 + ((ψ 1 - ψ (-1)) / 2) * vecMean (f N ω) := by
      have hNp : (N + 1 : ℝ) ≠ 0 := by positivity
      simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      rw [vecMean_def]; push_cast; field_simp [hNp]
    simp_rw [hrew]
    rw [integral_rademacherMeasure, smul_eq_mul, smul_eq_mul,
      show (1 / 2 : ℝ) * ψ (-1) + (1 / 2 : ℝ) * ψ 1 = (ψ 1 + ψ (-1)) / 2 +
        ((ψ 1 - ψ (-1)) / 2) * 0 by ring]
    exact tendsto_const_nhds.add (hvec_mean.const_mul ((ψ 1 - ψ (-1)) / 2))
  refine ⟨hpm, hψ, fun φ ↦ ?_⟩
  have heq (N : ℕ) : ∫ x, φ x ∂empiricalDist (f N ω) =
      (N + 1 : ℝ)⁻¹ * ∑ j : Fin (N + 1), φ (f N ω j) := by
    have h := integral_empiricalDist (Nat.succ_pos N) (f N ω) (f := (φ : ℝ → ℝ))
      φ.continuous.measurable
    push_cast at h; exact h
  simp_rw [heq]; exact hψ φ

/-- Rademacher signal/noise standing properties on `P₀.prod radXWP`. -/
theorem prod_radXW_props {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] :
    let P := P₀.prod radXWP
    let x₀ : (N : ℕ) → Ω₀ × RadXWOmega → Fin (N + 1) → ℝ := fun N ω ↦ (ω.2 N).1
    let w : (N : ℕ) → Ω₀ × RadXWOmega → Fin (N + 1) → ℝ := fun N ω ↦ (ω.2 N).2
    (∀ N, iIndepFun (fun j ω ↦ x₀ N ω j) P) ∧
    (∀ N j, HasLaw (fun ω ↦ x₀ N ω j) rademacherMeasure P) ∧
    (∀ N, iIndepFun (fun i ω ↦ w N ω i) P) ∧
    (∀ N i, HasLaw (fun ω ↦ w N ω i) rademacherMeasure P) ∧
    (∀ᵐ ω ∂P,
      (∀ N j, x₀ N ω j = -1 ∨ x₀ N ω j = 1) ∧
      (∀ N i, w N ω i = -1 ∨ w N ω i = 1) ∧
      (∀ ψ : ℝ → ℝ,
        Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ j : Fin (N + 1), ψ (x₀ N ω j))
          atTop (𝓝 (∫ x : ℝ, ψ x ∂rademacherMeasure)) ∧
        Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ i : Fin (N + 1), ψ (w N ω i))
          atTop (𝓝 (∫ x : ℝ, ψ x ∂rademacherMeasure))) ∧
      (∀ ψ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun N : ℕ ↦ ∫ x : ℝ, ψ x ∂empiricalDist (x₀ N ω))
          atTop (𝓝 (∫ x : ℝ, ψ x ∂rademacherMeasure))) ∧
      (∀ ψ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun N : ℕ ↦ ∫ x : ℝ, ψ x ∂empiricalDist (w N ω))
          atTop (𝓝 (∫ x : ℝ, ψ x ∂rademacherMeasure)))) := by
  intro P x₀ w
  have hx_mp (N : ℕ) : MeasurePreserving (x₀ N) P (radP N) :=
    measurePreserving_fst.comp ((measurePreserving_eval_infinitePi _ N).comp measurePreserving_snd)
  have hw_mp (N : ℕ) : MeasurePreserving (w N) P (radP N) :=
    measurePreserving_snd.comp ((measurePreserving_eval_infinitePi _ N).comp measurePreserving_snd)
  have hxp := radP_ae_pm_and_empirical x₀ hx_mp
  have hwp := radP_ae_pm_and_empirical w hw_mp
  refine ⟨fun N ↦ (radP_iIndep_and_laws N (hx_mp N)).1,
    fun N j ↦ (radP_iIndep_and_laws N (hx_mp N)).2 j,
    fun N ↦ (radP_iIndep_and_laws N (hw_mp N)).1,
    fun N i ↦ (radP_iIndep_and_laws N (hw_mp N)).2 i, ?_⟩
  filter_upwards [hxp, hwp] with ω ⟨h1x, h2x, h3x⟩ ⟨h1w, h2w, h3w⟩
  exact ⟨h1x, h1w, fun ψ ↦ ⟨h2x ψ, h2w ψ⟩, h3x, h3w⟩

private lemma iIndepFun_comp_measurePreserving
    {Ω Ω₀ ι : Type*} [Finite ι] [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {X : (i : ι) → Ω₀ → β i}
    (hX : iIndepFun X P₀) (hXm : ∀ i, Measurable (X i))
    {proj : Ω → Ω₀} (hmp : MeasurePreserving proj P P₀) :
    iIndepFun (fun i ω ↦ X i (proj ω)) P := by
  have := Fintype.ofFinite ι
  have hmeas (i : ι) : AEMeasurable (fun ω ↦ X i (proj ω)) P :=
    ((hXm i).comp hmp.measurable).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map hmeas).mpr ?_
  have hm1 : Measurable (fun x : Ω₀ ↦ fun i ↦ X i x) := measurable_pi_iff.mpr hXm
  have hmap : P.map (fun ω i ↦ X i (proj ω)) = P₀.map (fun x i ↦ X i x) := by
    rw [show (fun ω i ↦ X i (proj ω)) = (fun x i ↦ X i x) ∘ proj from rfl,
      ← Measure.map_map hm1 hmp.measurable, hmp.map_eq]
  rw [hmap, (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hXm i).aemeasurable).mp hX]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [show (fun ω ↦ X i (proj ω)) = X i ∘ proj from rfl,
    ← Measure.map_map (hXm i) hmp.measurable, hmp.map_eq]

/-- Pullback of `IsIndependentMeasurementMatrix` along a `MeasurePreserving` projection. -/
theorem isIndependentMeasurementMatrix_comp_measurePreserving
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    {n N : ℕ} {α M : ℝ} {B : Ω₀ → Matrix (Fin n) (Fin N) ℝ}
    (hB : IsIndependentMeasurementMatrix P₀ α M B)
    (hBm : ∀ i j, Measurable (fun x ↦ B x i j))
    {proj : Ω → Ω₀} (hmp : MeasurePreserving proj P P₀) :
    IsIndependentMeasurementMatrix P α M (fun ω ↦ B (proj ω)) := by
  have hint_eq (g : Ω₀ → ℝ) (hg : Measurable g) : ∫ ω, g (proj ω) ∂P = ∫ x, g x ∂P₀ := by
    have hmap : P.map proj = P₀ := hmp.map_eq
    have hga : AEStronglyMeasurable g (P.map proj) := hmap ▸ hg.aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hga, hmap]
  refine ⟨fun i j ↦ ((hBm i j).comp hmp.measurable).aestronglyMeasurable, ?_,
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact iIndepFun_comp_measurePreserving hB.2.1 (fun p ↦ hBm p.1 p.2) hmp
  · exact (hint_eq (fun x ↦ B x i j) (hBm i j)).trans (hB.2.2.1 i j)
  · exact (hint_eq (fun x ↦ (B x i j) ^ 2) ((hBm i j).pow_const 2)).trans (hB.2.2.2.1 i j)
  · refine ⟨hmp.integrable_comp_of_integrable (hB.2.2.2.2 i j).1, ?_⟩
    exact (hint_eq (fun x ↦ |B x i j| ^ (2 + 2 * α))
      ((continuous_abs.measurable.comp (hBm i j)).pow_const _)).le.trans (hB.2.2.2.2 i j).2

private lemma isOrthogonallyInvariantMatrix_comp_measurePreserving
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀}
    {n N : ℕ} {B : Ω₀ → Matrix (Fin n) (Fin N) ℝ}
    (hB : IsOrthogonallyInvariantMatrix P₀ B) (hBm : Measurable B)
    {proj : Ω → Ω₀} (hmp : MeasurePreserving proj P P₀) :
    IsOrthogonallyInvariantMatrix P (fun ω ↦ B (proj ω)) := fun U V ↦ by
  let f : Matrix (Fin n) (Fin N) ℝ → Matrix (Fin n) (Fin N) ℝ := fun M ↦
    (U : Matrix (Fin n) (Fin n) ℝ) * M * (V : Matrix (Fin N) (Fin N) ℝ)
  have hf : Measurable f :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hm₁ : AEMeasurable (fun ω ↦ f (B (proj ω))) P :=
    (hf.comp (hBm.comp hmp.measurable)).aemeasurable
  have hm₂ : AEMeasurable (fun ω ↦ B (proj ω)) P := (hBm.comp hmp.measurable).aemeasurable
  refine ⟨hm₁, hm₂, ?_⟩
  rw [show (fun ω ↦ f (B (proj ω))) = (f ∘ B) ∘ proj from rfl,
    ← Measure.map_map (hf.comp hBm) hmp.measurable, hmp.map_eq,
    show (fun ω ↦ B (proj ω)) = B ∘ proj from rfl,
    ← Measure.map_map hBm hmp.measurable, hmp.map_eq]
  exact (hB U V).map_eq

/-- Independence across matrix rows for any `IsIndependentMeasurementMatrix`. -/
theorem iIndepFun_matrix_rows_ref {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} {α M : ℝ} {A : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hA : IsIndependentMeasurementMatrix P α M A) :
    iIndepFun (fun i : Fin n ↦ fun ω j ↦ A ω i j) P := by
  let ν : Fin n × Fin N → Measure ℝ := fun p ↦ P.map (fun ω ↦ A ω p.1 p.2)
  have hae (q : Fin n × Fin N) : AEMeasurable (fun ω ↦ A ω q.1 q.2) P := (hA.1 q.1 q.2).aemeasurable
  have : ∀ q, IsProbabilityMeasure (ν q) := fun q ↦ ⟨by rw [Measure.map_apply_of_aemeasurable
    (hae q) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin N ↦ ℝ)
    (Equiv.sigmaEquivProd (Fin n) (Fin N))).symm.trans (MeasurableEquiv.piCurry fun _ _ ↦ ℝ)
  have hmpe : MeasurePreserving e (Measure.pi ν) (Measure.pi fun i : Fin n ↦ Measure.pi
      fun j : Fin N ↦ ν (i, j)) := (TauCeti.measurePreserving_piCurry fun i j ↦ ν (i, j)).comp
    ((MeasureTheory.measurePreserving_piCongrLeft ν
      (Equiv.sigmaEquivProd (Fin n) (Fin N))).symm _)
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ AEMeasurable.of_eval fun j ↦ hae (i, j)).mpr ?_
  rw [show (fun ω (i : Fin n) (j : Fin N) ↦ A ω i j) =
      e ∘ (fun ω (q : Fin n × Fin N) ↦ A ω q.1 q.2) from rfl,
    ← e.measurable.aemeasurable.map_map_of_aemeasurable (AEMeasurable.of_eval hae),
    hA.2.1.map_fun_eq_pi_map hae, hmpe.map_eq]
  exact congrArg Measure.pi (funext fun i ↦ (hA.2.1.precomp (g := fun j ↦ (i, j))
    (fun _ _ h ↦ (Prod.mk.injEq i _ i _).mp h |>.2)).map_fun_eq_pi_map (fun j ↦ hae (i, j))
    |>.symm)

/-- Coordinate projections on a product probability measure are independent. -/
theorem indepFun_prod_fst_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) Prod.snd (P₁.prod P₂) := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ ?_
  have h1 : (Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := by ext; simp
  have h2 : (Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' s = s ×ˢ Set.univ := by ext; simp
  have h3 : (Prod.snd : Ω₁ × Ω₂ → Ω₂) ⁻¹' t = Set.univ ×ˢ t := by ext; simp
  rw [h1, h2, h3]; simp only [Measure.prod_prod, measure_univ, mul_one, one_mul]

/-- Pullback of `IndepFun` along a `MeasurePreserving` map. -/
theorem indepFun_comp_measurePreserving
    {Ω Ω₀ α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {P₀ : Measure Ω₀}
    {f : Ω₀ → α} {g : Ω₀ → β} (h : IndepFun f g P₀) (hf : Measurable f) (hg : Measurable g)
    {proj : Ω → Ω₀} (hmp : MeasurePreserving proj P P₀) :
    IndepFun (fun ω ↦ f (proj ω)) (fun ω ↦ g (proj ω)) P := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ ?_
  have h1 : (fun ω ↦ f (proj ω)) ⁻¹' s ∩ (fun ω ↦ g (proj ω)) ⁻¹' t =
      proj ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := rfl
  rw [h1, hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    h.measure_inter_preimage_eq_mul s t hs ht,
    show (fun ω ↦ f (proj ω)) ⁻¹' s = proj ⁻¹' (f ⁻¹' s) from rfl,
    show (fun ω ↦ g (proj ω)) ⁻¹' t = proj ⁻¹' (g ⁻¹' t) from rfl,
    hmp.measure_preimage (hf hs).nullMeasurableSet,
    hmp.measure_preimage (hg ht).nullMeasurableSet]

/-- Mutual independence of any measurable function of `ω.1` from `(x₀ N, w N)`, and of `x₀ N`
from `w N`, on `P₀.prod radXWP`. -/
theorem prod_radXW_indepFun {Ω₀ α : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (N : ℕ) {B : Ω₀ → α} (hB : Measurable B) :
    IndepFun (fun ω : Ω₀ × RadXWOmega ↦ B ω.1)
      (fun ω : Ω₀ × RadXWOmega ↦ ((ω.2 N).1, (ω.2 N).2)) (P₀.prod radXWP) ∧
    IndepFun (fun ω : Ω₀ × RadXWOmega ↦ (ω.2 N).1)
      (fun ω : Ω₀ × RadXWOmega ↦ (ω.2 N).2) (P₀.prod radXWP) := by
  refine ⟨(indepFun_prod_fst_snd P₀ radXWP).comp hB (measurable_pi_apply N), ?_⟩
  have hmp : MeasurePreserving (fun ω : Ω₀ × RadXWOmega ↦ ω.2 N) (P₀.prod radXWP)
      ((radP N).prod (radP N)) :=
    (measurePreserving_eval_infinitePi _ N).comp measurePreserving_snd
  exact indepFun_comp_measurePreserving (indepFun_prod_fst_snd (radP N) (radP N))
    measurable_fst measurable_snd hmp

/-- Second moment $\mathbb{E}[(c Z)^2] = c^2$ on `(gaussianReal 0 1).prod rademacherMeasure`. -/
theorem integral_sq_mul_fst_rademacher (c : ℝ) :
    ∫ q : ℝ × ℝ, (c * q.1) ^ 2 ∂((gaussianReal 0 1).prod rademacherMeasure) = c ^ 2 := by
  have hp := integral_prod_mul (μ := gaussianReal 0 1) (ν := rademacherMeasure)
    (fun z : ℝ ↦ c ^ 2 * z ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
  simp only [mul_one] at hp
  rw [show (fun q : ℝ × ℝ ↦ (c * q.1) ^ 2) = fun q ↦ c ^ 2 * q.1 ^ 2 by ext q; ring,
    hp, integral_const_mul, show ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 by
      simpa using integral_sq_gaussianReal 0 1,
    integral_const, probReal_univ, one_smul, mul_one, mul_one]

/-- Second moment $\mathbb{E}[(c Z + Y)^2] = c^2 + 1$ for `Z ~ N(0, 1)` and independent
Rademacher `Y`. -/
theorem integral_sq_add_rademacher (c : ℝ) :
    ∫ q : ℝ × ℝ, (c * q.1 + q.2) ^ 2 ∂((gaussianReal 0 1).prod rademacherMeasure) = c ^ 2 + 1 := by
  let μ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod rademacherMeasure
  have h1m : Integrable (fun q : ℝ × ℝ ↦ c ^ 2 * q.1 ^ 2) μ := by
    have hg : Integrable (fun z : ℝ ↦ c ^ 2 * z ^ 2) (gaussianReal 0 1) :=
      ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
        (memLp_id_gaussianReal 2)).const_mul (c ^ 2)
    simpa [mul_one] using hg.mul_prod (integrable_const (1 : ℝ) : Integrable _ rademacherMeasure)
  have h2m : Integrable (fun q : ℝ × ℝ ↦ (2 * c * q.1) * q.2) μ :=
    ((memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).const_mul (2 * c)).mul_prod
      (integrable_rademacherMeasure fun y : ℝ ↦ y)
  have h3m : Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2) μ := by
    simpa [one_mul] using (integrable_const (1 : ℝ) : Integrable _ (gaussianReal 0 1)).mul_prod
      (integrable_rademacherMeasure (fun y : ℝ ↦ y ^ 2))
  have hexp : (fun q : ℝ × ℝ ↦ (c * q.1 + q.2) ^ 2) =
      (fun q : ℝ × ℝ ↦ c ^ 2 * q.1 ^ 2) + (fun q : ℝ × ℝ ↦ (2 * c * q.1) * q.2) +
        (fun q : ℝ × ℝ ↦ q.2 ^ 2) := by ext q; simp only [Pi.add_apply]; ring
  have hint_eq : ∫ q : ℝ × ℝ, (c * q.1 + q.2) ^ 2 ∂μ =
      (∫ q : ℝ × ℝ, c ^ 2 * q.1 ^ 2 ∂μ) + (∫ q : ℝ × ℝ, (2 * c * q.1) * q.2 ∂μ) +
        ∫ q : ℝ × ℝ, q.2 ^ 2 ∂μ :=
    (congrArg (integral μ) hexp).trans
      ((integral_add (h1m.add h2m) h3m).trans (congrArg (· + _) (integral_add h1m h2m)))
  have i1 : ∫ q : ℝ × ℝ, c ^ 2 * q.1 ^ 2 ∂μ = c ^ 2 := by
    simpa only [mul_pow] using integral_sq_mul_fst_rademacher c
  have i2 : ∫ q : ℝ × ℝ, (2 * c * q.1) * q.2 ∂μ = 0 := by
    rw [integral_prod_mul (μ := gaussianReal 0 1) (ν := rademacherMeasure)
      (fun z : ℝ ↦ 2 * c * z) (fun y : ℝ ↦ y), integral_id_rademacherMeasure, mul_zero]
  have i3 : ∫ q : ℝ × ℝ, q.2 ^ 2 ∂μ = 1 := by
    have hp := integral_prod_mul (μ := gaussianReal 0 1) (ν := rademacherMeasure)
      (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y ^ 2)
    simp only [one_mul] at hp
    rw [hp, integral_const, probReal_univ, one_smul, one_mul]
    simp [integral_rademacherMeasure]; norm_num
  change ∫ q : ℝ × ℝ, (c * q.1 + q.2) ^ 2 ∂μ = c ^ 2 + 1
  rw [hint_eq, i1, i2, i3, add_zero]

private lemma measureVariance_rademacherMeasure : measureVariance rademacherMeasure = 1 := by
  rw [measureVariance_def, measureMean_def, integral_id_rademacherMeasure]
  simp only [sub_zero, integral_rademacherMeasure]; norm_num

private lemma infinitePi_rad_ae_pm :
    let P_mat (N : ℕ) : Measure (Fin (N + 1) × Fin (N + 1) → ℝ) :=
      Measure.pi fun _ : Fin (N + 1) × Fin (N + 1) ↦ rademacherMeasure
    ∀ᵐ ω ∂((Measure.infinitePi P_mat).prod radXWP),
      ∀ (N : ℕ) (i j : Fin (N + 1)), ω.1 N (i, j) = -1 ∨ ω.1 N (i, j) = 1 := by
  intro P_mat
  exact ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
    have hmp : MeasurePreserving (fun ω ↦ ω.1 N (i, j)) ((Measure.infinitePi P_mat).prod radXWP)
        rademacherMeasure :=
      (measurePreserving_eval _ (i, j)).comp
        ((measurePreserving_eval_infinitePi P_mat N).comp measurePreserving_fst)
    have hr : ∀ᵐ x ∂rademacherMeasure, x = -1 ∨ x = 1 := by
      rw [ae_iff, rademacherMeasure_eq]; simp
    exact hmp.quasiMeasurePreserving.ae hr

private lemma measurable_scaled_mat_eval {c : ℝ} (N : ℕ) :
    Measurable (fun (z : (k : ℕ) → Fin (k + 1) × Fin (k + 1) → ℝ) ↦
      (Matrix.of fun i j : Fin (N + 1) ↦ c * z N (i, j))) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply N))

/-! ### Counterexample 1: Discontinuous Measurable Controlled $\phi_b$ for Rademacher
$\mathbf{A} \in \mathcal{I}$ -/

/-- Counterexample 1 refuting literal Theorem 1(d) (`b:b`, `MainResult.tex:206-209`) at `t = 0`:
under ALL Sections I–III standing hypotheses with i.i.d. Rademacher `A ∈ I`, `n = N + 1` (`ρ = 1`),
`q₀ = 1` (`σ₀ = 1`), i.i.d. Rademacher `x₀, w`, and smooth linear `f, g`, there exists a Borel
measurable bounded (hence controlled) function `φ_b : (Fin 2 → ℝ) → ℝ` whose AMP empirical average
at `t = 0` equals `1` a.s., while the Gaussian state-evolution expectation equals `0 ≠ 1`. -/
theorem theorem1_rademacher_discontinuous_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n N_dim : ℕ → ℕ) (ρ α M σ₀ C_q : ℝ)
      (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
      (q₀ : (N : ℕ) → Fin (N_dim N) → ℝ)
      (x₀ : (N : ℕ) → Ω → Fin (N_dim N) → ℝ)
      (w : (N : ℕ) → Ω → Fin (n N) → ℝ)
      (f g : ℕ → ℝ → ℝ → ℝ) (μ_X0 μ_W : Measure ℝ)
      (φ_b : (Fin 2 → ℝ) → ℝ),
      0 < ρ ∧ 1 < α ∧ 0 < σ₀ ∧ Tendsto n atTop atTop ∧ Tendsto N_dim atTop atTop ∧
      (∀ N, 0 < n N ∧ 0 < N_dim N ∧ (n N : ℝ) / (N_dim N : ℝ) = ρ) ∧
      (∀ N, IsIndependentMeasurementMatrix P α M (A N)) ∧
      Tendsto (fun N ↦ vecSecondMoment (q₀ N) / ρ) atTop (𝓝 (σ₀ ^ 2)) ∧
      (∀ N, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q) ∧
      IsProbabilityMeasure μ_X0 ∧ IsProbabilityMeasure μ_W ∧
      measureMean μ_X0 = 0 ∧ measureVariance μ_X0 = 1 ∧
      measureMean μ_W = 0 ∧ measureVariance μ_W = 1 ∧
      (∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
        Integrable (fun x ↦ ψ ![x]) μ_X0 ∧ Integrable (fun y ↦ ψ ![y]) μ_W) ∧
      (∀ N, iIndepFun (fun j ω ↦ x₀ N ω j) P ∧
        ∀ j, HasLaw (fun ω ↦ x₀ N ω j) μ_X0 P) ∧
      (∀ N, iIndepFun (fun i ω ↦ w N ω i) P ∧
        ∀ i, HasLaw (fun ω ↦ w N ω i) μ_W P) ∧
      (∀ N, IndepFun (A N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧ IndepFun (x₀ N) (w N) P) ∧
      (∀ t : ℕ, (∀ y, Differentiable ℝ (fun z ↦ f t z y)) ∧
        (∀ y, Differentiable ℝ (fun z ↦ g t z y)) ∧
        IsControlledFunction (fun p : Fin 2 → ℝ ↦ f t (p 0) (p 1)) ∧
        IsControlledFunction (fun p : Fin 2 → ℝ ↦ g t (p 0) (p 1))) ∧
      (∀ t : ℕ, 0 < seSigma σ₀ ρ μ_X0 μ_W f g t ∧ 0 < seTau σ₀ ρ μ_X0 μ_W f g t) ∧
      Measurable φ_b ∧ IsControlledFunction φ_b ∧
      (∀ᵐ ω ∂P,
        (∀ ψ : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (x₀ N ω))
            atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_X0))) ∧
        (∀ ψ : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (w N ω))
            atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_W))) ∧
        Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
          φ_b (ampVecU ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 i)) atTop (𝓝 1) ∧
        ¬ Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
          φ_b (ampVecU ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 i)) atTop
          (𝓝 (∫ q : ℝ × ℝ, φ_b ![seSigma σ₀ ρ μ_X0 μ_W f g 0 * q.1, q.2]
            ∂((gaussianReal 0 1).prod μ_W)))) ∧
      (∫ q : ℝ × ℝ, φ_b ![seSigma σ₀ ρ μ_X0 μ_W f g 0 * q.1, q.2]
        ∂((gaussianReal 0 1).prod μ_W)) = 0 := by
  classical
  let P_mat (N : ℕ) : Measure (Fin (N + 1) × Fin (N + 1) → ℝ) :=
    Measure.pi fun _ : Fin (N + 1) × Fin (N + 1) ↦ rademacherMeasure
  let Ω_A : Type := (N : ℕ) → (Fin (N + 1) × Fin (N + 1) → ℝ)
  let P_A : Measure Ω_A := Measure.infinitePi P_mat
  let Ω : Type := Ω_A × RadXWOmega
  let P : Measure Ω := P_A.prod radXWP
  let A (N : ℕ) (ω : Ω) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.of fun i j ↦ (Real.sqrt ((N : ℝ) + 1))⁻¹ * ω.1 N (i, j)
  let q₀ (N : ℕ) : Fin (N + 1) → ℝ := fun _ ↦ 1
  let x₀ (N : ℕ) (ω : Ω) : Fin (N + 1) → ℝ := (ω.2 N).1
  let w (N : ℕ) (ω : Ω) : Fin (N + 1) → ℝ := (ω.2 N).2
  let f (_ : ℕ) (h x : ℝ) : ℝ := h + x
  let g (_ : ℕ) (b y : ℝ) : ℝ := b + y
  let S : Set ℝ := ⋃ (k : ℕ) (m : ℤ), {(m : ℝ) * (Real.sqrt ((k : ℝ) + 1))⁻¹}
  have hS_cnt : S.Countable :=
    Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  have hS_meas : MeasurableSet S := hS_cnt.measurableSet
  let φ_b : (Fin 2 → ℝ) → ℝ := fun u ↦ if u 0 ∈ S then 1 else 0
  have hφ_meas : Measurable φ_b :=
    Measurable.ite (hS_meas.preimage (measurable_pi_apply 0)) measurable_const measurable_const
  have hφ_ctrl : IsControlledFunction φ_b := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl, one_lt_two, fun u ↦ ?_⟩
    rw [one_mul, one_mul, Real.rpow_one]
    have h1 : |φ_b u| ≤ 1 := by dsimp [φ_b]; split_ifs <;> norm_num
    exact h1.trans (Real.one_le_exp (vecL2Norm_nonneg u))
  have hA (N : ℕ) : IsIndependentMeasurementMatrix P 2 1 (A N) := by
    have hmp : MeasurePreserving (fun ω : Ω ↦ ω.1 N) P (P_mat N) :=
      (measurePreserving_eval_infinitePi P_mat N).comp (measurePreserving_fst (ν := radXWP))
    have hbase := isIndependentMeasurementMatrix_rademacher (n := N + 1) (N := N + 1)
      (Nat.succ_pos N) 2
    have hbase' := isIndependentMeasurementMatrix_comp_measurePreserving hbase
      (fun i j ↦ measurable_const.mul (measurable_pi_apply (i, j))) hmp
    change IsIndependentMeasurementMatrix P 2 1 (fun ω i j ↦ (Real.sqrt ((N : ℝ) + 1))⁻¹ *
      ω.1 N (i, j))
    exact (by simpa only [Nat.cast_add, Nat.cast_one] using hbase')
  have hxw := prod_radXW_props (P₀ := P_A)
  have hf_ctrl (t : ℕ) : IsControlledFunction (fun p : Fin 2 → ℝ ↦ f t (p 0) (p 1)) :=
    (isControlledFunction_apply 0).add (isControlledFunction_apply 1)
  have hae_mat := infinitePi_rad_ae_pm
  have hn_top : Tendsto (fun N : ℕ ↦ N + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hint0 : (∫ q : ℝ × ℝ, φ_b ![seSigma 1 1 rademacherMeasure rademacherMeasure f g 0 * q.1, q.2]
      ∂((gaussianReal 0 1).prod rademacherMeasure)) = 0 := by
    have hS0 : gaussianReal 0 1 S = 0 := by
      have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact hS_cnt.measure_zero (gaussianReal 0 1)
    have hae0 : ∀ᵐ x : ℝ ∂gaussianReal 0 1, x ∉ S := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hS0
    have hae : ∀ᵐ q : ℝ × ℝ ∂((gaussianReal 0 1).prod rademacherMeasure), q.1 ∉ S := by
      have hmp := measurePreserving_fst (μ := gaussianReal 0 1) (ν := rademacherMeasure)
      exact hmp.quasiMeasurePreserving.ae hae0
    rw [integral_congr_ae (hae.mono fun q hq ↦ ?_), integral_zero]
    simp [seSigma_zero, φ_b, hq]
  have hind_mut (N : ℕ) :
      IndepFun (A N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧ IndepFun (x₀ N) (w N) P :=
    prod_radXW_indepFun N (measurable_scaled_mat_eval (c := (Real.sqrt ((N : ℝ) + 1))⁻¹) N)
  have hse_ge1 : ∀ t : ℕ, 1 ≤ seSigma 1 1 rademacherMeasure rademacherMeasure f g t ∧
      1 ≤ seTau 1 1 rademacherMeasure rademacherMeasure f g t := fun t ↦ by
    have hs : 1 ≤ seSigma 1 1 rademacherMeasure rademacherMeasure f g t := by
      cases t with
      | zero => rw [seSigma_zero]
      | succ k =>
        rw [seSigma_succ, seSigmaSq_succ, div_one,
          integral_sq_add_rademacher (seTau 1 1 rademacherMeasure rademacherMeasure f g k)]
        have hsq := sq_nonneg (seTau 1 1 rademacherMeasure rademacherMeasure f g k)
        exact Real.one_le_sqrt.mpr (by linarith)
    refine ⟨hs, ?_⟩
    rw [seTau_def, seTauSq_def,
      integral_sq_add_rademacher (seSigma 1 1 rademacherMeasure rademacherMeasure f g t)]
    have hsq := sq_nonneg (seSigma 1 1 rademacherMeasure rademacherMeasure f g t)
    exact Real.one_le_sqrt.mpr (by linarith)
  refine ⟨Ω, inferInstance, P, inferInstance, fun N ↦ N + 1, fun N ↦ N + 1, 1, 2, 1, 1, 1,
    A, q₀, x₀, w, f, g, rademacherMeasure, rademacherMeasure, φ_b, one_pos, by norm_num, one_pos,
    hn_top, hn_top, fun N ↦ ⟨Nat.succ_pos N, Nat.succ_pos N, div_self (by positivity)⟩, hA,
    ?_, fun N ↦ ?_, inferInstance, inferInstance, integral_id_rademacherMeasure,
    measureVariance_rademacherMeasure, integral_id_rademacherMeasure,
    measureVariance_rademacherMeasure,
    fun ψ _ _ ↦ ⟨integrable_rademacherMeasure _, integrable_rademacherMeasure _⟩,
    fun N ↦ ⟨hxw.1 N, hxw.2.1 N⟩, fun N ↦ ⟨hxw.2.2.1 N, hxw.2.2.2.1 N⟩, hind_mut,
    fun _ ↦ ⟨fun y ↦ differentiable_id.add_const y, fun y ↦ differentiable_id.add_const y,
      hf_ctrl 0, hf_ctrl 0⟩,
    fun t ↦ ⟨by linarith [(hse_ge1 t).1], by linarith [(hse_ge1 t).2]⟩,
    hφ_meas, hφ_ctrl, ?_, hint0⟩
  · refine tendsto_const_nhds.congr fun N ↦ ?_
    have hNp : (N + 1 : ℝ) ≠ 0 := by positivity
    simp only [q₀, vecSecondMoment_def, div_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    exact (inv_mul_cancel₀ hNp).symm
  · have hNp : (N + 1 : ℝ) ≠ 0 := by positivity
    simp only [q₀, vecLpSum_def, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    exact (inv_mul_cancel₀ hNp).le
  · filter_upwards [hae_mat, hxw.2.2.2.2] with ω hmat ⟨_, _, _, hedx, hedw⟩
    have hlim1 : Tendsto (fun N ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1),
        φ_b (ampVecU 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 i)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun N ↦ ?_
      have hNp : (N + 1 : ℝ) ≠ 0 := by positivity
      have hmem (i : Fin (N + 1)) : ampVecU 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 i 0 ∈ S := by
        let m : ℤ := ∑ j : Fin (N + 1), if ω.1 N (i, j) = 1 then (1 : ℤ) else -1
        have hm_eq : (m : ℝ) = ∑ j : Fin (N + 1), ω.1 N (i, j) := by
          push_cast [m]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases hmat N i j with hj | hj
          · rw [hj]; norm_num
          · rw [hj]; norm_num
        have hval : ampVecU 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 i 0 =
            (m : ℝ) * (Real.sqrt ((N : ℝ) + 1))⁻¹ := by
          rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, ampVecU_castSucc, Fin.val_zero,
            ampB_zero]
          simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, q₀, mul_one, ← Finset.mul_sum,
            ← hm_eq]
          ring
        rw [hval]
        exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨m, Set.mem_singleton _⟩⟩
      have hsum : (∑ i : Fin (N + 1),
          φ_b (ampVecU 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 i)) = (N + 1 : ℝ) := by
        have hterm (i : Fin (N + 1)) :
            φ_b (ampVecU 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 i) = 1 :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd (hmem i) hnot
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Nat.cast_add, Nat.cast_one]
      push_cast
      rw [hsum, inv_mul_cancel₀ hNp]
    refine ⟨hedx, hedw, hlim1, fun hbad ↦ ?_⟩
    rw [hint0] at hbad
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hlim1 hbad
    norm_num at h10

/-! ### Counterexample 3: Non-i.i.d. $(\widetilde{Z}_0, \widetilde{Z}_1)$ at $t = 1$
for Gaussian $\mathbf{A} \in \mathcal{I} \cap \mathcal{R}$ -/

/-- Counterexample 3 refuting literal Theorem 1(d) (`b:b`, `MainResult.tex:206-219`) i.i.d.
`(\widetilde{Z}_0, \widetilde{Z}_1)` claim at `t = 1` for i.i.d. Gaussian `A ∈ I ∩ R`,
`f t h x = 1`, `g t b y = b`, and order-2 pseudo-Lipschitz `φ_b(b₀, b₁, w) = b₀ * b₁`. -/
theorem theorem1_gaussian_noniid_step1_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n N_dim : ℕ → ℕ) (ρ α M σ₀ C_q : ℝ)
      (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
      (q₀ : (N : ℕ) → Fin (N_dim N) → ℝ)
      (x₀ : (N : ℕ) → Ω → Fin (N_dim N) → ℝ)
      (w : (N : ℕ) → Ω → Fin (n N) → ℝ)
      (f g : ℕ → ℝ → ℝ → ℝ) (μ_X0 μ_W : Measure ℝ)
      (φ_b : (Fin 3 → ℝ) → ℝ),
      0 < ρ ∧ 1 < α ∧ 0 < σ₀ ∧ Tendsto n atTop atTop ∧ Tendsto N_dim atTop atTop ∧
      (∀ N, 0 < n N ∧ 0 < N_dim N ∧ (n N : ℝ) / (N_dim N : ℝ) = ρ) ∧
      (∀ N, IsIndependentMeasurementMatrix P α M (A N) ∧
        IsOrthogonallyInvariantMatrix P (A N)) ∧
      Tendsto (fun N ↦ vecSecondMoment (q₀ N) / ρ) atTop (𝓝 (σ₀ ^ 2)) ∧
      (∀ N, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q) ∧
      IsProbabilityMeasure μ_X0 ∧ IsProbabilityMeasure μ_W ∧
      measureMean μ_X0 = 0 ∧ measureVariance μ_X0 = 1 ∧
      measureMean μ_W = 0 ∧ measureVariance μ_W = 1 ∧
      (∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
        Integrable (fun x ↦ ψ ![x]) μ_X0 ∧ Integrable (fun y ↦ ψ ![y]) μ_W) ∧
      (∀ N, iIndepFun (fun j ω ↦ x₀ N ω j) P ∧
        ∀ j, HasLaw (fun ω ↦ x₀ N ω j) μ_X0 P) ∧
      (∀ N, iIndepFun (fun i ω ↦ w N ω i) P ∧
        ∀ i, HasLaw (fun ω ↦ w N ω i) μ_W P) ∧
      (∀ N, IndepFun (A N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧ IndepFun (x₀ N) (w N) P) ∧
      (∀ t : ℕ, (∀ y, Differentiable ℝ (fun z ↦ f t z y)) ∧
        (∀ y, Differentiable ℝ (fun z ↦ g t z y)) ∧
        IsControlledFunction (fun p : Fin 2 → ℝ ↦ f t (p 0) (p 1)) ∧
        IsControlledFunction (fun p : Fin 2 → ℝ ↦ g t (p 0) (p 1))) ∧
      (∀ t : ℕ, 0 < seSigma σ₀ ρ μ_X0 μ_W f g t ∧ 0 < seTau σ₀ ρ μ_X0 μ_W f g t) ∧
      IsPseudoLipschitz 2 φ_b ∧ Continuous φ_b ∧ IsControlledFunction φ_b ∧
      (∀ᵐ ω ∂P,
        (∀ ψ : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (x₀ N ω))
            atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_X0))) ∧
        (∀ ψ : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (w N ω))
            atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_W))) ∧
        Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
          φ_b (ampVecU ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 i)) atTop (𝓝 1) ∧
        ¬ Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
          φ_b (ampVecU ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 i)) atTop
          (𝓝 (∫ q : (Fin 2 → ℝ) × ℝ,
            φ_b ![seSigma σ₀ ρ μ_X0 μ_W f g 0 * q.1 0, seSigma σ₀ ρ μ_X0 μ_W f g 1 * q.1 1, q.2]
            ∂((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod μ_W)))) ∧
      (∫ q : (Fin 2 → ℝ) × ℝ,
        φ_b ![seSigma σ₀ ρ μ_X0 μ_W f g 0 * q.1 0, seSigma σ₀ ρ μ_X0 μ_W f g 1 * q.1 1, q.2]
        ∂((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod μ_W)) = 0 := by
  classical
  let P_mat (N : ℕ) : Measure (Fin (N + 1) × Fin (N + 1) → ℝ) :=
    Measure.pi fun _ : Fin (N + 1) × Fin (N + 1) ↦ gaussianReal 0 1
  let Ω_A : Type := (N : ℕ) → (Fin (N + 1) × Fin (N + 1) → ℝ)
  let P_A : Measure Ω_A := Measure.infinitePi P_mat
  let Ω : Type := Ω_A × RadXWOmega
  let P : Measure Ω := P_A.prod radXWP
  let M_G : ℝ := ∫ x : ℝ, |x| ^ (2 + 2 * (2 : ℝ)) ∂gaussianReal 0 1
  let A (N : ℕ) (ω : Ω) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    fun i j ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ω.1 N (i, j)
  let q₀ (N : ℕ) : Fin (N + 1) → ℝ := fun _ ↦ 1
  let x₀ (N : ℕ) (ω : Ω) : Fin (N + 1) → ℝ := (ω.2 N).1
  let w (N : ℕ) (ω : Ω) : Fin (N + 1) → ℝ := (ω.2 N).2
  let f (_ : ℕ) (_ _ : ℝ) : ℝ := 1
  let g (_ : ℕ) (b _ : ℝ) : ℝ := b
  let φ_b : (Fin 3 → ℝ) → ℝ := fun u ↦ u 0 * u 1
  have hφ_pl : IsPseudoLipschitz 2 φ_b := by
    refine ⟨one_lt_two, 1, zero_lt_one, fun u v ↦ ?_⟩
    have hdiff : φ_b u - φ_b v = (u 0 - v 0) * u 1 + v 0 * (u 1 - v 1) := by
      dsimp [φ_b]; ring
    have h0 := abs_apply_le_vecL2Norm (u - v) 0
    have h1 := abs_apply_le_vecL2Norm (u - v) 1
    have hu1 := abs_apply_le_vecL2Norm u 1
    have hv0 := abs_apply_le_vecL2Norm v 0
    simp only [Pi.sub_apply] at h0 h1
    have hbd1 : |u 0 - v 0| * |u 1| ≤ vecL2Norm u * vecL2Norm (u - v) := by
      rw [mul_comm (vecL2Norm u)]
      exact mul_le_mul h0 hu1 (abs_nonneg _) (vecL2Norm_nonneg _)
    have hbd2 : |v 0| * |u 1 - v 1| ≤ vecL2Norm v * vecL2Norm (u - v) :=
      mul_le_mul hv0 h1 (abs_nonneg _) (vecL2Norm_nonneg _)
    have habs : |φ_b u - φ_b v| ≤ (vecL2Norm u + vecL2Norm v) * vecL2Norm (u - v) := by
      rw [hdiff]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; linarith)
    refine habs.trans ?_
    rw [one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (vecL2Norm_nonneg _)
  have hφ_cont : Continuous φ_b :=
    (continuous_apply (0 : Fin 3)).mul (continuous_apply (1 : Fin 3))
  have hφ_ctrl : IsControlledFunction φ_b := hφ_pl.isControlledFunction
  have hA (N : ℕ) :
      IsIndependentMeasurementMatrix P 2 M_G (A N) ∧ IsOrthogonallyInvariantMatrix P (A N) := by
    have hmp : MeasurePreserving (fun ω : Ω ↦ ω.1 N) P (P_mat N) :=
      (measurePreserving_eval_infinitePi P_mat N).comp (measurePreserving_fst (ν := radXWP))
    have hbase := isOrthogonallyInvariantMatrix_gaussian (n := N + 1) (N := N + 1)
      (Nat.succ_pos N) (by norm_num : (0 : ℝ) < 2)
    let B : (Fin (N + 1) × Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      fun x i j ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * x (i, j)
    have hBm : Continuous B := continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_const.mul (continuous_apply (i, j))
    have hbase1 : IsIndependentMeasurementMatrix (P_mat N) 2 M_G B := hbase.1
    have hbase2 : IsOrthogonallyInvariantMatrix (P_mat N) B := hbase.2
    refine ⟨?_, ?_⟩
    · exact isIndependentMeasurementMatrix_comp_measurePreserving hbase1
        (fun i j ↦ measurable_const.mul (measurable_pi_apply (i, j))) hmp
    · exact isOrthogonallyInvariantMatrix_comp_measurePreserving hbase2 hBm.measurable hmp
  have hxw := prod_radXW_props (P₀ := P_A)
  have hn_top : Tendsto (fun N : ℕ ↦ N + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hq_sq : Tendsto (fun N ↦ vecSecondMoment (q₀ N)) atTop (𝓝 ((1 : ℝ) ^ 2)) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    have hNp : (N + 1 : ℝ) ≠ 0 := by positivity
    simp only [q₀, vecSecondMoment_def, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    exact (inv_mul_cancel₀ hNp).symm
  have hq_lp : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ)⁻¹ * vecLpSum (2 + 2 * (2 : ℝ)) (q₀ N) ≤ 1 :=
    fun N ↦ by
      have hNp : (N + 1 : ℝ) ≠ 0 := by positivity
      simp only [q₀, vecLpSum_def, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      exact (inv_mul_cancel₀ hNp).le
  have hint0 : (∫ q : (Fin 2 → ℝ) × ℝ,
      φ_b ![1 * q.1 0, seSigma 1 1 rademacherMeasure rademacherMeasure f g 1 * q.1 1, q.2]
      ∂((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod rademacherMeasure)) = 0 := by
    let Q : Measure ((Fin 2 → ℝ) × ℝ) :=
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod rademacherMeasure
    have hs1 : seSigma 1 1 rademacherMeasure rademacherMeasure f g 1 = 1 := by
      rw [seSigma_succ, seSigmaSq_succ, div_one]
      have : (fun p : ℝ × ℝ ↦
          (f 1 (seTau 1 1 rademacherMeasure rademacherMeasure f g 0 * p.1) p.2) ^ 2) =
          fun _ ↦ (1 : ℝ) := by
        ext p; simp [f]
      rw [this, integral_const, probReal_univ, one_smul, Real.sqrt_one]
    simp_rw [hs1, one_mul, φ_b, Matrix.cons_val_zero, Matrix.cons_val_one]
    change ∫ q : (Fin 2 → ℝ) × ℝ, q.1 0 * q.1 1 ∂Q = 0
    have hind : IndepFun (fun q : (Fin 2 → ℝ) × ℝ ↦ q.1 0) (fun q ↦ q.1 1) Q :=
      (iIndepFun_comp_measurePreserving (iIndepFun_pi (X := fun (_ : Fin 2) (x : ℝ) ↦ x)
        fun _ ↦ aemeasurable_id) (fun k ↦ measurable_pi_apply k) measurePreserving_fst).indepFun
        (by decide : (0 : Fin 2) ≠ 1)
    have hmp (k : Fin 2) : MeasurePreserving (fun q : (Fin 2 → ℝ) × ℝ ↦ q.1 k) Q
        (gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) k).comp measurePreserving_fst
    have hint (k : Fin 2) : Integrable (fun q : (Fin 2 → ℝ) × ℝ ↦ q.1 k) Q :=
      (hmp k).integrable_comp_of_integrable
        (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))
    have hzero (k : Fin 2) : ∫ q : (Fin 2 → ℝ) × ℝ, q.1 k ∂Q = 0 := by
      calc ∫ q : (Fin 2 → ℝ) × ℝ, q.1 k ∂Q
          = ∫ x : ℝ, x ∂(Q.map (fun q : (Fin 2 → ℝ) × ℝ ↦ q.1 k)) :=
            (integral_map (hmp k).measurable.aemeasurable aestronglyMeasurable_id).symm
        _ = ∫ x : ℝ, x ∂gaussianReal 0 1 := by rw [(hmp k).map_eq]
        _ = 0 := integral_id_gaussianReal
    rw [hind.integral_fun_mul_eq_mul_integral (hint 0).aestronglyMeasurable
      (hint 1).aestronglyMeasurable, hzero 0, hzero 1, mul_zero]
  have hint0' : (∫ q : (Fin 2 → ℝ) × ℝ,
      φ_b ![seSigma 1 1 rademacherMeasure rademacherMeasure f g 0 * q.1 0,
        seSigma 1 1 rademacherMeasure rademacherMeasure f g 1 * q.1 1, q.2]
      ∂((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod rademacherMeasure)) = 0 := by
    simpa only [seSigma_zero] using hint0
  have hind_mut (N : ℕ) :
      IndepFun (A N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧ IndepFun (x₀ N) (w N) P :=
    prod_radXW_indepFun N (measurable_scaled_mat_eval (c := (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹) N)
  have hse_pos (t : ℕ) : 0 < seSigma 1 1 rademacherMeasure rademacherMeasure f g t ∧
      0 < seTau 1 1 rademacherMeasure rademacherMeasure f g t := by
    have hs (k : ℕ) : seSigma 1 1 rademacherMeasure rademacherMeasure f g k = 1 := by
      cases k with
      | zero => exact seSigma_zero ..
      | succ k => simp [seSigma_succ, seSigmaSq_succ, f]
    have ht : seTauSq 1 1 rademacherMeasure rademacherMeasure f g t = 1 := by
      rw [seTauSq_def, hs t]; dsimp only [g]
      exact (integral_sq_mul_fst_rademacher 1).trans (one_pow 2)
    exact ⟨by rw [hs t]; exact one_pos, by rw [seTau_def, ht, Real.sqrt_one]; exact one_pos⟩
  refine ⟨Ω, inferInstance, P, inferInstance, fun N ↦ N + 1, fun N ↦ N + 1, 1, 2, M_G, 1, 1,
    A, q₀, x₀, w, f, g, rademacherMeasure, rademacherMeasure, φ_b, one_pos, by norm_num, one_pos,
    hn_top, hn_top, fun N ↦ ⟨Nat.succ_pos N, Nat.succ_pos N, div_self (by positivity)⟩, hA,
    by simpa only [div_one] using hq_sq, hq_lp, inferInstance, inferInstance,
    integral_id_rademacherMeasure, measureVariance_rademacherMeasure,
    integral_id_rademacherMeasure, measureVariance_rademacherMeasure,
    fun ψ _ _ ↦ ⟨integrable_rademacherMeasure _, integrable_rademacherMeasure _⟩,
    fun N ↦ ⟨hxw.1 N, hxw.2.1 N⟩, fun N ↦ ⟨hxw.2.2.1 N, hxw.2.2.2.1 N⟩, hind_mut,
    fun _ ↦ ⟨fun _ ↦ differentiable_const _, fun _ ↦ differentiable_id,
      isControlledFunction_const 1, isControlledFunction_apply 0⟩,
    hse_pos, hφ_pl, hφ_cont, hφ_ctrl, ?_, hint0'⟩
  have hb0 := ae_tendsto_vecInner_ampB_zero (P := P) (n := fun N ↦ N + 1) (N_dim := fun N ↦ N + 1)
    one_pos (by norm_num : (1 : ℝ) < 2) zero_lt_one
    (Eventually.of_forall fun N : ℕ ↦ by push_cast; linarith) hn_top
    (tendsto_const_nhds.congr fun N : ℕ ↦
      (div_self (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)).symm)
    A (fun N ↦ (hA N).1) q₀ (fun N _ ↦ 0) (fun N _ ↦ 0) f g (by simpa only [one_mul] using hq_sq)
    (Eventually.of_forall hq_lp)
  filter_upwards [hb0, hxw.2.2.2.2] with ω hω ⟨_, _, _, hedx, hedw⟩
  have hlim1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1),
      φ_b (ampVecU 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 i)) atTop (𝓝 1) := by
    have heq : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1),
        φ_b (ampVecU 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 i)) =
        fun N : ℕ ↦ vecInner (ampB 1 (A N ω) (q₀ N) (fun _ ↦ 0) (fun _ ↦ 0) f g 0)
          (ampB 1 (A N ω) (q₀ N) (fun _ ↦ 0) (fun _ ↦ 0) f g 0) := by
      ext N
      have hlam : ampLambda 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 = 0 := by
        rw [ampLambda_succ]
        have hzero : partialDerivVec (f 1) (ampH 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1)
            (x₀ N ω) = 0 := by
          ext j; simp [partialDerivVec_apply, f]
        rw [hzero, vecMean_def]; simp
      have hq1 : ampQ 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 = q₀ N := by
        ext j; simp [ampQ_succ, f, q₀]
      have hb1 : ampB 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 =
          (A N ω).mulVec (q₀ N) := by
        rw [ampB_succ, hlam, hq1, zero_smul, sub_zero]
      have hb0_eq : ampB 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 = (A N ω).mulVec (q₀ N) :=
        ampB_zero ..
      have hdet0 : ampB 1 (A N ω) (q₀ N) (fun _ ↦ 0) (fun _ ↦ 0) f g 0 = (A N ω).mulVec (q₀ N) :=
        ampB_zero ..
      rw [hdet0, vecInner_def]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
      have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
      dsimp only [φ_b]
      rw [h0, ampVecU_castSucc, h1, ampVecU_castSucc, Fin.val_zero, Fin.val_one, hb0_eq, hb1]
    rw [heq]; simpa only [one_pow] using hω
  refine ⟨hedx, hedw, hlim1, fun hbad ↦ ?_⟩
  rw [hint0'] at hbad
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hlim1 hbad
  norm_num at h10

private lemma ternary_coeff_sum_eq_zero {m : ℕ} (c : Fin m → ℤ)
    (hc : ∀ j, c j = -1 ∨ c j = 0 ∨ c j = 1)
    (hsum : ∑ j : Fin m, (c j : ℝ) * (1 + 10⁻¹ * (3⁻¹ : ℝ) ^ (j.val + 1)) = 0) :
    ∀ j : Fin m, c j = 0 := by
  have hbound : ∀ a b : ℕ, a ≤ b →
      ∑ k ∈ Finset.Ico a b, (3⁻¹ : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ a := by
    intro a b hab
    have hrew : ∑ k ∈ Finset.Ico a b, (3⁻¹ : ℝ) ^ (k + 1) =
        (3⁻¹ : ℝ) ^ (a + 1) * ∑ t ∈ Finset.range (b - a), (3⁻¹ : ℝ) ^ t := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← pow_add]; congr 1; omega
    have hgeom : ∀ n : ℕ, ∑ t ∈ Finset.range n, (3⁻¹ : ℝ) ^ t ≤ (3 / 2 : ℝ) := fun n ↦ by
      have hid : (∑ t ∈ Finset.range n, (3⁻¹ : ℝ) ^ t) * (2 / 3 : ℝ) = 1 - (3⁻¹ : ℝ) ^ n := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
      have hnn : 0 ≤ (3⁻¹ : ℝ) ^ n := pow_nonneg (by norm_num) n
      linarith
    rw [hrew]
    calc (3⁻¹ : ℝ) ^ (a + 1) * ∑ t ∈ Finset.range (b - a), (3⁻¹ : ℝ) ^ t
        ≤ (3⁻¹ : ℝ) ^ (a + 1) * (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (hgeom (b - a)) (pow_nonneg (by norm_num) _)
      _ = (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ a := by rw [pow_succ]; ring
  have hc_abs (j : Fin m) : |(c j : ℝ)| ≤ 1 := by
    rcases hc j with h | h | h <;> simp [h]
  have hsplit : (∑ j : Fin m, (c j : ℝ)) +
      10⁻¹ * ∑ j : Fin m, (c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1) = 0 := by
    rw [← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsmall : |10⁻¹ * ∑ j : Fin m, (c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1)| < 1 := by
    have htri : |∑ j : Fin m, (c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1)| ≤
        ∑ j : Fin m, (3⁻¹ : ℝ) ^ (j.val + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3⁻¹) _)]
      exact mul_le_of_le_one_left (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3⁻¹) _) (hc_abs j)
    have hle_half : ∑ j : Fin m, (3⁻¹ : ℝ) ^ (j.val + 1) ≤ 1 / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (3⁻¹ : ℝ) ^ (k + 1)), ← Nat.Ico_zero_eq_range]
      exact (hbound 0 m (Nat.zero_le m)).trans_eq (by norm_num)
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  have hint0 : (∑ j : Fin m, c j : ℤ) = 0 := by
    have hK_lt : |((∑ j : Fin m, c j : ℤ) : ℝ)| < 1 := by
      rw [show ((∑ j : Fin m, c j : ℤ) : ℝ) =
          -(10⁻¹ * ∑ j : Fin m, (c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1)) by push_cast; linarith,
        abs_neg]
      exact hsmall
    rw [← Int.cast_abs] at hK_lt
    have hlt_int : |∑ j : Fin m, c j| < 1 := by exact_mod_cast hK_lt
    rcases abs_cases (∑ j : Fin m, c j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hsum_pow : ∑ j : Fin m, (c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1) = 0 := by
    have h0 : (∑ j : Fin m, (c j : ℝ)) = 0 := by exact_mod_cast hint0
    rw [h0, zero_add, mul_eq_zero] at hsplit
    exact hsplit.resolve_left (by norm_num)
  by_contra hne; push Not at hne
  have hex : ∃ k : ℕ, ∃ hk : k < m, c ⟨k, hk⟩ ≠ 0 := by
    rcases hne with ⟨j, hj⟩; exact ⟨j.val, j.isLt, by simpa using hj⟩
  let k₀ := Nat.find hex
  have hk₀_spec : ∃ hk : k₀ < m, c ⟨k₀, hk⟩ ≠ 0 := Nat.find_spec hex
  have hk₀_lt : k₀ < m := hk₀_spec.1
  have hk₀_ne : c ⟨k₀, hk₀_lt⟩ ≠ 0 := hk₀_spec.2
  have hk₀_abs : |(c ⟨k₀, hk₀_lt⟩ : ℝ)| = 1 := by
    rcases hc ⟨k₀, hk₀_lt⟩ with h | h | h
    · simp [h]
    · exact absurd h hk₀_ne
    · simp [h]
  have hmin : ∀ j : Fin m, j.val < k₀ → c j = 0 := fun j hj ↦ by
    by_contra hcj
    exact Nat.find_min hex hj ⟨j.isLt, by simpa using hcj⟩
  have hiso : (c ⟨k₀, hk₀_lt⟩ : ℝ) * (3⁻¹ : ℝ) ^ (k₀ + 1) =
      -∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k₀ < j.val),
        (c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1) := by
    have hs : ∑ j : Fin m, (c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1) =
        (c ⟨k₀, hk₀_lt⟩ : ℝ) * (3⁻¹ : ℝ) ^ (k₀ + 1) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k₀ < j.val),
          (c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k₀, hk₀_lt⟩ : Fin m)),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ⟨k₀, hk₀_lt⟩)
          (fun j : Fin m ↦ k₀ < j.val)]
      have h0 : ∑ j ∈ (Finset.univ.erase ⟨k₀, hk₀_lt⟩).filter
          (fun j : Fin m ↦ ¬k₀ < j.val), (c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_erase, not_lt] at hj
          have hne' : j.val ≠ k₀ := fun h ↦ hj.1.1 (Fin.ext h)
          rw [hmin j (lt_of_le_of_ne hj.2 hne'), Int.cast_zero, zero_mul]
      have hfeq : (Finset.univ.erase ⟨k₀, hk₀_lt⟩).filter (fun j : Fin m ↦ k₀ < j.val) =
          Finset.univ.filter (fun j : Fin m ↦ k₀ < j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by rw [heq] at h; exact lt_irrefl _ h, h⟩⟩
      rw [h0, add_zero, hfeq]
    linarith
  have hle : (3⁻¹ : ℝ) ^ (k₀ + 1) ≤ (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ (k₀ + 1) := by
    have h1 : (3⁻¹ : ℝ) ^ (k₀ + 1) =
        |∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k₀ < j.val),
          (c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1)| := by
      have heq := congrArg abs hiso
      rw [abs_neg, abs_mul, hk₀_abs, one_mul,
        abs_of_nonneg (pow_nonneg (by norm_num) _)] at heq
      exact heq
    conv_lhs => rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle1 : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k₀ < j.val),
        |(c j : ℝ) * (3⁻¹ : ℝ) ^ (j.val + 1)| ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k₀ < j.val), (3⁻¹ : ℝ) ^ (j.val + 1) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3⁻¹) _)]
      exact mul_le_of_le_one_left (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3⁻¹) _) (hc_abs j)
    refine hle1.trans ?_
    have hsum_ico : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k₀ < j.val),
        (3⁻¹ : ℝ) ^ (j.val + 1) = ∑ k ∈ Finset.Ico (k₀ + 1) m, (3⁻¹ : ℝ) ^ (k + 1) := by
      refine Finset.sum_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_ico]
    exact hbound (k₀ + 1) m hk₀_lt
  have hpos : (0 : ℝ) < (3⁻¹ : ℝ) ^ (k₀ + 1) := pow_pos (by norm_num) _
  linarith

private lemma not_tendsto_dirac_gaussianReal (c : ℕ → ℝ) :
    ¬ Tendsto (β := ProbabilityMeasure ℝ) (fun N ↦ ⟨Measure.dirac (c N), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  intro ht
  let fcos : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup Real.cos Real.continuous_cos 1
      fun x ↦ Real.abs_cos_le_one x
  let fsin : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup Real.sin Real.continuous_sin 1
      fun x ↦ Real.abs_sin_le_one x
  have hc := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) fcos
  have hs := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) fsin
  have hchar : charFun (gaussianReal 0 1) 1 = Complex.exp (-(1 / 2 : ℂ)) := by
    rw [charFun_gaussianReal]; norm_num
  have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp (1 * (x : ℂ) * Complex.I))
      (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [one_mul]; exact (Complex.norm_exp_ofReal_mul_I x).le)
  have hc_eq : charFun (gaussianReal 0 1) 1 =
      ∫ x : ℝ, Complex.exp (1 * (x : ℂ) * Complex.I) ∂gaussianReal 0 1 := by
    rw [charFun_apply_real]; simp
  have hre : ∫ x : ℝ, Real.cos x ∂gaussianReal 0 1 = Real.exp (-1 / 2) := by
    have h1 := Complex.reCLM.integral_comp_comm hint_exp
    have h2 : (fun x : ℝ ↦ Complex.reCLM (Complex.exp (1 * (x : ℂ) * Complex.I))) = Real.cos := by
      ext x; rw [one_mul, Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
    rw [h2, ← hc_eq, hchar, Complex.reCLM_apply] at h1
    rw [h1, show (-(1 / 2 : ℂ)) = ((-1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  have him : ∫ x : ℝ, Real.sin x ∂gaussianReal 0 1 = 0 := by
    have h1 := Complex.imCLM.integral_comp_comm hint_exp
    have h2 : (fun x : ℝ ↦ Complex.imCLM (Complex.exp (1 * (x : ℂ) * Complex.I))) = Real.sin := by
      ext x; rw [one_mul, Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im]
    rw [h2, ← hc_eq, hchar, Complex.imCLM_apply] at h1
    rw [h1, show (-(1 / 2 : ℂ)) = ((-1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
      Complex.ofReal_im]
  have hc' : Tendsto (fun N ↦ Real.cos (c N)) atTop (𝓝 (Real.exp (-1 / 2))) := by
    simpa only [ProbabilityMeasure.coe_mk, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      fcos, integral_dirac, hre] using hc
  have hs' : Tendsto (fun N ↦ Real.sin (c N)) atTop (𝓝 0) := by
    simpa only [ProbabilityMeasure.coe_mk, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      fsin, integral_dirac, him] using hs
  have hsq : Tendsto (fun N ↦ (Real.cos (c N)) ^ 2 + (Real.sin (c N)) ^ 2) atTop
      (𝓝 ((Real.exp (-1 / 2)) ^ 2 + 0 ^ 2)) :=
    (hc'.pow 2).add (hs'.pow 2)
  have h1 : (fun N ↦ (Real.cos (c N)) ^ 2 + (Real.sin (c N)) ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext N; exact Real.cos_sq_add_sin_sq (c N)
  rw [h1] at hsq
  have heq := tendsto_nhds_unique hsq tendsto_const_nhds
  have hlt : (Real.exp (-1 / 2)) ^ 2 + 0 ^ 2 < 1 := by
    rw [sq, ← Real.exp_add, show -1 / 2 + -1 / 2 = (-1 : ℝ) by ring, zero_pow two_ne_zero, add_zero,
      ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-! ### Counterexample 4: Conditioning Collapse on $\mathcal{F}_{1,0}$ (`eq:h1`, Step 2a) -/

/-- Counterexample 4 refuting literal Theorem 1(a) (`eq:h1`, `MainResult.tex:170-175`) conditioning
on `\mathcal{F}_{1,0}` for i.i.d. Rademacher `A ∈ I`, `q₀(N) j = 1 + 10⁻¹ * 3⁻¹^(j + 1)`,
`f t h x = h + x`, and `g t b y = b`: conditioning on `F_{1,0}` determines `A(N)` a.s., collapsing
`h¹|_{F_{1,0}}` to a Dirac mass while the independent copy `A_tildeᵀ m⁰` converges weakly to
`N(0, τ₀²) = N(0, 1)`. -/
theorem theorem1_rademacher_cond_F10_collapse_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n N_dim : ℕ → ℕ) (ρ α M σ₀ C_q : ℝ)
      (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
      (q₀ : (N : ℕ) → Fin (N_dim N) → ℝ)
      (x₀ : (N : ℕ) → Ω → Fin (N_dim N) → ℝ)
      (w : (N : ℕ) → Ω → Fin (n N) → ℝ)
      (f g : ℕ → ℝ → ℝ → ℝ) (μ_X0 μ_W : Measure ℝ),
      0 < ρ ∧ 1 < α ∧ 0 < σ₀ ∧ Tendsto n atTop atTop ∧ Tendsto N_dim atTop atTop ∧
      (∀ N, 0 < n N ∧ 0 < N_dim N ∧ (n N : ℝ) / (N_dim N : ℝ) = ρ) ∧
      (∀ N, IsIndependentMeasurementMatrix P α M (A N)) ∧
      Tendsto (fun N ↦ vecSecondMoment (q₀ N) / ρ) atTop (𝓝 (σ₀ ^ 2)) ∧
      (∀ N, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q) ∧
      IsProbabilityMeasure μ_X0 ∧ IsProbabilityMeasure μ_W ∧
      measureMean μ_X0 = 0 ∧ measureVariance μ_X0 = 1 ∧
      measureMean μ_W = 0 ∧ measureVariance μ_W = 1 ∧
      (∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
        Integrable (fun x ↦ ψ ![x]) μ_X0 ∧ Integrable (fun y ↦ ψ ![y]) μ_W) ∧
      (∀ N, iIndepFun (fun j ω ↦ x₀ N ω j) P ∧
        ∀ j, HasLaw (fun ω ↦ x₀ N ω j) μ_X0 P) ∧
      (∀ N, iIndepFun (fun i ω ↦ w N ω i) P ∧
        ∀ i, HasLaw (fun ω ↦ w N ω i) μ_W P) ∧
      (∀ N, IndepFun (A N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧ IndepFun (x₀ N) (w N) P) ∧
      (∀ t : ℕ, (∀ y, Differentiable ℝ (fun z ↦ f t z y)) ∧
        (∀ y, Differentiable ℝ (fun z ↦ g t z y)) ∧
        IsControlledFunction (fun p : Fin 2 → ℝ ↦ f t (p 0) (p 1)) ∧
        IsControlledFunction (fun p : Fin 2 → ℝ ↦ g t (p 0) (p 1))) ∧
      (∀ t : ℕ, 0 < seSigma σ₀ ρ μ_X0 μ_W f g t ∧ 0 < seTau σ₀ ρ μ_X0 μ_W f g t) ∧
      let F10 (N : ℕ) (ω₀ : Ω) : Set Ω :=
        {ω | ampB ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 =
              ampB ρ (A N ω₀) (q₀ N) (x₀ N ω₀) (w N ω₀) f g 0 ∧
            ampM ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0 =
              ampM ρ (A N ω₀) (q₀ N) (x₀ N ω₀) (w N ω₀) f g 0 ∧
            x₀ N ω = x₀ N ω₀ ∧ w N ω = w N ω₀}
      ∀ᵐ ω₀ ∂P,
        (∀ ψ : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (x₀ N ω₀))
            atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_X0))) ∧
        (∀ ψ : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (w N ω₀))
            atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_W))) ∧
        (∀ N, MeasurableSet (F10 N ω₀) ∧ 0 < P (F10 N ω₀)) ∧
        ∀ j : (N : ℕ) → Fin (N_dim N),
          (∀ N, (P[| F10 N ω₀]).map
              (fun ω ↦ ampH ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 (j N)) =
            Measure.dirac (ampH ρ (A N ω₀) (q₀ N) (x₀ N ω₀) (w N ω₀) f g 1 (j N))) ∧
          (∀ (μ_cond : ℕ → ProbabilityMeasure ℝ),
            (∀ N, (μ_cond N : Measure ℝ) = (P[| F10 N ω₀]).map
              (fun ω ↦ ampH ρ (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 (j N))) →
            ¬ Tendsto μ_cond atTop
              (𝓝 ⟨gaussianReal 0 (Real.toNNReal (seTauSq σ₀ ρ μ_X0 μ_W f g 0)),
                inferInstance⟩)) ∧
          Tendsto (β := ProbabilityMeasure ℝ)
            (fun N ↦ ⟨P.map (fun ω ↦
              ((A N ω)ᵀ.mulVec (ampM ρ (A N ω₀) (q₀ N) (x₀ N ω₀) (w N ω₀) f g 0)) (j N)),
              inferInstance⟩)
            atTop (𝓝 ⟨gaussianReal 0 (Real.toNNReal (seTauSq σ₀ ρ μ_X0 μ_W f g 0)),
              inferInstance⟩) := by
  classical
  let P_mat (N : ℕ) : Measure (Fin (N + 1) × Fin (N + 1) → ℝ) :=
    Measure.pi fun _ : Fin (N + 1) × Fin (N + 1) ↦ rademacherMeasure
  let Ω_A : Type := (N : ℕ) → (Fin (N + 1) × Fin (N + 1) → ℝ)
  let P_A : Measure Ω_A := Measure.infinitePi P_mat
  let Ω : Type := Ω_A × RadXWOmega
  let P : Measure Ω := P_A.prod radXWP
  let A (N : ℕ) (ω : Ω) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    fun i j ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ω.1 N (i, j)
  let q₀ (N : ℕ) (j : Fin (N + 1)) : ℝ := 1 + 10⁻¹ * (3⁻¹ : ℝ) ^ (j.val + 1)
  let x₀ (N : ℕ) (ω : Ω) : Fin (N + 1) → ℝ := (ω.2 N).1
  let w (N : ℕ) (ω : Ω) : Fin (N + 1) → ℝ := (ω.2 N).2
  let f (_ : ℕ) (h x : ℝ) : ℝ := h + x
  let g (_ : ℕ) (b _ : ℝ) : ℝ := b
  have hq0_ge (N : ℕ) (j : Fin (N + 1)) : 1 ≤ q₀ N j := by
    dsimp [q₀]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3⁻¹) (j.val + 1)]
  have hq0_le (N : ℕ) (j : Fin (N + 1)) : q₀ N j ≤ 2 := by
    dsimp [q₀]
    have hp : (3⁻¹ : ℝ) ^ (j.val + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hq0_sq : Tendsto (fun N : ℕ ↦ vecSecondMoment (q₀ N)) atTop (𝓝 ((1 : ℝ) ^ 2)) := by
    have hgeom : ∀ n : ℕ, ∑ t ∈ Finset.range n, (3⁻¹ : ℝ) ^ t ≤ (3 / 2 : ℝ) := fun n ↦ by
      have hid : (∑ t ∈ Finset.range n, (3⁻¹ : ℝ) ^ t) * (2 / 3 : ℝ) = 1 - (3⁻¹ : ℝ) ^ n := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3⁻¹) n]
    have hlow (N : ℕ) : (1 : ℝ) ^ 2 ≤ vecSecondMoment (q₀ N) := by
      have hNp : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      rw [vecSecondMoment_def, one_pow]
      calc (1 : ℝ) = ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (N + 1), (1 : ℝ) := by
            push_cast at hNp ⊢
            simp [inv_mul_cancel₀ hNp.ne']
        _ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (N + 1), (q₀ N j) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by nlinarith [hq0_ge N j])
              (by positivity)
    have hup (N : ℕ) : vecSecondMoment (q₀ N) ≤ 1 + ((N + 1 : ℕ) : ℝ)⁻¹ := by
      have hNp : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      have hpt (j : Fin (N + 1)) : (q₀ N j) ^ 2 ≤ 1 + 3 * (10⁻¹ * (3⁻¹ : ℝ) ^ (j.val + 1)) := by
        have h1 : q₀ N j - 1 = 10⁻¹ * (3⁻¹ : ℝ) ^ (j.val + 1) := by dsimp [q₀]; ring
        have hle : q₀ N j + 1 ≤ 3 := by linarith [hq0_le N j]
        have hnn : 0 ≤ q₀ N j - 1 := sub_nonneg.mpr (hq0_ge N j)
        nlinarith
      have hsum3 : ∑ j : Fin (N + 1), (3⁻¹ : ℝ) ^ (j.val + 1) ≤ 1 / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (3⁻¹ : ℝ) ^ (k + 1))]
        simp_rw [pow_succ']; rw [← Finset.mul_sum]; linarith [hgeom (N + 1)]
      have hsum : ∑ j : Fin (N + 1), (q₀ N j) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) + 1 := by
        have hle1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt j
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.mul_sum] at hle1
        linarith
      rw [vecSecondMoment_def]
      calc ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (N + 1), (q₀ N j) ^ 2
          ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 + ((N + 1 : ℕ) : ℝ)⁻¹ := by rw [mul_add, inv_mul_cancel₀ hNp.ne', mul_one]
    have ht_up : Tendsto (fun N : ℕ ↦ (1 : ℝ) + ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 ((1 : ℝ) ^ 2)) := by
      have hi : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using tendsto_const_nhds.add hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_up hlow hup
  have hq0_lp_gen : ∀ (p : ℝ) (N : ℕ), 0 ≤ p →
      ((N + 1 : ℕ) : ℝ)⁻¹ * vecLpSum p (q₀ N) ≤ (2 : ℝ) ^ p := fun p N hp ↦ by
    have hNp : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    rw [vecLpSum_def]
    have hpt (j : Fin (N + 1)) : |q₀ N j| ^ p ≤ (2 : ℝ) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _)
        ((abs_of_nonneg (zero_le_one.trans (hq0_ge N j))).symm ▸ hq0_le N j) hp
    calc ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (N + 1), |q₀ N j| ^ p
        ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (N + 1), (2 : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
      _ = (2 : ℝ) ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hNp.ne', one_mul]
  have hA_gen (α' : ℝ) (N : ℕ) : IsIndependentMeasurementMatrix P α' 1 (A N) := by
    have hmp : MeasurePreserving (fun ω : Ω ↦ ω.1 N) P (P_mat N) :=
      (measurePreserving_eval_infinitePi P_mat N).comp (measurePreserving_fst (ν := radXWP))
    have hbase := isIndependentMeasurementMatrix_rademacher (n := N + 1) (N := N + 1)
      (Nat.succ_pos N) α'
    exact isIndependentMeasurementMatrix_comp_measurePreserving hbase
      (fun i j ↦ measurable_const.mul (measurable_pi_apply (i, j))) hmp
  have hA := hA_gen (3 / 2 : ℝ)
  have hxw := prod_radXW_props (P₀ := P_A)
  have hn_top : Tendsto (fun N : ℕ ↦ N + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hC_q : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ)⁻¹ * vecLpSum (2 + 2 * (3 / 2 : ℝ)) (q₀ N) ≤
      (2 : ℝ) ^ (2 + 2 * (3 / 2 : ℝ)) := fun N ↦ hq0_lp_gen _ N (by norm_num)
  have hind_mut (N : ℕ) :
      IndepFun (A N) (fun ω ↦ (x₀ N ω, w N ω)) P ∧ IndepFun (x₀ N) (w N) P :=
    prod_radXW_indepFun N (measurable_scaled_mat_eval (c := (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹) N)
  have hse_ge1 : ∀ t : ℕ, 1 ≤ seSigma 1 1 rademacherMeasure rademacherMeasure f g t ∧
      1 ≤ seTau 1 1 rademacherMeasure rademacherMeasure f g t := fun t ↦ by
    have htau_of (hs : 1 ≤ seSigma 1 1 rademacherMeasure rademacherMeasure f g t) :
        1 ≤ seTau 1 1 rademacherMeasure rademacherMeasure f g t := by
      rw [seTau_def, seTauSq_def]; dsimp only [g]
      rw [integral_sq_mul_fst_rademacher (seSigma 1 1 rademacherMeasure rademacherMeasure f g t)]
      exact Real.one_le_sqrt.mpr (by nlinarith)
    have hs : 1 ≤ seSigma 1 1 rademacherMeasure rademacherMeasure f g t := by
      cases t with
      | zero => rw [seSigma_zero]
      | succ k =>
        rw [seSigma_succ, seSigmaSq_succ, div_one]; dsimp only [f]
        rw [integral_sq_add_rademacher (seTau 1 1 rademacherMeasure rademacherMeasure f g k)]
        have hsq := sq_nonneg (seTau 1 1 rademacherMeasure rademacherMeasure f g k)
        exact Real.one_le_sqrt.mpr (by linarith)
    exact ⟨hs, htau_of hs⟩
  refine ⟨Ω, inferInstance, P, inferInstance, fun N ↦ N + 1, fun N ↦ N + 1, 1, 3 / 2, 1, 1,
    (2 : ℝ) ^ (2 + 2 * (3 / 2 : ℝ)), A, q₀, x₀, w, f, g, rademacherMeasure, rademacherMeasure,
    one_pos, by norm_num, one_pos, hn_top, hn_top,
    fun N ↦ ⟨Nat.succ_pos N, Nat.succ_pos N, div_self (by positivity)⟩, hA,
    by simpa only [div_one] using hq0_sq, hC_q, inferInstance, inferInstance,
    integral_id_rademacherMeasure, measureVariance_rademacherMeasure,
    integral_id_rademacherMeasure, measureVariance_rademacherMeasure,
    fun ψ _ _ ↦ ⟨integrable_rademacherMeasure _, integrable_rademacherMeasure _⟩,
    fun N ↦ ⟨hxw.1 N, hxw.2.1 N⟩, fun N ↦ ⟨hxw.2.2.1 N, hxw.2.2.2.1 N⟩, hind_mut,
    fun _ ↦ ⟨fun y ↦ differentiable_id.add_const y, fun _ ↦ differentiable_id,
      (isControlledFunction_apply 0).add (isControlledFunction_apply 1),
      isControlledFunction_apply 0⟩,
    fun t ↦ ⟨by linarith [(hse_ge1 t).1], by linarith [(hse_ge1 t).2]⟩, ?_⟩
  intro F10
  have hae_mat := infinitePi_rad_ae_pm
  have hb0_norm := ae_tendsto_vecInner_ampB_zero (P := P) (n := fun N ↦ N + 1)
    (N_dim := fun N ↦ N + 1) one_pos (by norm_num : (1 : ℝ) < 3 / 2) zero_lt_one
    (Eventually.of_forall fun N : ℕ ↦ by push_cast; linarith) hn_top
    (tendsto_const_nhds.congr fun N : ℕ ↦
      (div_self (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)).symm)
    A hA q₀ (fun N _ ↦ 0) (fun N _ ↦ 0) f g (by simpa only [one_mul] using hq0_sq)
    (Eventually.of_forall hC_q)
  have hb0_lp : ∀ᵐ ω₀ ∂P, Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (N + 1), |ampB 1 (A N ω₀) (q₀ N) (fun _ ↦ 0) (fun _ ↦ 0) f g 0 i| ^ (5 : ℝ))
      atTop (𝓝 (∫ u : ℝ × ℝ, |1 * u.1| ^ (5 : ℝ)
        ∂((gaussianReal 0 1).prod (Measure.dirac 0)))) := by
    refine ae_tendsto_avg_continuous_poly_ampB_zero (P := P) (n := fun N ↦ N + 1)
      (N_dim := fun N ↦ N + 1) one_pos (by norm_num : (1 : ℝ) < 10) zero_lt_one
      (Eventually.of_forall fun N : ℕ ↦ by push_cast; linarith) hn_top
      (tendsto_const_nhds.congr fun N : ℕ ↦
        (div_self (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)).symm)
      A (hA_gen 10) q₀ (fun N _ ↦ 0) (fun N _ ↦ 0) f g (by simpa only [one_mul] using hq0_sq)
      (Eventually.of_forall fun N ↦ hq0_lp_gen (2 + 2 * (10 : ℝ)) N (by norm_num))
      (p := 5) (q := 12) (C := 1) (C_w := 0) (by norm_num) (by norm_num) (by norm_num) zero_le_one
      (Eventually.of_forall fun N ↦ by simp [vecLpSum_def])
      (fun b _ ↦ |b| ^ (5 : ℝ)) (by fun_prop) (fun b w₀ ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), one_mul]
        linarith [Real.rpow_nonneg (abs_nonneg w₀) (5 : ℝ)])
      (Measure.dirac 0) fun ψ ↦ tendsto_const_nhds.congr fun N ↦ by
        rw [integral_dirac' _ _ ψ.continuous.stronglyMeasurable,
          integral_empiricalDist (Nat.succ_pos N) _ ψ.continuous.measurable, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]
  have htau0 : seTauSq 1 1 rademacherMeasure rademacherMeasure f g 0 = 1 := by
    rw [seTauSq_def, seSigma_zero]; dsimp only [g]
    exact (integral_sq_mul_fst_rademacher 1).trans (one_pow 2)
  filter_upwards [hae_mat, hxw.2.2.2.2, hb0_norm, hb0_lp] with ω₀ hmat₀ ⟨hx₀, hw₀, _, hedx, hedw⟩
    hnorm0 hlp0
  have hF_meas (N : ℕ) : MeasurableSet (F10 N ω₀) := by
    have hmA (i j : Fin (N + 1)) : Measurable (fun ω : Ω ↦ A N ω i j) :=
      measurable_const.mul ((measurable_pi_apply (i, j)).comp
        ((measurable_pi_apply N).comp measurable_fst))
    have hmb : Measurable (fun ω : Ω ↦ ampB 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0) := by
      simp_rw [ampB_zero]
      exact measurable_pi_iff.mpr fun i ↦ Finset.measurable_fun_sum Finset.univ fun j _ ↦
        (hmA i j).mul measurable_const
    have hmm : Measurable (fun ω : Ω ↦ ampM 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0) := by
      simp only [ampM_def, g]; exact hmb
    have hmx : Measurable (fun ω : Ω ↦ x₀ N ω) :=
      measurable_fst.comp ((measurable_pi_apply N).comp measurable_snd)
    have hmw : Measurable (fun ω : Ω ↦ w N ω) :=
      measurable_snd.comp ((measurable_pi_apply N).comp measurable_snd)
    have hF_eq : F10 N ω₀ =
        ((fun ω : Ω ↦ ampB 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0) ⁻¹'
          {ampB 1 (A N ω₀) (q₀ N) (x₀ N ω₀) (w N ω₀) f g 0}) ∩
        (((fun ω : Ω ↦ ampM 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 0) ⁻¹'
          {ampM 1 (A N ω₀) (q₀ N) (x₀ N ω₀) (w N ω₀) f g 0}) ∩
         (((fun ω : Ω ↦ x₀ N ω) ⁻¹' {x₀ N ω₀}) ∩
          ((fun ω : Ω ↦ w N ω) ⁻¹' {w N ω₀}))) := rfl
    rw [hF_eq]
    exact ((measurableSet_singleton _).preimage hmb).inter
      (((measurableSet_singleton _).preimage hmm).inter
        (((measurableSet_singleton _).preimage hmx).inter
          ((measurableSet_singleton _).preimage hmw)))
  have hF_pos (N : ℕ) : 0 < P (F10 N ω₀) := by
    let S_A : Set Ω_A := Function.eval N ⁻¹' {ω₀.1 N}
    let S_XW : Set RadXWOmega := Function.eval N ⁻¹' {ω₀.2 N}
    have hsub : S_A ×ˢ S_XW ⊆ F10 N ω₀ := by
      rintro ω ⟨h1, h2⟩
      have h1' : ω.1 N = ω₀.1 N := h1
      have h2' : ω.2 N = ω₀.2 N := h2
      have hAeq : A N ω = A N ω₀ := by ext i j; simp [A, h1']
      have hxeq : x₀ N ω = x₀ N ω₀ := congrArg Prod.fst h2'
      have hweq : w N ω = w N ω₀ := congrArg Prod.snd h2'
      refine ⟨?_, ?_, hxeq, hweq⟩ <;> simp [ampB_zero, ampM_def, g, hAeq]
    have hPA_pos : P_A S_A ≠ 0 := by
      have hmp := measurePreserving_eval_infinitePi P_mat N
      have heq : P_A S_A = P_mat N {ω₀.1 N} :=
        hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet
      rw [heq]
      dsimp only [P_mat]
      rw [Measure.pi_singleton]
      exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ by
        rcases hmat₀ N p.1 p.2 with h | h <;> rw [h, rademacherMeasure_singleton] <;> norm_num
    have hPXW_pos : radXWP S_XW ≠ 0 := by
      have hmp := measurePreserving_eval_infinitePi (fun k ↦ (radP k).prod (radP k)) N
      have heq : radXWP S_XW = ((radP N).prod (radP N)) {ω₀.2 N} :=
        hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet
      rw [heq, ← Set.singleton_prod_singleton, Measure.prod_prod]
      refine mul_ne_zero ?_ ?_
      · rw [radP, Measure.pi_singleton]
        exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
          rcases hx₀ N j with h | h <;> rw [h, rademacherMeasure_singleton] <;> norm_num
      · rw [radP, Measure.pi_singleton]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
          rcases hw₀ N i with h | h <;> rw [h, rademacherMeasure_singleton] <;> norm_num
    have hprod_pos : 0 < P (S_A ×ˢ S_XW) := by
      dsimp [P]; rw [Measure.prod_prod]
      exact ENNReal.mul_pos hPA_pos hPXW_pos
    exact hprod_pos.trans_le (measure_mono hsub)
  have hmap_dirac (N : ℕ) (j₀ : Fin (N + 1)) : (P[| F10 N ω₀]).map
      (fun ω ↦ ampH 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 j₀) =
      Measure.dirac (ampH 1 (A N ω₀) (q₀ N) (x₀ N ω₀) (w N ω₀) f g 1 j₀) := by
    let Hc (ω : Ω) : ℝ := ampH 1 (A N ω) (q₀ N) (x₀ N ω) (w N ω) f g 1 j₀
    let G_mat : Set Ω := {ω | ∀ i j : Fin (N + 1), ω.1 N (i, j) = -1 ∨ ω.1 N (i, j) = 1}
    have hG_compl : P G_matᶜ = 0 := ae_iff.mp (hae_mat.mono fun ω hω ↦ hω N)
    have hHc_eq : ∀ ω ∈ F10 N ω₀ ∩ G_mat, Hc ω = Hc ω₀ := by
      intro ω ⟨hF, hG⟩
      have hAeq : A N ω = A N ω₀ := by
        ext i j
        have hrow : (A N ω).mulVec (q₀ N) i = (A N ω₀).mulVec (q₀ N) i := by
          simpa [ampB_zero] using congrFun hF.1 i
        let c : Fin (N + 1) → ℤ := fun k ↦
          if ω.1 N (i, k) = ω₀.1 N (i, k) then 0 else if ω.1 N (i, k) = 1 then 1 else -1
        have hck : ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1 := fun k ↦ by
          dsimp [c]; split_ifs <;> simp
        have hdiff_k (k : Fin (N + 1)) : ω.1 N (i, k) - ω₀.1 N (i, k) = 2 * (c k : ℝ) := by
          rcases hG i k with ha | ha <;> rcases hmat₀ N i k with hb | hb <;>
            simp [c, ha, hb] <;> norm_num
        have hsqrt : (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ ≠ 0 :=
          inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsum0 : ∑ k : Fin (N + 1), (c k : ℝ) * (1 + 10⁻¹ * (3⁻¹ : ℝ) ^ (k.val + 1)) = 0 := by
          have hmul_sum : (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ *
              (2 * ∑ k : Fin (N + 1), (c k : ℝ) * q₀ N k) = 0 := by
            have h1 : (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ *
                (2 * ∑ k : Fin (N + 1), (c k : ℝ) * q₀ N k) =
                (A N ω).mulVec (q₀ N) i - (A N ω₀).mulVec (q₀ N) i := by
              simp only [Matrix.mulVec, dotProduct, A, Finset.mul_sum]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [show (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * (2 * ((c k : ℝ) * q₀ N k)) =
                  (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * (2 * (c k : ℝ)) * q₀ N k by ring,
                ← hdiff_k k]
              ring
            rw [h1, hrow, sub_self]
          rcases mul_eq_zero.mp hmul_sum with h | h
          · exact absurd h hsqrt
          · rcases mul_eq_zero.mp h with h2 | h2
            · norm_num at h2
            · exact h2
        have hcj := ternary_coeff_sum_eq_zero c hck hsum0 j
        have hdiffj := hdiff_k j
        rw [hcj, Int.cast_zero, mul_zero, sub_eq_zero] at hdiffj
        simp [A, hdiffj]
      have hxeq : x₀ N ω = x₀ N ω₀ := hF.2.2.1
      have hweq : w N ω = w N ω₀ := hF.2.2.2
      dsimp only [Hc]
      rw [hAeq, hxeq, hweq]
    have hHc_meas : Measurable Hc := by
      have hmA (i j : Fin (N + 1)) : Measurable (fun ω : Ω ↦ A N ω i j) :=
        measurable_const.mul ((measurable_pi_apply (i, j)).comp
          ((measurable_pi_apply N).comp measurable_fst))
      have hHc_fn : Hc = fun ω ↦
          (∑ i : Fin (N + 1), A N ω i j₀ * (∑ k : Fin (N + 1), A N ω i k * q₀ N k)) -
            q₀ N j₀ := by
        ext ω
        have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hxi : vecMean (partialDerivVec (g 0) ((A N ω).mulVec (q₀ N)) (w N ω)) = 1 := by
          rw [vecMean_def]
          have h1 : partialDerivVec (g 0) ((A N ω).mulVec (q₀ N)) (w N ω) = 1 := by
            ext i; simp [partialDerivVec_apply, g]
          rw [h1]
          simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ hN0
        simp only [Hc, ampH_succ, ampM_def, ampXi_def, ampQ_zero, ampB_zero, hxi, one_smul]
        simp only [g, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hHc_fn]
      refine (Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_).sub measurable_const
      exact (hmA i j₀).mul
        (Finset.measurable_fun_sum Finset.univ fun k _ ↦ (hmA i k).mul measurable_const)
    have hP_cond := cond_isProbabilityMeasure (hF_pos N).ne'
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hHc_meas hs, cond_apply (hF_meas N), Measure.dirac_apply' _ hs]
    by_cases hmem : Hc ω₀ ∈ s
    · have hsub : F10 N ω₀ ∩ G_mat ⊆ F10 N ω₀ ∩ Hc ⁻¹' s := fun ω hω ↦
        ⟨hω.1, by simp only [Set.mem_preimage, hHc_eq ω hω]; exact hmem⟩
      have hcompl0 : P (F10 N ω₀ \ (F10 N ω₀ ∩ Hc ⁻¹' s)) = 0 := by
        refine measure_mono_null (fun ω ⟨h1, h2⟩ ↦ ?_) hG_compl
        intro hg; exact h2 (hsub ⟨h1, hg⟩)
      have heq_m : P (F10 N ω₀ ∩ Hc ⁻¹' s) = P (F10 N ω₀) := by
        have hsplit := measure_inter_add_sdiff (μ := P) (F10 N ω₀)
          ((hF_meas N).inter (hs.preimage hHc_meas))
        rw [Set.inter_eq_right.mpr Set.inter_subset_left, hcompl0, add_zero] at hsplit
        exact hsplit
      rw [heq_m, ENNReal.inv_mul_cancel (hF_pos N).ne' (measure_ne_top P _)]
      exact (Set.indicator_of_mem (f := (1 : ℝ → ℝ≥0∞)) hmem).symm
    · have hzero : P (F10 N ω₀ ∩ Hc ⁻¹' s) = 0 := by
        refine measure_mono_null (fun ω ⟨h1, h2⟩ ↦ ?_) hG_compl
        intro hg
        have hmem' : Hc ω₀ ∈ s := by
          have := hHc_eq ω ⟨h1, hg⟩; rw [← this]; exact h2
        exact hmem hmem'
      rw [hzero, mul_zero]
      exact (Set.indicator_of_notMem (f := (1 : ℝ → ℝ≥0∞)) hmem).symm
  refine ⟨hedx, hedw, fun N ↦ ⟨hF_meas N, hF_pos N⟩, fun j ↦ ⟨fun N ↦ hmap_dirac N (j N), ?_, ?_⟩⟩
  · intro μ_cond hμ_eq
    have hsub : μ_cond = fun N ↦ ⟨Measure.dirac (ampH 1 (A N ω₀) (q₀ N) (x₀ N ω₀) (w N ω₀)
        f g 1 (j N)), inferInstance⟩ := by
      ext N s _; rw [(hμ_eq N).trans (hmap_dirac N (j N)), ProbabilityMeasure.coe_mk]
    rw [hsub, htau0, Real.toNNReal_one]
    exact not_tendsto_dirac_gaussianReal _
  · let m₀ (N : ℕ) : Fin (N + 1) → ℝ := ampM 1 (A N ω₀) (q₀ N) (x₀ N ω₀) (w N ω₀) f g 0
    have hm_sq : Tendsto (fun N : ℕ ↦ vecSecondMoment (m₀ N)) atTop (𝓝 ((1 : ℝ) ^ 2)) := by
      simpa only [m₀, ampM_def, g, ampB_zero, vecSecondMoment_eq_vecInner_self] using hnorm0
    have hm_lp : ∃ C_m : ℝ, ∀ᶠ N : ℕ in atTop,
        ((N + 1 : ℕ) : ℝ)⁻¹ * vecLpSum (2 + 2 * (3 / 2 : ℝ)) (m₀ N) ≤ C_m := by
      have hexp : 2 + 2 * (3 / 2 : ℝ) = 5 := by norm_num
      refine ⟨(∫ u : ℝ × ℝ, |1 * u.1| ^ (5 : ℝ) ∂((gaussianReal 0 1).prod (Measure.dirac 0))) + 1,
        ?_⟩
      filter_upwards [(tendsto_order.mp hlp0).2 _ (lt_add_one _)] with N hN
      simpa only [m₀, ampM_def, g, ampB_zero, vecLpSum_def, hexp] using hN.le
    rcases hm_lp with ⟨C_m, hCm⟩
    let B (N : ℕ) (ω : Ω) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      Real.sqrt (((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) • (A N ω)ᵀ
    have hB (N : ℕ) : IsIndependentMeasurementMatrix P (3 / 2 : ℝ) 1 (B N) :=
      isIndependentMeasurementMatrix_transpose_scaled (Nat.succ_pos N) (Nat.succ_pos N) (hA N)
    have hBeq (N : ℕ) (ω : Ω) : B N ω = (A N ω)ᵀ := by
      have hNp : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [B]; rw [div_self hNp, Real.sqrt_one, one_smul]
    have hclt := tendsto_probabilityMeasure_mulVec_entry (P := fun _ ↦ P)
      (n := fun N ↦ N + 1) (N_dim := fun N ↦ N + 1) (s₀ := 1) one_pos
      (by norm_num : (1 : ℝ) < 3 / 2) hn_top (tendsto_const_nhds.congr fun N : ℕ ↦
        (div_self (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)).symm)
      B hB m₀ hm_sq hCm j
    simp_rw [hBeq, htau0, one_pow, div_one, Real.toNNReal_one] at hclt ⊢
    exact hclt

end

end Papers.arxiv_2305_08754
