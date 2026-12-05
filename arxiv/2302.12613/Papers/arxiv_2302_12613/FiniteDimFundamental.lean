module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.FiniteDimSpectral
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

/-!
# Fundamental Matrix, Variation-of-Constants, Lemma 2.1, and Next-Generation Integral

Formalization of the signed Riesz–Markov–Kakutani (RMK) extension `extendCLM` of bounded linear
operators $L \in \mathcal{L}(C([-\tau, 0], \mathbb{R}^m), \mathbb{R}^m)$, the fundamental matrix
$X(t)$ of $u'(t) = -V(u_t)$, Schumacher's ramp approximation
$X(t) x = \lim_{\varepsilon \to 0^+} [\Phi(t)(h^\varepsilon x)](0)$, exponential decay under
$s(-V) < 0$, the inhomogeneous variation-of-constants formula, Lemma 2.1
($\int_0^\infty X(s)\,ds = \hat{V}^{-1}$), and the next-generation integral identity
$\int_0^\infty F(\tilde{u}_t)\,dt = \hat{F}(\hat{V}^{-1} x)$ from Section 2 of Xiao-Qiang Zhao,
*The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs* (`arXiv:2302.12613v1`),
under standard Lean axioms.

## Source correspondence

* `main.tex`, Section 2 (lines 191–295).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported Matrix Matrix.Norms.Elementwise NNReal ENNReal

namespace Papers.arxiv_2302_12613

/-- Elementwise `ENormedAddMonoid` on `Matrix m n E` aligned with `Matrix.Norms.Elementwise`. -/
@[instance_reducible]
def matrixElementwiseENormedAddMonoid {m n E : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup E] : ENormedAddMonoid (Matrix m n E) :=
  @NormedAddGroup.toENormedAddMonoid (Matrix m n E) Matrix.normedAddCommGroup.toNormedAddGroup

attribute [scoped instance] matrixElementwiseENormedAddMonoid
private theorem matrixPseudoMetrizable {m n E : Type*} [Finite m] [Finite n]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix m n E) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (m → n → E))
private theorem matrixSecondCountable {m n E : Type*} [Finite m] [Finite n]
    [TopologicalSpace E] [SecondCountableTopology E] : SecondCountableTopology (Matrix m n E) :=
  inferInstanceAs (SecondCountableTopology (m → n → E))
attribute [local instance] matrixPseudoMetrizable matrixSecondCountable
open scoped Papers.arxiv_2302_12613

/-! ### Private measurability, CLM, and matrix helpers -/

private abbrev ContOp (τ : ℝ) (m : ℕ) := C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)
private lemma measurable_of_continuousOn_Ici_zero {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [Zero E] {u : ℝ → E}
    (hcont : ContinuousOn u (Ici 0)) (hneg : ∀ t < 0, u t = 0) : Measurable u := by
  have hm : Measurable fun t : ℝ ↦ if (0 : ℝ) ≤ t then u (max t 0) else 0 :=
    Measurable.ite (measurableSet_Ici (a := (0 : ℝ)))
      (hcont.comp_continuous (continuous_id.max continuous_const) fun _ ↦
        le_max_right _ _).measurable
      measurable_const
  rwa [show (fun t : ℝ ↦ if (0 : ℝ) ≤ t then u (max t 0) else 0) = u from funext fun t ↦ by
    by_cases ht : 0 ≤ t
    · simp [ht]
    · simp [ht, hneg t (not_le.mp ht)]] at hm
private lemma measurable_mulVec {α : Type*} [MeasurableSpace α] {m : ℕ}
    {A : α → Matrix (Fin m) (Fin m) ℝ} {v : α → Fin m → ℝ}
    (hA : Measurable A) (hv : Measurable v) : Measurable fun a ↦ A a *ᵥ v a :=
  Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    (hA.eval_matrix (i := i) (j := j)).mul ((measurable_pi_apply j).comp hv)
private lemma norm_mat_mulVec_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖A *ᵥ v‖ ≤ (m : ℝ) * ‖A‖ * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le.trans <|
      mul_le_mul (Matrix.norm_apply_le_norm A) (norm_le_pi_norm v j)
        (norm_nonneg _) (norm_nonneg A)).trans_eq (by simp [mul_assoc])
private def mulVecCLM {m : ℕ} (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
  LinearMap.mkContinuous
    ({ toFun := fun A ↦ A *ᵥ x
       map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
       map_smul' := fun c A ↦ Matrix.smul_mulVec c A x } :
      Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ))
    ((m : ℝ) * ‖x‖)
    (fun A ↦ (norm_mat_mulVec_le A x).trans_eq (by ring))
@[simp] private lemma mulVecCLM_apply {m : ℕ} (x : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    mulVecCLM x A = A *ᵥ x := rfl
private lemma mulVecCLM_integrable {α : Type*} [MeasurableSpace α] {ν : Measure α} {m : ℕ}
    (x : Fin m → ℝ) {A : α → Matrix (Fin m) (Fin m) ℝ} (hA : Integrable A ν) :
    Integrable (fun a ↦ A a *ᵥ x) ν :=
  (mulVecCLM x).integrable_comp hA
private lemma mulVecCLM_integral_comm {α : Type*} [MeasurableSpace α] {ν : Measure α} {m : ℕ}
    (x : Fin m → ℝ) {A : α → Matrix (Fin m) (Fin m) ℝ} (hA : Integrable A ν) :
    (∫ a, A a ∂ν) *ᵥ x = ∫ a, A a *ᵥ x ∂ν :=
  ((mulVecCLM x).integral_comp_comm hA).symm
private lemma mulVecCLM_intervalIntegral_comm {a b : ℝ} {m : ℕ} (x : Fin m → ℝ)
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} (hA : IntervalIntegrable A volume a b) :
    (∫ s in a..b, A s) *ᵥ x = ∫ s in a..b, A s *ᵥ x :=
  ((mulVecCLM x).intervalIntegral_comp_comm hA).symm
private lemma continuous_historyMap_max {τ : ℝ} {m : ℕ} {y : ℝ → Fin m → ℝ}
    (hy : ContinuousOn y (Ici (-τ))) :
    Continuous fun s : ℝ ↦ historyMap y hy (max s 0) (le_max_right s 0) :=
  (ContinuousMap.curry ⟨fun p : ℝ × Icc (-τ) 0 ↦ y (max p.1 0 + p.2.1),
      hy.comp_continuous (((continuous_id.max continuous_const).comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)) fun p ↦ by
          simp only [mem_Ici]; linarith [le_max_right p.1 0, p.2.2.1]⟩).continuous.congr
    fun _ ↦ by ext θ i; rfl

section FiniteDimFundamental
variable {τ : ℝ} {m : ℕ}

/-! ### Section 1: Signed RMK extension of operators on $C([-\tau, 0], \mathbb{R}^m)$ -/

private def singleContMap (j : Fin m) (f : C(Icc (-τ) 0, ℝ)) : C(Icc (-τ) 0, Fin m → ℝ) :=
  ⟨fun θ ↦ Pi.single j (f θ), continuous_pi fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simpa using f.continuous
    · simp_rw [Pi.single_eq_of_ne hkj]; exact continuous_const⟩
private lemma norm_singleContMap_le (j : Fin m) (f : C(Icc (-τ) 0, ℝ)) :
    ‖singleContMap j f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun θ ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun k ↦ by
      change ‖(Pi.single j (f θ) : Fin m → ℝ) k‖ ≤ ‖f‖
      by_cases hkj : k = j
      · subst hkj; rw [Pi.single_eq_same]; exact f.norm_coe_le_norm θ
      · rw [Pi.single_eq_of_ne hkj, norm_zero]; exact norm_nonneg f
private def coordFunctional (L : ContOp τ m) (i j : Fin m) : C_c(Icc (-τ) 0, ℝ) →ₗ[ℝ] ℝ where
  toFun f := L (singleContMap j f.toContinuousMap) i
  map_add' f g := by
    rw [show singleContMap j (f + g).toContinuousMap =
        singleContMap j f.toContinuousMap + singleContMap j g.toContinuousMap by
      ext θ k; simp [singleContMap, Pi.single_add], map_add, Pi.add_apply]
  map_smul' c f := by
    rw [show singleContMap j (c • f).toContinuousMap = c • singleContMap j f.toContinuousMap by
      ext θ k; by_cases hkj : k = j <;> simp [singleContMap, hkj], map_smul]; rfl
private lemma abs_coordFunctional_le (L : ContOp τ m) (i j : Fin m) (f : C_c(Icc (-τ) 0, ℝ)) :
    |coordFunctional L i j f| ≤ ‖L‖ * ‖f.toContinuousMap‖ :=
  ((norm_le_pi_norm (L (singleContMap j f.toContinuousMap)) i).trans (L.le_opNorm _)).trans
    (mul_le_mul_of_nonneg_left (norm_singleContMap_le j _) (norm_nonneg L))
private lemma coordFunctional_bddAbove (L : ContOp τ m) (i j : Fin m) (f : C_c(Icc (-τ) 0, ℝ)) :
    BddAbove (coordFunctional L i j '' Icc 0 f) := by
  refine ⟨‖L‖ * ‖f.toContinuousMap‖, ?_⟩; rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
  exact (le_abs_self _).trans ((abs_coordFunctional_le L i j g).trans <|
    mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le g.toContinuousMap
      (norm_nonneg f.toContinuousMap)).mpr fun θ ↦ by
        have hg0θ : 0 ≤ g.toContinuousMap θ := hg0 θ
        change |g.toContinuousMap θ| ≤ ‖f.toContinuousMap‖
        rw [abs_of_nonneg hg0θ]
        exact (hgf θ).trans ((le_abs_self _).trans (f.toContinuousMap.norm_coe_le_norm θ)))
      (norm_nonneg L))
private def rieszPosMeasure (L : ContOp τ m) (i j : Fin m) : Measure (Icc (-τ) 0) :=
  RealRMK.rieszMeasure
    (TauCeti.RealRMK.posPart (coordFunctional L i j) (coordFunctional_bddAbove L i j))
private def rieszNegMeasure (L : ContOp τ m) (i j : Fin m) : Measure (Icc (-τ) 0) :=
  RealRMK.rieszMeasure
    (TauCeti.RealRMK.negPart (coordFunctional L i j) (coordFunctional_bddAbove L i j))
private theorem isFiniteMeasure_rieszPosMeasure (L : ContOp τ m) (i j : Fin m) :
    IsFiniteMeasure (rieszPosMeasure L i j) :=
  show IsFiniteMeasure (RealRMK.rieszMeasure _) from ⟨isCompact_univ.measure_lt_top⟩
private theorem isFiniteMeasure_rieszNegMeasure (L : ContOp τ m) (i j : Fin m) :
    IsFiniteMeasure (rieszNegMeasure L i j) :=
  show IsFiniteMeasure (RealRMK.rieszMeasure _) from ⟨isCompact_univ.measure_lt_top⟩
attribute [local instance] isFiniteMeasure_rieszPosMeasure isFiniteMeasure_rieszNegMeasure
private lemma rieszMeasure_univ_real_le (L : ContOp τ m) (i j : Fin m) :
    (rieszPosMeasure L i j).real Set.univ ≤ ‖L‖ ∧ (rieszNegMeasure L i j).real Set.univ ≤ ‖L‖ := by
  let oneCc : C_c(Icc (-τ) 0, ℝ) :=
    ⟨ContinuousMap.const (Icc (-τ) 0) (1 : ℝ), HasCompactSupport.of_compactSpace _⟩
  have hgn : ∀ g : C_c(Icc (-τ) 0, ℝ), 0 ≤ g → g ≤ oneCc → ‖g.toContinuousMap‖ ≤ 1 :=
    fun g hg0 hg1 ↦ (ContinuousMap.norm_le _ zero_le_one).mpr fun θ ↦ by
      change |g θ| ≤ 1; rw [abs_of_nonneg (hg0 θ)]; exact hg1 θ
  refine ⟨?_, ?_⟩
  · rw [show (rieszPosMeasure L i j).real Set.univ = ∫ θ, oneCc θ ∂rieszPosMeasure L i j by
      simp [oneCc, integral_const], rieszPosMeasure, RealRMK.integral_rieszMeasure]
    exact TauCeti.RealRMK.posPart_apply_le _ (fun _ ↦ zero_le_one) fun g hg0 hg1 ↦
      (le_abs_self _).trans ((abs_coordFunctional_le L i j g).trans
        (mul_le_of_le_one_right (norm_nonneg L) (hgn g hg0 hg1)))
  · rw [show (rieszNegMeasure L i j).real Set.univ = ∫ θ, oneCc θ ∂rieszNegMeasure L i j by
      simp [oneCc, integral_const], rieszNegMeasure, RealRMK.integral_rieszMeasure]
    exact TauCeti.RealRMK.negPart_apply_le _ (fun _ ↦ zero_le_one) fun g hg0 hg1 ↦
      (neg_le_abs _).trans ((abs_coordFunctional_le L i j g).trans
        (mul_le_of_le_one_right (norm_nonneg L) (hgn g hg0 hg1)))

/-- Canonical signed Riesz–Markov–Kakutani extension of $L$ to bounded measurable functions
$[-\tau, 0] \to \mathbb{R}^m$. -/
def extendCLM (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (f : Icc (-τ) 0 → Fin m → ℝ) :
    Fin m → ℝ :=
  fun i ↦ ∑ j : Fin m,
    ((∫ θ, f θ j ∂rieszPosMeasure L i j) - (∫ θ, f θ j ∂rieszNegMeasure L i j))

/-- On continuous histories $\phi \in C([-\tau, 0], \mathbb{R}^m)$, `extendCLM L` agrees with
`L`. -/
@[simp] theorem extendCLM_eq_apply (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) : extendCLM L ϕ = L ϕ := by
  ext i
  have hϕ : ϕ = ∑ j : Fin m, singleContMap j
      ⟨fun θ ↦ ϕ θ j, (continuous_apply j).comp ϕ.continuous⟩ := by
    ext θ k; simp [singleContMap, Pi.single_apply]
  have hterm : ∀ j : Fin m, (∫ θ, ϕ θ j ∂rieszPosMeasure L i j) -
      (∫ θ, ϕ θ j ∂rieszNegMeasure L i j) =
      L (singleContMap j ⟨fun θ ↦ ϕ θ j, (continuous_apply j).comp ϕ.continuous⟩) i := fun j ↦
    TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
      (coordFunctional_bddAbove L i j)
      ⟨⟨fun θ ↦ ϕ θ j, (continuous_apply j).comp ϕ.continuous⟩, HasCompactSupport.of_compactSpace _⟩
  simp only [extendCLM, hterm]; conv_rhs => rw [hϕ, map_sum, Finset.sum_apply]

/-- On constant histories, `extendCLM L` agrees with `constEval L`. -/
@[simp] theorem extendCLM_const (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (x : Fin m → ℝ) : extendCLM L (fun _ ↦ x) = constEval L x :=
  extendCLM_eq_apply L (constHistory τ m x)

/-- `extendCLM L` vanishes at `0`. -/
@[simp] theorem extendCLM_zero (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    extendCLM L 0 = 0 := by ext i; simp [extendCLM]

/-- `extendCLM L` commutes with negation. -/
theorem extendCLM_neg (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (f : Icc (-τ) 0 → Fin m → ℝ) : extendCLM L (-f) = -extendCLM L f := by
  ext i; simp only [extendCLM, Pi.neg_apply, integral_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `extendCLM L` commutes with scalar multiplication. -/
theorem extendCLM_smul (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (c : ℝ)
    (f : Icc (-τ) 0 → Fin m → ℝ) : extendCLM L (c • f) = c • extendCLM L f := by
  ext i; simp only [extendCLM, Pi.smul_apply, smul_eq_mul, integral_const_mul, ← mul_sub,
    Finset.mul_sum]

private lemma integrable_coord_of_measurable_bounded {f : Icc (-τ) 0 → Fin m → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ θ, ‖f θ‖ ≤ C) (μ : Measure (Icc (-τ) 0))
    [IsFiniteMeasure μ] (j : Fin m) : Integrable (fun θ ↦ f θ j) μ :=
  Integrable.of_bound ((measurable_pi_apply j).comp hf).aestronglyMeasurable C
    (Eventually.of_forall fun θ ↦ (norm_le_pi_norm (f θ) j).trans (hC θ))

/-- Additivity of `extendCLM L` on bounded measurable functions. -/
theorem extendCLM_add (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {f g : Icc (-τ) 0 → Fin m → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_b : ∃ C, ∀ θ, ‖f θ‖ ≤ C) (hg_b : ∃ C, ∀ θ, ‖g θ‖ ≤ C) :
    extendCLM L (f + g) = extendCLM L f + extendCLM L g := by
  rcases hf_b with ⟨Cf, hCf⟩; rcases hg_b with ⟨Cg, hCg⟩
  ext i; simp only [extendCLM, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add (integrable_coord_of_measurable_bounded hf hCf _ j)
      (integrable_coord_of_measurable_bounded hg hCg _ j),
    integral_add (integrable_coord_of_measurable_bounded hf hCf _ j)
      (integrable_coord_of_measurable_bounded hg hCg _ j)]; ring

/-- Subtractivity of `extendCLM L` on bounded measurable functions. -/
theorem extendCLM_sub (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {f g : Icc (-τ) 0 → Fin m → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_b : ∃ C, ∀ θ, ‖f θ‖ ≤ C) (hg_b : ∃ C, ∀ θ, ‖g θ‖ ≤ C) :
    extendCLM L (f - g) = extendCLM L f - extendCLM L g := by
  rw [sub_eq_add_neg, extendCLM_add L hf hg.neg hf_b
    (let ⟨C, hC⟩ := hg_b; ⟨C, fun θ ↦ by simpa using hC θ⟩), extendCLM_neg, sub_eq_add_neg]

/-- Uniform total-variation norm bound for `extendCLM L`. -/
theorem norm_extendCLM_le (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (f : Icc (-τ) 0 → Fin m → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ θ, ‖f θ‖ ≤ C) :
    ‖extendCLM L f‖ ≤ (2 * (m : ℝ) * ‖L‖) * C :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun j _ ↦ by
      have ⟨hp, hn⟩ := rieszMeasure_univ_real_le L i j
      have h1 := (MeasureTheory.norm_integral_le_of_norm_le_const (μ := rieszPosMeasure L i j)
        (Eventually.of_forall fun θ ↦ (norm_le_pi_norm (f θ) j).trans (hf θ))).trans
        (mul_le_mul_of_nonneg_left hp hC)
      have h2 := (MeasureTheory.norm_integral_le_of_norm_le_const (μ := rieszNegMeasure L i j)
        (Eventually.of_forall fun θ ↦ (norm_le_pi_norm (f θ) j).trans (hf θ))).trans
        (mul_le_mul_of_nonneg_left hn hC)
      exact (norm_sub_le _ _).trans (by linarith : _ ≤ 2 * ‖L‖ * C)).trans_eq (by simp; ring)

private lemma measurable_extendCLM_uncurry {α : Type*} [MeasurableSpace α] (L : ContOp τ m)
    {f : α → Icc (-τ) 0 → Fin m → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a ↦ extendCLM L (f a)) :=
  Measurable.of_eval fun _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    have hm : StronglyMeasurable (Function.uncurry fun a θ ↦ f a θ j) :=
      ((measurable_pi_apply j).comp hf).stronglyMeasurable
    hm.integral_prod_right.measurable.sub hm.integral_prod_right.measurable
private lemma eval_integral_pi {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → Fin m → ℝ}
    (hf : Integrable f ν) (j : Fin m) : (∫ t, f t ∂ν) j = ∫ t, f t j ∂ν :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).integral_comp_comm hf).symm

/-- Joint integrability implies integrability of `t ↦ extendCLM L (f t)`. -/
theorem integrable_extendCLM_of_norm_le (hτ : 0 ≤ τ)
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {ν : Measure ℝ}
    {f : ℝ → Icc (-τ) 0 → Fin m → ℝ} (hf : Measurable (Function.uncurry f))
    {g : ℝ → ℝ} (hg : Integrable g ν) (hbound : ∀ᵐ t ∂ν, ∀ θ, ‖f t θ‖ ≤ g t) :
    Integrable (fun t ↦ extendCLM L (f t)) ν :=
  (hg.const_mul (2 * (m : ℝ) * ‖L‖)).mono' (measurable_extendCLM_uncurry L hf).aestronglyMeasurable
    (hbound.mono fun t ht ↦ norm_extendCLM_le L (f t)
      ((norm_nonneg (f t ⟨0, neg_nonpos.mpr hτ, le_rfl⟩)).trans (ht _)) ht)

/-- Fubini swap theorem for `extendCLM L` against any `SFinite` measure `ν` on `ℝ`. -/
theorem integral_extendCLM_eq (hτ : 0 ≤ τ) (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {ν : Measure ℝ} [SFinite ν] {f : ℝ → Icc (-τ) 0 → Fin m → ℝ}
    (hf : Measurable (Function.uncurry f)) {g : ℝ → ℝ} (hg : Integrable g ν)
    (hbound : ∀ᵐ t ∂ν, ∀ θ, ‖f t θ‖ ≤ g t) :
    ∫ t, extendCLM L (f t) ∂ν = extendCLM L (fun θ ↦ ∫ t, f t θ ∂ν) := by
  have hint_ext := integrable_extendCLM_of_norm_le hτ L hf hg hbound
  have hint_f : ∀ θ : Icc (-τ) 0, Integrable (fun t ↦ f t θ) ν := fun θ ↦
    hg.mono' (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (hbound.mono fun t ht ↦ ht θ)
  have hprod : ∀ (μ : Measure (Icc (-τ) 0)) [IsFiniteMeasure μ] (j : Fin m),
      Integrable (Function.uncurry fun t θ ↦ f t θ j) (ν.prod μ) := fun μ _ j ↦
    (hg.comp_fst μ).mono' ((measurable_pi_apply j).comp hf).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae hbound).mono fun p hp ↦
        (norm_le_pi_norm (f p.1 p.2) j).trans (hp p.2))
  ext i; rw [eval_integral_pi hint_ext i]
  have hterm : ∀ j : Fin m, Integrable (fun t ↦ (∫ θ, f t θ j ∂rieszPosMeasure L i j) -
      (∫ θ, f t θ j ∂rieszNegMeasure L i j)) ν :=
    fun j ↦ (hprod _ j).integral_prod_left.sub (hprod _ j).integral_prod_left
  change ∫ t, (∑ j : Fin m, _) ∂ν = ∑ j : Fin m, _
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : Integrable (fun t ↦ ∫ θ, f t θ j ∂rieszPosMeasure L i j) ν :=
    (hprod (rieszPosMeasure L i j) j).integral_prod_left
  have h2 : Integrable (fun t ↦ ∫ θ, f t θ j ∂rieszNegMeasure L i j) ν :=
    (hprod (rieszNegMeasure L i j) j).integral_prod_left
  rw [integral_sub h1 h2, MeasureTheory.integral_integral_swap (hprod (rieszPosMeasure L i j) j),
    MeasureTheory.integral_integral_swap (hprod (rieszNegMeasure L i j) j)]
  simp_rw [eval_integral_pi (hint_f _) j]

/-- Interval-integral Fubini swap for `extendCLM L` on `[a, b]` (`a ≤ b`). -/
theorem intervalIntegral_extendCLM_eq (hτ : 0 ≤ τ)
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {a b C : ℝ} (hab : a ≤ b)
    {f : ℝ → Icc (-τ) 0 → Fin m → ℝ} (hf : Measurable (Function.uncurry f))
    (hbound : ∀ t ∈ Icc a b, ∀ θ, ‖f t θ‖ ≤ C) :
    ∫ t in a..b, extendCLM L (f t) = extendCLM L (fun θ ↦ ∫ t in a..b, f t θ) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact integral_extendCLM_eq hτ L hf (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)) <|
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht θ ↦ hbound t ⟨ht.1.le, ht.2⟩ θ

/-- Columnwise signed RMK extension of $L$ to bounded measurable matrix-valued histories. -/
def extendCLM_mat (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (M : Icc (-τ) 0 → Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ extendCLM L (fun θ k ↦ M θ k j) i

/-- Uniform norm bound for `extendCLM_mat L`. -/
theorem norm_extendCLM_mat_le (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (M : Icc (-τ) 0 → Matrix (Fin m) (Fin m) ℝ) {C : ℝ} (hC : 0 ≤ C) (hM : ∀ θ, ‖M θ‖ ≤ C) :
    ‖extendCLM_mat L M‖ ≤ (2 * (m : ℝ) * ‖L‖) * C :=
  (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦
    (norm_le_pi_norm (extendCLM L (fun θ k ↦ M θ k j)) i).trans
      (norm_extendCLM_le L _ hC fun θ ↦ (pi_norm_le_iff_of_nonneg hC).mpr fun k ↦
        (Matrix.norm_apply_le_norm (M θ)).trans (hM θ))

/-- Matrix-vector compatibility of `extendCLM_mat` for bounded measurable `M`. -/
theorem extendCLM_mat_mulVec (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {M : Icc (-τ) 0 → Matrix (Fin m) (Fin m) ℝ}
    (hM_meas : ∀ j : Fin m, Measurable (fun θ k ↦ M θ k j))
    (hM_bdd : ∃ C, ∀ θ, ‖M θ‖ ≤ C) (x : Fin m → ℝ) :
    extendCLM_mat L M *ᵥ x = extendCLM L (fun θ ↦ M θ *ᵥ x) := by
  rcases hM_bdd with ⟨C, hC⟩
  have hint : ∀ (μ : Measure (Icc (-τ) 0)) [IsFiniteMeasure μ] (k j : Fin m),
      Integrable (fun θ ↦ M θ k j * x j) μ := fun μ _ k j ↦
    Integrable.of_bound
      (((measurable_pi_apply k).comp (hM_meas j)).mul measurable_const).aestronglyMeasurable
      (max C 0 * ‖x j‖) (Eventually.of_forall fun θ ↦ (norm_mul _ _).le.trans <|
        mul_le_mul_of_nonneg_right ((Matrix.norm_apply_le_norm (M θ)).trans
          ((hC θ).trans (le_max_left _ _))) (norm_nonneg _))
  ext i
  simp only [Matrix.mulVec, dotProduct, extendCLM_mat, Matrix.of_apply, extendCLM, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint _ k j,
    integral_finsetSum Finset.univ fun j _ ↦ hint _ k j, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_mul_const, sub_mul]

private lemma intervalIntegrable_extendCLM_shift {a b C : ℝ} (hC : 0 ≤ C) (L : ContOp τ m)
    {u : ℝ → Fin m → ℝ} (hu : Measurable u)
    (hb : ∀ s ∈ uIoc a b, ∀ θ : Icc (-τ) 0, ‖u (s + θ.1)‖ ≤ C) :
    IntervalIntegrable (fun s ↦ extendCLM L (fun θ ↦ u (s + θ.1))) volume a b :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (2 * (m : ℝ) * ‖L‖) * C))
    (measurable_extendCLM_uncurry L (f := fun s (θ : Icc (-τ) 0) ↦ u (s + θ.1))
      (hu.comp (measurable_fst.add
        (measurable_subtype_coe.comp measurable_snd)))).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ norm_extendCLM_le L _ hC (hb s hs))
private lemma intervalIntegrable_extendCLM_mat_shift {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (L : ContOp τ m) {Y : ℝ → Matrix (Fin m) (Fin m) ℝ} (hY : Measurable Y)
    (hb : ∀ s ∈ Ioc a b, ∀ θ : Icc (-τ) 0, ‖Y (s + θ.1)‖ ≤ C) :
    IntervalIntegrable (fun s ↦ extendCLM_mat L (fun θ ↦ Y (s + θ.1))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hm : Measurable (fun s ↦ extendCLM_mat L (fun θ ↦ Y (s + θ.1))) :=
    Measurable.of_eval_matrix _ fun i j ↦
      (measurable_pi_apply i).comp (measurable_extendCLM_uncurry L
        (f := fun s (θ : Icc (-τ) 0) k ↦ Y (s + θ.1) k j) <|
        Measurable.of_eval fun k ↦ (hY.eval_matrix (i := k) (j := j)).comp
          (measurable_fst.add (measurable_subtype_coe.comp measurable_snd)))
  exact (integrableOn_const (C := (2 * (m : ℝ) * ‖L‖) * C) (hs := measure_Ioc_lt_top.ne)).mono'
    hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      norm_extendCLM_mat_le L _ hC (hb s hs))

/-! ### Section 2: Fundamental matrix via weighted Banach contraction -/

private def tvConst (V : ContOp τ m) : ℝ := 2 * (m : ℝ) * ‖V‖
private def weightAlpha (V : ContOp τ m) : ℝ := 2 * tvConst V + 1
private lemma weightAlpha_pos (V : ContOp τ m) : 0 < weightAlpha V := by
  dsimp only [weightAlpha, tvConst]; positivity
private lemma weightAlpha_ratio_le (V : ContOp τ m) : tvConst V / weightAlpha V ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (weightAlpha_pos V) zero_lt_two]; dsimp only [weightAlpha]; linarith
private lemma integral_exp_le_div {α r : ℝ} (hα : 0 < α) :
    ∫ s in 0..r, Real.exp (α * s) ≤ Real.exp (α * r) / α := by
  rw [TauCeti.integral_exp_mul hα.ne', mul_zero, Real.exp_zero]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hα.le
private def matOne (m : ℕ) : Fin m → Fin m → ℝ := fun i j ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j
private def extendCLM_pi (L : ContOp τ m) (M : Icc (-τ) 0 → Fin m → Fin m → ℝ) :
    Fin m → Fin m → ℝ := fun i j ↦ extendCLM L (fun θ k ↦ M θ k j) i
private lemma norm_extendCLM_pi_le (L : ContOp τ m) (M : Icc (-τ) 0 → Fin m → Fin m → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ θ, ‖M θ‖ ≤ C) : ‖extendCLM_pi L M‖ ≤ tvConst L * C :=
  norm_extendCLM_mat_le L (fun θ ↦ Matrix.of (M θ)) hC hM
private lemma extendCLM_pi_sub (L : ContOp τ m) {M₁ M₂ : Icc (-τ) 0 → Fin m → Fin m → ℝ}
    (h₁ : Measurable M₁) (h₂ : Measurable M₂) (hb₁ : ∃ C, ∀ θ, ‖M₁ θ‖ ≤ C)
    (hb₂ : ∃ C, ∀ θ, ‖M₂ θ‖ ≤ C) :
    extendCLM_pi L (M₁ - M₂) = extendCLM_pi L M₁ - extendCLM_pi L M₂ := by
  rcases hb₁ with ⟨C₁, hC₁⟩; rcases hb₂ with ⟨C₂, hC₂⟩; funext i j
  have hcol : ∀ (M : Icc (-τ) 0 → Fin m → Fin m → ℝ) (C : ℝ), (∀ θ, ‖M θ‖ ≤ C) →
      ∃ C', ∀ θ, ‖(fun k ↦ M θ k j)‖ ≤ C' := fun M C hC ↦
    ⟨max C 0, fun θ ↦ (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun k ↦
      ((norm_le_pi_norm (M θ k) j).trans (norm_le_pi_norm (M θ) k)).trans
        ((hC θ).trans (le_max_left _ _))⟩
  exact congrFun (extendCLM_sub L
    (Measurable.of_eval fun k ↦ (measurable_pi_apply j).comp ((measurable_pi_apply k).comp h₁))
    (Measurable.of_eval fun k ↦ (measurable_pi_apply j).comp ((measurable_pi_apply k).comp h₂))
    (hcol M₁ C₁ hC₁) (hcol M₂ C₂ hC₂)) i
private def weightedZeroExt {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (v : C(Icc 0 T, Fin m → Fin m → ℝ))
    (r : ℝ) : Fin m → Fin m → ℝ :=
  if hr : 0 ≤ r then Real.exp (α * min r T) • v ⟨min r T, le_min hr hT, min_le_right r T⟩ else 0
private lemma measurable_weightedZeroExt {T : ℝ} (hT : 0 ≤ T) (α : ℝ)
    (v : C(Icc 0 T, Fin m → Fin m → ℝ)) : Measurable (weightedZeroExt hT α v) :=
  measurable_of_continuousOn_Ici_zero
    (((Real.continuous_exp.comp ((continuous_const : Continuous fun _ : ℝ ↦ α).mul
        ((continuous_id.max (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))).min
          (continuous_const : Continuous fun _ : ℝ ↦ T)))).smul
      (v.continuous.comp (Continuous.subtype_mk
        ((continuous_id.max (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))).min
          (continuous_const : Continuous fun _ : ℝ ↦ T))
        fun r : ℝ ↦ ⟨le_min (le_max_right r 0) hT, min_le_right _ _⟩))).continuousOn.congr
      fun r hr ↦ by simp [weightedZeroExt, mem_Ici.mp hr])
    fun r hr ↦ by simp [weightedZeroExt, not_le.mpr hr]
private lemma norm_weightedZeroExt_le {T : ℝ} (hT : 0 ≤ T) {α : ℝ} (hα : 0 ≤ α)
    (v : C(Icc 0 T, Fin m → Fin m → ℝ)) {r s : ℝ} (hrs : r ≤ s) :
    ‖weightedZeroExt hT α v r‖ ≤ Real.exp (α * s) * ‖v‖ := by
  by_cases hr : 0 ≤ r
  · simp only [weightedZeroExt, hr, ↓reduceDIte, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((min_le_left r T).trans hrs) hα)) (v.norm_coe_le_norm _) (norm_nonneg _) (Real.exp_nonneg _)
  · simp only [weightedZeroExt, hr, ↓reduceDIte, norm_zero]; positivity
private lemma intervalIntegrable_extendCLM_pi_shift {T b : ℝ} (hT : 0 ≤ T) (hb0 : 0 ≤ b)
    (hbT : b ≤ T) (V : ContOp τ m) (v : C(Icc 0 T, Fin m → Fin m → ℝ)) :
    IntervalIntegrable (fun s ↦ extendCLM_pi V (fun θ ↦
      weightedZeroExt hT (weightAlpha V) v (s + θ.1))) volume 0 b :=
  intervalIntegrable_extendCLM_mat_shift hb0 (by positivity) V
    (Y := fun r ↦ Matrix.of (weightedZeroExt hT (weightAlpha V) v r))
    (measurable_weightedZeroExt hT (weightAlpha V) v) fun s hs θ ↦
      norm_weightedZeroExt_le hT (weightAlpha_pos V).le v (s := T) (by linarith [hs.2, hbT, θ.2.2])
private def volterraOp {T : ℝ} (hT : 0 ≤ T) (V : ContOp τ m)
    (v : C(Icc 0 T, Fin m → Fin m → ℝ)) : C(Icc 0 T, Fin m → Fin m → ℝ) :=
  ⟨fun t ↦ Real.exp (-weightAlpha V * t.1) • (matOne m -
      ∫ s in 0..t.1, extendCLM_pi V (fun θ ↦ weightedZeroExt hT (weightAlpha V) v (s + θ.1))), by
    have hint : IntegrableOn
        (fun s ↦ extendCLM_pi V (fun θ ↦ weightedZeroExt hT (weightAlpha V) v (s + θ.1)))
        (uIcc 0 T) volume := by
      rw [uIcc_of_le hT, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
        (intervalIntegrable_extendCLM_pi_shift hT hT le_rfl V v)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
      (continuous_const.sub ((intervalIntegral.continuousOn_primitive_interval hint).comp_continuous
        continuous_subtype_val fun t : Icc 0 T ↦ by rw [uIcc_of_le hT]; exact t.2))⟩

private lemma contractingWith_volterraOp {T : ℝ} (hT : 0 ≤ T) (V : ContOp τ m) :
    ContractingWith (1 / 2 : ℝ≥0) (volterraOp hT V) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  dsimp only [ContinuousMap.sub_apply, Pi.sub_apply, volterraOp, ContinuousMap.coe_mk]
  rw [← smul_sub, sub_sub_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_sub_rev]
  have hint := fun v ↦ intervalIntegrable_extendCLM_pi_shift hT t.2.1 t.2.2 V v
  rw [← intervalIntegral.integral_sub (hint v₁) (hint v₂)]
  have hK_nn : 0 ≤ tvConst V := by dsimp only [tvConst]; positivity
  have hnorm_int : ‖∫ s in 0..t.1,
      (extendCLM_pi V (fun θ ↦ weightedZeroExt hT (weightAlpha V) v₁ (s + θ.1)) -
        extendCLM_pi V (fun θ ↦ weightedZeroExt hT (weightAlpha V) v₂ (s + θ.1)))‖ ≤
      (tvConst V * ‖v₁ - v₂‖) * (Real.exp (weightAlpha V * t.1) / weightAlpha V) := by
    have hle := (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans <|
      intervalIntegral.integral_mono_on t.2.1 ((hint v₁).sub (hint v₂)).norm
        (g := fun s : ℝ ↦ tvConst V * ‖v₁ - v₂‖ * Real.exp (weightAlpha V * s))
        (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable 0 t.1) fun s hs ↦ ?_
    · rw [intervalIntegral.integral_const_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (integral_exp_le_div (weightAlpha_pos V))
        (by positivity))
    have h1 := extendCLM_pi_sub V
      (M₁ := fun θ : Icc (-τ) 0 ↦ weightedZeroExt hT (weightAlpha V) v₁ (s + θ.1))
      (M₂ := fun θ : Icc (-τ) 0 ↦ weightedZeroExt hT (weightAlpha V) v₂ (s + θ.1))
      ((measurable_weightedZeroExt hT (weightAlpha V) v₁).comp
        (measurable_const.add measurable_subtype_coe))
      ((measurable_weightedZeroExt hT (weightAlpha V) v₂).comp
        (measurable_const.add measurable_subtype_coe))
      ⟨Real.exp (weightAlpha V * T) * ‖v₁‖, fun θ ↦ norm_weightedZeroExt_le hT
        (weightAlpha_pos V).le v₁ (by linarith [hs.2, t.2.2, θ.2.2])⟩
      ⟨Real.exp (weightAlpha V * T) * ‖v₂‖, fun θ ↦ norm_weightedZeroExt_le hT
        (weightAlpha_pos V).le v₂ (by linarith [hs.2, t.2.2, θ.2.2])⟩
    rw [show extendCLM_pi V (fun θ ↦ weightedZeroExt hT (weightAlpha V) v₁ (s + θ.1)) -
        extendCLM_pi V (fun θ ↦ weightedZeroExt hT (weightAlpha V) v₂ (s + θ.1)) =
        extendCLM_pi V (fun θ ↦ weightedZeroExt hT (weightAlpha V) (v₁ - v₂) (s + θ.1)) by
      rw [← h1]; congr 1; exact funext fun θ ↦ by
        by_cases h0 : 0 ≤ s + θ.1 <;> simp [weightedZeroExt, h0, smul_sub]]
    exact (norm_extendCLM_pi_le V _ (by positivity) fun θ ↦ norm_weightedZeroExt_le hT
      (weightAlpha_pos V).le (v₁ - v₂) (s := s) (by linarith [θ.2.2])).trans_eq (by ring)
  have h1 := (mul_le_mul_of_nonneg_left hnorm_int (Real.exp_nonneg (-weightAlpha V * t.1))).trans_eq
    (by ring : _ = (Real.exp (-weightAlpha V * t.1) * Real.exp (weightAlpha V * t.1)) *
      ((tvConst V / weightAlpha V) * ‖v₁ - v₂‖))
  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at h1
  have h2 : (tvConst V / weightAlpha V) * ‖v₁ - v₂‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖v₁ - v₂‖ := by
    push_cast
    exact mul_le_mul_of_nonneg_right (weightAlpha_ratio_le V) (norm_nonneg _)
  rw [neg_mul]
  exact h1.trans h2

private def volterraSolOn {T : ℝ} (hT : 0 ≤ T) (V : ContOp τ m) : C(Icc 0 T, Fin m → Fin m → ℝ) :=
  (contractingWith_volterraOp hT V).fixedPoint (volterraOp hT V)
private lemma volterraSolOn_eq {T : ℝ} (hT : 0 ≤ T) (V : ContOp τ m) (t : Icc 0 T) :
    Real.exp (weightAlpha V * t.1) • volterraSolOn hT V t = matOne m -
      ∫ s in 0..t.1, extendCLM_pi V (fun θ ↦
        weightedZeroExt hT (weightAlpha V) (volterraSolOn hT V) (s + θ.1)) := by
  have hfp := congrArg (fun f : C(Icc 0 T, Fin m → Fin m → ℝ) ↦ f t)
    (contractingWith_volterraOp hT V).fixedPoint_isFixedPt
  dsimp only [volterraOp, ContinuousMap.coe_mk] at hfp
  dsimp only [volterraSolOn]; rw [← hfp, smul_smul, ← Real.exp_add]; simp
private lemma eq_volterraSolOn_of_eq {T : ℝ} (hT : 0 ≤ T) (V : ContOp τ m)
    {Y : ℝ → Matrix (Fin m) (Fin m) ℝ} (hY_neg : ∀ r < 0, Y r = 0)
    (hY_cont : ContinuousOn Y (Icc 0 T))
    (hY_eq : ∀ t ∈ Icc 0 T, Y t = 1 - ∫ s in 0..t, extendCLM_mat V (fun θ ↦ Y (s + θ.1)))
    (t : Icc 0 T) : Y t.1 = Matrix.of (Real.exp (weightAlpha V * t.1) • volterraSolOn hT V t) := by
  let v : C(Icc 0 T, Fin m → Fin m → ℝ) :=
    ⟨fun s ↦ Real.exp (-weightAlpha V * s.1) • (fun i j ↦ Y s.1 i j),
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
        (hY_cont.comp_continuous continuous_subtype_val fun s ↦ s.2)⟩
  have hwe : ∀ r ≤ T, weightedZeroExt hT (weightAlpha V) v r = (fun i j ↦ Y r i j) := fun r hr ↦ by
    by_cases h0 : 0 ≤ r
    · simp only [weightedZeroExt, h0, ↓reduceDIte, min_eq_left hr]
      change Real.exp (weightAlpha V * r) •
        (Real.exp (-weightAlpha V * r) • (fun i j ↦ Y r i j)) = _
      rw [smul_smul, ← Real.exp_add]; simp
    · simp [weightedZeroExt, h0, hY_neg r (not_le.mp h0)]; rfl
  have hfp : Function.IsFixedPt (volterraOp hT V) v := ContinuousMap.ext fun s ↦ by
    dsimp only [volterraOp, v, ContinuousMap.coe_mk]; congr 1; rw [hY_eq s.1 s.2]; congr 1
    refine (intervalIntegral.integral_congr fun r hr ↦ ?_).symm; rw [uIcc_of_le s.2.1] at hr
    exact congrArg (extendCLM_pi V)
      (funext fun θ : Icc (-τ) 0 ↦ hwe (r + θ.1) (by linarith [hr.2, s.2.2, θ.2.2])).symm
  dsimp only [volterraSolOn]; rw [← (contractingWith_volterraOp hT V).fixedPoint_unique hfp]
  ext i j; change Y t.1 i j = (Real.exp (weightAlpha V * t.1) •
    (Real.exp (-weightAlpha V * t.1) • fun a b ↦ Y t.1 a b)) i j
  rw [smul_smul, ← Real.exp_add]; simp

/-- Fundamental matrix $X(t) \in \mathbb{R}^{m \times m}$ of $u'(t) = -V(u_t)$, vanishing for
$t < 0$, continuous on $[0, \infty)$ with $X(0) = I$, and satisfying
$X(t) = I - \int_0^t \widetilde{V}(X_s)\,ds$. -/
def fundamentalMatrix (_hτ : 0 ≤ τ) (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if ht : 0 ≤ t then Matrix.of (Real.exp (weightAlpha V * t) • volterraSolOn ht V ⟨t, ht, le_rfl⟩)
  else 0

private lemma fundamentalMatrix_eq_volterraSolOn (hτ : 0 ≤ τ) {T : ℝ} (hT : 0 ≤ T)
    (V : ContOp τ m) (t : Icc 0 T) :
    fundamentalMatrix hτ V t.1 =
      Matrix.of (Real.exp (weightAlpha V * t.1) • volterraSolOn hT V t) := by
  let uT : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
    Matrix.of (weightedZeroExt hT (weightAlpha V) (volterraSolOn hT V) r)
  have huT_on : ∀ s : Icc 0 T, uT s.1 =
      Matrix.of (Real.exp (weightAlpha V * s.1) • volterraSolOn hT V s) :=
    fun s ↦ by simp [uT, weightedZeroExt, s.2.1, min_eq_left s.2.2]
  have huT_cont : ContinuousOn uT (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr <|
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
      (volterraSolOn hT V).continuous).congr fun s ↦ (huT_on s).symm
  have h1 := eq_volterraSolOn_of_eq t.2.1 V
    (fun r hr ↦ by simp [uT, weightedZeroExt, not_le.mpr hr])
    (huT_cont.mono (Icc_subset_Icc_right t.2.2)) (fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
      rw [huT_on ⟨s, hsT⟩]; exact volterraSolOn_eq hT V ⟨s, hsT⟩) ⟨t.1, t.2.1, le_rfl⟩
  rw [huT_on t] at h1; simpa only [fundamentalMatrix, t.2.1, ↓reduceDIte] using h1.symm

/-- `fundamentalMatrix hτ V t = 0` for `t < 0`. -/
theorem fundamentalMatrix_of_neg (hτ : 0 ≤ τ) (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {t : ℝ} (ht : t < 0) : fundamentalMatrix hτ V t = 0 := by
  simp [fundamentalMatrix, not_le.mpr ht]

/-- `fundamentalMatrix hτ V` is continuous on `[0, ∞)`. -/
theorem continuousOn_fundamentalMatrix_Ici (hτ : 0 ≤ τ)
    (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    ContinuousOn (fundamentalMatrix hτ V) (Ici 0) := by
  intro t₀ ht₀; set T : ℝ := t₀ + 1; have hT : 0 ≤ T := by linarith [mem_Ici.mp ht₀]
  have hc : ContinuousOn (fun t : ℝ ↦ Matrix.of (Real.exp (weightAlpha V * t) •
      volterraSolOn hT V (projIcc 0 T hT t))) (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((volterraSolOn hT V).continuous.comp continuous_projIcc)).continuousOn
  refine (hc t₀ ht₀).congr_of_eventuallyEq ?_ (by
    rw [fundamentalMatrix_eq_volterraSolOn hτ hT V ⟨t₀, ht₀, by linarith⟩,
      projIcc_of_mem hT ⟨ht₀, by linarith⟩])
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show t₀ < T by linarith)),
    self_mem_nhdsWithin] with t (ht_lt : t < T) (ht_ge : 0 ≤ t)
  rw [fundamentalMatrix_eq_volterraSolOn hτ hT V ⟨t, ht_ge, ht_lt.le⟩,
    projIcc_of_mem hT ⟨ht_ge, ht_lt.le⟩]

private lemma measurable_fundamentalMatrix (hτ : 0 ≤ τ) (V : ContOp τ m) :
    Measurable (fundamentalMatrix hτ V) :=
  measurable_of_continuousOn_Ici_zero (continuousOn_fundamentalMatrix_Ici hτ V)
    fun _ hr ↦ fundamentalMatrix_of_neg hτ V hr
private lemma exists_bound_fundamentalMatrix_le (hτ : 0 ≤ τ) (V : ContOp τ m) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≤ T, ‖fundamentalMatrix hτ V s‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    ((continuousOn_fundamentalMatrix_Ici hτ V).mono Icc_subset_Ici_self)
  refine ⟨max C 0, le_max_right _ _, fun s hs ↦ ?_⟩
  by_cases h0 : 0 ≤ s
  · exact (hC s ⟨h0, hs⟩).trans (le_max_left _ _)
  · rw [fundamentalMatrix_of_neg hτ V (not_le.mp h0), norm_zero]; exact le_max_right _ _

/-- Matrix Volterra integral equation for `fundamentalMatrix hτ V` ($t \ge 0$):
$X(t) = I - \int_0^t \widetilde{V}(X_s)\,ds$. -/
theorem fundamentalMatrix_eq_one_sub_integral (hτ : 0 ≤ τ)
    (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    fundamentalMatrix hτ V t =
      1 - ∫ s in 0..t, extendCLM_mat V (fun θ ↦ fundamentalMatrix hτ V (s + θ.1)) := by
  rw [fundamentalMatrix_eq_volterraSolOn hτ ht V ⟨t, ht, le_rfl⟩]
  change Real.exp (weightAlpha V * t) • volterraSolOn ht V ⟨t, ht, le_rfl⟩ = _
  rw [volterraSolOn_eq ht V ⟨t, ht, le_rfl⟩]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le ht] at hs
  congr 1; exact funext fun θ ↦ by
    by_cases h0 : 0 ≤ s + θ.1
    · have hmem : s + θ.1 ∈ Icc 0 t := ⟨h0, by linarith [hs.2, θ.2.2]⟩
      rw [fundamentalMatrix_eq_volterraSolOn hτ ht V ⟨s + θ.1, hmem⟩]
      simp [weightedZeroExt, h0, min_eq_left hmem.2]; rfl
    · simp [weightedZeroExt, fundamentalMatrix, h0]; rfl

/-- `fundamentalMatrix hτ V 0 = 1`. -/
@[simp] theorem fundamentalMatrix_zero (hτ : 0 ≤ τ)
    (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : fundamentalMatrix hτ V 0 = 1 := by
  rw [fundamentalMatrix_eq_one_sub_integral hτ V le_rfl, intervalIntegral.integral_same, sub_zero]

/-- Uniqueness of the fundamental matrix on $\mathbb{R}$. -/
theorem eqOn_fundamentalMatrix_of_volterra (hτ : 0 ≤ τ)
    (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {Y : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hY_neg : ∀ t < 0, Y t = 0) (hY_cont : ContinuousOn Y (Ici 0))
    (hY_eq : ∀ t ≥ 0, Y t = 1 - ∫ s in 0..t, extendCLM_mat V (fun θ ↦ Y (s + θ.1))) (t : ℝ) :
    Y t = fundamentalMatrix hτ V t := by
  by_cases ht : 0 ≤ t
  · rw [fundamentalMatrix_eq_volterraSolOn hτ ht V ⟨t, ht, le_rfl⟩]
    exact eq_volterraSolOn_of_eq ht V hY_neg (hY_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hY_eq s hs.1) ⟨t, ht, le_rfl⟩
  · rw [hY_neg t (not_le.mp ht), fundamentalMatrix_of_neg hτ V (not_le.mp ht)]

/-- Vector Volterra integral equation for `fundamentalMatrix hτ V t *ᵥ x` ($t \ge 0$). -/
theorem fundamentalMatrix_mulVec_eq_sub_integral (hτ : 0 ≤ τ)
    (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (x : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fundamentalMatrix hτ V t *ᵥ x =
      x - ∫ s in 0..t, extendCLM V (fun θ ↦ fundamentalMatrix hτ V (s + θ.1) *ᵥ x) := by
  obtain ⟨MX, hMX, hX_le⟩ := exists_bound_fundamentalMatrix_le hτ V t
  have hint_mat := intervalIntegrable_extendCLM_mat_shift ht hMX V
    (measurable_fundamentalMatrix hτ V) fun s hs θ ↦ hX_le _ (by linarith [hs.2, θ.2.2])
  rw [fundamentalMatrix_eq_one_sub_integral hτ V ht, Matrix.sub_mulVec, Matrix.one_mulVec,
    mulVecCLM_intervalIntegral_comm x hint_mat]
  refine congrArg (x - ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [uIcc_of_le ht] at hs
  exact extendCLM_mat_mulVec V (M := fun θ ↦ fundamentalMatrix hτ V (s + θ.1))
    (fun j ↦ Measurable.of_eval fun k ↦
      ((measurable_fundamentalMatrix hτ V).eval_matrix (i := k) (j := j)).comp
        (measurable_const.add measurable_subtype_coe))
    ⟨MX, fun θ ↦ hX_le _ (by linarith [hs.2, θ.2.2])⟩ x

/-! ### Section 3: Schumacher ramp limit and exponential decay under $s(-V) < 0$ -/

/-- Piecewise-linear Schumacher ramp $h^\varepsilon(\theta) = \max(1 + \theta / \varepsilon, 0)$ on
$[-\tau, 0]$ for $\varepsilon > 0$. -/
def schumacherRamp (_hτ : 0 ≤ τ) (ε : ℝ) : C(Icc (-τ) 0, ℝ) :=
  if _hε : 0 < ε then ⟨fun θ ↦ max (1 + θ.1 / ε) 0,
    (continuous_const.add (continuous_subtype_val.div_const ε)).max continuous_const⟩
  else ContinuousMap.const (Icc (-τ) 0) 1

/-- Nonnegativity of `schumacherRamp`. -/
theorem schumacherRamp_nonneg (hτ : 0 ≤ τ) (ε : ℝ) (θ : Icc (-τ) 0) :
    0 ≤ schumacherRamp hτ ε θ := by by_cases hε : 0 < ε <;> simp [schumacherRamp, hε]

/-- Upper bound `schumacherRamp hτ ε θ ≤ 1`. -/
theorem schumacherRamp_le_one (hτ : 0 ≤ τ) (ε : ℝ) (θ : Icc (-τ) 0) :
    schumacherRamp hτ ε θ ≤ 1 := by
  by_cases hε : 0 < ε
  · simp only [schumacherRamp, hε, ↓reduceDIte, ContinuousMap.coe_mk, max_le_iff]
    exact ⟨by linarith [div_nonpos_of_nonpos_of_nonneg θ.2.2 hε.le], zero_le_one⟩
  · simp [schumacherRamp, hε]

/-- Endpoint value `schumacherRamp hτ ε 0 = 1`. -/
@[simp] theorem schumacherRamp_zero (hτ : 0 ≤ τ) (ε : ℝ) :
    schumacherRamp hτ ε ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ = 1 := by
  by_cases hε : 0 < ε <;> simp [schumacherRamp, hε]

/-- Vanishing of `schumacherRamp` on $[-\tau, -\varepsilon]$ for $\varepsilon > 0$. -/
theorem schumacherRamp_eq_zero_of_le (hτ : 0 ≤ τ) {ε : ℝ} (hε : 0 < ε) {θ : Icc (-τ) 0}
    (hθ : θ.1 ≤ -ε) : schumacherRamp hτ ε θ = 0 := by
  simp only [schumacherRamp, hε, ↓reduceDIte, ContinuousMap.coe_mk, max_eq_right_iff]
  linarith [(div_le_iff₀ hε).mpr (by linarith : θ.1 ≤ -1 * ε)]

/-- **Schumacher ramp limit** (`main.tex` L231–245): for any family of continuous ramps
$h^\varepsilon : [-\tau, 0] \to [0, 1]$ with $h^\varepsilon(0) = 1$ and $h^\varepsilon(\theta) = 0$
for $\theta \le -\varepsilon$, $[\Phi(t)(h^\varepsilon \cdot x)](0) \to X(t) x$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_fdeSemigroup_ramp_apply (hτ : 0 ≤ τ)
    (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (h : ℝ → C(Icc (-τ) 0, ℝ))
    (hh : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ θ : Icc (-τ) 0, 0 ≤ h ε θ ∧ h ε θ ≤ 1) ∧ h ε ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ = 1 ∧
      ∀ θ : Icc (-τ) 0, θ.1 ≤ -ε → h ε θ = 0)
    {t : ℝ} (ht : 0 ≤ t) (x : Fin m → ℝ) :
    Tendsto (fun ε ↦ (fdeSemigroup hτ (-V)).realOperator t
        ⟨fun θ ↦ h ε θ • x, (h ε).continuous.smul continuous_const⟩
        ⟨0, neg_nonpos.mpr hτ, le_rfl⟩)
      (𝓝[>] (0 : ℝ)) (𝓝 (fundamentalMatrix hτ V t *ᵥ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set α : ℝ := weightAlpha V; set K : ℝ := tvConst V; set B : ℝ := 2 * K * Real.exp (α * t) * ‖x‖
  have hK_nn : 0 ≤ K := by dsimp only [K, tvConst]; positivity
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).const_mul B)
  filter_upwards [hh, self_mem_nhdsWithin] with ε ⟨h01, hzero, hvan⟩ (hε_pos : 0 < ε)
  let ϕ : C(Icc (-τ) 0, Fin m → ℝ) := ⟨fun θ ↦ h ε θ • x, (h ε).continuous.smul continuous_const⟩
  let uε := fdeSolution hτ (-V) ϕ
  let u : ℝ → Fin m → ℝ := fun r ↦ fundamentalMatrix hτ V r *ᵥ x
  let d : ℝ → Fin m → ℝ := fun r ↦ uε r - u r
  let dPos : ℝ → Fin m → ℝ := fun r ↦ if 0 ≤ r then d r else 0
  let dNeg : ℝ → Fin m → ℝ := fun r ↦ if r < 0 then uε r else 0
  have hu_cont : ContinuousOn u (Ici 0) :=
    ((mulVecCLM x).continuous.comp_continuousOn (continuousOn_fundamentalMatrix_Ici hτ V)).congr
      fun r _ ↦ (mulVecCLM_apply x (fundamentalMatrix hτ V r)).symm
  have hu_meas : Measurable u := measurable_of_continuousOn_Ici_zero hu_cont
    fun r hr ↦ by simp [u, fundamentalMatrix_of_neg hτ V hr]
  have hwd_cont : ContinuousOn (fun s ↦ Real.exp (-α * s) * ‖d s‖) (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((continuous_fdeSolution hτ (-V) ϕ).continuousOn.sub (hu_cont.mono Icc_subset_Ici_self)).norm
  obtain ⟨tStar, htStar_mem, htStar_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht⟩ hwd_cont
  set Mε : ℝ := Real.exp (-α * tStar) * ‖d tStar‖; have hMε_nn : 0 ≤ Mε := by positivity
  have hMε_bound : ∀ s ∈ Icc 0 t, ‖d s‖ ≤ Real.exp (α * s) * Mε := fun s hs ↦ by
    have hmul := mul_le_mul_of_nonneg_left (htStar_max hs) (Real.exp_nonneg (α * s))
    rw [← mul_assoc, ← Real.exp_add] at hmul; simpa [Mε, mul_comm] using hmul
  have hdPos_meas : Measurable dPos := measurable_of_continuousOn_Ici_zero
    (((continuous_fdeSolution hτ (-V) ϕ).continuousOn.sub hu_cont).congr fun r hr ↦ by
      simp [dPos, d, uε, mem_Ici.mp hr]) (fun r hr ↦ by simp [dPos, not_le.mpr hr])
  have hdNeg_meas : Measurable dNeg :=
    (continuous_fdeSolution hτ (-V) ϕ).measurable.ite measurableSet_Iio measurable_const
  have hdNeg_bound : ∀ s ∈ Icc 0 t, ∀ θ : Icc (-τ) 0, ‖dNeg (s + θ.1)‖ ≤ ‖x‖ := fun s hs θ ↦ by
    by_cases hneg : s + θ.1 < 0
    · have hmem : s + θ.1 ∈ Icc (-τ) 0 := ⟨by linarith [hs.1, θ.2.1], hneg.le⟩
      simp only [dNeg, hneg, ↓reduceIte, uε, fdeSolution_apply_init hτ (-V) ϕ ⟨s + θ.1, hmem⟩]
      change ‖h ε ⟨s + θ.1, hmem⟩ • x‖ ≤ ‖x‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h01 _).1]
      exact mul_le_of_le_one_left (norm_nonneg x) (h01 _).2
    · simp [dNeg, hneg]
  have hdPos_bound : ∀ s ∈ Icc 0 t, ∀ θ : Icc (-τ) 0,
      ‖dPos (s + θ.1)‖ ≤ Real.exp (α * s) * Mε := fun s hs θ ↦ by
    by_cases h0 : 0 ≤ s + θ.1
    · simp only [dPos, h0, ↓reduceIte]
      exact (hMε_bound (s + θ.1) ⟨h0, by linarith [hs.2, θ.2.2]⟩).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [θ.2.2])
          (weightAlpha_pos V).le)) hMε_nn)
    · simp only [dPos, h0, ↓reduceIte, norm_zero]; positivity
  obtain ⟨MX, hMX, hX_le⟩ := exists_bound_fundamentalMatrix_le hτ V t
  obtain ⟨Cε, hCε⟩ := (isCompact_Icc (a := -τ) (b := t)).exists_bound_of_continuousOn
    (continuous_fdeSolution hτ (-V) ϕ).continuousOn
  have hstep : ∀ r ∈ Icc 0 t, Real.exp (-α * r) * ‖d r‖ ≤ (1 / 2) * Mε + K * ε * ‖x‖ := by
    intro r hr
    have huε_r : uε r = x - ∫ s in 0..r, extendCLM V (fun θ ↦ uε (s + θ.1)) := by
      have h1 := fdeSolution_eq_integral hτ (-V) ϕ hr.1
      rw [show ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ = x by
        change h ε ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ • x = x; rw [hzero, one_smul]] at h1
      change uε r = _ at h1 ⊢; rw [h1, sub_eq_add_neg, ← intervalIntegral.integral_neg]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le hr.1] at hs
      rw [neg_apply, ← extendCLM_eq_apply V]; congr 2; ext θ; simp [uε, max_eq_left hs.1]
    have hint_pos := intervalIntegrable_extendCLM_shift (by positivity : 0 ≤ Real.exp (α * t) * Mε)
      V hdPos_meas fun s hs θ ↦ by
        rw [uIoc_of_le hr.1] at hs
        exact (hdPos_bound s ⟨hs.1.le, hs.2.trans hr.2⟩ θ).trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hr.2)
            (weightAlpha_pos V).le)) hMε_nn)
    have hint_neg := intervalIntegrable_extendCLM_shift (norm_nonneg x) V hdNeg_meas fun s hs θ ↦ by
      rw [uIoc_of_le hr.1] at hs; exact hdNeg_bound s ⟨hs.1.le, hs.2.trans hr.2⟩ θ
    have hd_eq : d r = -((∫ s in 0..r, extendCLM V (fun θ ↦ dPos (s + θ.1))) +
        ∫ s in 0..r, extendCLM V (fun θ ↦ dNeg (s + θ.1))) := by
      have hint_uε := intervalIntegrable_extendCLM_shift (le_max_right Cε 0) V
        (continuous_fdeSolution hτ (-V) ϕ).measurable fun s hs θ ↦ by
          rw [uIoc_of_le hr.1] at hs
          exact (hCε _ ⟨by linarith [hs.1, θ.2.1], by linarith [hs.2, hr.2, θ.2.2]⟩).trans
            (le_max_left Cε 0)
      have hint_u := intervalIntegrable_extendCLM_shift (by positivity : 0 ≤ (m : ℝ) * MX * ‖x‖) V
        hu_meas fun s hs θ ↦ by
          rw [uIoc_of_le hr.1] at hs
          exact (norm_mat_mulVec_le _ _).trans <| mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hX_le _ (by linarith [hs.2, hr.2, θ.2.2]))
              (Nat.cast_nonneg m)) (norm_nonneg x)
      change uε r - fundamentalMatrix hτ V r *ᵥ x = _
      rw [huε_r, fundamentalMatrix_mulVec_eq_sub_integral hτ V x hr.1, sub_sub_sub_cancel_left,
        ← intervalIntegral.integral_sub hint_u hint_uε,
        ← intervalIntegral.integral_add hint_pos hint_neg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le hr.1] at hs
      have hsub := extendCLM_sub V (f := fun θ : Icc (-τ) 0 ↦ uε (s + θ.1))
        (g := fun θ : Icc (-τ) 0 ↦ u (s + θ.1))
        ((continuous_fdeSolution hτ (-V) ϕ).measurable.comp
          (measurable_const.add measurable_subtype_coe))
        (hu_meas.comp (measurable_const.add measurable_subtype_coe))
        ⟨max Cε 0, fun θ ↦ (hCε _ ⟨by linarith [hs.1, θ.2.1],
          by linarith [hs.2, hr.2, θ.2.2]⟩).trans (le_max_left _ _)⟩
        ⟨(m : ℝ) * MX * ‖x‖, fun θ ↦ (norm_mat_mulVec_le _ _).trans <|
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hX_le _ (by linarith [hs.2, hr.2, θ.2.2])) (Nat.cast_nonneg m)) (norm_nonneg x)⟩
      have hadd := extendCLM_add V (f := fun θ : Icc (-τ) 0 ↦ dPos (s + θ.1))
        (g := fun θ : Icc (-τ) 0 ↦ dNeg (s + θ.1))
        (hdPos_meas.comp (measurable_const.add measurable_subtype_coe))
        (hdNeg_meas.comp (measurable_const.add measurable_subtype_coe))
        ⟨Real.exp (α * s) * Mε, hdPos_bound s ⟨hs.1, hs.2.trans hr.2⟩⟩
        ⟨‖x‖, hdNeg_bound s ⟨hs.1, hs.2.trans hr.2⟩⟩
      rw [← hadd, show (fun θ : Icc (-τ) 0 ↦ dPos (s + θ.1)) + (fun θ ↦ dNeg (s + θ.1)) =
          (fun θ ↦ uε (s + θ.1)) - (fun θ ↦ u (s + θ.1)) by
        ext θ; by_cases h0 : 0 ≤ s + θ.1
        · simp [dPos, dNeg, d, h0, not_lt.mpr h0]
        · simp [dPos, dNeg, d, u, h0, not_le.mp h0, fundamentalMatrix_of_neg hτ V (not_le.mp h0)],
        hsub, neg_sub]
    have hpos_est : ‖∫ s in 0..r, extendCLM V (fun θ ↦ dPos (s + θ.1))‖ ≤
        (K / α) * Real.exp (α * r) * Mε := by
      have h1 := (intervalIntegral.norm_integral_le_integral_norm hr.1).trans <|
        intervalIntegral.integral_mono_on hr.1 hint_pos.norm
          (g := fun s : ℝ ↦ (K * Mε) * Real.exp (α * s))
          (((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable 0 r) fun s hs ↦
            (norm_extendCLM_le V _ (by positivity)
              (hdPos_bound s ⟨hs.1, hs.2.trans hr.2⟩)).trans_eq (by dsimp only [K, tvConst]; ring)
      rw [intervalIntegral.integral_const_mul] at h1
      exact h1.trans <| (mul_le_mul_of_nonneg_left (integral_exp_le_div (weightAlpha_pos V))
        (mul_nonneg hK_nn hMε_nn)).trans_eq (by dsimp only [α]; ring)
    have hneg_est : ‖∫ s in 0..r, extendCLM V (fun θ ↦ dNeg (s + θ.1))‖ ≤ K * ε * ‖x‖ := by
      rw [intervalIntegral_extendCLM_eq hτ V hr.1 (f := fun s (θ : Icc (-τ) 0) ↦ dNeg (s + θ.1))
        (hdNeg_meas.comp (measurable_fst.add (measurable_subtype_coe.comp measurable_snd)))
        (fun s hs θ ↦ hdNeg_bound s ⟨hs.1, hs.2.trans hr.2⟩ θ)]
      refine (norm_extendCLM_le V _ (C := ε * ‖x‖) (by positivity) fun θ ↦ ?_).trans_eq
        (by dsimp only [K, tvConst]; ring)
      rw [intervalIntegral.integral_of_le hr.1]; refine (norm_integral_le_integral_norm _).trans ?_
      let ind : ℝ → ℝ := (Ioc (-θ.1 - ε) (-θ.1)).indicator (fun _ ↦ ‖x‖)
      have hind_int : Integrable ind volume :=
        (integrableOn_const (C := ‖x‖) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
          measurableSet_Ioc
      have hint_norm : IntegrableOn (fun s ↦ ‖dNeg (s + θ.1)‖) (Ioc 0 r) volume :=
        (integrableOn_const (C := ‖x‖) (hs := measure_Ioc_lt_top.ne)).mono'
          (hdNeg_meas.comp (measurable_id.add measurable_const)).norm.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            simpa only [Real.norm_eq_abs, abs_norm] using
              hdNeg_bound s ⟨hs.1.le, hs.2.trans hr.2⟩ θ)
      refine (setIntegral_mono_on hint_norm hind_int.integrableOn measurableSet_Ioc
        fun s hs ↦ ?_).trans <|
        (setIntegral_le_integral hind_int (Eventually.of_forall fun _ ↦
          indicator_nonneg (fun _ _ ↦ norm_nonneg x) _)).trans_eq <| by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc]
          simp [max_eq_left hε_pos.le]
      dsimp only [ind]; by_cases hmem : s ∈ Ioc (-θ.1 - ε) (-θ.1)
      · rw [indicator_of_mem hmem]; exact hdNeg_bound s ⟨hs.1.le, hs.2.trans hr.2⟩ θ
      · rw [indicator_of_notMem hmem]; by_cases hneg : s + θ.1 < 0
        · have hle_neg : s + θ.1 ≤ -ε := by
            by_contra hgt; push Not at hgt; exact hmem ⟨by linarith, by linarith⟩
          have hIcc : s + θ.1 ∈ Icc (-τ) 0 := ⟨by linarith [hs.1, θ.2.1], hneg.le⟩
          simp only [dNeg, hneg, ↓reduceIte, uε, fdeSolution_apply_init hτ (-V) ϕ ⟨s + θ.1, hIcc⟩]
          change ‖h ε ⟨s + θ.1, hIcc⟩ • x‖ ≤ 0
          rw [hvan ⟨s + θ.1, hIcc⟩ hle_neg, zero_smul, norm_zero]
        · simp [dNeg, hneg]
    have hd_norm : ‖d r‖ ≤ (K / α) * Real.exp (α * r) * Mε + K * ε * ‖x‖ := by
      rw [hd_eq, norm_neg]; exact (norm_add_le _ _).trans (add_le_add hpos_est hneg_est)
    have hexp_le_one : Real.exp (-α * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [weightAlpha_pos V, hr.1])
    calc Real.exp (-α * r) * ‖d r‖
        ≤ (K / α) * (Real.exp (-α * r) * Real.exp (α * r)) * Mε +
            Real.exp (-α * r) * (K * ε * ‖x‖) :=
          (mul_le_mul_of_nonneg_left hd_norm (Real.exp_nonneg _)).trans_eq (by ring)
      _ = (K / α) * Mε + Real.exp (-α * r) * (K * ε * ‖x‖) := by rw [← Real.exp_add]; simp
      _ ≤ (1 / 2) * Mε + K * ε * ‖x‖ := by
          linarith [mul_le_mul_of_nonneg_right (weightAlpha_ratio_le V) hMε_nn,
            mul_le_mul_of_nonneg_right hexp_le_one (by positivity : 0 ≤ K * ε * ‖x‖)]
  have hMε_le : Mε ≤ 2 * K * ε * ‖x‖ := by linarith [hstep tStar htStar_mem]
  rw [fdeSemigroup_realOperator_apply hτ (-V) ht ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩, add_zero]
  exact (hMε_bound t ⟨ht, le_rfl⟩).trans <|
    (mul_le_mul_of_nonneg_left hMε_le (Real.exp_nonneg _)).trans_eq (by dsimp only [B]; ring)

/-- Exponential decay of `fundamentalMatrix hτ V` when $s(-V) < 0$ ($m \ge 1$). -/
theorem exists_exp_bound_fundamentalMatrix_of_fdeStabilityModulus_neg (hτ : 0 ≤ τ) [NeZero m]
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hs : fdeStabilityModulus hτ (-V) < 0) :
    ∃ α M : ℝ, 0 < α ∧ 0 < M ∧ ∀ t ≥ 0, ‖fundamentalMatrix hτ V t‖ ≤ M * Real.exp (-α * t) := by
  set α : ℝ := -fdeStabilityModulus hτ (-V) / 2; have hα : 0 < α := by dsimp only [α]; linarith
  have hlt : (fdeSemigroup hτ (-V)).growthBound < ((-α : ℝ) : EReal) := by
    rw [fdeSemigroup_growthBound_eq hτ (-V), EReal.coe_lt_coe_iff]; dsimp only [α]; linarith
  obtain ⟨M, hb⟩ := (fdeSemigroup hτ (-V)).exists_hasGrowthBound_of_growthBound_lt hlt
  refine ⟨α, M, hα, zero_lt_one.trans_le hb.one_le, fun t ht ↦
    (Matrix.norm_le_iff (by have := hb.one_le; positivity)).mpr fun i j ↦ ?_⟩
  have hh : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ θ : Icc (-τ) 0, 0 ≤ schumacherRamp hτ ε θ ∧ schumacherRamp hτ ε θ ≤ 1) ∧
      schumacherRamp hτ ε ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ = 1 ∧
      ∀ θ : Icc (-τ) 0, θ.1 ≤ -ε → schumacherRamp hτ ε θ = 0 :=
    eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      ⟨fun θ ↦ ⟨schumacherRamp_nonneg hτ ε θ, schumacherRamp_le_one hτ ε θ⟩,
        schumacherRamp_zero hτ ε, fun _ hθ ↦ schumacherRamp_eq_zero_of_le hτ hε hθ⟩
  have hcol : ‖fundamentalMatrix hτ V t *ᵥ Pi.single j 1‖ ≤ M * Real.exp (-α * t) :=
    le_of_tendsto (tendsto_fdeSemigroup_ramp_apply hτ V (schumacherRamp hτ) hh ht
      (Pi.single j 1)).norm (Eventually.of_forall fun ε ↦ by
        let ϕ : C(Icc (-τ) 0, Fin m → ℝ) :=
          ⟨fun θ ↦ schumacherRamp hτ ε θ • Pi.single j (1 : ℝ),
            (schumacherRamp hτ ε).continuous.smul continuous_const⟩
        have hϕ_norm : ‖ϕ‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun θ ↦
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
            change |schumacherRamp hτ ε θ * (Pi.single j (1 : ℝ) : Fin m → ℝ) k| ≤ 1
            by_cases hkj : k = j
            · subst hkj; rw [Pi.single_eq_same, mul_one,
                abs_of_nonneg (schumacherRamp_nonneg hτ ε θ)]; exact schumacherRamp_le_one hτ ε θ
            · rw [Pi.single_eq_of_ne hkj, mul_zero, abs_zero]; exact zero_le_one
        have hM_nn : 0 ≤ M * Real.exp (-α * t) := by have := hb.one_le; positivity
        exact ((ContinuousMap.norm_coe_le_norm _ _).trans
          (ContinuousLinearMap.le_opNorm _ _)).trans <|
          (mul_le_mul (hb.bound t ht) hϕ_norm (norm_nonneg _) hM_nn).trans_eq (mul_one _))
  exact (show (fundamentalMatrix hτ V t *ᵥ Pi.single j 1) i = fundamentalMatrix hτ V t i j by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]) ▸
    (norm_le_pi_norm (fundamentalMatrix hτ V t *ᵥ Pi.single j 1) i).trans hcol

/-- Integrability of `fundamentalMatrix hτ V` on $[0, \infty)$ when $s(-V) < 0$ ($m \ge 1$). -/
theorem integrableOn_fundamentalMatrix_of_fdeStabilityModulus_neg (hτ : 0 ≤ τ) [NeZero m]
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hs : fdeStabilityModulus hτ (-V) < 0) :
    IntegrableOn (fundamentalMatrix hτ V) (Ici 0) volume := by
  obtain ⟨α, M, hα, _, hbound⟩ :=
    exists_exp_bound_fundamentalMatrix_of_fdeStabilityModulus_neg hτ hs
  exact (IntegrableOn.congr_set_ae ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul M)
    Ioi_ae_eq_Ici.symm).mono' (measurable_fundamentalMatrix hτ V).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ hbound t ht)

/-! ### Section 4: Inhomogeneous variation-of-constants (`main.tex` L222–230) -/

/-- Global solution predicate for $u'(t) = -V(u_t) + g(t)$ ($t \ge 0$) with $u_0 = \phi$. -/
@[expose] def IsInhomLinearFdeSol (_hτ : 0 ≤ τ) (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (g : ℝ → Fin m → ℝ) (y : ℝ → Fin m → ℝ) : Prop :=
  (∀ θ : Icc (-τ) 0, y θ.1 = ϕ θ) ∧ ∃ hy : ContinuousOn y (Ici (-τ)),
    ∀ (t : ℝ) (ht : 0 ≤ t), HasDerivWithinAt y (-V (historyMap y hy t ht) + g t) (Ici 0) t

/-- Definitional unfolding of `IsInhomLinearFdeSol`. -/
theorem isInhomLinearFdeSol_def (hτ : 0 ≤ τ) (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (g : ℝ → Fin m → ℝ) (y : ℝ → Fin m → ℝ) :
    IsInhomLinearFdeSol hτ V ϕ g y = ((∀ θ : Icc (-τ) 0, y θ.1 = ϕ θ) ∧
      ∃ hy : ContinuousOn y (Ici (-τ)), ∀ (t : ℝ) (ht : 0 ≤ t),
        HasDerivWithinAt y (-V (historyMap y hy t ht) + g t) (Ici 0) t) := rfl

/-- Characterization of `IsInhomLinearFdeSol`. -/
@[simp, grind =] theorem isInhomLinearFdeSol_iff (hτ : 0 ≤ τ)
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {ϕ : C(Icc (-τ) 0, Fin m → ℝ)}
    {g y : ℝ → Fin m → ℝ} :
    IsInhomLinearFdeSol hτ V ϕ g y ↔ (∀ θ : Icc (-τ) 0, y θ.1 = ϕ θ) ∧
      ∃ hy : ContinuousOn y (Ici (-τ)), ∀ (t : ℝ) (ht : 0 ≤ t),
        HasDerivWithinAt y (-V (historyMap y hy t ht) + g t) (Ici 0) t := Iff.rfl

/-- Every inhomogeneous solution is classically differentiable (`HasDerivAt`) at all $t > 0$. -/
theorem IsInhomLinearFdeSol.hasDerivAt_of_pos {hτ : 0 ≤ τ}
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {ϕ : C(Icc (-τ) 0, Fin m → ℝ)}
    {g y : ℝ → Fin m → ℝ} (h : IsInhomLinearFdeSol hτ V ϕ g y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt y (-V (historyMap y h.2.choose t ht.le) + g t) t :=
  (h.2.choose_spec t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Integral-equation characterization of `IsInhomLinearFdeSol` for continuous forcing `g`. -/
theorem isInhomLinearFdeSol_iff_integral (hτ : 0 ≤ τ)
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {ϕ : C(Icc (-τ) 0, Fin m → ℝ)}
    {g : ℝ → Fin m → ℝ} (hg : ContinuousOn g (Ici 0)) {y : ℝ → Fin m → ℝ} :
    IsInhomLinearFdeSol hτ V ϕ g y ↔ (∀ θ : Icc (-τ) 0, y θ.1 = ϕ θ) ∧
      ∃ hy : ContinuousOn y (Ici (-τ)), ∀ t ≥ 0, y t = ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ +
        ∫ s in 0..t, (-V (historyMap y hy (max s 0) (le_max_right s 0)) + g s) := by
  have hF_prop : ∀ (hy : ContinuousOn y (Ici (-τ))),
      Continuous (fun s ↦ -V (historyMap y hy (max s 0) (le_max_right s 0)) + g (max s 0)) ∧
      ∀ s (hs : 0 ≤ s), -V (historyMap y hy (max s 0) (le_max_right s 0)) + g (max s 0) =
        -V (historyMap y hy s hs) + g s := fun hy ↦
    ⟨((-V).continuous.comp (continuous_historyMap_max hy)).add
        (hg.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _),
      fun s hs ↦ congrArg₂ (· + ·) (congrArg (fun ψ ↦ -V ψ) (by ext θ i; simp [max_eq_left hs]))
        (congrArg g (max_eq_left hs))⟩
  constructor
  · rintro ⟨hinit, hy, hderiv⟩; obtain ⟨hFext, hFeq⟩ := hF_prop hy
    refine ⟨hinit, hy, fun t ht ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (hy.mono fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1])
      (fun s hs ↦ hFeq s hs.1.le ▸ (hderiv s hs.1.le).mono
        (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hs.1.le)))
      (hFext.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_congr (g := fun s ↦ -V (historyMap y hy (max s 0)
        (le_max_right s 0)) + g s) fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [max_eq_left hs.1]] at hftc
    rw [hftc, hinit ⟨0, neg_nonpos.mpr hτ, le_rfl⟩, add_sub_cancel]
  · rintro ⟨hinit, hy, hint⟩; obtain ⟨hFext, hFeq⟩ := hF_prop hy
    refine ⟨hinit, hy, fun t ht ↦ ?_⟩
    have hder := (intervalIntegral.integral_hasDerivAt_right (hFext.intervalIntegrable 0 t)
      hFext.stronglyMeasurable.stronglyMeasurableAtFilter hFext.continuousAt).hasDerivWithinAt
      (s := Ici 0)
    have hcongr : ∀ r ≥ 0, y r = ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ + ∫ s in 0..r,
        (-V (historyMap y hy (max s 0) (le_max_right s 0)) + g (max s 0)) := fun r hr ↦
      (hint r hr).trans (congrArg _ <| intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr] at hs; simp [max_eq_left hs.1])
    have hd := (hder.const_add (ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩)).congr hcongr (hcongr t ht)
    rwa [hFeq t ht] at hd

/-- Uniqueness of solutions to the inhomogeneous linear FDE on $[-\tau, \infty)$. -/
theorem eqOn_of_isInhomLinearFdeSol (hτ : 0 ≤ τ)
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {ϕ : C(Icc (-τ) 0, Fin m → ℝ)}
    {g y₁ y₂ : ℝ → Fin m → ℝ}
    (hy₁ : IsInhomLinearFdeSol hτ V ϕ g y₁) (hy₂ : IsInhomLinearFdeSol hτ V ϕ g y₂) :
    EqOn y₁ y₂ (Ici (-τ)) := by
  obtain ⟨hinit₁, hc₁, hd₁⟩ := hy₁; obtain ⟨hinit₂, hc₂, hd₂⟩ := hy₂
  have hdiff : IsLinearFdeSol (-V) 0 (y₁ - y₂) := by
    refine ⟨fun θ ↦ by simp [hinit₁ θ, hinit₂ θ], hc₁.sub hc₂, fun t ht ↦ ?_⟩
    convert (hd₁ t ht).sub (hd₂ t ht) using 1
    rw [show historyMap (y₁ - y₂) (hc₁.sub hc₂) t ht =
        historyMap y₁ hc₁ t ht - historyMap y₂ hc₂ t ht by ext θ i; rfl,
      map_sub, neg_apply, neg_apply]; abel
  have h0 := eqOn_of_isLinearFdeSol hτ hdiff (isLinearFdeSol_fdeSolution hτ (-V) 0)
  intro t ht; have h := h0 ht; rw [fdeSolution_zero, Pi.sub_apply] at h; exact sub_eq_zero.mp h

/-- Variation-of-constants candidate solution
$y(t) = [\Phi(t)\phi](0) + \int_0^t X(t - s) g(s)\,ds$ ($t \ge 0$), extending $\phi$ on
$[-\tau, 0]$. -/
def inhomFdeSol (hτ : 0 ≤ τ) (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) (g : ℝ → Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  if 0 ≤ t then (fdeSemigroup hτ (-V)).realOperator t ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ +
      ∫ s in 0..t, fundamentalMatrix hτ V (t - s) *ᵥ g s
  else ϕ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) t)

private def zeroExt (g : ℝ → Fin m → ℝ) (s : ℝ) : Fin m → ℝ := if 0 ≤ s then g s else 0

private lemma measurable_zeroExt {g : ℝ → Fin m → ℝ} (hg : ContinuousOn g (Ici 0)) :
    Measurable (zeroExt g) :=
  measurable_of_continuousOn_Ici_zero (hg.congr fun _ hs ↦ by simp [zeroExt, mem_Ici.mp hs])
    fun _ hs ↦ by simp [zeroExt, not_le.mpr hs]

private lemma continuousOn_zeroConv (hτ : 0 ≤ τ) (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {g : ℝ → Fin m → ℝ} (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun t : ℝ ↦ if 0 ≤ t then ∫ s in 0..t, fundamentalMatrix hτ V (t - s) *ᵥ g s
      else 0) (Ici (-τ)) := by
  let w : ℝ → Fin m → ℝ := fun t ↦
    if 0 ≤ t then ∫ s in 0..t, fundamentalMatrix hτ V (t - s) *ᵥ g s else 0
  have hw_Iic : ContinuousOn w (Iic 0) :=
    (continuousOn_const (c := (0 : Fin m → ℝ))).congr fun t ht ↦ by
      rcases (mem_Iic.mp ht).eq_or_lt with rfl | hlt
      · simp [w]
      · simp [w, not_le.mpr hlt]
  have hw_Ici : ContinuousOn w (Ici 0) := by
    intro t₀ ht₀; set T : ℝ := t₀ + 1
    obtain ⟨MX, hMX, hX_le⟩ := exists_bound_fundamentalMatrix_le hτ V T
    obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (hg.mono Icc_subset_Ici_self)
    set Mg : ℝ := max Cg 0; have hMg : 0 ≤ Mg := le_max_right _ _
    let F : ℝ → ℝ → Fin m → ℝ := fun t s ↦
      (Ioc 0 t).indicator (fun s ↦ fundamentalMatrix hτ V (t - s) *ᵥ g s) s
    have hdom : ContinuousWithinAt (fun t ↦ ∫ s in Ioc 0 T, F t s) (Ici 0) t₀ := by
      refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ ↦ (m : ℝ) * MX * Mg)
        (Eventually.of_forall fun t ↦ by
          have hF_meas : Measurable (fun s ↦ (Ioc 0 t).indicator
              (fun r ↦ fundamentalMatrix hτ V (t - r) *ᵥ zeroExt g r) s) :=
            (measurable_mulVec ((measurable_fundamentalMatrix hτ V).comp
              (measurable_const.sub measurable_id)) (measurable_zeroExt hg)).indicator
              measurableSet_Ioc
          refine hF_meas.aestronglyMeasurable.congr (Eventually.of_forall fun s ↦ ?_)
          by_cases hs : s ∈ Ioc 0 t
          · simp [F, zeroExt, hs, hs.1.le]
          · simp [F, hs])
        ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show t₀ < T by linarith)),
          self_mem_nhdsWithin] with t (ht_lt : t < T) _
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hst : s ∈ Ioc 0 t
        · rw [show F t s = fundamentalMatrix hτ V (t - s) *ᵥ g s from indicator_of_mem hst _]
          exact (norm_mat_mulVec_le _ _).trans <| mul_le_mul
            (mul_le_mul_of_nonneg_left (hX_le _ (by linarith [hst.1, ht_lt])) (Nat.cast_nonneg m))
            ((hCg s ⟨hs.1.le, hs.2⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
        · simp only [F, indicator_of_notMem hst, norm_zero]; positivity
      · have hne : ∀ᵐ s ∂volume, s ≠ t₀ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hne_s
        rcases lt_or_gt_of_ne hne_s with hlt | hgt
        · have hcX : ContinuousAt (fun t : ℝ ↦ fundamentalMatrix hτ V (t - s)) t₀ :=
            ((continuousOn_fundamentalMatrix_Ici hτ V).continuousAt
              (Ici_mem_nhds (sub_pos.mpr hlt))).comp (f := fun t : ℝ ↦ t - s)
              (continuous_id.sub continuous_const).continuousAt
          refine ((mulVecCLM (g s)).continuous.continuousAt.comp hcX).continuousWithinAt
            |>.congr_of_eventuallyEq ?_ (by
              simp [F, indicator_of_mem (show s ∈ Ioc 0 t₀ from ⟨hs.1, hlt.le⟩), mulVecCLM_apply])
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t ht
          simp [F, indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs.1, ht.le⟩), mulVecCLM_apply]
        · refine (continuousWithinAt_const (b := (0 : Fin m → ℝ))).congr_of_eventuallyEq ?_ (by
            simp [F, indicator_of_notMem (show s ∉ Ioc 0 t₀ from fun h ↦ hgt.not_ge h.2)])
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t ht
          simp [F, indicator_of_notMem (show s ∉ Ioc 0 t from fun h ↦ ht.not_ge h.2)]
    refine hdom.congr_of_eventuallyEq ?_ (by
      simp only [w, mem_Ici.mp ht₀, ↓reduceIte, intervalIntegral.integral_of_le (mem_Ici.mp ht₀), F]
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_right (by linarith))])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show t₀ < T by linarith)),
      self_mem_nhdsWithin] with t (ht_lt : t < T) (ht_ge : 0 ≤ t)
    simp only [w, ht_ge, ↓reduceIte, intervalIntegral.integral_of_le ht_ge, F]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_right ht_lt.le)]
  exact (hw_Iic.union_of_isClosed hw_Ici isClosed_Iic isClosed_Ici).mono
    (by rw [Iic_union_Ici]; exact subset_univ _)

private lemma intervalIntegral_triangle_swap {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    {K : ℝ → ℝ → Fin m → ℝ} (hK : Measurable (Function.uncurry K))
    (hbound : ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t, ‖K s r‖ ≤ B) :
    IntervalIntegrable (fun s ↦ ∫ r in s..t, K s r) volume 0 t ∧
      ∫ s in 0..t, ∫ r in s..t, K s r = ∫ r in 0..t, ∫ s in 0..r, K s r := by
  let G : ℝ → ℝ → Fin m → ℝ := fun s r ↦ if s ≤ r then K s r else 0
  have hmem : ∀ᵐ p ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))),
      p.1 ∈ Ioc 0 t ∧ p.2 ∈ Ioc 0 t := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ⟨hs, hr⟩
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
    (integrable_const B).mono' (Measurable.ite (measurableSet_le measurable_fst measurable_snd) hK
      measurable_const).aestronglyMeasurable <| hmem.mono fun p ⟨hs, hr⟩ ↦ by
        by_cases hle : p.1 ≤ p.2
        · simpa [G, Function.uncurry, hle] using
            hbound p.1 ⟨hs.1.le, hs.2⟩ p.2 ⟨hr.1.le, hr.2⟩
        · simpa [G, Function.uncurry, hle] using hB
  have hslice : ∀ s ∈ Ioc 0 t, (∫ r in s..t, K s r) = ∫ r in Ioc 0 t, G s r := fun s hs ↦ by
    rw [intervalIntegral.integral_of_le hs.2]
    have hne : ∀ᵐ r ∂volume, r ≠ s := by rw [ae_iff]; simp
    have hae : (fun r ↦ G s r) =ᵐ[volume.restrict (Ioc 0 t)] (Ioc s t).indicator (K s) :=
      ((ae_restrict_mem measurableSet_Ioc).and (ae_restrict_of_ae hne)).mono fun r ⟨hr, hne_s⟩ ↦ by
        by_cases hsr : s < r
        · simp [G, hsr.le, indicator_of_mem (show r ∈ Ioc s t from ⟨hsr, hr.2⟩)]
        · have hlt : r < s := lt_of_le_of_ne (not_lt.mp hsr) hne_s
          simp [G, not_le.mpr hlt, indicator_of_notMem (show r ∉ Ioc s t from fun h ↦
            not_lt.mpr hlt.le h.1)]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left hs.1.le)]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr <|
    hG_int.integral_prod_left.congr <|
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hslice s hs).symm, ?_⟩
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    setIntegral_congr_fun measurableSet_Ioc hslice]
  have hR : ∫ r in Ioc 0 t, (∫ s in 0..r, K s r) = ∫ r in Ioc 0 t, ∫ s in Ioc 0 t, G s r :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      rw [intervalIntegral.integral_of_le hr.1.le, setIntegral_congr_fun measurableSet_Ioc
        (f := fun s ↦ G s r) (g := (Ioc 0 r).indicator (fun s ↦ K s r)) fun s hs ↦ by
          by_cases hsr : s ≤ r
          · simp [G, hsr, indicator_of_mem (show s ∈ Ioc 0 r from ⟨hs.1, hsr⟩)]
          · rw [indicator_of_notMem (show s ∉ Ioc 0 r from fun h ↦ hsr h.2)]; simp [G, hsr],
        setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_right hr.2)]
  rw [hR, MeasureTheory.integral_integral_swap hG_int]

/-- **Variation-of-constants theorem** (`main.tex` L222–230): for any
$\phi \in C([-\tau, 0], \mathbb{R}^m)$ and continuous $g$ on $[0, \infty)$, `inhomFdeSol hτ V ϕ g`
is the solution of $u'(t) = -V(u_t) + g(t)$ with $u_0 = \phi$. -/
theorem isInhomLinearFdeSol_inhomFdeSol (hτ : 0 ≤ τ)
    (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (ϕ : C(Icc (-τ) 0, Fin m → ℝ))
    {g : ℝ → Fin m → ℝ} (hg : ContinuousOn g (Ici 0)) :
    IsInhomLinearFdeSol hτ V ϕ g (inhomFdeSol hτ V ϕ g) := by
  let w : ℝ → Fin m → ℝ := fun t ↦
    if 0 ≤ t then ∫ s in 0..t, fundamentalMatrix hτ V (t - s) *ᵥ g s else 0
  have hw_cont : ContinuousOn w (Ici (-τ)) := continuousOn_zeroConv hτ V hg
  have hw_sol : IsInhomLinearFdeSol hτ V 0 g w := by
    rw [isInhomLinearFdeSol_iff_integral hτ hg]
    refine ⟨fun θ ↦ by
        rcases θ.2.2.eq_or_lt with h0 | hn
        · simp [w, h0]
        · simp [w, not_le.mpr hn],
      hw_cont, fun t ht ↦ ?_⟩
    simp only [ContinuousMap.coe_zero, Pi.zero_apply, zero_add, w, ht, ↓reduceIte]
    obtain ⟨MX, hMX, hX_le⟩ := exists_bound_fundamentalMatrix_le hτ V t
    obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
      (hg.mono Icc_subset_Ici_self)
    set Mg : ℝ := max Cg 0; have hMg : 0 ≤ Mg := le_max_right _ _
    have hXg_le : ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t, ∀ θ : Icc (-τ) 0,
        ‖fundamentalMatrix hτ V (r - s + θ.1) *ᵥ zeroExt g s‖ ≤ (m : ℝ) * MX * Mg :=
      fun s hs r hr θ ↦ (norm_mat_mulVec_le _ _).trans <| mul_le_mul
        (mul_le_mul_of_nonneg_left (hX_le _ (by linarith [hs.1, hr.2, θ.2.2])) (Nat.cast_nonneg m))
        (by simp only [zeroExt, hs.1, ↓reduceIte]; exact (hCg s hs).trans (le_max_left _ _))
        (norm_nonneg _) (by positivity)
    have hg_int : IntervalIntegrable g volume 0 t :=
      (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hVw_int : IntervalIntegrable
        (fun s ↦ -V (historyMap w hw_cont (max s 0) (le_max_right _ _))) volume 0 t :=
      (continuous_neg.comp (V.continuous.comp
        (continuous_historyMap_max hw_cont))).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hVw_int hg_int,
      add_comm, intervalIntegral.integral_neg, ← sub_eq_add_neg]
    let K_fun : ℝ → ℝ → Fin m → ℝ := fun s r ↦
      extendCLM V (fun θ ↦ fundamentalMatrix hτ V (r - s + θ.1) *ᵥ zeroExt g s)
    have hK_meas : Measurable (Function.uncurry K_fun) :=
      measurable_extendCLM_uncurry V
        (f := fun (p : ℝ × ℝ) (θ : Icc (-τ) 0) ↦
          fundamentalMatrix hτ V (p.2 - p.1 + θ.1) *ᵥ zeroExt g p.1) <|
        measurable_mulVec ((measurable_fundamentalMatrix hτ V).comp
          (((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst)).add
            (measurable_subtype_coe.comp measurable_snd)))
          ((measurable_zeroExt hg).comp (measurable_fst.comp measurable_fst))
    obtain ⟨hK_int, htri⟩ := intervalIntegral_triangle_swap ht
      (show 0 ≤ tvConst V * ((m : ℝ) * MX * Mg) by dsimp only [tvConst]; positivity)
      hK_meas
      fun s hs r hr ↦ norm_extendCLM_le V _ (by positivity) (hXg_le s hs r hr)
    have hLHS : ∫ s in 0..t, fundamentalMatrix hτ V (t - s) *ᵥ g s =
        (∫ s in 0..t, g s) - ∫ s in 0..t, ∫ r in s..t, K_fun s r := by
      rw [← intervalIntegral.integral_sub hg_int hK_int]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le ht] at hs
      rw [fundamentalMatrix_mulVec_eq_sub_integral hτ V (g s) (sub_nonneg.mpr hs.2)]; congr 1
      have hshift := intervalIntegral.integral_comp_add_right
        (f := fun r ↦ K_fun s r) (a := 0) (b := t - s) s
      rw [zero_add, sub_add_cancel] at hshift; rw [← hshift]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        simp only [K_fun, zeroExt, hs.1, ↓reduceIte, add_sub_cancel_right]
    have hRHS : ∫ r in 0..t, ∫ s in 0..r, K_fun s r =
        ∫ r in 0..t, V (historyMap w hw_cont (max r 0) (le_max_right r 0)) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_; rw [uIcc_of_le ht] at hr
      have hf_meas : Measurable (Function.uncurry fun s (θ : Icc (-τ) 0) ↦
          fundamentalMatrix hτ V (r - s + θ.1) *ᵥ zeroExt g s) :=
        measurable_mulVec ((measurable_fundamentalMatrix hτ V).comp
          ((measurable_const.sub measurable_fst).add (measurable_subtype_coe.comp measurable_snd)))
          ((measurable_zeroExt hg).comp measurable_fst)
      rw [intervalIntegral_extendCLM_eq hτ V hr.1 hf_meas (C := (m : ℝ) * MX * Mg)
        (fun s hs ↦ hXg_le s ⟨hs.1, hs.2.trans hr.2⟩ r hr), ← extendCLM_eq_apply V]
      congr 1; refine funext fun θ ↦ ?_
      change ∫ s in 0..r, fundamentalMatrix hτ V (r - s + θ.1) *ᵥ zeroExt g s = w (max r 0 + θ.1)
      rw [max_eq_left hr.1, intervalIntegral.integral_of_le hr.1]; by_cases h0 : 0 ≤ r + θ.1
      · simp only [w, h0, ↓reduceIte, intervalIntegral.integral_of_le h0]
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        congr 1; ext s
        by_cases hmem : s ∈ Ioc 0 (r + θ.1)
        · have hs_r : s ∈ Ioc 0 r := ⟨hmem.1, hmem.2.trans (by linarith [θ.2.2])⟩
          simp only [indicator_of_mem hmem, indicator_of_mem hs_r, zeroExt, hmem.1.le, ↓reduceIte]
          congr 2; ring
        · rw [indicator_of_notMem hmem]
          by_cases hs_r : s ∈ Ioc 0 r
          · have hgt : r + θ.1 < s := by
              by_contra hle; exact hmem ⟨hs_r.1, not_lt.mp hle⟩
            rw [indicator_of_mem hs_r,
              fundamentalMatrix_of_neg hτ V (by linarith), Matrix.zero_mulVec]
          · rw [indicator_of_notMem hs_r]
      · simp only [w, h0, ↓reduceIte]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          rw [fundamentalMatrix_of_neg hτ V (by linarith [hs.1, not_le.mp h0]), Matrix.zero_mulVec]
    rw [hLHS, htri, hRHS]
  obtain ⟨hinit_h, hc_h, hd_h⟩ := isLinearFdeSol_fdeSolution hτ (-V) ϕ
  obtain ⟨hinit_w, hc_w, hd_w⟩ := hw_sol
  have heq : EqOn (inhomFdeSol hτ V ϕ g) (fun t ↦ fdeSolution hτ (-V) ϕ t + w t) (Ici (-τ)) := by
    intro t ht; by_cases h0 : 0 ≤ t
    · simp only [inhomFdeSol, w, h0, ↓reduceIte,
        fdeSemigroup_realOperator_apply hτ (-V) h0 ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩, add_zero]
    · have hmem : t ∈ Icc (-τ) 0 := ⟨ht, (not_le.mp h0).le⟩
      simp only [inhomFdeSol, w, h0, ↓reduceIte, add_zero, projIcc_of_mem (neg_nonpos.mpr hτ) hmem]
      exact (fdeSolution_apply_init hτ (-V) ϕ ⟨t, hmem⟩).symm
  refine ⟨fun θ ↦ by rw [heq θ.2.1]; dsimp only; rw [hinit_h θ, hinit_w θ]; simp,
    (hc_h.add hc_w).congr heq, fun t ht ↦ ?_⟩
  rw [show historyMap (inhomFdeSol hτ V ϕ g) ((hc_h.add hc_w).congr heq) t ht =
      historyMap (fdeSolution hτ (-V) ϕ) hc_h t ht + historyMap w hc_w t ht by
    ext θ i; change inhomFdeSol hτ V ϕ g (t + θ.1) i = _
    rw [heq (show -τ ≤ t + θ.1 by linarith [ht, θ.2.1])]; rfl, map_add, neg_add, add_assoc]
  exact ((hd_h t ht).add (hd_w t ht)).congr
    (fun s hs ↦ heq (show -τ ≤ s by linarith [mem_Ici.mp hs])) (heq (show -τ ≤ t by linarith))

/-- Every solution of the inhomogeneous linear FDE equals `inhomFdeSol hτ V ϕ g` on
$[-\tau, \infty)$. -/
theorem eqOn_inhomFdeSol_of_isInhomLinearFdeSol (hτ : 0 ≤ τ)
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {ϕ : C(Icc (-τ) 0, Fin m → ℝ)}
    {g y : ℝ → Fin m → ℝ} (hg : ContinuousOn g (Ici 0)) (hy : IsInhomLinearFdeSol hτ V ϕ g y) :
    EqOn y (inhomFdeSol hτ V ϕ g) (Ici (-τ)) :=
  eqOn_of_isInhomLinearFdeSol hτ hy (isInhomLinearFdeSol_inhomFdeSol hτ V ϕ hg)

/-! ### Section 5: Lemma 2.1 ($\int_0^\infty X(s)\,ds = \hat{V}^{-1}$) -/

/-- If $s(-V) < 0$ ($m \ge 1$), then $\hat{V}$ is invertible (no `0` characteristic root). -/
theorem isUnit_constEvalMatrix_of_fdeStabilityModulus_neg (hτ : 0 ≤ τ) [NeZero m]
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hs : fdeStabilityModulus hτ (-V) < 0) :
    IsUnit (constEvalMatrix V) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hVv : V (constHistory τ m v) = 0 := by rwa [← constEval_apply, ← mulVec_constEvalMatrix]
  let vc : Fin m → ℂ := fun i ↦ (v i : ℂ)
  have hvc_ne : vc ≠ 0 := fun h ↦ hv_ne (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h i))
  have hexp : expHistory τ m 0 vc = TauCeti.Complexification.ofReal (constHistory τ m v) :=
    TauCeti.Complexification.ext (by ext θ k; simp [vc, expHistory_re_apply])
      (by ext θ k; simp [vc, expHistory_im_apply])
  have heig : IsFdeEigenvalue hτ (-V) 0 :=
    (isFdeEigenvalue_iff_exists_mulVec_eq_zero hτ (-V) 0).mpr ⟨vc, hvc_ne, by
      rw [fdeCharMatrix_mulVec, zero_smul, zero_sub, hexp, ContinuousLinearMap.complexify_ofReal,
        neg_apply, hVv, neg_zero]; ext i; simp⟩
  linarith [(isGreatest_fdeStabilityModulus hτ (-V)).2 ⟨0, heig, Complex.zero_re⟩]

/-- **Lemma 2.1** (`main.tex` L251–268): if $s(-V) < 0$ ($m \ge 1$), then
$\int_0^\infty X(s)\,ds = \hat{V}^{-1}$. -/
theorem integral_fundamentalMatrix_eq_inv (hτ : 0 ≤ τ) [NeZero m]
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hs : fdeStabilityModulus hτ (-V) < 0) :
    ∫ s in Ici 0, fundamentalMatrix hτ V s = (constEvalMatrix V)⁻¹ := by
  have hunit := isUnit_constEvalMatrix_of_fdeStabilityModulus_neg hτ hs
  have hint := integrableOn_fundamentalMatrix_of_fdeStabilityModulus_neg hτ hs
  have hIoi_lim : Tendsto (fun t : ℝ ↦ ∫ s in 0..t, fundamentalMatrix hτ V s) atTop
      (𝓝 (∫ s in Ici 0, fundamentalMatrix hτ V s)) := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (hint.mono_set Ioi_subset_Ici_self) tendsto_id
  set α : ℝ := -fdeStabilityModulus hτ (-V) / 2; have hα : 0 < α := by dsimp only [α]; linarith
  have hlt : (fdeSemigroup hτ (-V)).growthBound < ((-α : ℝ) : EReal) := by
    rw [fdeSemigroup_growthBound_eq hτ (-V), EReal.coe_lt_coe_iff]; dsimp only [α]; linarith
  obtain ⟨M, hb⟩ := (fdeSemigroup hτ (-V)).exists_hasGrowthBound_of_growthBound_lt hlt
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  let x : Fin m → ℝ := Pi.single j 1; let uStar : Fin m → ℝ := (constEvalMatrix V)⁻¹ *ᵥ x
  have hVu : V (constHistory τ m uStar) = x := by
    rw [← constEval_apply, ← mulVec_constEvalMatrix, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  let z : ℝ → Fin m → ℝ := inhomFdeSol hτ V 0 (fun _ ↦ x)
  obtain ⟨hiz, hcz, hdz⟩ := isInhomLinearFdeSol_inhomFdeSol hτ V 0 (g := fun _ ↦ x)
    continuousOn_const
  have hdiff_sol : IsLinearFdeSol (-V) (-constHistory τ m uStar) (fun t ↦ z t - uStar) := by
    refine ⟨fun θ ↦ by change inhomFdeSol hτ V 0 (fun _ ↦ x) θ.1 - uStar = _; rw [hiz θ]; simp,
      hcz.sub continuousOn_const, fun t ht ↦ ?_⟩
    have hc : HasDerivWithinAt (fun _ : ℝ ↦ uStar) (-V (constHistory τ m uStar) + x) (Ici 0) t := by
      rw [hVu, neg_add_cancel]; exact hasDerivWithinAt_const t (Ici 0) uStar
    rw [show historyMap (fun r ↦ z r - uStar) (hcz.sub continuousOn_const) t ht =
        historyMap z hcz t ht - constHistory τ m uStar by ext θ i; rfl, map_sub, neg_apply,
      neg_apply]; convert (hdz t ht).sub hc using 1; abel
  have hz_lim₁ : Tendsto z atTop (𝓝 uStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun t : ℝ ↦
        (M * ‖-constHistory τ m uStar‖) * Real.exp (-α * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul _
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [show z t - uStar = (fdeSemigroup hτ (-V)).realOperator t (-constHistory τ m uStar)
        ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ by
      rw [fdeSemigroup_realOperator_apply hτ (-V) ht _ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩, add_zero]
      exact eqOn_fdeSolution_of_isLinearFdeSol hτ hdiff_sol (show -τ ≤ t by linarith)]
    exact ((ContinuousMap.norm_coe_le_norm _ _).trans (ContinuousLinearMap.le_opNorm _ _)).trans <|
      (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg _)).trans_eq (by ring)
  have hz_lim₂ : Tendsto z atTop (𝓝 ((∫ s in Ici 0, fundamentalMatrix hτ V s) *ᵥ x)) := by
    have hlim := ((mulVecCLM x).continuous.tendsto _).comp hIoi_lim
    rw [mulVecCLM_apply] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hcomm := mulVecCLM_intervalIntegral_comm x
      (((continuousOn_fundamentalMatrix_Ici hτ V).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
    refine hcomm.trans ?_
    simp only [z, inhomFdeSol, ht, ↓reduceIte, map_zero, ContinuousMap.coe_zero, Pi.zero_apply,
      zero_add]
    simpa [sub_zero, sub_self] using (intervalIntegral.integral_comp_sub_left
      (f := fun s ↦ fundamentalMatrix hτ V s *ᵥ x) (a := 0) (b := t) t).symm
  exact tendsto_nhds_unique hz_lim₂ hz_lim₁

/-! ### Section 6: Next-generation integral identity (`main.tex` L277–295) -/

/-- Internal evolution trajectory $\tilde{u}(t) = X(t) x$ for $t \ge 0$ and $0$ for $t < 0$
(`main.tex` L279–284). -/
def internalEvolution (hτ : 0 ≤ τ) (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (x : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  if 0 ≤ t then fundamentalMatrix hτ V t *ᵥ x else 0

/-- Since $X(t) = 0$ for $t < 0$, `internalEvolution hτ V x t = fundamentalMatrix hτ V t *ᵥ x`. -/
@[simp] theorem internalEvolution_eq_mulVec (hτ : 0 ≤ τ)
    (V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (x : Fin m → ℝ) (t : ℝ) :
    internalEvolution hτ V x t = fundamentalMatrix hτ V t *ᵥ x := by
  by_cases ht : 0 ≤ t
  · simp [internalEvolution, ht]
  · simp [internalEvolution, ht, fundamentalMatrix_of_neg hτ V (not_le.mp ht)]

/-- **Next-generation integral identity** (`main.tex` L286–295): under $s(-V) < 0$ ($m \ge 1$),
$\int_0^\infty \widetilde{F}(\tilde{u}_t)\,dt = \hat{F}(\hat{V}^{-1} x)$. -/
theorem integral_extendCLM_internalEvolution_eq (hτ : 0 ≤ τ) [NeZero m]
    (F : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hs : fdeStabilityModulus hτ (-V) < 0)
    (x : Fin m → ℝ) :
    ∫ t in Ici 0, extendCLM F (fun θ ↦ internalEvolution hτ V x (t + θ.1)) =
      constEval F ((constEvalMatrix V)⁻¹ *ᵥ x) := by
  obtain ⟨α, M, hα, hM, hbound⟩ :=
    exists_exp_bound_fundamentalMatrix_of_fdeStabilityModulus_neg hτ hs
  have hint_X := integrableOn_fundamentalMatrix_of_fdeStabilityModulus_neg hτ hs
  have hf_meas : Measurable (Function.uncurry fun (t : ℝ) (θ : Icc (-τ) 0) ↦
      internalEvolution hτ V x (t + θ.1)) := by
    simp_rw [internalEvolution_eq_mulVec]
    exact measurable_mulVec ((measurable_fundamentalMatrix hτ V).comp
      (measurable_fst.add (measurable_subtype_coe.comp measurable_snd))) measurable_const
  set C : ℝ := (m : ℝ) * M * Real.exp (α * τ) * ‖x‖
  have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-α * t)) (Ici 0) volume :=
    IntegrableOn.congr_set_ae ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul C)
      Ioi_ae_eq_Ici.symm
  rw [integral_extendCLM_eq hτ F hf_meas hdom <|
    (ae_restrict_mem measurableSet_Ici).mono fun t _ θ ↦ by
      by_cases h0 : 0 ≤ t + θ.1
      · simp only [internalEvolution, h0, ↓reduceIte]
        have h1 : ‖fundamentalMatrix hτ V (t + θ.1) *ᵥ x‖ ≤
            (m : ℝ) * (M * Real.exp (-α * (t + θ.1))) * ‖x‖ :=
          (norm_mat_mulVec_le _ _).trans (by gcongr; exact hbound _ h0)
        have h2 : Real.exp (-α * (t + θ.1)) ≤ Real.exp (α * τ) * Real.exp (-α * t) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [θ.2.1])
        exact h1.trans <| (by gcongr : _ ≤ (m : ℝ) *
          (M * (Real.exp (α * τ) * Real.exp (-α * t))) * ‖x‖).trans_eq (by dsimp only [C]; ring)
      · simp only [internalEvolution, h0, ↓reduceIte, norm_zero]; dsimp only [C]; positivity]
  have hfun : internalEvolution hτ V x = fun s ↦ fundamentalMatrix hτ V s *ᵥ x :=
    funext (internalEvolution_eq_mulVec hτ V x)
  have hinner : ∀ θ : Icc (-τ) 0,
      ∫ t in Ici 0, internalEvolution hτ V x (t + θ.1) = (constEvalMatrix V)⁻¹ *ᵥ x := fun θ ↦ by
    have hshift : ∫ t in Ici 0, internalEvolution hτ V x (t + θ.1) =
        ∫ s in Ici θ.1, internalEvolution hτ V x s := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
        show (fun t ↦ (Ici 0).indicator (fun r ↦ internalEvolution hτ V x (r + θ.1)) t) =
            fun t ↦ (Ici θ.1).indicator (internalEvolution hτ V x) (t + θ.1) by
          ext t; by_cases ht : 0 ≤ t <;> simp [indicator, ht],
        MeasureTheory.integral_add_right_eq_self]
    have hint_co : IntegrableOn (internalEvolution hτ V x) (Ico θ.1 0) volume :=
      (integrableOn_zero (μ := volume) (s := Ico θ.1 0)).congr_fun
        (fun s hs ↦ by simp [internalEvolution, not_le.mpr hs.2]) measurableSet_Ico
    rw [hshift, ← Ico_union_Ici_eq_Ici θ.2.2,
      setIntegral_union (disjoint_left.mpr fun s (hs1 : s ∈ Ico θ.1 0) (hs2 : s ∈ Ici 0) ↦
        not_le.mpr hs1.2 hs2) measurableSet_Ici hint_co
        (hfun ▸ mulVecCLM_integrable x hint_X),
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        simp [internalEvolution, not_le.mpr hs.2], zero_add, hfun,
      ← mulVecCLM_integral_comm x hint_X, integral_fundamentalMatrix_eq_inv hτ hs]
  simp_rw [hinner, extendCLM_const]

/-- Matrix-vector form of the next-generation integral identity (`main.tex` L293–298):
$\int_0^\infty \widetilde{F}(\tilde{u}_t)\,dt = (\hat{F}\hat{V}^{-1}) x$. -/
theorem integral_extendCLM_internalEvolution_eq_mulVec (hτ : 0 ≤ τ) [NeZero m]
    (F : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hs : fdeStabilityModulus hτ (-V) < 0)
    (x : Fin m → ℝ) :
    ∫ t in Ici 0, extendCLM F (fun θ ↦ internalEvolution hτ V x (t + θ.1)) =
      (constEvalMatrix F * (constEvalMatrix V)⁻¹) *ᵥ x := by
  rw [integral_extendCLM_internalEvolution_eq hτ F hs x, ← mulVec_constEvalMatrix,
    Matrix.mulVec_mulVec]

end FiniteDimFundamental

end Papers.arxiv_2302_12613
