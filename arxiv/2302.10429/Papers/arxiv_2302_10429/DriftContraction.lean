module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Tiansheng Huang, Liang
   Ding, Dacheng Tao, "FedSpeed: Larger Local Interval, Less Communication Round, and Higher
   Generalization Accuracy", arXiv:2302.10429 (v2), https://arxiv.org/abs/2302.10429v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10429.SmoothDescent

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local Offset Round-Mean Bound and Controller-Drift Contraction

Definitions of the controller-drift potential `controllerDriftSq`, average prox-controller second
moment `avgProxControlNormSq`, weighted local-offset second moment `localOffsetRoundMeanSq`, the
uniform-over-`k` local-offset bound `localOffsetRoundMeanSq_le`, and the controller-drift
contraction inequality `controllerDriftSq_succ_le` for `arXiv:2302.10429v2`
(`text/appendix.tex:555-605`).

## Main declarations

* `controllerDriftSq`, `controllerDriftSq_nonneg`, `controllerDriftSq_zero`: expected squared
  controller drift `D_t = m⁻¹ ∑_i E‖ĝ_i^{t-1} - ∇F_i(z^t)‖^2`.
* `avgProxControlNormSq`, `avgProxControlNormSq_nonneg`, `avgProxControlNormSq_zero`: expected
  squared average prox-controller norm `H_t = E‖m⁻¹ ∑_i ĝ_i^{t-1}‖^2`.
* `localOffsetRoundMeanSq`, `localOffsetRoundMeanSq_nonneg`, `localOffsetRoundMeanSq_le`:
  weighted mean-squared local offset `c^t` and its uniform-over-`k` upper bound under `λ L ≤ 1/64`.
* `controllerDriftSq_succ_le`: `13 / 40` one-round contraction bound on `D_t`.

## Source correspondence

* `text/appendix.tex:555-605`: `localOffsetRoundMeanSq`, `localOffsetRoundMeanSq_le`,
  `controllerDriftSq`, `controllerDriftSq_succ_le`.

## Formalization notes

* `text/appendix.tex:587, 603-606` (`arXiv:2302.10429v2`): the paper's `a = 1` contraction bound
  `(1 + a)(1 - η_l / λ)^2 + (1 + 1/a) 16 η_l^2 L^2 ≤ 1 - η_l / λ` fails for `0 ≤ η_l < λ / 2`;
  `localOffsetRoundMeanSq_le` replaces that step by direct cumulative-weight bounding over
  `k < K` under `λ L ≤ 1 / 64`.
-/

public section

namespace Papers.arxiv_2302_10429

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Elementary Hilbert-space, Finset, and conditional expectation helpers -/

section Helpers

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [norm_add_le u v, norm_nonneg (u + v), sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_add_sq_le_young {E : Type*} [SeminormedAddCommGroup E] {θ : ℝ} (hθ : 0 < θ)
    (u v : E) : ‖u + v‖ ^ 2 ≤ (1 + θ) * ‖u‖ ^ 2 + (1 + θ⁻¹) * ‖v‖ ^ 2 := by
  have hq : 0 ≤ θ * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + θ⁻¹ * ‖v‖ ^ 2 :=
    (mul_nonneg (inv_nonneg.2 hθ.le) (sq_nonneg (θ * ‖u‖ - ‖v‖))).trans_eq
      (by field_simp [hθ.ne']; ring)
  nlinarith [norm_add_le u v, norm_nonneg (u + v)]

private lemma norm_convex_comb_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u v : E) :
    ‖(1 - t) • u + t • v‖ ^ 2 ≤ (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 := by
  have h := mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sq_nonneg ‖u - v‖)
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, mul_pow, sq_abs] at h ⊢; nlinarith

private lemma norm_sum_mul_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {w : ℕ → ℝ} (hw : ∀ j ∈ Finset.range k, 0 ≤ w j) (v : ℕ → E) :
    ‖∑ j ∈ Finset.range k, w j • v j‖ ^ 2 ≤
      (∑ j ∈ Finset.range k, w j) * ∑ j ∈ Finset.range k, w j * ‖v j‖ ^ 2 := by
  have hn : ‖∑ j ∈ Finset.range k, w j • v j‖ ≤
      ∑ j ∈ Finset.range k, Real.sqrt (w j) * (Real.sqrt (w j) * ‖v j‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw j hj), ← mul_assoc, Real.mul_self_sqrt (hw j hj)])
  exact ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans_eq (congrArg₂ (· * ·) (Finset.sum_congr rfl
    fun j hj ↦ Real.sq_sqrt (hw j hj)) (Finset.sum_congr rfl fun j hj ↦ by
    rw [mul_pow, Real.sq_sqrt (hw j hj)]))

private lemma norm_weightedSum_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {w : ℕ → ℝ} (hw : ∀ k ∈ Finset.range K, 0 ≤ w k)
    (hw_sum : ∑ k ∈ Finset.range K, w k = 1) (v : ℕ → E) :
    ‖∑ k ∈ Finset.range K, w k • v k‖ ^ 2 ≤ ∑ k ∈ Finset.range K, w k * ‖v k‖ ^ 2 :=
  (norm_sum_mul_sq_le hw v).trans_eq (by rw [hw_sum, one_mul])

private lemma norm_weighted_local_mean_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {w : ℕ → ℝ} (hw : ∀ j ∈ Finset.range k, 0 ≤ w j)
    (hw_sum : ∑ j ∈ Finset.range k, w j ≤ lam) (q : ℕ → E) (g z : E) :
    ‖∑ j ∈ Finset.range k, w j • (q j - g)‖ ^ 2 ≤
      2 * lam * ∑ j ∈ Finset.range k, w j * ‖q j - z‖ ^ 2 + 2 * lam ^ 2 * ‖g - z‖ ^ 2 := by
  have h1 : ∑ j ∈ Finset.range k, w j * ‖q j - g‖ ^ 2 ≤ 2 * ∑ j ∈ Finset.range k,
      w j * ‖q j - z‖ ^ 2 + (∑ j ∈ Finset.range k, w j) * (2 * ‖g - z‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj ↦ (mul_le_mul_of_nonneg_left (by
      simpa only [sub_add_sub_cancel, norm_sub_rev z g] using norm_add_sq_le_two_mul (q j - z)
        (z - g)) (hw j hj)).trans_eq (by ring)
  exact ((norm_sum_mul_sq_le hw _).trans (mul_le_mul hw_sum (h1.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hw_sum (by positivity)))) (Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hw j hj) (sq_nonneg _)) hlam)).trans_eq (by ring)

private lemma finAvg_le_finAvg {m : ℕ} {f g : Fin m → ℝ} (h : ∀ i, f i ≤ g i) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, f i ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, g i :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) (inv_nonneg.2 (Nat.cast_nonneg m))

private lemma finAvg_const {m : ℕ} (hm : 0 < m) (c : ℝ) : (m : ℝ)⁻¹ * ∑ _i : Fin m, c = c := by
  simp [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hm.ne' : (m : ℝ) ≠ 0)]

private lemma memLp_norm_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  hf.integrable_norm_pow (by norm_num)

private lemma integrable_sub_norm_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {μ : Measure Ω} {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) μ := (hf.sub hg).integrable_norm_pow (by norm_num)

private lemma integral_finsetSum_mul {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {w : ι → ℝ} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, w i * f i ω ∂μ = ∑ i ∈ s, w i * ∫ ω, f i ω ∂μ :=
  (integral_finsetSum s fun i hi ↦ (hf i hi).const_mul (w i)).trans
    (Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) (f i))

private lemma integral_le_lin2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {h f g : Ω → ℝ} {a b : ℝ} (hh : Integrable h μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hpt : ∀ ω, h ω ≤ a * f ω + b * g ω) : ∫ ω, h ω ∂μ ≤ a * ∫ ω, f ω ∂μ + b * ∫ ω, g ω ∂μ :=
  (integral_mono hh ((hf.const_mul a).add (hg.const_mul b)) hpt).trans_eq (by
    rw [integral_add' (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul])

private lemma integral_le_lin3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {h f1 f2 f3 : Ω → ℝ} {a1 a2 a3 : ℝ} (hh : Integrable h μ) (h1 : Integrable f1 μ)
    (h2 : Integrable f2 μ) (h3 : Integrable f3 μ)
    (hpt : ∀ ω, h ω ≤ a1 * f1 ω + a2 * f2 ω + a3 * f3 ω) :
    ∫ ω, h ω ∂μ ≤ a1 * ∫ ω, f1 ω ∂μ + a2 * ∫ ω, f2 ω ∂μ + a3 * ∫ ω, f3 ω ∂μ :=
  (integral_le_lin2 hh ((h1.const_mul a1).add (h2.const_mul a2)) h3 (a := 1) (b := a3)
    fun ω ↦ by simpa only [one_mul, Pi.add_apply] using hpt ω).trans_eq (by rw [one_mul,
      integral_add' (h1.const_mul a1) (h2.const_mul a2), integral_const_mul, integral_const_mul])

private lemma integral_le_lin4 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {h f1 f2 f3 f4 : Ω → ℝ} {a1 a2 a3 a4 : ℝ} (hh : Integrable h μ) (h1 : Integrable f1 μ)
    (h2 : Integrable f2 μ) (h3 : Integrable f3 μ) (h4 : Integrable f4 μ)
    (hpt : ∀ ω, h ω ≤ a1 * f1 ω + a2 * f2 ω + a3 * f3 ω + a4 * f4 ω) :
    ∫ ω, h ω ∂μ ≤
      a1 * ∫ ω, f1 ω ∂μ + a2 * ∫ ω, f2 ω ∂μ + a3 * ∫ ω, f3 ω ∂μ + a4 * ∫ ω, f4 ω ∂μ :=
  (integral_le_lin3 hh h1 h2 ((h3.const_mul a3).add (h4.const_mul a4)) (a3 := 1) fun ω ↦ by
    simpa only [one_mul, Pi.add_apply, add_assoc] using hpt ω).trans_eq (by
      rw [one_mul, integral_add' (h3.const_mul a3) (h4.const_mul a4), integral_const_mul,
        integral_const_mul]; ring)

private lemma integral_norm_sq_eq_add_condExp_of_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    [IsFiniteMeasure μ] (m0 : MeasurableSpace Ω) (hm0 : m0 ≤ mΩ) {X Y : Ω → E}
    (hXm : StronglyMeasurable[m0] X) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hzero : μ[fun ω ↦ Y ω - X ω | m0] =ᵐ[μ] 0) :
    ∫ ω, ‖Y ω‖ ^ 2 ∂μ = ∫ ω, ‖X ω‖ ^ 2 ∂μ + ∫ ω, ‖Y ω - X ω‖ ^ 2 ∂μ := by
  let ℱc : Filtration ℕ mΩ := { seq := fun _ ↦ m0, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ hm0 }
  have hint := integral_congr_ae (ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
    (ℱ := ℱc) (k := 0) hXm hX (hY.sub hX) hzero
    (Filter.Eventually.of_forall fun ω ↦ (add_sub_cancel (X ω) (Y ω)).symm))
  rwa [integral_condExp hm0, integral_add' (memLp_norm_sq hX) integrable_condExp,
    integral_condExp hm0] at hint

private lemma integral_norm_condExp_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    [IsFiniteMeasure μ] (m0 : MeasurableSpace Ω) (hm0 : m0 ≤ mΩ) {Y : Ω → E} (hY : MemLp Y 2 μ) :
    ∫ ω, ‖μ[Y | m0] ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  have hidem := condExp_of_stronglyMeasurable hm0 (stronglyMeasurable_condExp (m := m0) (f := Y))
    (integrable_condExp (m := m0) (μ := μ) (f := Y))
  have hzero : μ[fun ω ↦ Y ω - μ[Y | m0] ω | m0] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hY.integrable one_le_two) integrable_condExp m0] with ω hω
    change μ[Y - μ[Y | m0] | m0] ω = (0 : Ω → E) ω; rw [hω, Pi.sub_apply, hidem, sub_self]; rfl
  linarith [integral_norm_sq_eq_add_condExp_of_zero m0 hm0 stronglyMeasurable_condExp
    (hY.condExp one_le_two) hY hzero,
    integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Y ω - μ[Y | m0] ω‖]

private lemma avg_het_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m : ℕ} {L σ_g : ℝ}
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : IsSmoothClientFamily L F_loc)
    (hhetero : HasBoundedHeterogeneity σ_g F_loc) {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : MemLp Z 2 μ) : (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, ‖gradient (F_loc i) (Z ω) - gradient (TauCeti.finiteSumObj F_loc) (Z ω)‖ ^ 2 ∂μ ≤
      σ_g ^ 2 := by
  have hi : ∀ i, Integrable (fun ω ↦ ‖gradient (F_loc i) (Z ω) -
      gradient (TauCeti.finiteSumObj F_loc) (Z ω)‖ ^ 2) μ := fun i ↦ integrable_sub_norm_sq
    (hsmooth.memLp_gradient_comp i hZ) (hsmooth.memLp_gradient_finiteSumObj_comp hZ)
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hi i, ← integral_const_mul]
  exact (integral_mono ((integrable_finsetSum Finset.univ fun i _ ↦ hi i).const_mul _)
    (integrable_const _) fun ω ↦ hhetero.bound (Z ω)).trans_eq (by simp)

end Helpers

/-! ### Local offset round-mean bound and controller-drift contraction -/

section DriftAndContraction

section DriftDefs
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ} (μ : Measure Ω) (η_l lam α : ℝ) (K : ℕ)
  (x0 : EuclideanSpace ℝ (Fin d)) (g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Mean squared controller drift `D_t = m⁻¹ ∑_i E‖ĝ_i^{t-1} - ∇F_i(z^t)‖^2`. -/
@[expose] noncomputable def controllerDriftSq (t : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖stochProxControl η_l lam α K x0 g1 g2 t i ω -
    gradient (F_loc i) (stochZSeq η_l lam α K x0 g1 g2 t ω)‖ ^ 2 ∂μ

/-- Defining formula for `controllerDriftSq`. -/
theorem controllerDriftSq_def (t : ℕ) : controllerDriftSq μ η_l lam α K x0 g1 g2 F_loc t =
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖stochProxControl η_l lam α K x0 g1 g2 t i ω -
      gradient (F_loc i) (stochZSeq η_l lam α K x0 g1 g2 t ω)‖ ^ 2 ∂μ := rfl

@[simp, grind =] theorem controllerDriftSq_apply (t : ℕ) :
    controllerDriftSq μ η_l lam α K x0 g1 g2 F_loc t =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖stochProxControl η_l lam α K x0 g1 g2 t i ω -
        gradient (F_loc i) (stochZSeq η_l lam α K x0 g1 g2 t ω)‖ ^ 2 ∂μ := rfl

/-- Nonnegativity of `controllerDriftSq`. -/
theorem controllerDriftSq_nonneg (t : ℕ) :
    0 ≤ controllerDriftSq μ η_l lam α K x0 g1 g2 F_loc t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- At `t = 0`, `controllerDriftSq` equals `m⁻¹ ∑_i ‖∇F_i(x0)‖^2` on a probability space. -/
theorem controllerDriftSq_zero [IsProbabilityMeasure μ] :
    controllerDriftSq μ η_l lam α K x0 g1 g2 F_loc 0 =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2 := by simp

/-- Mean squared average prox-controller norm `H_t = E‖m⁻¹ ∑_i ĝ_i^{t-1}‖^2`. -/
@[expose] noncomputable def avgProxControlNormSq (t : ℕ) : ℝ :=
  ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, stochProxControl η_l lam α K x0 g1 g2 t i ω‖ ^ 2 ∂μ

/-- Defining formula for `avgProxControlNormSq`. -/
theorem avgProxControlNormSq_def (t : ℕ) : avgProxControlNormSq μ η_l lam α K x0 g1 g2 t =
    ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, stochProxControl η_l lam α K x0 g1 g2 t i ω‖ ^ 2 ∂μ := rfl

@[simp, grind =] theorem avgProxControlNormSq_apply (t : ℕ) :
    avgProxControlNormSq μ η_l lam α K x0 g1 g2 t =
      ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, stochProxControl η_l lam α K x0 g1 g2 t i ω‖ ^ 2 ∂μ := rfl

/-- Nonnegativity of `avgProxControlNormSq`. -/
theorem avgProxControlNormSq_nonneg (t : ℕ) : 0 ≤ avgProxControlNormSq μ η_l lam α K x0 g1 g2 t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- At `t = 0`, `avgProxControlNormSq` vanishes because `ĝ_i^{-1} = 0`. -/
theorem avgProxControlNormSq_zero :
    avgProxControlNormSq μ η_l lam α K x0 g1 g2 0 = 0 := by simp

/-- Weighted mean squared local offset
`c^t = m⁻¹ ∑_i ∑_{k < K} (γ_k / γ) E‖x_{i,k}^t - x^t‖^2`. -/
@[expose] noncomputable def localOffsetRoundMeanSq (η_l lam α : ℝ) (K : ℕ)
    (x0 : EuclideanSpace ℝ (Fin d)) (g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (μ : Measure Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
    (proxWeight η_l lam K k / proxWeightSum η_l lam K) *
      ∫ ω, ‖stochLocal η_l lam α K x0 g1 g2 t i k ω -
        stochGlobal η_l lam α K x0 g1 g2 t ω‖ ^ 2 ∂μ

/-- Defining formula for `localOffsetRoundMeanSq`. -/
theorem localOffsetRoundMeanSq_def (t : ℕ) : localOffsetRoundMeanSq η_l lam α K x0 g1 g2 t μ =
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (proxWeight η_l lam K k / proxWeightSum η_l lam K) *
        ∫ ω, ‖stochLocal η_l lam α K x0 g1 g2 t i k ω -
          stochGlobal η_l lam α K x0 g1 g2 t ω‖ ^ 2 ∂μ := rfl

@[simp, grind =] theorem localOffsetRoundMeanSq_apply (t : ℕ) :
    localOffsetRoundMeanSq η_l lam α K x0 g1 g2 t μ =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (proxWeight η_l lam K k / proxWeightSum η_l lam K) *
          ∫ ω, ‖stochLocal η_l lam α K x0 g1 g2 t i k ω -
            stochGlobal η_l lam α K x0 g1 g2 t ω‖ ^ 2 ∂μ := rfl

/-- Nonnegativity of `localOffsetRoundMeanSq` for `0 ≤ η_l ≤ lam`, `0 < lam`. -/
theorem localOffsetRoundMeanSq_nonneg (hη : 0 ≤ η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (t : ℕ) :
    0 ≤ localOffsetRoundMeanSq η_l lam α K x0 g1 g2 t μ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (div_nonneg (proxWeight_nonneg hη hlam hle K k) (proxWeightSum_def η_l lam K ▸
      Finset.sum_nonneg fun j _ ↦ proxWeight_nonneg hη hlam hle K j))
      (integral_nonneg fun _ ↦ sq_nonneg _))

end DriftDefs

section DriftProps
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}
  {ℱ : Filtration ℕ mΩ} {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {η_l lam α ρ L σ_g σ_l : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin d)}
  {g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
local notation "HB" => HasBoundedStochasticGrad ℱ μ F_loc η_l lam α ρ K x0 σ_l g1 g2
local notation "FObj" => TauCeti.finiteSumObj F_loc
local notation "qMean" => stochQuasiGradMean ℱ μ α K g1 g2
local notation "qNoise" => stochQuasiGradNoise ℱ μ α K g1 g2
local notation "xGlob" => stochGlobal η_l lam α K x0 g1 g2
local notation "gHat" => stochProxControl η_l lam α K x0 g1 g2
local notation "xLoc" => stochLocal η_l lam α K x0 g1 g2
local notation "xExt" => stochExtraPoint η_l lam α ρ K x0 g1 g2
local notation "zIt" => stochZSeq η_l lam α K x0 g1 g2
local notation "qMeanAvg" => stochRoundQuasiMean ℱ μ η_l lam α K g1 g2
local notation "γWt" => proxWeight η_l lam K
local notation "γSum" => proxWeightSum η_l lam K
local notation "H_sq" => avgProxControlNormSq μ η_l lam α K x0 g1 g2
local notation "D_sq" => controllerDriftSq μ η_l lam α K x0 g1 g2 F_loc
local notation "C_off" => localOffsetRoundMeanSq η_l lam α K x0 g1 g2

private lemma sum_localStepWeights_le {η_l lam : ℝ} (hη : 0 < η_l) (hlam : 0 < lam)
    (hle : η_l ≤ lam) (k : ℕ) : (∀ j ∈ Finset.range k, 0 ≤ η_l * (1 - η_l / lam) ^ (k - 1 - j))
      ∧ ∑ j ∈ Finset.range k, η_l * (1 - η_l / lam) ^ (k - 1 - j) ≤ lam :=
  ⟨fun _ _ ↦ mul_nonneg hη.le (pow_nonneg (sub_nonneg.2 ((div_le_one hlam).2 hle)) _),
    (show ∑ j ∈ Finset.range k, η_l * (1 - η_l / lam) ^ (k - 1 - j) =
        lam * proxWeightSum η_l lam k by
      rw [proxWeightSum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [proxWeight_def]; field_simp [hlam.ne']).trans_le
      (mul_le_of_le_one_right hlam.le (proxWeightSum_le_one hlam hle k))⟩

private lemma integral_norm_g1_sq_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ}
    (hk : k < K) :
    ∫ ω, ‖g1 t i k ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 ∂μ + σ_l ^ 2 := by
  have hgx_m := hsmooth.stronglyMeasurable_gradient_comp i
    (stronglyMeasurable_stochLocal hbdd t i hk.le)
  have hgx_l2 := hsmooth.memLp_gradient_comp i (memLp_stochLocal hbdd t i hk.le)
  have he1 : μ[fun ω ↦ g1 t i k ω - gradient (F_loc i) (xLoc t i k ω) | ℱ (t * K + k)]
      =ᵐ[μ] 0 := by
    have hidem := condExp_of_stronglyMeasurable (ℱ.le _) hgx_m (hgx_l2.integrable one_le_two)
    filter_upwards [condExp_sub ((hbdd.memLp_g1 t i hk).integrable one_le_two)
      (hgx_l2.integrable one_le_two) (ℱ (t * K + k)), hbdd.condExp_g1 t i hk] with ω hs hu
    change μ[g1 t i k - fun ω' ↦ gradient (F_loc i) (xLoc t i k ω') | ℱ (t * K + k)] ω = 0
    rw [hs, Pi.sub_apply, hu, hidem, sub_self]
  linarith [integral_norm_sq_eq_add_condExp_of_zero (ℱ (t * K + k)) (ℱ.le _) hgx_m hgx_l2
    (hbdd.memLp_g1 t i hk) he1, (integral_condExp (ℱ.le (t * K + k))).symm.trans_le
    ((integral_mono_ae integrable_condExp (integrable_const (σ_l ^ 2))
    (hbdd.condVar_g1 t i hk)).trans_eq (by simp : ∫ _ : Ω, σ_l ^ 2 ∂μ = σ_l ^ 2))]

private lemma norm_gradient_client_sq_le (hsmooth : IsSmoothClientFamily L F_loc) (i : Fin m)
    (x x0 z : EuclideanSpace ℝ (Fin d)) : ‖gradient (F_loc i) x‖ ^ 2 ≤ 6 * L ^ 2 * ‖x - x0‖ ^ 2 +
      6 * L ^ 2 * ‖x0 - z‖ ^ 2 + 3 * ‖gradient (F_loc i) z - gradient FObj z‖ ^ 2 +
      3 * ‖gradient FObj z‖ ^ 2 := by
  have hy := norm_add_sq_le_young (by norm_num : (0 : ℝ) < 1 / 2)
    ((gradient (F_loc i) x - gradient (F_loc i) z) + (gradient (F_loc i) z - gradient FObj z))
    (gradient FObj z)
  have h2 := norm_add_sq_le_two_mul (gradient (F_loc i) x - gradient (F_loc i) z)
    (gradient (F_loc i) z - gradient FObj z)
  have hlip := (pow_le_pow_left₀ (norm_nonneg _) ((hsmooth.client i).lipschitz x z) 2).trans_eq
    (mul_pow L _ 2)
  rw [add_assoc, sub_add_cancel, sub_add_cancel] at hy
  rw [sub_add_sub_cancel] at h2
  norm_num at hy
  nlinarith [sq_nonneg L, sub_add_sub_cancel x x0 z ▸ norm_add_sq_le_two_mul (x - x0) (x0 - z)]

private lemma client_step_drift_one_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 3)
    (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    ∫ ω, ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ ≤
      8 * L ^ 2 * ∫ ω, ‖xLoc t i k ω - xGlob t ω‖ ^ 2 ∂μ +
      8 * L ^ 2 * ∫ ω, ‖xGlob t ω - zIt t ω‖ ^ 2 ∂μ +
      6 * α ^ 2 * L ^ 2 * ρ ^ 2 *
        ∫ ω, ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 ∂μ +
      6 * α ^ 2 * L ^ 2 * ρ ^ 2 * ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ +
      2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 := by
  have hZ_l2 := memLp_stochZSeq hbdd t; have hX0_l2 := memLp_stochGlobal hbdd t
  have hgx_m := hsmooth.stronglyMeasurable_gradient_comp i
    (stronglyMeasurable_stochLocal hbdd t i hk.le)
  have hgx_l2 := hsmooth.memLp_gradient_comp i (memLp_stochLocal hbdd t i hk.le)
  have hgxE_l2 := hsmooth.memLp_gradient_comp i (memLp_stochExtraPoint hbdd t i hk)
  have hgiZ_l2 := hsmooth.memLp_gradient_comp i hZ_l2
  let ΔE : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω' ↦ gradient (F_loc i) (xExt t i k ω') - gradient (F_loc i) (xLoc t i k ω')
  have hCE_diff : MemLp ΔE 2 μ := hgxE_l2.sub hgx_l2
  have hCE_sq := memLp_norm_sq (hCE_diff.condExp (m := ℱ (t * K + k)) one_le_two)
  have hLoc_sq := integrable_sub_norm_sq (memLp_stochLocal hbdd t i hk.le) hX0_l2
  have hXZ_sq := integrable_sub_norm_sq hX0_l2 hZ_l2
  have hpt_ae : ∀ᵐ ω ∂μ, ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ≤
      4 * L ^ 2 * ‖xLoc t i k ω - xGlob t ω‖ ^ 2 + 4 * L ^ 2 * ‖xGlob t ω - zIt t ω‖ ^ 2 +
      2 * α ^ 2 * ‖μ[ΔE | ℱ (t * K + k)] ω‖ ^ 2 := by
    have hidem := condExp_of_stronglyMeasurable (ℱ.le _) hgx_m (hgx_l2.integrable one_le_two)
    filter_upwards [stochQuasiGradMean_ae_eq hsmooth hbdd t i hk, condExp_sub
      (hgxE_l2.integrable one_le_two) (hgx_l2.integrable one_le_two) (ℱ (t * K + k))] with ω hM h
    have hsub' : μ[ΔE | ℱ (t * K + k)] ω = μ[fun ω' ↦ gradient (F_loc i) (xExt t i k ω') |
        ℱ (t * K + k)] ω - gradient (F_loc i) (xLoc t i k ω) := by
      change μ[(fun ω' ↦ gradient (F_loc i) (xExt t i k ω')) -
        (fun ω' ↦ gradient (F_loc i) (xLoc t i k ω')) | ℱ (t * K + k)] ω = _
      rw [h, Pi.sub_apply, hidem]
    have h2 := norm_add_sq_le_two_mul (gradient (F_loc i) (xLoc t i k ω) -
      gradient (F_loc i) (zIt t ω)) (α • μ[ΔE | ℱ (t * K + k)] ω)
    rw [show gradient (F_loc i) (xLoc t i k ω) - gradient (F_loc i) (zIt t ω) +
      α • μ[ΔE | ℱ (t * K + k)] ω = qMean t i k ω - gradient (F_loc i) (zIt t ω) by
        rw [hM, hsub', sub_smul, one_smul, smul_sub]; module,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
    have hl := (pow_le_pow_left₀ (norm_nonneg _)
      ((hsmooth.client i).lipschitz (xLoc t i k ω) (zIt t ω)) 2).trans_eq (mul_pow L _ 2)
    nlinarith [sq_nonneg L, sub_add_sub_cancel (xLoc t i k ω) (xGlob t ω) (zIt t ω) ▸
      norm_add_sq_le_two_mul (xLoc t i k ω - xGlob t ω) (xGlob t ω - zIt t ω)]
  have hint1 : ∫ ω, ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ ≤
      4 * L ^ 2 * ∫ ω, ‖xLoc t i k ω - xGlob t ω‖ ^ 2 ∂μ +
      4 * L ^ 2 * ∫ ω, ‖xGlob t ω - zIt t ω‖ ^ 2 ∂μ +
      2 * α ^ 2 * ∫ ω, ‖μ[ΔE | ℱ (t * K + k)] ω‖ ^ 2 ∂μ :=
    (integral_mono_ae (integrable_sub_norm_sq (memLp_stochQuasiGradMean hbdd t i k) hgiZ_l2)
      (((hLoc_sq.const_mul (4 * L ^ 2)).add (hXZ_sq.const_mul (4 * L ^ 2))).add
        (hCE_sq.const_mul (2 * α ^ 2))) hpt_ae).trans_eq (by
      rw [integral_add' ((hLoc_sq.const_mul _).add (hXZ_sq.const_mul _)) (hCE_sq.const_mul _),
        integral_add' (hLoc_sq.const_mul _) (hXZ_sq.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul])
  have hint_ce : ∫ ω, ‖μ[ΔE | ℱ (t * K + k)] ω‖ ^ 2 ∂μ ≤
      L ^ 2 * ρ ^ 2 * (∫ ω, ‖gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 ∂μ + σ_l ^ 2) :=
    (integral_norm_condExp_sq_le (ℱ (t * K + k)) (ℱ.le _) hCE_diff).trans
      ((integral_mono (integrable_sub_norm_sq hgxE_l2 hgx_l2) ((memLp_norm_sq
        (hbdd.memLp_g1 t i hk)).const_mul (L ^ 2 * ρ ^ 2)) fun ω ↦ (pow_le_pow_left₀
        (norm_nonneg _) (((hsmooth.client i).lipschitz _ _).trans (by
          rw [show xExt t i k ω - xLoc t i k ω = ρ • g1 t i k ω by
            simp [stochExtraPoint_apply, fedSpeedExtraPoint_apply], norm_smul,
            Real.norm_eq_abs])) 2).trans_eq (by rw [mul_pow, mul_pow, sq_abs]; ring)).trans
        ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left
          (integral_norm_g1_sq_le hsmooth hbdd t i hk) (by positivity))))
  have hint_grad := integral_le_lin4 (a1 := 6 * L ^ 2) (a2 := 6 * L ^ 2) (a3 := 3) (a4 := 3)
    (memLp_norm_sq hgx_l2) hLoc_sq hXZ_sq (integrable_sub_norm_sq hgiZ_l2
      (hsmooth.memLp_gradient_finiteSumObj_comp hZ_l2))
    (memLp_norm_sq (hsmooth.memLp_gradient_finiteSumObj_comp hZ_l2))
    fun ω ↦ norm_gradient_client_sq_le hsmooth i (xLoc t i k ω) (xGlob t ω) (zIt t ω)
  let Iloc := ∫ ω, ‖xLoc t i k ω - xGlob t ω‖ ^ 2 ∂μ
  let Ixz := ∫ ω, ‖xGlob t ω - zIt t ω‖ ^ 2 ∂μ
  let Ig := ∫ ω, ‖gradient (F_loc i) (zIt t ω) - gradient FObj (zIt t ω)‖ ^ 2 ∂μ
  let If := ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ
  have h2ce := mul_le_mul_of_nonneg_left (hint_ce.trans (mul_le_mul_of_nonneg_left
    (add_le_add hint_grad le_rfl) (by positivity))) (by positivity : 0 ≤ 2 * α ^ 2)
  have hSx := mul_le_mul_of_nonneg_right (by linarith : 4 + 12 * α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 8)
    (mul_nonneg (sq_nonneg L) (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _) : 0 ≤ Iloc + Ixz))
  linarith only [hint1, h2ce, hSx,
    show 4 * L ^ 2 * Iloc + 4 * L ^ 2 * Ixz + 2 * α ^ 2 * (L ^ 2 * ρ ^ 2 *
      (6 * L ^ 2 * Iloc + 6 * L ^ 2 * Ixz + 3 * Ig + 3 * If + σ_l ^ 2)) -
      (4 + 12 * α ^ 2 * L ^ 2 * ρ ^ 2) * (L ^ 2 * (Iloc + Ixz)) =
      6 * α ^ 2 * L ^ 2 * ρ ^ 2 * Ig + 6 * α ^ 2 * L ^ 2 * ρ ^ 2 * If +
      2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 by dsimp only [Iloc, Ixz, Ig, If]; ring,
    show (8 : ℝ) * (L ^ 2 * (Iloc + Ixz)) = 8 * L ^ 2 * Iloc + 8 * L ^ 2 * Ixz by ring]

private lemma client_step_drift_integral_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hm : 0 < m) (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (hK : lam / η_l ≤ (K : ℝ)) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 3) (t : ℕ) {k : ℕ}
    (hk : k < K) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ ≤
      8 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖xLoc t i k ω - xGlob t ω‖ ^ 2 ∂μ) +
      8 * lam ^ 2 * L ^ 2 * H_sq t +
      6 * α ^ 2 * L ^ 2 * ρ ^ 2 * (∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ + σ_g ^ 2) +
      2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 := by
  have hγ_pos := proxWeightSum_pos hη hlam hle
    (Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hlam hη) hK))
  have hZ_l2 := memLp_stochZSeq hbdd t
  have hsum := finAvg_le_finAvg fun i ↦ client_step_drift_one_le hsmooth hbdd hρ t i hk
  simp only [Finset.sum_add_distrib, mul_add, finAvg_const hm] at hsum
  simp only [← Finset.mul_sum, mul_left_comm (m : ℝ)⁻¹] at hsum
  have htrack : ∫ ω, ‖xGlob t ω - zIt t ω‖ ^ 2 ∂μ ≤ lam ^ 2 * H_sq t :=
    (integral_mono (integrable_sub_norm_sq (memLp_stochGlobal hbdd t) hZ_l2) ((memLp_norm_sq
      ((memLp_finsetSum Finset.univ fun i _ ↦ memLp_stochProxControl hbdd t i).const_smul
        (m : ℝ)⁻¹)).const_mul (lam ^ 2)) fun ω ↦ by
      rw [stochGlobal_sub_stochZSeq_eq hm hlam.ne' hγ_pos.ne' t ω, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, mul_pow, mul_assoc]
      exact mul_le_of_le_one_left (by positivity)
        (one_sub_two_mul_proxWeightSum_div_sq_le_one hη hlam hle hK)).trans_eq (by
      simp only [Pi.smul_apply, integral_const_mul, avgProxControlNormSq_def])
  linarith [mul_le_mul_of_nonneg_left (avg_het_integral_le hsmooth hhetero hZ_l2)
    (by positivity : 0 ≤ 6 * α ^ 2 * L ^ 2 * ρ ^ 2),
    mul_le_mul_of_nonneg_left htrack (by positivity : 0 ≤ 8 * L ^ 2)]

private lemma localOffset_client_step_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hη : 0 < η_l) (hlam : 0 < lam)
    (hle : η_l ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 12)
    (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    ∫ ω, ‖xLoc t i k ω - xGlob t ω‖ ^ 2 ∂μ ≤
      4 * lam * ∑ j ∈ Finset.range k, (η_l * (1 - η_l / lam) ^ (k - 1 - j)) *
        ∫ ω, ‖qMean t i j ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ +
      4 * lam ^ 2 * ∫ ω, ‖gHat t i ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ +
      6 * η_l * lam * σ_l ^ 2 := by
  let w : ℕ → ℝ := fun j ↦ η_l * (1 - η_l / lam) ^ (k - 1 - j)
  obtain ⟨hw_nn, hw_sum⟩ := sum_localStepWeights_le hη hlam hle k
  let M : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    -η_l • ∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - 1 - j) • (qMean t i j ω - gHat t i ω)
  let N : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    η_l • ∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - 1 - j) • qNoise t i j ω
  have hM_L2 : MemLp M 2 μ := (memLp_finsetSum (Finset.range k) fun j _ ↦
    ((memLp_stochQuasiGradMean hbdd t i j).sub (memLp_stochProxControl hbdd t i)).const_smul
      ((1 - η_l / lam) ^ (k - 1 - j))).const_smul (-η_l)
  have hN_L2 : MemLp N 2 μ := (memLp_finsetSum (Finset.range k) fun j _ ↦
    (memLp_stochQuasiGradNoise hbdd t i j).const_smul ((1 - η_l / lam) ^ (k - 1 - j))).const_smul
    η_l
  have hsp : ∀ ω, xLoc t i k ω - xGlob t ω = M ω + -N ω := fun ω ↦ by
    have h0 : xLoc t i k ω - xGlob t ω = -η_l • ∑ j ∈ Finset.range k,
        (1 - η_l / lam) ^ (k - 1 - j) • (stochQuasiGrad α g1 g2 t i j ω - gHat t i ω) := by
      simpa only [stochLocal_apply, fedSpeedLocal_def, stochGlobal_apply, stochQuasiGrad_apply,
        stochProxControl_apply] using localLoop_sub_init_eq η_l lam _ _ _ k
    rw [h0]; dsimp only [M, N]; rw [← neg_smul, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [stochQuasiGrad_eq_mean_add_noise ℱ μ α K g1 g2 t i ((Finset.mem_range.1 hj).trans hk) ω,
        add_sub_right_comm, smul_add]
  have hint_mn := integral_le_lin2 (a := 2) (b := 2)
    (integrable_sub_norm_sq (memLp_stochLocal hbdd t i hk.le) (memLp_stochGlobal hbdd t))
    (memLp_norm_sq hM_L2) (memLp_norm_sq hN_L2) fun ω ↦
      hsp ω ▸ (norm_add_sq_le_two_mul (M ω) (-N ω)).trans_eq (by rw [norm_neg])
  have hqm_sq : ∀ j, Integrable (fun ω ↦ ‖qMean t i j ω - gradient (F_loc i) (zIt t ω)‖ ^ 2) μ :=
    fun j ↦ integrable_sub_norm_sq (memLp_stochQuasiGradMean hbdd t i j)
      (hsmooth.memLp_gradient_comp i (memLp_stochZSeq hbdd t))
  have hint_m : ∫ ω, ‖M ω‖ ^ 2 ∂μ ≤ 2 * lam * ∑ j ∈ Finset.range k, w j *
        ∫ ω, ‖qMean t i j ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ +
      2 * lam ^ 2 * ∫ ω, ‖gHat t i ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ :=
    (integral_le_lin2 (a := 2 * lam) (b := 2 * lam ^ 2) (memLp_norm_sq hM_L2)
      (integrable_finsetSum (Finset.range k) fun j _ ↦ (hqm_sq j).const_mul (w j))
      (integrable_sub_norm_sq (memLp_stochProxControl hbdd t i)
        (hsmooth.memLp_gradient_comp i (memLp_stochZSeq hbdd t))) fun ω ↦ by
      rw [show M ω = -(∑ j ∈ Finset.range k, w j • (qMean t i j ω - gHat t i ω)) by
        dsimp only [M, w]; rw [neg_smul, neg_inj, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ smul_smul .., norm_neg]
      exact norm_weighted_local_mean_sq_le hlam.le hw_nn hw_sum
        (fun j ↦ qMean t i j ω) (gHat t i ω) (gradient (F_loc i) (zIt t ω))).trans_eq (by
      rw [integral_finsetSum_mul (Finset.range k) fun j _ ↦ hqm_sq j])
  have hint_n : ∫ ω, ‖N ω‖ ^ 2 ∂μ ≤ 3 * η_l * lam * σ_l ^ 2 :=
    integral_norm_localOffset_stochQuasiGradNoise_sq_le hsmooth hbdd hη.le hlam hle
      hα0 hα1 (hρ.trans (by norm_num)) t i k
  linarith [hint_mn, hint_m]

/-- **Uniform-over-`k` Local-Offset Bound**: bounds `localOffsetRoundMeanSq` cleanly by
`avgProxControlNormSq`, `controllerDriftSq`, `‖∇F(z^t)‖^2`, `σ_g^2`, and `σ_l^2`. -/
theorem localOffsetRoundMeanSq_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hm : 0 < m) (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (hK : lam / η_l ≤ (K : ℝ)) (hstep : lam * L ≤ 1 / 64)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 12) (t : ℕ) :
    C_off t μ ≤ 64 * lam ^ 4 * L ^ 2 * H_sq t + 8 * lam ^ 2 * D_sq t +
      48 * lam ^ 2 * α ^ 2 * L ^ 2 * ρ ^ 2 *
        (∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ + σ_g ^ 2) +
      16 * lam ^ 2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 + 12 * η_l * lam * σ_l ^ 2 := by
  have hK_pos : 0 < K := Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hlam hη) hK)
  have hγ_pos := proxWeightSum_pos hη hlam hle hK_pos
  let c : ℕ → ℝ := fun k ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖xLoc t i k ω - xGlob t ω‖ ^ 2 ∂μ
  let cMax : ℝ := (Finset.range K).sup' (Finset.nonempty_range_iff.2 hK_pos.ne') c
  have hc_le : ∀ j < K, c j ≤ cMax := fun j hj ↦ Finset.le_sup' c (Finset.mem_range.2 hj)
  have hcmax_nn : 0 ≤ cMax := (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).trans (hc_le 0 hK_pos)
  have hc_step : ∀ k < K, c k ≤ 32 * lam ^ 2 * L ^ 2 * cMax + 32 * lam ^ 4 * L ^ 2 * H_sq t +
      4 * lam ^ 2 * D_sq t + 24 * lam ^ 2 * α ^ 2 * L ^ 2 * ρ ^ 2 *
        (∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ + σ_g ^ 2) +
      8 * lam ^ 2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 + 6 * η_l * lam * σ_l ^ 2 := by
    intro k hk; obtain ⟨hw_nn, hw_sum⟩ := sum_localStepWeights_le hη hlam hle k
    have havg := finAvg_le_finAvg fun i ↦
      localOffset_client_step_le hsmooth hbdd hη hlam hle hα0 hα1 hρ t i hk
    simp only [Finset.sum_add_distrib, mul_add, finAvg_const hm] at havg
    simp only [← Finset.mul_sum, mul_left_comm (m : ℝ)⁻¹] at havg
    have hswap : (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j ∈ Finset.range k,
        (η_l * (1 - η_l / lam) ^ (k - 1 - j)) *
          ∫ ω, ‖qMean t i j ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ =
        ∑ j ∈ Finset.range k, (η_l * (1 - η_l / lam) ^ (k - 1 - j)) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖qMean t i j ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    let R0 : ℝ := 8 * L ^ 2 * cMax + 8 * lam ^ 2 * L ^ 2 * H_sq t + 6 * α ^ 2 * L ^ 2 * ρ ^ 2 *
      (∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ + σ_g ^ 2) + 2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2
    have hH_nn := avgProxControlNormSq_nonneg μ η_l lam α K x0 g1 g2 t
    have hG_nn : 0 ≤ ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsum_j : ∑ j ∈ Finset.range k, (η_l * (1 - η_l / lam) ^ (k - 1 - j)) * ((m : ℝ)⁻¹ *
        ∑ i : Fin m, ∫ ω, ‖qMean t i j ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ) ≤ lam * R0 :=
      (Finset.sum_le_sum (g := fun j ↦ (η_l * (1 - η_l / lam) ^ (k - 1 - j)) * R0) fun j hj ↦
        mul_le_mul_of_nonneg_left (by
          have hjk := (Finset.mem_range.1 hj).trans hk
          linarith [client_step_drift_integral_le hsmooth hhetero hbdd hm hη hlam hle hK
            (hρ.trans (by norm_num)) t hjk, mul_le_mul_of_nonneg_left (hc_le j hjk)
            (by positivity : 0 ≤ 8 * L ^ 2)]) (hw_nn j hj)).trans (by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hw_sum (by dsimp only [R0]; positivity))
    rw [hswap, ← controllerDriftSq_def] at havg
    have hsc := mul_le_mul_of_nonneg_left hsum_j (by positivity : 0 ≤ 4 * lam)
    dsimp only [R0] at hsc; change c k ≤ _ at havg; linarith
  obtain ⟨k0, hk0_mem, hk0_eq⟩ :=
    Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.2 hK_pos.ne') c
  have hlamL_sq : 32 * lam ^ 2 * L ^ 2 ≤ 1 / 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hlam.le hsmooth.nonneg) hstep 2
    rw [mul_pow] at hsq; linarith
  have hmax_le : cMax ≤ 64 * lam ^ 4 * L ^ 2 * H_sq t + 8 * lam ^ 2 * D_sq t +
      48 * lam ^ 2 * α ^ 2 * L ^ 2 * ρ ^ 2 * (∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ + σ_g ^ 2) +
      16 * lam ^ 2 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 + 12 * η_l * lam * σ_l ^ 2 := by
    have h0 := hc_step k0 (Finset.mem_range.1 hk0_mem); rw [← hk0_eq] at h0
    linarith [mul_le_mul_of_nonneg_right hlamL_sq hcmax_nn]
  refine le_trans ?_ hmax_le
  rw [localOffsetRoundMeanSq_def, Finset.sum_comm]; simp_rw [Finset.mul_sum]
  rw [show ∑ k ∈ Finset.range K, ∑ i : Fin m, (m : ℝ)⁻¹ * ((γWt k / γSum) *
      ∫ ω, ‖xLoc t i k ω - xGlob t ω‖ ^ 2 ∂μ) = ∑ k ∈ Finset.range K, (γWt k / γSum) * c k from
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [c]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring]
  exact (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hc_le k (Finset.mem_range.1 hk))
    (div_nonneg (proxWeight_nonneg hη.le hlam hle K k) hγ_pos.le)).trans_eq
    (by rw [← Finset.sum_mul, sum_proxWeight_div_eq_one hγ_pos.ne', one_mul])

private lemma controllerDrift_client_succ_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hm : 0 < m)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 2) (t : ℕ) (i : Fin m) :
    ∫ ω, ‖gHat (t + 1) i ω - gradient (F_loc i) (zIt (t + 1) ω)‖ ^ 2 ∂μ ≤
      (27 / 40 : ℝ) * ∫ ω, ‖gHat t i ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ +
      (27 / 16 : ℝ) * ∑ k ∈ Finset.range K, (γWt k / γSum) *
        ∫ ω, ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ +
      3 * L ^ 2 * lam ^ 2 * ∫ ω, ‖stochRoundQuasiAvg η_l lam α K g1 g2 t ω‖ ^ 2 ∂μ +
      162 * (η_l / lam) * σ_l ^ 2 := by
  have hK_pos : 0 < K := Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hlam hη) hK)
  have hγ_pos := proxWeightSum_pos hη hlam hle hK_pos; have hγ_le := proxWeightSum_le_one hlam hle K
  have h1γ_le : 1 - γSum ≤ 2 / 5 := (one_sub_proxWeightSum_le_exp_neg_one hη hlam hle hK).trans
    (by rw [Real.exp_neg]; exact ((inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).2
      (by linarith [Real.exp_one_gt_d9])).le)
  have hZ1_l2 := memLp_stochZSeq hbdd (t + 1); have hZ0_l2 := memLp_stochZSeq hbdd t
  have hg0_L2 : MemLp (fun ω ↦ gHat t i ω - gradient (F_loc i) (zIt t ω)) 2 μ :=
    (memLp_stochProxControl hbdd t i).sub (hsmooth.memLp_gradient_comp i hZ0_l2)
  have hqm_L2 : ∀ k, MemLp (fun ω ↦ qMean t i k ω - gradient (F_loc i) (zIt t ω)) 2 μ :=
    fun k ↦ (memLp_stochQuasiGradMean hbdd t i k).sub (hsmooth.memLp_gradient_comp i hZ0_l2)
  let A : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ gHat (t + 1) i ω - gradient (F_loc i) (zIt t ω)
  let B : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ gradient (F_loc i) (zIt t ω) - gradient (F_loc i) (zIt (t + 1) ω)
  let V : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (1 - γSum) • (gHat t i ω - gradient (F_loc i) (zIt t ω)) +
    γSum • ∑ k ∈ Finset.range K, (γWt k / γSum) • (qMean t i k ω - gradient (F_loc i) (zIt t ω))
  let W : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ γSum • ∑ k ∈ Finset.range K, (γWt k / γSum) • qNoise t i k ω
  have hA_sq := integrable_sub_norm_sq (memLp_stochProxControl hbdd (t + 1) i)
    (hsmooth.memLp_gradient_comp i hZ0_l2)
  have hB_sq := integrable_sub_norm_sq (hsmooth.memLp_gradient_comp i hZ0_l2)
    (hsmooth.memLp_gradient_comp i hZ1_l2)
  have hV_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := memLp_norm_sq ((hg0_L2.const_smul
    (1 - γSum)).add ((memLp_finsetSum (Finset.range K) fun k _ ↦
      (hqm_L2 k).const_smul (γWt k / γSum)).const_smul γSum))
  have hW_sq : Integrable (fun ω ↦ ‖W ω‖ ^ 2) μ := memLp_norm_sq ((memLp_finsetSum
    (Finset.range K) fun k _ ↦ (memLp_stochQuasiGradNoise hbdd t i k).const_smul
    (γWt k / γSum)).const_smul γSum)
  have h1_int := integral_le_lin2 (a := 3 / 2) (b := 3) (integrable_sub_norm_sq
      (memLp_stochProxControl hbdd (t + 1) i) (hsmooth.memLp_gradient_comp i hZ1_l2))
    hA_sq hB_sq fun ω ↦ by
    rw [show gHat (t + 1) i ω - gradient (F_loc i) (zIt (t + 1) ω) = A ω + B ω by
      dsimp only [A, B]; module]
    simpa only [show 1 + (1 / 2 : ℝ) = 3 / 2 by norm_num, show 1 + ((1 / 2 : ℝ))⁻¹ = 3 by norm_num]
      using norm_add_sq_le_young (by norm_num : (0 : ℝ) < 1 / 2) (A ω) (B ω)
  have h2_int := integral_le_lin2 (a := 9 / 8) (b := 9) hA_sq hV_sq hW_sq fun ω ↦ by
    have hrec : gHat (t + 1) i ω = (1 - γSum) • gHat t i ω + γSum • ∑ k ∈ Finset.range K,
        (γWt k / γSum) • (qMean t i k ω + qNoise t i k ω) := by
      have h0 : gHat (t + 1) i ω = _ := fedSpeedProxControl_succ_normalized_eq hγ_pos.ne' t i
      rw [h0]; congr 2; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [← stochQuasiGrad_eq_mean_add_noise ℱ μ α K g1 g2 t i (Finset.mem_range.1 hk) ω]; rfl
    have hgrad : gradient (F_loc i) (zIt t ω) = (1 - γSum) • gradient (F_loc i) (zIt t ω) +
        γSum • ∑ k ∈ Finset.range K, (γWt k / γSum) • gradient (F_loc i) (zIt t ω) := by
      rw [← Finset.sum_smul, sum_proxWeight_div_eq_one hγ_pos.ne', one_smul, sub_smul, one_smul]
      module
    have hsum_eq : ∑ k ∈ Finset.range K, (γWt k / γSum) • (qMean t i k ω + qNoise t i k ω) -
        ∑ k ∈ Finset.range K, (γWt k / γSum) • gradient (F_loc i) (zIt t ω) =
        ∑ k ∈ Finset.range K, (γWt k / γSum) • (qMean t i k ω - gradient (F_loc i) (zIt t ω)) +
        ∑ k ∈ Finset.range K, (γWt k / γSum) • qNoise t i k ω := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_add, smul_sub]; abel
    change ‖A ω‖ ^ 2 ≤ _; rw [show A ω = V ω + W ω by
      dsimp only [A, V, W]; rw [hrec]; conv_lhs => rw [hgrad]
      rw [add_sub_add_comm, ← smul_sub, ← smul_sub, hsum_eq, smul_add]; abel]
    simpa only [show 1 + (1 / 8 : ℝ) = 9 / 8 by norm_num, show 1 + ((1 / 8 : ℝ))⁻¹ = 9 by norm_num]
      using norm_add_sq_le_young (by norm_num : (0 : ℝ) < 1 / 8) (V ω) (W ω)
  have hV_int := (integral_le_lin2 (a := 2 / 5) (b := 1) hV_sq (memLp_norm_sq hg0_L2)
    (integrable_finsetSum (Finset.range K) fun k _ ↦ (memLp_norm_sq (hqm_L2 k)).const_mul
      (γWt k / γSum)) fun ω ↦ by
      have hc := norm_convex_comb_sq_le hγ_pos.le hγ_le (gHat t i ω - gradient (F_loc i) (zIt t ω))
        (∑ k ∈ Finset.range K, (γWt k / γSum) • (qMean t i k ω - gradient (F_loc i) (zIt t ω)))
      have hw := norm_weightedSum_sq_le (fun k _ ↦ div_nonneg (proxWeight_nonneg hη.le hlam hle K k)
        hγ_pos.le) (sum_proxWeight_div_eq_one hγ_pos.ne')
        (fun k ↦ qMean t i k ω - gradient (F_loc i) (zIt t ω))
      have h1 := mul_le_mul_of_nonneg_right h1γ_le
        (sq_nonneg ‖gHat t i ω - gradient (F_loc i) (zIt t ω)‖)
      have h2 := mul_le_mul hγ_le hw (sq_nonneg _) zero_le_one; dsimp only [V]; linarith).trans_eq
    (by rw [one_mul, integral_finsetSum_mul (Finset.range K) fun k _ ↦ memLp_norm_sq (hqm_L2 k)])
  have hW_int : ∫ ω, ‖W ω‖ ^ 2 ∂μ ≤ 12 * (η_l / lam) * σ_l ^ 2 :=
    (integral_mono hW_sq (memLp_norm_sq (memLp_finsetSum (Finset.range K) fun k _ ↦
      (memLp_stochQuasiGradNoise hbdd t i k).const_smul (γWt k / γSum))) fun ω ↦ by
      change ‖γSum • ∑ k ∈ Finset.range K, (γWt k / γSum) • qNoise t i k ω‖ ^ 2 ≤ _
      rw [norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hγ_pos.le hγ_le)).trans
      (integral_norm_proxWeight_div_stochQuasiGradNoise_sq_le hsmooth hbdd hη hlam hle hK hα0 hα1
        hρ t i)
  have hB_int : ∫ ω, ‖B ω‖ ^ 2 ∂μ ≤
      L ^ 2 * lam ^ 2 * ∫ ω, ‖stochRoundQuasiAvg η_l lam α K g1 g2 t ω‖ ^ 2 ∂μ :=
    (integral_mono hB_sq ((memLp_norm_sq (memLp_stochRoundQuasiAvg hbdd t)).const_mul
      (L ^ 2 * lam ^ 2)) fun ω ↦ (pow_le_pow_left₀ (norm_nonneg _) (((hsmooth.client i).lipschitz
      (zIt t ω) (zIt (t + 1) ω)).trans_eq (by rw [stochZSeq_succ_eq hm hlam.ne' hγ_pos.ne' t ω,
      sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hlam])) 2).trans_eq
      (by ring)).trans_eq (integral_const_mul _ _)
  linarith only [h1_int, h2_int, hV_int, hW_int, hB_int]

/-- **Controller-Drift Contraction** (`D_t` vs `D_{t+1}`): bounds `(13 / 40) D_t` in terms of
`D_t - D_{t+1}`, `R1.a`, `M2_t`, and `O((η_l / λ) σ_l^2)`. -/
theorem controllerDriftSq_succ_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hm : 0 < m)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 2) (t : ℕ) :
    (13 / 40 : ℝ) * D_sq t ≤ (D_sq t - D_sq (t + 1)) +
      (27 / 16 : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (γWt k / γSum) * ∫ ω, ‖qMean t i k ω - gradient (F_loc i) (zIt t ω)‖ ^ 2 ∂μ) +
      6 * L ^ 2 * lam ^ 2 * ∫ ω, ‖qMeanAvg t ω‖ ^ 2 ∂μ +
      (162 + 72 * L ^ 2 * lam ^ 2) * (η_l / lam) * σ_l ^ 2 := by
  have havg := finAvg_le_finAvg fun i ↦
    controllerDrift_client_succ_le hsmooth hbdd hm hη hlam hle hK hα0 hα1 hρ t i
  simp only [Finset.sum_add_distrib, mul_add, finAvg_const hm] at havg
  simp only [← Finset.mul_sum, mul_left_comm (m : ℝ)⁻¹, ← controllerDriftSq_def] at havg
  have hvar := integral_norm_stochRoundQuasiAvg_sq_le hsmooth hbdd hm hη hlam hle hK hα0 hα1 hρ t
  change ∫ ω, ‖stochRoundQuasiAvg η_l lam α K g1 g2 t ω‖ ^ 2 ∂μ ≤
    2 * ∫ ω, ‖qMeanAvg t ω‖ ^ 2 ∂μ + 24 * (η_l / lam) * σ_l ^ 2 at hvar
  linarith [mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ 3 * L ^ 2 * lam ^ 2)]

end DriftProps

end DriftAndContraction

end Papers.arxiv_2302_10429
