module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14224.PoissonExpBounds

/-!
# Multiplicative Poisson Equations for Markov and Stationary Controls (`Section 3`)

Formalization of Proposition `\ref{prop4}` and Corollary `\ref{cor7}` of Łukasz Stettner,
*Long run stochastic control problems with general discounting* (`arXiv:2306.14224`, Section 3).

## Main declarations

- `Papers.«arxiv-2306.14224».prop4`: existence of bounded measurable solutions
  $(w^{V_m^k, \gamma}, (\lambda^{V_m^k, \gamma}(i)))$ to the time-dependent multiplicative Poisson
  equation `\eqref{P2}` for a Markov control $V_m^k$.
- `Papers.«arxiv-2306.14224».cor7`: existence of bounded measurable solutions
  $(w^{u, \gamma}, \lambda^{u, \gamma})$ to the stationary multiplicative Poisson equation
  `\eqref{P4}` with $\lambda^{u, \gamma} = I_x^\gamma(u)$.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 3 lines
555–589, Equations `\eqref{P2}`–`\eqref{vvvp4}`).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

/-! ### 1. Multiplicative Poisson Operator on `TimeSpanBM E` (`Proposition 4`) -/

section MultiplicativePoisson

variable {E U : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  [Nonempty E] [MetricSpace U] [MeasurableSpace U] [Nonempty U]

/-- One-step unnormalized multiplicative Poisson operator
$$\Psi^\gamma w(i, x) = \ln\left[e^{\phi(i) c(x, u_i(x)) \gamma}
  \int_E e^{w(i+1, y)}\,\mathbb{P}^{u_i(x)}(x, dy)\right]$$
on `TimeSpanBM E` at slice `i : ℕ`. -/
def riskPoissonSlice [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (w : TimeSpanBM E) (i : ℕ) : BoundedMeasurable E where
  toFun x := φ i * c (x, u i x) * γ + Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x))
  measurable_toFun := by
    have hpair : Measurable (fun x : E ↦ (x, u i x)) := measurable_id.prodMk (hu i)
    have hc_meas : Measurable (fun x : E ↦ φ i * c (x, u i x) * γ) :=
      ((c.continuous.measurable.comp hpair).const_mul _).mul_const _
    have hexp_meas : Measurable (fun y : E ↦ Real.exp (w.toSeq (i + 1) y)) :=
      Real.continuous_exp.measurable.comp (w.toSeq (i + 1)).measurable_toFun
    have hint_meas : Measurable (fun x : E ↦ ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x)) :=
      (hexp_meas.stronglyMeasurable.integral_kernel.measurable).comp hpair
    exact hc_meas.add hint_meas.log
  bdd_range := by
    refine ⟨|γ| * ‖c‖ + w.spanSupNorm, fun x ↦ ?_⟩
    have h1 : |φ i * c (x, u i x) * γ| ≤ |γ| * ‖c‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hφ.nonneg i)]
      calc
        φ i * |c (x, u i x)| * |γ| ≤ 1 * ‖c‖ * |γ| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hφ.le_one i) (c.norm_coe_le_norm _) (abs_nonneg _) zero_le_one)
            (abs_nonneg γ)
        _ = |γ| * ‖c‖ := by ring
    have hw_bd := w.supNorm_toSeq_le_spanSupNorm (i + 1)
    have hexp_meas : Measurable (fun y : E ↦ Real.exp (w.toSeq (i + 1) y)) :=
      Real.continuous_exp.measurable.comp (w.toSeq (i + 1)).measurable_toFun
    have hint_exp : Integrable (fun y : E ↦ Real.exp (w.toSeq (i + 1) y)) (P (x, u i x)) :=
      Integrable.of_bound hexp_meas.aestronglyMeasurable
        (Real.exp (w.toSeq (i + 1)).supNorm) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr
            ((le_abs_self _).trans ((w.toSeq (i + 1)).abs_coe_le_supNorm y)))
    have hZ_pos : 0 < ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x) :=
      integral_exp_pos_bm (P (x, u i x)) (w.toSeq (i + 1))
    have hZ_low : Real.exp (-w.spanSupNorm) ≤ ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x) := by
      calc
        Real.exp (-w.spanSupNorm) = ∫ _y, Real.exp (-w.spanSupNorm) ∂P (x, u i x) := by simp
        _ ≤ ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x) :=
          integral_mono (integrable_const _) hint_exp fun y ↦
            Real.exp_le_exp.mpr (by
              have hy := (abs_le.mp (((w.toSeq (i + 1)).abs_coe_le_supNorm y).trans hw_bd)).1
              linarith)
    have hZ_high : ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x) ≤ Real.exp w.spanSupNorm := by
      calc
        ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x)
          ≤ ∫ _y, Real.exp w.spanSupNorm ∂P (x, u i x) :=
            integral_mono hint_exp (integrable_const _) fun y ↦
              Real.exp_le_exp.mpr
                (((le_abs_self _).trans ((w.toSeq (i + 1)).abs_coe_le_supNorm y)).trans hw_bd)
        _ = Real.exp w.spanSupNorm := by simp
    have h2 : |Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x))| ≤ w.spanSupNorm := by
      rw [abs_le]
      constructor
      · have := Real.log_le_log (Real.exp_pos _) hZ_low; rwa [Real.log_exp] at this
      · have := Real.log_le_log hZ_pos hZ_high; rwa [Real.log_exp] at this
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

omit [PolishSpace E] [BorelSpace E] [Nonempty U] in
lemma abs_riskPoissonSlice_le [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (w : TimeSpanBM E) (i : ℕ) (x : E) :
    |riskPoissonSlice P hφ c γ u hu w i x| ≤ |γ| * ‖c‖ + w.spanSupNorm := by
  dsimp only [riskPoissonSlice]
  have h1 : |φ i * c (x, u i x) * γ| ≤ |γ| * ‖c‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hφ.nonneg i)]
    calc
      φ i * |c (x, u i x)| * |γ| ≤ 1 * ‖c‖ * |γ| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hφ.le_one i) (c.norm_coe_le_norm _) (abs_nonneg _) zero_le_one)
          (abs_nonneg γ)
      _ = |γ| * ‖c‖ := by ring
  have hw_bd := w.supNorm_toSeq_le_spanSupNorm (i + 1)
  have hexp_meas : Measurable (fun y : E ↦ Real.exp (w.toSeq (i + 1) y)) :=
    Real.continuous_exp.measurable.comp (w.toSeq (i + 1)).measurable_toFun
  have hint_exp : Integrable (fun y : E ↦ Real.exp (w.toSeq (i + 1) y)) (P (x, u i x)) :=
    Integrable.of_bound hexp_meas.aestronglyMeasurable
      (Real.exp (w.toSeq (i + 1)).supNorm) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr
          ((le_abs_self _).trans ((w.toSeq (i + 1)).abs_coe_le_supNorm y)))
  have hZ_pos : 0 < ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x) :=
    integral_exp_pos_bm (P (x, u i x)) (w.toSeq (i + 1))
  have hZ_low : Real.exp (-w.spanSupNorm) ≤ ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x) := by
    calc
      Real.exp (-w.spanSupNorm) = ∫ _y, Real.exp (-w.spanSupNorm) ∂P (x, u i x) := by simp
      _ ≤ ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x) :=
        integral_mono (integrable_const _) hint_exp fun y ↦
          Real.exp_le_exp.mpr (by
            have hy := (abs_le.mp (((w.toSeq (i + 1)).abs_coe_le_supNorm y).trans hw_bd)).1
            linarith)
  have hZ_high : ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x) ≤ Real.exp w.spanSupNorm := by
    calc
      ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x)
        ≤ ∫ _y, Real.exp w.spanSupNorm ∂P (x, u i x) :=
          integral_mono hint_exp (integrable_const _) fun y ↦
            Real.exp_le_exp.mpr
              (((le_abs_self _).trans ((w.toSeq (i + 1)).abs_coe_le_supNorm y)).trans hw_bd)
      _ = Real.exp w.spanSupNorm := by simp
  have h2 : |Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x))| ≤ w.spanSupNorm := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (Real.exp_pos _) hZ_low; rwa [Real.log_exp] at this
    · have := Real.log_le_log hZ_pos hZ_high; rwa [Real.log_exp] at this
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Quotient multiplicative Poisson operator $\Psi^\gamma : B_{sp} \to B_{sp}$. -/
def riskPoissonOp [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (w : TimeSpanBM E) : TimeSpanBM E :=
  TimeSpanBM.ofSeq (riskPoissonSlice P hφ c γ u hu w) <| by
    refine ⟨2 * (|γ| * ‖c‖ + w.spanSupNorm), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact rawSpan_le_two_mul_of_abs_le (abs_riskPoissonSlice_le P hφ c γ u hu w i)

omit [PolishSpace E] [BorelSpace E] [Nonempty U] in
lemma riskPoissonOp_toSeq_apply [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (w : TimeSpanBM E) (i : ℕ) (x : E) :
    (riskPoissonOp P hφ c γ u hu w).toSeq i x =
      riskPoissonSlice P hφ c γ u hu w i x -
        riskPoissonSlice P hφ c γ u hu w i (Classical.arbitrary E) := rfl

omit [PolishSpace E] [BorelSpace E] [Nonempty U] in
lemma riskPoissonOp_rawSpan_toSeq_eq [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (w : TimeSpanBM E) (i : ℕ) :
    rawSpan ((riskPoissonOp P hφ c γ u hu w).toSeq i) =
      rawSpan (riskPoissonSlice P hφ c γ u hu w i) :=
  rawSpan_sub_const_right (riskPoissonSlice P hφ c γ u hu w i).bddAbove_range
    (riskPoissonSlice P hφ c γ u hu w i).bddBelow_range _

omit [PolishSpace E] [BorelSpace E] [Nonempty U] in
/-- Local contraction of `riskPoissonOp` on `TimeSpanBM E` under `(A.1)`. -/
lemma dist_riskPoissonOp_le [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (γ : ℝ) (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    {M : ℝ} (hM : 0 < M) {w₁ w₂ : TimeSpanBM E} (hw₁ : ‖w₁‖ < M) (hw₂ : ‖w₂‖ < M) :
    dist (riskPoissonOp P hφ c γ u hu w₁) (riskPoissonOp P hφ c γ u hu w₂) ≤
      riskBellmanRadius Δ M * dist w₁ w₂ := by
  rw [dist_eq_norm, dist_eq_norm, TimeSpanBM.norm_def, TimeSpanBM.norm_def]
  refine TimeSpanBM.spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦ ?_
  have hsp₁ : rawSpan (w₁.toSeq (i + 1)) ≤ M := (w₁.rawSpan_le_spanSupNorm (i + 1)).trans hw₁.le
  have hsp₂ : rawSpan (w₂.toSeq (i + 1)) ≤ M := (w₂.rawSpan_le_spanSupNorm (i + 1)).trans hw₂.le
  have hdiff_eq :
      (((riskPoissonOp P hφ c γ u hu w₁ - riskPoissonOp P hφ c γ u hu w₂).toSeq i :
        BoundedMeasurable E) : E → ℝ) =
      fun x ↦ (riskPoissonSlice P hφ c γ u hu w₁ i x - riskPoissonSlice P hφ c γ u hu w₂ i x) -
        (riskPoissonSlice P hφ c γ u hu w₁ i (Classical.arbitrary E) -
          riskPoissonSlice P hφ c γ u hu w₂ i (Classical.arbitrary E)) := by
    ext x
    simp only [TimeSpanBM.sub_toSeq, BoundedMeasurable.sub_apply, riskPoissonOp_toSeq_apply]
    ring
  rw [hdiff_eq, rawSpan_sub_const_right
    (f := fun x ↦ riskPoissonSlice P hφ c γ u hu w₁ i x - riskPoissonSlice P hφ c γ u hu w₂ i x)
    ((riskPoissonSlice P hφ c γ u hu w₁ i - riskPoissonSlice P hφ c γ u hu w₂ i).bddAbove_range)
    ((riskPoissonSlice P hφ c γ u hu w₁ i - riskPoissonSlice P hφ c γ u hu w₂ i).bddBelow_range)]
  refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
  have hd_x : riskPoissonSlice P hφ c γ u hu w₁ i x - riskPoissonSlice P hφ c γ u hu w₂ i x =
      Real.log (∫ y, Real.exp (w₁.toSeq (i + 1) y) ∂P (x, u i x)) -
        Real.log (∫ y, Real.exp (w₂.toSeq (i + 1) y) ∂P (x, u i x)) := by
    simp only [riskPoissonSlice]; ring
  have hd_x' : riskPoissonSlice P hφ c γ u hu w₁ i x' - riskPoissonSlice P hφ c γ u hu w₂ i x' =
      Real.log (∫ y, Real.exp (w₁.toSeq (i + 1) y) ∂P (x', u i x')) -
        Real.log (∫ y, Real.exp (w₂.toSeq (i + 1) y) ∂P (x', u i x')) := by
    simp only [riskPoissonSlice]; ring
  rw [hd_x, hd_x']
  refine (log_integral_exp_sub_le_bm hM
    (fun {B} hB ↦ hA1.measure_sub_le x x' (u i x) (u i x') hB)
    (w₁.toSeq (i + 1)) (w₂.toSeq (i + 1)) hsp₁ hsp₂).trans ?_
  have hr_nn : 0 ≤ riskBellmanRadius Δ M :=
    (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM).le
  exact mul_le_mul_of_nonneg_left ((w₁ - w₂).rawSpan_le_spanSupNorm (i + 1)) hr_nn


private lemma bddAbove_range_mul_bcf {α : Type*} [TopologicalSpace α] (γ : ℝ) (c : α →ᵇ ℝ) :
    BddAbove (Set.range fun q : α ↦ γ * c q) :=
  ⟨|γ| * ‖c‖, by
    rintro _ ⟨q, rfl⟩
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm q) (abs_nonneg γ)⟩

private lemma bddBelow_range_mul_bcf {α : Type*} [TopologicalSpace α] (γ : ℝ) (c : α →ᵇ ℝ) :
    BddBelow (Set.range fun q : α ↦ γ * c q) :=
  ⟨-(|γ| * ‖c‖), by
    rintro _ ⟨q, rfl⟩
    refine neg_le_of_abs_le ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm q) (abs_nonneg γ)⟩

/-- Span norm bound on `riskPoissonOp` under action-uniform `(B.1)`. -/
lemma norm_riskPoissonOp_le_of_satisfiesB1Uniform [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {K : ℝ} (hB1 : SatisfiesB1Uniform P K)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i)) (w : TimeSpanBM E) :
    ‖riskPoissonOp P hφ c γ u hu w‖ ≤ rawSpan (fun q ↦ γ * c q) + Real.log K := by
  rw [TimeSpanBM.norm_def]
  refine TimeSpanBM.spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦ ?_
  rw [riskPoissonOp_rawSpan_toSeq_eq]
  refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
  dsimp only [riskPoissonSlice]
  have hS_bddA := bddAbove_range_mul_bcf γ c
  have hS_bddB := bddBelow_range_mul_bcf γ c
  have hc_sub : φ i * c (x, u i x) * γ - φ i * c (x', u i x') * γ ≤
      rawSpan (fun q ↦ γ * c q) := by
    have heq : φ i * c (x, u i x) * γ - φ i * c (x', u i x') * γ =
        φ i * ((fun q ↦ γ * c q) (x, u i x) - (fun q ↦ γ * c q) (x', u i x')) := by ring
    rw [heq]
    by_cases hdiff_nn : 0 ≤ (fun q ↦ γ * c q) (x, u i x) - (fun q ↦ γ * c q) (x', u i x')
    · calc
        φ i * ((fun q ↦ γ * c q) (x, u i x) - (fun q ↦ γ * c q) (x', u i x'))
          ≤ 1 * rawSpan (fun q ↦ γ * c q) :=
            mul_le_mul (hφ.le_one i) (sub_le_rawSpan hS_bddA hS_bddB (x, u i x) (x', u i x'))
              hdiff_nn zero_le_one
        _ = rawSpan (fun q ↦ γ * c q) := one_mul _
    · push Not at hdiff_nn
      exact (mul_nonpos_of_nonneg_of_nonpos (hφ.nonneg i) hdiff_nn.le).trans
        (rawSpan_nonneg hS_bddA hS_bddB)
  have hlog_sub :
      Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x)) -
        Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x', u i x')) ≤ Real.log K := by
    have hpos1 := integral_exp_pos_bm (P (x, u i x)) (w.toSeq (i + 1))
    have hpos2 := integral_exp_pos_bm (P (x', u i x')) (w.toSeq (i + 1))
    have hK0 : 0 ≤ K := le_trans zero_le_one hB1.one_le
    have hmeas_le : P (x, u i x) ≤ ENNReal.ofReal K • P (x', u i x') := by
      rw [Measure.le_iff]
      intro B hB
      rw [smul_apply, smul_eq_mul,
        ← ENNReal.ofReal_toReal (measure_ne_top (P (x, u i x)) B),
        ← ENNReal.ofReal_toReal (measure_ne_top (P (x', u i x')) B),
        ← ENNReal.ofReal_mul hK0]
      exact ENNReal.ofReal_le_ofReal
        (measure_le_of_satisfiesB1Uniform hB1 x x' (u i x) (u i x') hB)
    have hint2 : Integrable (fun y ↦ Real.exp (w.toSeq (i + 1) y)) (P (x', u i x')) :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp
          (w.toSeq (i + 1)).measurable_toFun).aestronglyMeasurable
        (Real.exp (w.toSeq (i + 1)).supNorm) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr
            ((le_abs_self _).trans ((w.toSeq (i + 1)).abs_coe_le_supNorm y)))
    have hrat : ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x) ≤
        K * ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x', u i x') := by
      calc
        ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, u i x)
          ≤ ∫ y, Real.exp (w.toSeq (i + 1) y) ∂(ENNReal.ofReal K • P (x', u i x')) :=
            integral_mono_measure hmeas_le (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
              (hint2.smul_measure ENNReal.ofReal_ne_top)
        _ = K * ∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x', u i x') := by
            rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hK0]
    rw [← Real.log_div hpos1.ne' hpos2.ne']
    exact Real.log_le_log (div_pos hpos1 hpos2) ((div_le_iff₀ hpos2).mpr hrat)
  linarith

omit [PolishSpace E] [BorelSpace E] in
/-- Span norm bound on `riskPoissonOp` under `(B.2)`. -/
lemma norm_riskPoissonOp_le_of_satisfiesB2 [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hB2 : SatisfiesB2 c Δ γ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    {w : TimeSpanBM E} (hw : ‖w‖ ≤ riskSmallRadius c Δ γ) :
    ‖riskPoissonOp P hφ c γ u hu w‖ ≤ riskSmallRadius c Δ γ := by
  let S : ℝ := rawSpan (fun q : E × U ↦ γ * c q)
  have hB2' : Δ * Real.exp S < 1 := by
    have h := (SatisfiesB2_def c Δ γ).mp hB2; linarith [mul_comm (Real.exp S) Δ]
  have hden_pos : 0 < 1 - Δ * Real.exp S := by linarith
  have hexp_le : Real.exp ‖w‖ ≤ Real.exp S / (1 - Δ * Real.exp S) := by
    calc
      Real.exp ‖w‖ ≤ Real.exp (riskSmallRadius c Δ γ) := Real.exp_le_exp.mpr hw
      _ = Real.exp S / (1 - Δ * Real.exp S) := by
        rw [riskSmallRadius_def]; dsimp only [S]
        rw [Real.exp_sub, Real.exp_log hden_pos]
  have hstep : ‖riskPoissonOp P hφ c γ u hu w‖ ≤ S + Real.log (Δ * Real.exp ‖w‖ + 1) := by
    rw [TimeSpanBM.norm_def]
    refine TimeSpanBM.spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦ ?_
    rw [riskPoissonOp_rawSpan_toSeq_eq]
    refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
    dsimp only [riskPoissonSlice]
    have hS_bddA := bddAbove_range_mul_bcf γ c
    have hS_bddB := bddBelow_range_mul_bcf γ c
    have hc_sub : φ i * c (x, u i x) * γ - φ i * c (x', u i x') * γ ≤ S := by
      have heq : φ i * c (x, u i x) * γ - φ i * c (x', u i x') * γ =
          φ i * ((fun q ↦ γ * c q) (x, u i x) - (fun q ↦ γ * c q) (x', u i x')) := by ring
      rw [heq]
      by_cases hdiff_nn : 0 ≤ (fun q ↦ γ * c q) (x, u i x) - (fun q ↦ γ * c q) (x', u i x')
      · calc
          φ i * ((fun q ↦ γ * c q) (x, u i x) - (fun q ↦ γ * c q) (x', u i x'))
            ≤ 1 * S :=
              mul_le_mul (hφ.le_one i) (sub_le_rawSpan hS_bddA hS_bddB (x, u i x) (x', u i x'))
                hdiff_nn zero_le_one
          _ = S := one_mul _
      · push Not at hdiff_nn
        exact (mul_nonpos_of_nonneg_of_nonpos (hφ.nonneg i) hdiff_nn.le).trans
          (rawSpan_nonneg hS_bddA hS_bddB)
    let f : BoundedMeasurable E := w.toSeq (i + 1)
    let m : ℝ := ⨅ z, f z
    let g : BoundedMeasurable E :=
      { toFun := fun z ↦ f z - m
        measurable_toFun := f.measurable_toFun.sub measurable_const
        bdd_range := ⟨f.supNorm + |m|, fun z ↦
          (abs_sub _ _).trans (add_le_add (f.abs_coe_le_supNorm z) le_rfl)⟩ }
    have hg_low : ∀ z, 0 ≤ g z := fun z ↦ sub_nonneg.mpr (ciInf_le f.bddBelow_range z)
    have hg_high : ∀ z, g z ≤ ‖w‖ := fun z ↦
      (sub_le_sub_right (le_ciSup f.bddAbove_range z) _).trans (w.rawSpan_le_spanSupNorm (i + 1))
    have hf_shift : (f : E → ℝ) = fun z ↦ g z + m := by ext z; dsimp only [g]; ring
    have hlog_sub :
        Real.log (∫ y, Real.exp (f y) ∂P (x, u i x)) -
          Real.log (∫ y, Real.exp (f y) ∂P (x', u i x')) ≤
        Real.log (Δ * Real.exp ‖w‖ + 1) := by
      rw [hf_shift, log_integral_exp_add_const_bm (P (x, u i x)) g m,
        log_integral_exp_add_const_bm (P (x', u i x')) g m, add_sub_add_right_eq_sub]
      have hpos1 := integral_exp_pos_bm (P (x, u i x)) g
      have hpos2 := integral_exp_pos_bm (P (x', u i x')) g
      have hint_g1 : Integrable (fun y ↦ Real.exp (g y)) (P (x, u i x)) :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp g.measurable_toFun).aestronglyMeasurable
          (Real.exp g.supNorm) (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (g.abs_coe_le_supNorm y)))
      have hint_g2 : Integrable (fun y ↦ Real.exp (g y)) (P (x', u i x')) :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp g.measurable_toFun).aestronglyMeasurable
          (Real.exp g.supNorm) (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (g.abs_coe_le_supNorm y)))
      have hZ2_ge : 1 ≤ ∫ y, Real.exp (g y) ∂P (x', u i x') := by
        calc
          (1 : ℝ) = ∫ _y, (1 : ℝ) ∂P (x', u i x') := by simp
          _ ≤ ∫ y, Real.exp (g y) ∂P (x', u i x') :=
            integral_mono (integrable_const 1) hint_g2 fun y ↦ Real.one_le_exp (hg_low y)
      have hdiff_Z :
          ∫ y, Real.exp (g y) ∂P (x, u i x) - ∫ y, Real.exp (g y) ∂P (x', u i x') ≤
            Δ * (Real.exp ‖w‖ - 1) := by
        have hsp_g : rawSpan (fun z ↦ Real.exp (g z)) ≤ Real.exp ‖w‖ - 1 := by
          have h1 : (⨆ z, Real.exp (g z)) ≤ Real.exp ‖w‖ :=
            ciSup_le fun z ↦ Real.exp_le_exp.mpr (hg_high z)
          have h2 : (1 : ℝ) ≤ ⨅ z, Real.exp (g z) :=
            le_ciInf fun z ↦ Real.one_le_exp (hg_low z)
          rw [rawSpan_def]
          linarith
        exact (integral_sub_integral_le_dobrushin_mul_rawSpan
          (fun {B} hB ↦ hA1.measure_sub_le x x' (u i x) (u i x') hB)
          (Real.continuous_exp.measurable.comp g.measurable_toFun)
          ⟨Real.exp g.supNorm, by
            rintro _ ⟨y, rfl⟩
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (g.abs_coe_le_supNorm y))⟩
          ⟨0, by rintro _ ⟨y, rfl⟩; exact (Real.exp_pos _).le⟩).trans
          (mul_le_mul_of_nonneg_left hsp_g hA1.nonneg)
      have hdiv_le :
          (∫ y, Real.exp (g y) ∂P (x, u i x)) / (∫ y, Real.exp (g y) ∂P (x', u i x')) ≤
            Δ * Real.exp ‖w‖ + 1 := by
        rw [div_le_iff₀ hpos2]
        have hΔ0 : 0 ≤ Δ := hA1.nonneg
        have h1 : Δ * (Real.exp ‖w‖ - 1) ≤ Δ * Real.exp ‖w‖ := by nlinarith
        have h2 : Δ * Real.exp ‖w‖ ≤ (Δ * Real.exp ‖w‖) * ∫ y, Real.exp (g y) ∂P (x', u i x') :=
          le_mul_of_one_le_right (mul_nonneg hΔ0 (Real.exp_pos _).le) hZ2_ge
        linarith [hdiff_Z]
      rw [← Real.log_div hpos1.ne' hpos2.ne']
      exact Real.log_le_log (div_pos hpos1 hpos2) hdiv_le
    linarith
  have halg : S + Real.log (Δ * Real.exp ‖w‖ + 1) ≤ riskSmallRadius c Δ γ := by
    rw [riskSmallRadius_def]
    dsimp only [S]
    have hlog_le : Real.log (Δ * Real.exp ‖w‖ + 1) ≤ -Real.log (1 - Δ * Real.exp S) := by
      have hpos1 : 0 < Δ * Real.exp ‖w‖ + 1 := by
        have := mul_nonneg hA1.nonneg (Real.exp_pos ‖w‖).le
        linarith
      have h1 : Δ * Real.exp ‖w‖ + 1 ≤ (1 - Δ * Real.exp S)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hden_pos]
        have hmul := mul_le_mul_of_nonneg_left hexp_le hA1.nonneg
        have hne : 1 - Δ * Real.exp S ≠ 0 := hden_pos.ne'
        have heq_id : (Δ * (Real.exp S / (1 - Δ * Real.exp S)) + 1) * (1 - Δ * Real.exp S) = 1 := by
          field_simp [hne]; ring
        have hmul2 : (Δ * Real.exp ‖w‖ + 1) * (1 - Δ * Real.exp S) ≤
            (Δ * (Real.exp S / (1 - Δ * Real.exp S)) + 1) * (1 - Δ * Real.exp S) :=
          mul_le_mul_of_nonneg_right (by linarith) hden_pos.le
        linarith
      calc
        Real.log (Δ * Real.exp ‖w‖ + 1) ≤ Real.log ((1 - Δ * Real.exp S)⁻¹) :=
          Real.log_le_log hpos1 h1
        _ = -Real.log (1 - Δ * Real.exp S) := Real.log_inv _
    linarith
  exact hstep.trans halg

/-- Unified regime for `prop4` and `cor7`: either action-uniform `(B.1)` or `(B.2)`. -/
def RiskPoissonRegime (P : Kernel (E × U) E) (c : (E × U) →ᵇ ℝ) (Δ γ : ℝ) : Prop :=
  (∃ K : ℝ, SatisfiesB1Uniform P K) ∨ SatisfiesB2 c Δ γ

/-- Existence of a fixed point of `riskPoissonOp` on `TimeSpanBM E` under `RiskPoissonRegime`. -/
theorem exists_fixedPoint_riskPoissonOp [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hreg : RiskPoissonRegime P c Δ γ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i)) :
    ∃ w : TimeSpanBM E,
      riskPoissonOp P hφ c γ u hu w = w ∧
      (∀ K : ℝ, SatisfiesB1Uniform P K → ‖w‖ ≤ rawSpan (fun q ↦ γ * c q) + Real.log K) ∧
      (SatisfiesB2 c Δ γ → ‖w‖ ≤ riskSmallRadius c Δ γ) := by
  have hex_ball : ∃ R : ℝ, 0 ≤ R ∧
      (∀ w ∈ Metric.closedBall (0 : TimeSpanBM E) R,
        riskPoissonOp P hφ c γ u hu w ∈ Metric.closedBall (0 : TimeSpanBM E) R) ∧
      (∀ K : ℝ, SatisfiesB1Uniform P K →
        ∃ R₁ : ℝ, 0 ≤ R₁ ∧
          (∀ w ∈ Metric.closedBall (0 : TimeSpanBM E) R₁,
            riskPoissonOp P hφ c γ u hu w ∈ Metric.closedBall (0 : TimeSpanBM E) R₁) ∧
          R₁ ≤ rawSpan (fun q ↦ γ * c q) + Real.log K) ∧
      (SatisfiesB2 c Δ γ →
        ∃ R₂ : ℝ, 0 ≤ R₂ ∧
          (∀ w ∈ Metric.closedBall (0 : TimeSpanBM E) R₂,
            riskPoissonOp P hφ c γ u hu w ∈ Metric.closedBall (0 : TimeSpanBM E) R₂) ∧
          R₂ ≤ riskSmallRadius c Δ γ) := by
    have hb1 : ∀ K : ℝ, SatisfiesB1Uniform P K →
        ∃ R₁ : ℝ, 0 ≤ R₁ ∧
          (∀ w ∈ Metric.closedBall (0 : TimeSpanBM E) R₁,
            riskPoissonOp P hφ c γ u hu w ∈ Metric.closedBall (0 : TimeSpanBM E) R₁) ∧
          R₁ ≤ rawSpan (fun q ↦ γ * c q) + Real.log K := by
      intro K hB1
      have hS_bddA := bddAbove_range_mul_bcf γ c
      have hS_bddB := bddBelow_range_mul_bcf γ c
      refine ⟨rawSpan (fun q ↦ γ * c q) + Real.log K,
        add_nonneg (rawSpan_nonneg hS_bddA hS_bddB) (Real.log_nonneg hB1.one_le), ?_, le_rfl⟩
      intro w _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_riskPoissonOp_le_of_satisfiesB1Uniform hB1 hφ c γ u hu w
    have hb2 : SatisfiesB2 c Δ γ →
        ∃ R₂ : ℝ, 0 ≤ R₂ ∧
          (∀ w ∈ Metric.closedBall (0 : TimeSpanBM E) R₂,
            riskPoissonOp P hφ c γ u hu w ∈ Metric.closedBall (0 : TimeSpanBM E) R₂) ∧
          R₂ ≤ riskSmallRadius c Δ γ := by
      intro hB2
      let S : ℝ := rawSpan (fun q : E × U ↦ γ * c q)
      have hS_bddA := bddAbove_range_mul_bcf γ c
      have hS_bddB := bddBelow_range_mul_bcf γ c
      have hB2' : Δ * Real.exp S < 1 := by
        have h := (SatisfiesB2_def c Δ γ).mp hB2; linarith [mul_comm (Real.exp S) Δ]
      have hden_pos : 0 < 1 - Δ * Real.exp S := by linarith
      have hden_le : 1 - Δ * Real.exp S ≤ 1 := by
        have := mul_nonneg hA1.nonneg (Real.exp_pos S).le
        linarith
      have hR2_nn : 0 ≤ riskSmallRadius c Δ γ := by
        rw [riskSmallRadius_def]
        have hlog_np : Real.log (1 - Δ * Real.exp S) ≤ 0 := Real.log_nonpos hden_pos.le hden_le
        have hS_nn : 0 ≤ S := rawSpan_nonneg hS_bddA hS_bddB
        dsimp only [S] at hlog_np
        linarith
      refine ⟨riskSmallRadius c Δ γ, hR2_nn, ?_, le_rfl⟩
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
      exact norm_riskPoissonOp_le_of_satisfiesB2 hA1 hφ c hB2 u hu hw
    rcases hreg with ⟨K, hB1⟩ | hB2
    · obtain ⟨R₁, hR₁, hm₁, _⟩ := hb1 K hB1
      exact ⟨R₁, hR₁, hm₁, hb1, hb2⟩
    · obtain ⟨R₂, hR₂, hm₂, _⟩ := hb2 hB2
      exact ⟨R₂, hR₂, hm₂, hb1, hb2⟩
  obtain ⟨R, hR0, hmaps, hb1_ball, hb2_ball⟩ := hex_ball
  let M : ℝ := R + 1
  have hM : 0 < M := by linarith
  let B := Metric.closedBall (0 : TimeSpanBM E) R
  have hB_ne : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self hR0⟩⟩
  have hB_comp : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let T : B → B := fun w ↦ ⟨riskPoissonOp P hφ c γ u hu w.1, hmaps w.1 w.2⟩
  let L : NNReal := ⟨riskBellmanRadius Δ M, (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM).le⟩
  have hT_contr : ContractingWith L T := by
    refine ⟨riskBellmanRadius_lt_one hA1.lt_one, fun w₁ w₂ ↦ ?_⟩
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist]
    have hL_val : (L : ℝ) = riskBellmanRadius Δ M := rfl
    rw [ENNReal.coe_nnreal_eq L, hL_val,
      ← ENNReal.ofReal_mul (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw₁ : ‖w₁.1‖ < M := by
      have h := w₁.2; dsimp only [B] at h; rw [Metric.mem_closedBall, dist_zero_right] at h
      linarith
    have hw₂ : ‖w₂.1‖ < M := by
      have h := w₂.2; dsimp only [B] at h; rw [Metric.mem_closedBall, dist_zero_right] at h
      linarith
    exact dist_riskPoissonOp_le hA1 hφ c γ u hu hM hw₁ hw₂
  let w_star : TimeSpanBM E := (hT_contr.fixedPoint T).1
  have hfix : riskPoissonOp P hφ c γ u hu w_star = w_star :=
    congrArg Subtype.val (hT_contr.fixedPoint_isFixedPt)
  have hw_norm_R : ‖w_star‖ ≤ R := by
    have h := (hT_contr.fixedPoint T).2; dsimp only [B] at h
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  refine ⟨w_star, hfix, ?_, ?_⟩
  · intro K hB1
    obtain ⟨R₁, hR₁, hm₁, hR₁_le⟩ := hb1_ball K hB1
    let M₁ : ℝ := max R R₁ + 1
    have hM₁ : 0 < M₁ := by positivity
    let B₁ := Metric.closedBall (0 : TimeSpanBM E) R₁
    have hB₁_ne : Nonempty B₁ := ⟨⟨0, Metric.mem_closedBall_self hR₁⟩⟩
    have hB₁_comp : CompleteSpace B₁ := Metric.isClosed_closedBall.completeSpace_coe
    let T₁ : B₁ → B₁ := fun w ↦ ⟨riskPoissonOp P hφ c γ u hu w.1, hm₁ w.1 w.2⟩
    let L₁ : NNReal :=
      ⟨riskBellmanRadius Δ M₁, (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM₁).le⟩
    have hT₁_contr : ContractingWith L₁ T₁ := by
      refine ⟨riskBellmanRadius_lt_one hA1.lt_one, fun w₁ w₂ ↦ ?_⟩
      rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist]
      have hL_val : (L₁ : ℝ) = riskBellmanRadius Δ M₁ := rfl
      rw [ENNReal.coe_nnreal_eq L₁, hL_val,
        ← ENNReal.ofReal_mul (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM₁).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw₁ : ‖w₁.1‖ < M₁ := by
        have h := w₁.2; dsimp only [B₁] at h; rw [Metric.mem_closedBall, dist_zero_right] at h
        exact lt_of_le_of_lt (h.trans (le_max_right R R₁)) (lt_add_one _)
      have hw₂ : ‖w₂.1‖ < M₁ := by
        have h := w₂.2; dsimp only [B₁] at h; rw [Metric.mem_closedBall, dist_zero_right] at h
        exact lt_of_le_of_lt (h.trans (le_max_right R R₁)) (lt_add_one _)
      exact dist_riskPoissonOp_le hA1 hφ c γ u hu hM₁ hw₁ hw₂
    let w₁_star : TimeSpanBM E := (hT₁_contr.fixedPoint T₁).1
    have hfix₁ : riskPoissonOp P hφ c γ u hu w₁_star = w₁_star :=
      congrArg Subtype.val (hT₁_contr.fixedPoint_isFixedPt)
    have hw₁_norm_R₁ : ‖w₁_star‖ ≤ R₁ := by
      have h := (hT₁_contr.fixedPoint T₁).2; dsimp only [B₁] at h
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have heq_fp : w_star = w₁_star := by
      by_contra hne
      have hd_pos : 0 < dist w_star w₁_star := dist_pos.mpr hne
      have hw_lt : ‖w_star‖ < M₁ :=
        lt_of_le_of_lt (hw_norm_R.trans (le_max_left R R₁)) (lt_add_one _)
      have hw₁_lt : ‖w₁_star‖ < M₁ :=
        lt_of_le_of_lt (hw₁_norm_R₁.trans (le_max_right R R₁)) (lt_add_one _)
      have hcontr_eq := dist_riskPoissonOp_le hA1 hφ c γ u hu hM₁ hw_lt hw₁_lt
      rw [hfix, hfix₁] at hcontr_eq
      have hlt1 := riskBellmanRadius_lt_one (M := M₁) hA1.lt_one
      nlinarith
    rw [heq_fp]
    exact hw₁_norm_R₁.trans hR₁_le
  · intro hB2
    obtain ⟨R₂, hR₂, hm₂, hR₂_le⟩ := hb2_ball hB2
    let M₂ : ℝ := max R R₂ + 1
    have hM₂ : 0 < M₂ := by positivity
    let B₂ := Metric.closedBall (0 : TimeSpanBM E) R₂
    have hB₂_ne : Nonempty B₂ := ⟨⟨0, Metric.mem_closedBall_self hR₂⟩⟩
    have hB₂_comp : CompleteSpace B₂ := Metric.isClosed_closedBall.completeSpace_coe
    let T₂ : B₂ → B₂ := fun w ↦ ⟨riskPoissonOp P hφ c γ u hu w.1, hm₂ w.1 w.2⟩
    let L₂ : NNReal :=
      ⟨riskBellmanRadius Δ M₂, (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM₂).le⟩
    have hT₂_contr : ContractingWith L₂ T₂ := by
      refine ⟨riskBellmanRadius_lt_one hA1.lt_one, fun w₁ w₂ ↦ ?_⟩
      rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist]
      have hL_val : (L₂ : ℝ) = riskBellmanRadius Δ M₂ := rfl
      rw [ENNReal.coe_nnreal_eq L₂, hL_val,
        ← ENNReal.ofReal_mul (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM₂).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw₁ : ‖w₁.1‖ < M₂ := by
        have h := w₁.2; dsimp only [B₂] at h; rw [Metric.mem_closedBall, dist_zero_right] at h
        exact lt_of_le_of_lt (h.trans (le_max_right R R₂)) (lt_add_one _)
      have hw₂ : ‖w₂.1‖ < M₂ := by
        have h := w₂.2; dsimp only [B₂] at h; rw [Metric.mem_closedBall, dist_zero_right] at h
        exact lt_of_le_of_lt (h.trans (le_max_right R R₂)) (lt_add_one _)
      exact dist_riskPoissonOp_le hA1 hφ c γ u hu hM₂ hw₁ hw₂
    let w₂_star : TimeSpanBM E := (hT₂_contr.fixedPoint T₂).1
    have hfix₂ : riskPoissonOp P hφ c γ u hu w₂_star = w₂_star :=
      congrArg Subtype.val (hT₂_contr.fixedPoint_isFixedPt)
    have hw₂_norm_R₂ : ‖w₂_star‖ ≤ R₂ := by
      have h := (hT₂_contr.fixedPoint T₂).2; dsimp only [B₂] at h
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have heq_fp : w_star = w₂_star := by
      by_contra hne
      have hd_pos : 0 < dist w_star w₂_star := dist_pos.mpr hne
      have hw_lt : ‖w_star‖ < M₂ :=
        lt_of_le_of_lt (hw_norm_R.trans (le_max_left R R₂)) (lt_add_one _)
      have hw₂_lt : ‖w₂_star‖ < M₂ :=
        lt_of_le_of_lt (hw₂_norm_R₂.trans (le_max_right R R₂)) (lt_add_one _)
      have hcontr_eq := dist_riskPoissonOp_le hA1 hφ c γ u hu hM₂ hw_lt hw₂_lt
      rw [hfix, hfix₂] at hcontr_eq
      have hlt1 := riskBellmanRadius_lt_one (M := M₂) hA1.lt_one
      nlinarith
    rw [heq_fp]
    exact hw₂_norm_R₂.trans hR₂_le

/-- **Proposition 4** (`Ge.tex`, `\label{prop4}`): Under `(A.1)` and either action-uniform `(B.1)`
for $\gamma \ne 0$ or `(B.2)` for $\gamma \ne 0$ satisfying `(B.2)`, for any Markov control
$V_m^k = (u_i)_{i \ge k}$ there exist a bounded measurable sequence $w(i, \cdot)$ with
$\inf_{y \in E} w(i, y) = 0$ and a sequence $(\lambda(i))$ satisfying the multiplicative Poisson
equation `\eqref{P2}`:
$$e^{w(i, x)} = e^{\phi(i)(c(x, u_i(x)) - \lambda(i))\gamma}
  \int_E e^{w(i+1, y)}\,\mathbb{P}^{u_i(x)}(x, dy)$$
for all $i \ge k$, with $\|w\| \le \|\gamma c\|_{sp} + K$ under `(B.1)` and $\|w\| \le r(\gamma)$
under `(B.2)`. -/
theorem prop4 [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) (hreg : RiskPoissonRegime P c Δ γ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i)) (k : ℕ) :
    ∃ (w : ℕ → BoundedMeasurable E) (lam : ℕ → ℝ),
      (∀ i, ⨅ y : E, w i y = 0) ∧
      (∀ i ≥ k, ∀ x : E,
        Real.exp (w i x) =
          Real.exp (φ i * (c (x, u i x) - lam i) * γ) *
            ∫ y, Real.exp (w (i + 1) y) ∂P (x, u i x)) ∧
      (∀ K : ℝ, SatisfiesB1Uniform P K →
        ∀ i ≥ k, ∀ x : E, |w i x| ≤ rawSpan (fun q ↦ γ * c q) + K) ∧
      (SatisfiesB2 c Δ γ → ∀ i ≥ k, ∀ x : E, |w i x| ≤ riskSmallRadius c Δ γ) := by
  obtain ⟨w_star, hfix, hnorm_b1, hnorm_b2⟩ :=
    exists_fixedPoint_riskPoissonOp hA1 hφ c hreg u hu
  let m : ℕ → ℝ := fun i ↦ ⨅ y : E, w_star.toSeq i y
  let w : ℕ → BoundedMeasurable E := fun i ↦
    { toFun := fun x ↦ w_star.toSeq i x - m i
      measurable_toFun := (w_star.toSeq i).measurable_toFun.sub measurable_const
      bdd_range := ⟨(w_star.toSeq i).supNorm + |m i|, fun x ↦
        (abs_sub _ _).trans (add_le_add ((w_star.toSeq i).abs_coe_le_supNorm x) le_rfl)⟩ }
  let lam : ℕ → ℝ := fun i ↦
    (riskPoissonSlice P hφ c γ u hu w_star i (Classical.arbitrary E) + m i - m (i + 1)) /
      (φ i * γ)
  have hbound_w : ∀ i x, |w i x| ≤ ‖w_star‖ := by
    intro i x
    have hbdd_above := (w_star.toSeq i).bddAbove_range
    have hbdd_below := (w_star.toSeq i).bddBelow_range
    have hnonneg : 0 ≤ w i x := sub_nonneg.mpr (ciInf_le hbdd_below x)
    have hle_span : w i x ≤ rawSpan (w_star.toSeq i) := by
      dsimp only [w, m]
      exact sub_le_sub (le_ciSup hbdd_above x) le_rfl
    rw [abs_of_nonneg hnonneg]
    exact hle_span.trans (w_star.rawSpan_le_spanSupNorm i)
  refine ⟨w, lam, ?_, ?_, ?_, ?_⟩
  · intro i
    have hbdd_below := (w_star.toSeq i).bddBelow_range
    have hbdd_sub : BddBelow (Set.range fun y : E ↦ w_star.toSeq i y - m i) := by
      obtain ⟨L, hL⟩ := hbdd_below
      exact ⟨L - m i, by rintro _ ⟨y, rfl⟩; linarith [hL ⟨y, rfl⟩]⟩
    change ⨅ y : E, (w_star.toSeq i y - m i) = 0
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hinf_lt : ⨅ y : E, w_star.toSeq i y < m i + ε := lt_add_of_pos_right (m i) hε
      obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt hinf_lt
      exact (ciInf_le hbdd_sub y).trans (by linarith)
    · refine le_ciInf fun y ↦ ?_
      linarith [ciInf_le hbdd_below y]
  · intro i _ x
    have hfix_ix : w_star.toSeq i x =
        riskPoissonSlice P hφ c γ u hu w_star i x -
          riskPoissonSlice P hφ c γ u hu w_star i (Classical.arbitrary E) := by
      have := congrArg (fun z : TimeSpanBM E ↦ z.toSeq i x) hfix
      exact this.symm
    have hshift_next : (w_star.toSeq (i + 1) : E → ℝ) = fun y ↦ w (i + 1) y + m (i + 1) := by
      ext y; dsimp only [w]; ring
    have hφγ : φ i * γ ≠ 0 := mul_ne_zero (hφ.pos i).ne' hγ
    have hlog_eq : w i x =
        φ i * (c (x, u i x) - lam i) * γ +
          Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, u i x)) := by
      have hslice : riskPoissonSlice P hφ c γ u hu w_star i x =
          φ i * c (x, u i x) * γ +
            Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, u i x)) + m (i + 1) := by
        dsimp only [riskPoissonSlice]
        rw [hshift_next, log_integral_exp_add_const_bm (P (x, u i x)) (w (i + 1)) (m (i + 1))]
        ring
      have hlam_mul : φ i * lam i * γ =
          riskPoissonSlice P hφ c γ u hu w_star i (Classical.arbitrary E) + m i - m (i + 1) := by
        dsimp only [lam]
        calc
          φ i *
              ((riskPoissonSlice P hφ c γ u hu w_star i (Classical.arbitrary E) + m i - m (i + 1)) /
                (φ i * γ)) * γ
            = (riskPoissonSlice P hφ c γ u hu w_star i (Classical.arbitrary E) + m i - m (i + 1)) *
                ((φ i * γ) / (φ i * γ)) := by ring
          _ = riskPoissonSlice P hφ c γ u hu w_star i (Classical.arbitrary E) +
                m i - m (i + 1) := by
              rw [div_self hφγ, mul_one]
      have hw_def : w i x = w_star.toSeq i x - m i := rfl
      have hdist_alg : φ i * (c (x, u i x) - lam i) * γ =
          φ i * c (x, u i x) * γ - φ i * lam i * γ := by ring
      rw [hdist_alg]
      linarith
    rw [hlog_eq, Real.exp_add, Real.exp_log (integral_exp_pos_bm (P (x, u i x)) (w (i + 1)))]
  · intro K hB1 i _ x
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hB1.one_le
    have hlogK : Real.log K ≤ K := (Real.log_le_sub_one_of_pos hK_pos).trans (by linarith)
    linarith [hbound_w i x, hnorm_b1 K hB1]
  · intro hB2 i _ x
    exact (hbound_w i x).trans (hnorm_b2 hB2)

/-! ### 2. Stationary Multiplicative Poisson Equation (`Corollary 7`) -/

/-- **Corollary 7** (`Ge.tex`, `\label{cor7}`): Under `(A.1)` and either action-uniform `(B.1)`
for $\gamma \ne 0$ or `(B.2)` for $\gamma \ne 0$ satisfying `(B.2)`, for any measurable stationary
Markov control $u : E \to U$ there exist a bounded measurable function $w^{u,\gamma} \in B(E)$ with
$\inf_{y \in E} w^{u,\gamma}(y) = 0$ and a constant $\lambda^{u,\gamma} \in \mathbb{R}$
satisfying the stationary multiplicative Poisson equation `\eqref{P4}`:
$$e^{w^{u,\gamma}(x)} = e^{(c(x, u(x)) - \lambda^{u,\gamma})\gamma}
  \int_E e^{w^{u,\gamma}(y)}\,\mathbb{P}^{u(x)}(x, dy),$$
with $\|w^{u,\gamma}\| \le \|\gamma c\|_{sp} + K$ under `(B.1)` or $\|w^{u,\gamma}\| \le r(\gamma)$
under `(B.2)`, and $\lambda^{u,\gamma} = I_x^\gamma(u)$ for every $x \in E$. -/
theorem cor7 [CompactSpace U] [BorelSpace U] [MeasurableSingletonClass E]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) (hreg : RiskPoissonRegime P c Δ γ)
    (u : E → U) (hu : Measurable u) :
    ∃ (w : BoundedMeasurable E) (lam : ℝ),
      (⨅ y : E, w y = 0) ∧
      (∀ x : E,
        Real.exp (w x) =
          Real.exp ((c (x, u x) - lam) * γ) * ∫ y, Real.exp (w y) ∂P (x, u x)) ∧
      (∀ K : ℝ, SatisfiesB1Uniform P K → ∀ x : E, |w x| ≤ rawSpan (fun q ↦ γ * c q) + K) ∧
      (SatisfiesB2 c Δ γ → ∀ x : E, |w x| ≤ riskSmallRadius c Δ γ) ∧
      (∀ x : E,
        riskReward P c γ x (AdmissibleStrategy.ofStationary u hu) = lam ∧
        Tendsto (fun n : ℕ ↦ (γ * discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
          Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, (1 : ℝ) * c (ω j))
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu))) atTop (𝓝 lam)) := by
  let φ₁ : ℕ → ℝ := fun _ ↦ 1
  let u_seq : ℕ → E → U := fun _ ↦ u
  have hu_seq : ∀ i, Measurable (u_seq i) := fun _ ↦ hu
  let IsConstSeq : Set (TimeSpanBM E) := {z | ∀ i, z.toSeq i = z.toSeq 0}
  have hclosed_const : IsClosed IsConstSeq := by
    rw [← isSeqClosed_iff_isClosed]
    intro zs z hzs htend i
    ext x
    have hev : ∀ k, (zs k).toSeq i x = (zs k).toSeq 0 x := fun k ↦ by rw [hzs k i]
    have hlim_i : Tendsto (fun k ↦ (zs k).toSeq i x) atTop (𝓝 (z.toSeq i x)) := by
      rw [Metric.tendsto_atTop] at htend ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := htend ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      exact (((zs k - z).toSeq i).abs_coe_le_supNorm x).trans_lt
        (((zs k - z).supNorm_toSeq_le_spanSupNorm i).trans_lt
          (by simpa [dist_eq_norm, TimeSpanBM.norm_def] using hN k hk))
    have hlim_0 : Tendsto (fun k ↦ (zs k).toSeq 0 x) atTop (𝓝 (z.toSeq 0 x)) := by
      rw [Metric.tendsto_atTop] at htend ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := htend ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      exact (((zs k - z).toSeq 0).abs_coe_le_supNorm x).trans_lt
        (((zs k - z).supNorm_toSeq_le_spanSupNorm 0).trans_lt
          (by simpa [dist_eq_norm, TimeSpanBM.norm_def] using hN k hk))
    simp_rw [hev] at hlim_i
    exact tendsto_nhds_unique hlim_i hlim_0
  have hmaps_const : ∀ z ∈ IsConstSeq,
      riskPoissonOp P isGeneralDiscount_const_one c γ u_seq hu_seq z ∈ IsConstSeq := by
    intro z hz i
    ext x
    simp only [riskPoissonOp_toSeq_apply, riskPoissonSlice, u_seq, hz (i + 1), hz 1]
  have hb1_ball : ∀ K : ℝ, SatisfiesB1Uniform P K →
      ∃ R₁ : ℝ, 0 ≤ R₁ ∧
        (∀ z ∈ Metric.closedBall (0 : TimeSpanBM E) R₁ ∩ IsConstSeq,
          riskPoissonOp P isGeneralDiscount_const_one c γ u_seq hu_seq z ∈
            Metric.closedBall (0 : TimeSpanBM E) R₁ ∩ IsConstSeq) ∧
        R₁ ≤ rawSpan (fun q ↦ γ * c q) + Real.log K := by
    intro K hB1
    have hS_bddA := bddAbove_range_mul_bcf γ c
    have hS_bddB := bddBelow_range_mul_bcf γ c
    refine ⟨rawSpan (fun q ↦ γ * c q) + Real.log K,
      add_nonneg (rawSpan_nonneg hS_bddA hS_bddB) (Real.log_nonneg hB1.one_le), ?_, le_rfl⟩
    intro z hz
    refine ⟨?_, hmaps_const z hz.2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_riskPoissonOp_le_of_satisfiesB1Uniform
      hB1 isGeneralDiscount_const_one c γ u_seq hu_seq z
  have hb2_ball : SatisfiesB2 c Δ γ →
      ∃ R₂ : ℝ, 0 ≤ R₂ ∧
        (∀ z ∈ Metric.closedBall (0 : TimeSpanBM E) R₂ ∩ IsConstSeq,
          riskPoissonOp P isGeneralDiscount_const_one c γ u_seq hu_seq z ∈
            Metric.closedBall (0 : TimeSpanBM E) R₂ ∩ IsConstSeq) ∧
        R₂ ≤ riskSmallRadius c Δ γ := by
    intro hB2
    let S : ℝ := rawSpan (fun q : E × U ↦ γ * c q)
    have hS_bddA := bddAbove_range_mul_bcf γ c
    have hS_bddB := bddBelow_range_mul_bcf γ c
    have hB2' : Δ * Real.exp S < 1 := by
      have h := (SatisfiesB2_def c Δ γ).mp hB2; linarith [mul_comm (Real.exp S) Δ]
    have hden_pos : 0 < 1 - Δ * Real.exp S := by linarith
    have hden_le : 1 - Δ * Real.exp S ≤ 1 := by
      have := mul_nonneg hA1.nonneg (Real.exp_pos S).le
      linarith
    have hR2_nn : 0 ≤ riskSmallRadius c Δ γ := by
      rw [riskSmallRadius_def]
      have hlog_np : Real.log (1 - Δ * Real.exp S) ≤ 0 := Real.log_nonpos hden_pos.le hden_le
      have hS_nn : 0 ≤ S := rawSpan_nonneg hS_bddA hS_bddB
      dsimp only [S] at hlog_np
      linarith
    refine ⟨riskSmallRadius c Δ γ, hR2_nn, ?_, le_rfl⟩
    intro z hz
    refine ⟨?_, hmaps_const z hz.2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz_ball : ‖z‖ ≤ riskSmallRadius c Δ γ := by
      simpa [dist_zero_right] using hz.1
    exact norm_riskPoissonOp_le_of_satisfiesB2 hA1 isGeneralDiscount_const_one c hB2
      u_seq hu_seq hz_ball
  have hex_ball : ∃ R : ℝ, 0 ≤ R ∧
      (∀ z ∈ Metric.closedBall (0 : TimeSpanBM E) R ∩ IsConstSeq,
        riskPoissonOp P isGeneralDiscount_const_one c γ u_seq hu_seq z ∈
          Metric.closedBall (0 : TimeSpanBM E) R ∩ IsConstSeq) := by
    rcases hreg with ⟨K, hB1⟩ | hB2
    · obtain ⟨R₁, hR₁, hm₁, _⟩ := hb1_ball K hB1
      exact ⟨R₁, hR₁, hm₁⟩
    · obtain ⟨R₂, hR₂, hm₂, _⟩ := hb2_ball hB2
      exact ⟨R₂, hR₂, hm₂⟩
  obtain ⟨R, hR0, hmaps⟩ := hex_ball
  let M : ℝ := R + 1
  have hM : 0 < M := by linarith
  let B := Metric.closedBall (0 : TimeSpanBM E) R ∩ IsConstSeq
  have hB_closed : IsClosed B := Metric.isClosed_closedBall.inter hclosed_const
  have hB_ne : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self hR0, fun _ ↦ rfl⟩⟩
  have hB_comp : CompleteSpace B := hB_closed.completeSpace_coe
  let T : B → B := fun z ↦
    ⟨riskPoissonOp P isGeneralDiscount_const_one c γ u_seq hu_seq z.1, hmaps z.1 z.2⟩
  let L : NNReal := ⟨riskBellmanRadius Δ M, (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM).le⟩
  have hT_contr : ContractingWith L T := by
    refine ⟨riskBellmanRadius_lt_one hA1.lt_one, fun z₁ z₂ ↦ ?_⟩
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist]
    have hL_val : (L : ℝ) = riskBellmanRadius Δ M := rfl
    rw [ENNReal.coe_nnreal_eq L, hL_val,
      ← ENNReal.ofReal_mul (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hz₁ : ‖z₁.1‖ < M := by
      have h := z₁.2.1; rw [Metric.mem_closedBall, dist_zero_right] at h; linarith
    have hz₂ : ‖z₂.1‖ < M := by
      have h := z₂.2.1; rw [Metric.mem_closedBall, dist_zero_right] at h; linarith
    exact dist_riskPoissonOp_le hA1 isGeneralDiscount_const_one c γ u_seq hu_seq hM hz₁ hz₂
  let w_star : TimeSpanBM E := (hT_contr.fixedPoint T).1
  have hfix : riskPoissonOp P isGeneralDiscount_const_one c γ u_seq hu_seq w_star = w_star :=
    congrArg Subtype.val (hT_contr.fixedPoint_isFixedPt)
  have hw_const : ∀ i, w_star.toSeq i = w_star.toSeq 0 := (hT_contr.fixedPoint T).2.2
  have hw_norm : ‖w_star‖ ≤ R := by
    have h := (hT_contr.fixedPoint T).2.1; rwa [Metric.mem_closedBall, dist_zero_right] at h
  let m : ℝ := ⨅ y : E, w_star.toSeq 0 y
  let w : BoundedMeasurable E :=
    { toFun := fun x ↦ w_star.toSeq 0 x - m
      measurable_toFun := (w_star.toSeq 0).measurable_toFun.sub measurable_const
      bdd_range := ⟨(w_star.toSeq 0).supNorm + |m|, fun x ↦
        (abs_sub _ _).trans (add_le_add ((w_star.toSeq 0).abs_coe_le_supNorm x) le_rfl)⟩ }
  let lam : ℝ :=
    (riskPoissonSlice P isGeneralDiscount_const_one c γ u_seq hu_seq w_star 0
      (Classical.arbitrary E)) / γ
  have hpois : ∀ x : E,
      w x = (c (x, u x) - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, u x)) := by
    intro x
    have hfix_0x : w_star.toSeq 0 x =
        riskPoissonSlice P isGeneralDiscount_const_one c γ u_seq hu_seq w_star 0 x -
          riskPoissonSlice P isGeneralDiscount_const_one c γ u_seq hu_seq w_star 0
            (Classical.arbitrary E) := by
      have := congrArg (fun z : TimeSpanBM E ↦ z.toSeq 0 x) hfix
      exact this.symm
    have hshift_1 : (w_star.toSeq 1 : E → ℝ) = fun y ↦ w y + m := by
      ext y; rw [hw_const 1]; dsimp only [w]; ring
    have hslice : riskPoissonSlice P isGeneralDiscount_const_one c γ u_seq hu_seq w_star 0 x =
        c (x, u x) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, u x)) + m := by
      dsimp only [riskPoissonSlice, u_seq]
      rw [one_mul, hshift_1, log_integral_exp_add_const_bm (P (x, u x)) w m]
      ring
    have hlam_mul : lam * γ =
        riskPoissonSlice P isGeneralDiscount_const_one c γ u_seq hu_seq w_star 0
          (Classical.arbitrary E) := by
      dsimp only [lam]; exact div_mul_cancel₀ _ hγ
    have hw_def : w x = w_star.toSeq 0 x - m := rfl
    linarith
  have hbound_w : ∀ x, |w x| ≤ ‖w_star‖ := by
    intro x
    have hbdd_above := (w_star.toSeq 0).bddAbove_range
    have hbdd_below := (w_star.toSeq 0).bddBelow_range
    have hnonneg : 0 ≤ w x := sub_nonneg.mpr (ciInf_le hbdd_below x)
    have hle_span : w x ≤ rawSpan (w_star.toSeq 0) := by
      dsimp only [w, m]
      exact sub_le_sub (le_ciSup hbdd_above x) le_rfl
    rw [abs_of_nonneg hnonneg]
    exact hle_span.trans (w_star.rawSpan_le_spanSupNorm 0)
  refine ⟨w, lam, ?_, ?_, ?_, ?_, ?_⟩
  · have hbdd_below := (w_star.toSeq 0).bddBelow_range
    have hbdd_sub : BddBelow (Set.range fun y : E ↦ w_star.toSeq 0 y - m) := by
      obtain ⟨L, hL⟩ := hbdd_below
      exact ⟨L - m, by rintro _ ⟨y, rfl⟩; linarith [hL ⟨y, rfl⟩]⟩
    change ⨅ y : E, (w_star.toSeq 0 y - m) = 0
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hinf_lt : ⨅ y : E, w_star.toSeq 0 y < m + ε := lt_add_of_pos_right m hε
      obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt hinf_lt
      exact (ciInf_le hbdd_sub y).trans (by linarith)
    · refine le_ciInf fun y ↦ ?_
      linarith [ciInf_le hbdd_below y]
  · intro x
    rw [hpois x, Real.exp_add, Real.exp_log (integral_exp_pos_bm (P (x, u x)) w)]
  · intro K hB1 x
    obtain ⟨R₁, hR₁, hm₁, hR₁_le⟩ := hb1_ball K hB1
    let M₁ : ℝ := max R R₁ + 1
    have hM₁ : 0 < M₁ := by positivity
    let B₁ := Metric.closedBall (0 : TimeSpanBM E) R₁ ∩ IsConstSeq
    have hB₁_closed : IsClosed B₁ := Metric.isClosed_closedBall.inter hclosed_const
    have hB₁_ne : Nonempty B₁ := ⟨⟨0, Metric.mem_closedBall_self hR₁, fun _ ↦ rfl⟩⟩
    have hB₁_comp : CompleteSpace B₁ := hB₁_closed.completeSpace_coe
    let T₁ : B₁ → B₁ := fun z ↦
      ⟨riskPoissonOp P isGeneralDiscount_const_one c γ u_seq hu_seq z.1, hm₁ z.1 z.2⟩
    let L₁ : NNReal :=
      ⟨riskBellmanRadius Δ M₁, (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM₁).le⟩
    have hT₁_contr : ContractingWith L₁ T₁ := by
      refine ⟨riskBellmanRadius_lt_one hA1.lt_one, fun z₁ z₂ ↦ ?_⟩
      rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist]
      have hL_val : (L₁ : ℝ) = riskBellmanRadius Δ M₁ := rfl
      rw [ENNReal.coe_nnreal_eq L₁, hL_val,
        ← ENNReal.ofReal_mul (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM₁).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hz₁ : ‖z₁.1‖ < M₁ := by
        have h := z₁.2.1; rw [Metric.mem_closedBall, dist_zero_right] at h
        exact lt_of_le_of_lt (h.trans (le_max_right R R₁)) (lt_add_one _)
      have hz₂ : ‖z₂.1‖ < M₁ := by
        have h := z₂.2.1; rw [Metric.mem_closedBall, dist_zero_right] at h
        exact lt_of_le_of_lt (h.trans (le_max_right R R₁)) (lt_add_one _)
      exact dist_riskPoissonOp_le hA1 isGeneralDiscount_const_one c γ u_seq hu_seq hM₁ hz₁ hz₂
    let w₁_star : TimeSpanBM E := (hT₁_contr.fixedPoint T₁).1
    have hfix₁ : riskPoissonOp P isGeneralDiscount_const_one c γ u_seq hu_seq w₁_star = w₁_star :=
      congrArg Subtype.val (hT₁_contr.fixedPoint_isFixedPt)
    have hw₁_norm : ‖w₁_star‖ ≤ R₁ := by
      have h := (hT₁_contr.fixedPoint T₁).2.1; rwa [Metric.mem_closedBall, dist_zero_right] at h
    have heq_fp : w_star = w₁_star := by
      by_contra hne
      have hd_pos : 0 < dist w_star w₁_star := dist_pos.mpr hne
      have hw_lt : ‖w_star‖ < M₁ :=
        lt_of_le_of_lt (hw_norm.trans (le_max_left R R₁)) (lt_add_one _)
      have hw₁_lt : ‖w₁_star‖ < M₁ :=
        lt_of_le_of_lt (hw₁_norm.trans (le_max_right R R₁)) (lt_add_one _)
      have hcontr_eq := dist_riskPoissonOp_le hA1 isGeneralDiscount_const_one c γ u_seq hu_seq
        hM₁ hw_lt hw₁_lt
      rw [hfix, hfix₁] at hcontr_eq
      have hlt1 := riskBellmanRadius_lt_one (M := M₁) hA1.lt_one
      nlinarith
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hB1.one_le
    have hlogK : Real.log K ≤ K := (Real.log_le_sub_one_of_pos hK_pos).trans (by linarith)
    linarith [hbound_w x, heq_fp ▸ hw₁_norm]
  · intro hB2 x
    obtain ⟨R₂, hR₂, hm₂, hR₂_le⟩ := hb2_ball hB2
    let M₂ : ℝ := max R R₂ + 1
    have hM₂ : 0 < M₂ := by positivity
    let B₂ := Metric.closedBall (0 : TimeSpanBM E) R₂ ∩ IsConstSeq
    have hB₂_closed : IsClosed B₂ := Metric.isClosed_closedBall.inter hclosed_const
    have hB₂_ne : Nonempty B₂ := ⟨⟨0, Metric.mem_closedBall_self hR₂, fun _ ↦ rfl⟩⟩
    have hB₂_comp : CompleteSpace B₂ := hB₂_closed.completeSpace_coe
    let T₂ : B₂ → B₂ := fun z ↦
      ⟨riskPoissonOp P isGeneralDiscount_const_one c γ u_seq hu_seq z.1, hm₂ z.1 z.2⟩
    let L₂ : NNReal :=
      ⟨riskBellmanRadius Δ M₂, (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM₂).le⟩
    have hT₂_contr : ContractingWith L₂ T₂ := by
      refine ⟨riskBellmanRadius_lt_one hA1.lt_one, fun z₁ z₂ ↦ ?_⟩
      rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist]
      have hL_val : (L₂ : ℝ) = riskBellmanRadius Δ M₂ := rfl
      rw [ENNReal.coe_nnreal_eq L₂, hL_val,
        ← ENNReal.ofReal_mul (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM₂).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hz₁ : ‖z₁.1‖ < M₂ := by
        have h := z₁.2.1; rw [Metric.mem_closedBall, dist_zero_right] at h
        exact lt_of_le_of_lt (h.trans (le_max_right R R₂)) (lt_add_one _)
      have hz₂ : ‖z₂.1‖ < M₂ := by
        have h := z₂.2.1; rw [Metric.mem_closedBall, dist_zero_right] at h
        exact lt_of_le_of_lt (h.trans (le_max_right R R₂)) (lt_add_one _)
      exact dist_riskPoissonOp_le hA1 isGeneralDiscount_const_one c γ u_seq hu_seq hM₂ hz₁ hz₂
    let w₂_star : TimeSpanBM E := (hT₂_contr.fixedPoint T₂).1
    have hfix₂ : riskPoissonOp P isGeneralDiscount_const_one c γ u_seq hu_seq w₂_star = w₂_star :=
      congrArg Subtype.val (hT₂_contr.fixedPoint_isFixedPt)
    have hw₂_norm : ‖w₂_star‖ ≤ R₂ := by
      have h := (hT₂_contr.fixedPoint T₂).2.1; rwa [Metric.mem_closedBall, dist_zero_right] at h
    have heq_fp : w_star = w₂_star := by
      by_contra hne
      have hd_pos : 0 < dist w_star w₂_star := dist_pos.mpr hne
      have hw_lt : ‖w_star‖ < M₂ :=
        lt_of_le_of_lt (hw_norm.trans (le_max_left R R₂)) (lt_add_one _)
      have hw₂_lt : ‖w₂_star‖ < M₂ :=
        lt_of_le_of_lt (hw₂_norm.trans (le_max_right R R₂)) (lt_add_one _)
      have hcontr_eq := dist_riskPoissonOp_le hA1 isGeneralDiscount_const_one c γ u_seq hu_seq
        hM₂ hw_lt hw₂_lt
      rw [hfix, hfix₂] at hcontr_eq
      have hlt1 := riskBellmanRadius_lt_one (M := M₂) hA1.lt_one
      nlinarith
    exact (hbound_w x).trans ((heq_fp ▸ hw₂_norm).trans hR₂_le)
  · have hbw : ∀ (_j : ℕ) (y : E), |w y| ≤ R := fun _ y ↦ (hbound_w y).trans hw_norm
    intro x
    have htend :
        Tendsto (fun n : ℕ ↦ (γ * discountPartialSum φ₁ 0 n)⁻¹ *
          Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ₁ (0 + j) * c (ω j))
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu)))
          atTop (𝓝 lam) := by
      rw [Metric.tendsto_atTop]
      have hlim_zero :
          Tendsto (fun n : ℕ ↦ (2 * R * |γ|⁻¹) * (discountPartialSum φ₁ 0 n)⁻¹) atTop (𝓝 0) :=
        tendsto_const_mul_inv_of_tendsto_atTop
          (isGeneralDiscount_const_one.tendsto_partialSum_atTop 0) (2 * R * |γ|⁻¹)
      rw [Metric.tendsto_atTop] at hlim_zero
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hlim_zero ε hε
      refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
      have hsum_pos := isGeneralDiscount_const_one.partialSum_pos 0 hn1
      have hhs_ne : discountPartialSum φ₁ 0 n ≠ 0 := hsum_pos.ne'
      let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ₁ (0 + j) * c (ω j)
      have hYn_meas : Measurable Yn :=
        Finset.measurable_sum (Finset.range n) fun j _ ↦
          (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
      have htele := integral_exp_weighted_reward_eq_ofMarkov c (fun _ ↦ γ) (fun _ ↦ lam)
        (fun _ ↦ w) (fun _ ↦ w.measurable_toFun) hbw 0 (fun _ ↦ u) (fun _ ↦ hu) n
        (fun j _ y ↦ by
          have hb := hpois y
          linarith [show γ * (c (y, u y) - lam) = (c (y, u y) - lam) * γ by ring])
        x
      have hZ_up :
          ∫ ω, Real.exp (γ * Yn ω)
              ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) ≤
            Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x + R) := by
        calc
          ∫ ω, Real.exp (γ * Yn ω)
              ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu)
            = (∫ ω, Real.exp (γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) - R)
                ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu)) *
                Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + R) := by
              rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              dsimp only; rw [← Real.exp_add]; congr 1; ring
          _ ≤ (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * (c (ω j) - lam)) + w (ω n).1)
                ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu)) *
                Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + R) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              refine integral_mono
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    (((hYn_meas.const_mul γ).sub measurable_const).sub
                      measurable_const)).aestronglyMeasurable
                  (Real.exp (|γ| * ((n : ℝ) * ‖c‖) + |γ * (discountPartialSum φ₁ 0 n * lam) + R|))
                  (ae_of_all _ fun ω ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                    have h1 : |γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) - R| ≤
                        |γ * Yn ω| + |γ * (discountPartialSum φ₁ 0 n * lam) + R| := by
                      have : γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) - R =
                          γ * Yn ω - (γ * (discountPartialSum φ₁ 0 n * lam) + R) := by ring
                      rw [this]; exact abs_sub _ _
                    have h2 : |γ * Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                      calc
                        |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ₁ (0 + j) * c (ω j)| :=
                            Finset.abs_sum_le_sum_abs _ _
                        _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                            rw [abs_mul, abs_of_nonneg zero_le_one]
                            exact (mul_le_mul le_rfl (c.norm_coe_le_norm _)
                              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                        _ = (n : ℝ) * ‖c‖ := by simp
                    linarith))
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                      ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
                        measurable_const).const_mul _).add
                      (w.measurable_toFun.comp
                        (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
                  (Real.exp ((∑ _j ∈ Finset.range n, |γ| * (‖c‖ + |lam|)) + R))
                  (ae_of_all _ fun ω ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                    refine (abs_add_le _ _).trans (add_le_add ?_ (hbw n (ω n).1))
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left
                      ((abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl))
                      (abs_nonneg _)))
                fun ω ↦ Real.exp_le_exp.mpr ?_
              have hsum_split : ∑ j ∈ Finset.range n, γ * (c (ω j) - lam) =
                  γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) := by
                dsimp only [Yn, φ₁]
                rw [discountPartialSum_const_one, Finset.mul_sum]
                simp only [mul_sub, Finset.sum_sub_distrib, one_mul, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul]
                ring
              have hwn : -R ≤ w (ω n).1 := neg_le_of_abs_le (hbw n (ω n).1)
              linarith
          _ = Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x + R) := by
              change (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * (c (ω j) - lam)) + w (ω n).1)
                ∂trajMeasure P x (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u) (fun _ ↦ hu))) *
                Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + R) = _
              rw [htele, ← Real.exp_add]; congr 1; ring
      have hZ_lo : Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x - R) ≤
          ∫ ω, Real.exp (γ * Yn ω)
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) := by
        calc
          Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x - R)
            = (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * (c (ω j) - lam)) + w (ω n).1)
                ∂trajMeasure P x (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u) (fun _ ↦ hu))) *
                Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) - R) := by
              rw [htele, ← Real.exp_add]; congr 1; ring
          _ ≤ (∫ ω, Real.exp (γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) + R)
                ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu)) *
                Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) - R) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              refine integral_mono
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                      ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
                        measurable_const).const_mul _).add
                      (w.measurable_toFun.comp
                        (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
                  (Real.exp ((∑ _j ∈ Finset.range n, |γ| * (‖c‖ + |lam|)) + R))
                  (ae_of_all _ fun ω ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                    refine (abs_add_le _ _).trans (add_le_add ?_ (hbw n (ω n).1))
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left
                      ((abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl))
                      (abs_nonneg _)))
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    (((hYn_meas.const_mul γ).sub measurable_const).add
                      measurable_const)).aestronglyMeasurable
                  (Real.exp (|γ| * ((n : ℝ) * ‖c‖) + |γ * (discountPartialSum φ₁ 0 n * lam) - R|))
                  (ae_of_all _ fun ω ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                    have h1 : |γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) + R| ≤
                        |γ * Yn ω| + |γ * (discountPartialSum φ₁ 0 n * lam) - R| := by
                      have : γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) + R =
                          γ * Yn ω - (γ * (discountPartialSum φ₁ 0 n * lam) - R) := by ring
                      rw [this]; exact abs_sub _ _
                    have h2 : |γ * Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                      calc
                        |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ₁ (0 + j) * c (ω j)| :=
                            Finset.abs_sum_le_sum_abs _ _
                        _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                            rw [abs_mul, abs_of_nonneg zero_le_one]
                            exact (mul_le_mul le_rfl (c.norm_coe_le_norm _)
                              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                        _ = (n : ℝ) * ‖c‖ := by simp
                    linarith))
                fun ω ↦ Real.exp_le_exp.mpr ?_
              have hsum_split : ∑ j ∈ Finset.range n, γ * (c (ω j) - lam) =
                  γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) := by
                dsimp only [Yn, φ₁]
                rw [discountPartialSum_const_one, Finset.mul_sum]
                simp only [mul_sub, Finset.sum_sub_distrib, one_mul, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul]
                ring
              have hwn : w (ω n).1 ≤ R := (le_abs_self _).trans (hbw n (ω n).1)
              linarith
          _ = ∫ ω, Real.exp (γ * Yn ω)
                ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) := by
              rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              dsimp only; rw [← Real.exp_add]; congr 1; ring
      have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω)
          ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) :=
        lt_of_lt_of_le (Real.exp_pos _) hZ_lo
      have hlog_lo := Real.log_le_log (Real.exp_pos _) hZ_lo
      rw [Real.log_exp] at hlog_lo
      have hlog_up := Real.log_le_log hZ_pos hZ_up
      rw [Real.log_exp] at hlog_up
      have hlog_diff : |Real.log (∫ ω, Real.exp (γ * Yn ω)
          ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu)) -
            γ * (discountPartialSum φ₁ 0 n * lam)| ≤ 2 * R := by
        have hwk : |w x| ≤ R := hbw 0 x
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp hwk).1, (abs_le.mp hwk).2]
      have hdiff_eq :
          (γ * discountPartialSum φ₁ 0 n)⁻¹ *
            Real.log (∫ ω, Real.exp (γ * Yn ω)
              ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu)) - lam =
          (γ * discountPartialSum φ₁ 0 n)⁻¹ *
            (Real.log (∫ ω, Real.exp (γ * Yn ω)
              ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu)) -
              γ * (discountPartialSum φ₁ 0 n * lam)) := by
        field_simp [hγ, hhs_ne]
      rw [Real.dist_eq, hdiff_eq, abs_mul, abs_inv, abs_mul, abs_of_pos hsum_pos]
      have ha_ne : |γ| ≠ 0 := abs_ne_zero.mpr hγ
      have halg : (|γ| * discountPartialSum φ₁ 0 n)⁻¹ * (2 * R) =
          (2 * R * |γ|⁻¹) * (discountPartialSum φ₁ 0 n)⁻¹ := by
        field_simp [ha_ne, hhs_ne]
      refine ((mul_le_mul_of_nonneg_left hlog_diff
        (inv_nonneg.mpr (mul_nonneg (abs_nonneg γ) hsum_pos.le))).trans_eq halg).trans_lt ?_
      have hN := hN₀ n ((le_max_left N₀ 1).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR0) (inv_nonneg.mpr (abs_nonneg γ)))
          (inv_nonneg.mpr hsum_pos.le))] at hN
      exact hN
    exact ⟨htend.liminf_eq, htend⟩

end MultiplicativePoisson

end Papers.arxiv_2306_14224
