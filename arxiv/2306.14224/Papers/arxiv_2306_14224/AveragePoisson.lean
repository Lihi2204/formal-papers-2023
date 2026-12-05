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

public import Papers.arxiv_2306_14224.AverageStationary
public import Papers.arxiv_2306_14224.TimeSpanBM

/-!
# Additive Poisson Equations for Markov and Stationary Controls (`Corollaries 2–4`)

Formalization of Corollaries `\ref{cor2}`–`\ref{cor4}` of Łukasz Stettner, *Long run stochastic
control problems with general discounting* (`arXiv:2306.14224`, Section 2).

## Main declarations

- `Papers.«arxiv-2306.14224».cor2`: existence of bounded Borel measurable solutions
  $(w^{V_m^k}, (\lambda^{V_m^k}(i)))$ to the time-dependent additive Poisson equation `\eqref{P1}`
  for a given Markov control $V_m^k$, with $J_{k,x}^g(V_m^k)$ given by the discounted `liminf`
  average of $\lambda^{V_m^k}(i)$ independent of $x$.
- `Papers.«arxiv-2306.14224».cor3`: existence of bounded Borel measurable solutions
  $(w^u, \lambda^u)$ to the stationary additive Poisson equation `\eqref{P3}` with sharp span
  bound $\|w^u\|_{sp} \le \|c\|_{sp} / (1 - \Delta)$ and $\lambda^u = J_x(u)$.
- `Papers.«arxiv-2306.14224».cor4`: equality $J_{k,x}^g(V_m) = \lambda^u$ for stationary Markov
  policies under `(A.1)`.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 2 lines
257–319, Equations `\eqref{P1}`–`\eqref{eqqn}`). In Corollary `\ref{cor3}` (`Ge.tex`, line 286),
the source states $\|w^u\|_{sp} \le 1 / (1 - \Delta)$ without assuming $\|c\|_{sp} \le 1$; `cor3`
proves the sharp bound `rawSpan w ≤ rawSpan c / (1 - Δ)` (with `cor3_unit_span` recovering
`1 / (1 - Δ)` when `rawSpan c ≤ 1`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

/-! ### 1. Contraction for the Time-Dependent Additive Poisson Operator (`Corollary 2`) -/

section PoissonOperator

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [Nonempty E]
  [MetricSpace U] [MeasurableSpace U]

/-- One-step unnormalized Poisson operator
$\Phi_{\mathrm{raw}} w(i, x) = \phi(i) c(x, u_i(x)) + \int_E w(i+1, y)\,\mathbb{P}^{u_i(x)}(x, dy)$
on `TimeSpanBM E` at slice `i : ℕ`. -/
def poissonDiscountSlice [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (w : TimeSpanBM E) (i : ℕ) : BoundedMeasurable E where
  toFun x := φ i * c (x, u i x) + ∫ y, w.toSeq (i + 1) y ∂P (x, u i x)
  measurable_toFun := by
    have hpair : Measurable (fun x : E ↦ (x, u i x)) := measurable_id.prodMk (hu i)
    have hc_meas : Measurable (fun x : E ↦ φ i * c (x, u i x)) :=
      (c.continuous.measurable.comp hpair).const_mul _
    have hint_meas : Measurable (fun x : E ↦ ∫ y, w.toSeq (i + 1) y ∂P (x, u i x)) :=
      ((w.toSeq (i + 1)).measurable_toFun.stronglyMeasurable.integral_kernel.measurable).comp
        hpair
    exact hc_meas.add hint_meas
  bdd_range := by
    refine ⟨‖c‖ + w.spanSupNorm, fun x ↦ ?_⟩
    have h1 : |φ i * c (x, u i x)| ≤ ‖c‖ := by
      rw [abs_mul, abs_of_nonneg (hφ.nonneg i)]
      calc
        φ i * |c (x, u i x)| ≤ 1 * ‖c‖ :=
          mul_le_mul (hφ.le_one i) (c.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
        _ = ‖c‖ := one_mul _
    have h2 : |∫ y, w.toSeq (i + 1) y ∂P (x, u i x)| ≤ w.spanSupNorm :=
      (abs_integral_le_integral_abs).trans
        ((integral_mono ((w.toSeq (i + 1)).integrable (P (x, u i x))).abs
          (integrable_const (w.toSeq (i + 1)).supNorm)
          (fun y ↦ (w.toSeq (i + 1)).abs_coe_le_supNorm y)).trans
          (by simpa using w.supNorm_toSeq_le_spanSupNorm (i + 1)))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma abs_poissonDiscountSlice_le [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (w : TimeSpanBM E) (i : ℕ) (x : E) :
    |poissonDiscountSlice P hφ c u hu w i x| ≤ ‖c‖ + w.spanSupNorm := by
  unfold poissonDiscountSlice
  have h1 : |φ i * c (x, u i x)| ≤ ‖c‖ := by
    rw [abs_mul, abs_of_nonneg (hφ.nonneg i)]
    calc
      φ i * |c (x, u i x)| ≤ 1 * ‖c‖ :=
        mul_le_mul (hφ.le_one i) (c.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
      _ = ‖c‖ := one_mul _
  have h2 : |∫ y, w.toSeq (i + 1) y ∂P (x, u i x)| ≤ w.spanSupNorm :=
    (abs_integral_le_integral_abs).trans
      ((integral_mono ((w.toSeq (i + 1)).integrable (P (x, u i x))).abs
        (integrable_const (w.toSeq (i + 1)).supNorm)
        (fun y ↦ (w.toSeq (i + 1)).abs_coe_le_supNorm y)).trans
        (by simpa using w.supNorm_toSeq_le_spanSupNorm (i + 1)))
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Pairwise oscillation bound for `poissonDiscountSlice` under `(A.1)`. -/
lemma poissonDiscountSlice_diff_sub_le [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (w₁ w₂ : TimeSpanBM E) (i : ℕ) (x x' : E) :
    (poissonDiscountSlice P hφ c u hu w₁ i x - poissonDiscountSlice P hφ c u hu w₂ i x) -
      (poissonDiscountSlice P hφ c u hu w₁ i x' - poissonDiscountSlice P hφ c u hu w₂ i x') ≤
      Δ * rawSpan (w₁.toSeq (i + 1) - w₂.toSeq (i + 1)) := by
  have h1 : poissonDiscountSlice P hφ c u hu w₁ i x - poissonDiscountSlice P hφ c u hu w₂ i x =
      ∫ y, (w₁.toSeq (i + 1) - w₂.toSeq (i + 1)) y ∂P (x, u i x) := by
    simp only [poissonDiscountSlice, BoundedMeasurable.sub_apply]
    rw [integral_sub ((w₁.toSeq (i + 1)).integrable _) ((w₂.toSeq (i + 1)).integrable _)]
    ring
  have h2 :
      poissonDiscountSlice P hφ c u hu w₁ i x' - poissonDiscountSlice P hφ c u hu w₂ i x' =
        ∫ y, (w₁.toSeq (i + 1) - w₂.toSeq (i + 1)) y ∂P (x', u i x') := by
    simp only [poissonDiscountSlice, BoundedMeasurable.sub_apply]
    rw [integral_sub ((w₁.toSeq (i + 1)).integrable _) ((w₂.toSeq (i + 1)).integrable _)]
    ring
  rw [h1, h2]
  exact integral_sub_integral_le_dobrushin_mul_rawSpan
    (fun {B} hB ↦ hA1.measure_sub_le x x' (u i x) (u i x') hB)
    (w₁.toSeq (i + 1) - w₂.toSeq (i + 1)).measurable_toFun
    (w₁.toSeq (i + 1) - w₂.toSeq (i + 1)).bddAbove_range
    (w₁.toSeq (i + 1) - w₂.toSeq (i + 1)).bddBelow_range

/-- Quotient Poisson operator $\Phi : B_{sp} \to B_{sp}$ for Markov policy `u`. -/
def poissonDiscountOp [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (w : TimeSpanBM E) : TimeSpanBM E :=
  TimeSpanBM.ofSeq (poissonDiscountSlice P hφ c u hu w) <| by
    refine ⟨2 * (‖c‖ + w.spanSupNorm), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact rawSpan_le_two_mul_of_abs_le (abs_poissonDiscountSlice_le P hφ c u hu w i)

lemma poissonDiscountOp_toSeq_apply [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i))
    (w : TimeSpanBM E) (i : ℕ) (x : E) :
    (poissonDiscountOp P hφ c u hu w).toSeq i x =
      poissonDiscountSlice P hφ c u hu w i x -
        poissonDiscountSlice P hφ c u hu w i (Classical.arbitrary E) := by
  simp [poissonDiscountOp, TimeSpanBM.ofSeq_toSeq]

/-- Under `(A.1)`, `poissonDiscountOp` is a strict contraction on `TimeSpanBM E` with Lipschitz
constant $\Delta < 1$. -/
lemma contractingWith_poissonDiscountOp [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i)) :
    ContractingWith ⟨Δ, hA1.nonneg⟩ (poissonDiscountOp P hφ c u hu) := by
  refine ⟨NNReal.coe_lt_coe.mp hA1.lt_one, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  change (poissonDiscountOp P hφ c u hu w₁ - poissonDiscountOp P hφ c u hu w₂).spanSupNorm ≤
    Δ * (w₁ - w₂).spanSupNorm
  refine TimeSpanBM.spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦ ?_
  refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
  simp only [TimeSpanBM.sub_toSeq, BoundedMeasurable.sub_apply, poissonDiscountOp_toSeq_apply]
  have hsub :
      (poissonDiscountSlice P hφ c u hu w₁ i x -
        poissonDiscountSlice P hφ c u hu w₁ i (Classical.arbitrary E) -
        (poissonDiscountSlice P hφ c u hu w₂ i x -
          poissonDiscountSlice P hφ c u hu w₂ i (Classical.arbitrary E))) -
      (poissonDiscountSlice P hφ c u hu w₁ i x' -
        poissonDiscountSlice P hφ c u hu w₁ i (Classical.arbitrary E) -
        (poissonDiscountSlice P hφ c u hu w₂ i x' -
          poissonDiscountSlice P hφ c u hu w₂ i (Classical.arbitrary E))) =
      (poissonDiscountSlice P hφ c u hu w₁ i x - poissonDiscountSlice P hφ c u hu w₂ i x) -
      (poissonDiscountSlice P hφ c u hu w₁ i x' - poissonDiscountSlice P hφ c u hu w₂ i x') := by
    ring
  rw [hsub]
  exact (poissonDiscountSlice_diff_sub_le hA1 hφ c u hu w₁ w₂ i x x').trans
    (mul_le_mul_of_nonneg_left ((w₁ - w₂).rawSpan_le_spanSupNorm (i + 1)) hA1.nonneg)

end PoissonOperator

/-! ### 2. Corollaries 2–4: Additive Poisson Equations for Markov & Stationary Controls -/

section PoissonCorollaries

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableSingletonClass E] [Nonempty E] [MetricSpace U] [CompactSpace U]
  [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (E × U)]

/-- **Corollary 2** (`Ge.tex`, `\label{cor2}`): Under `(A.1)`, for any Markov control
$V_m^k = (u_k(X_0), u_{k+1}(X_1), \dots)$, there exist bounded Borel measurable functions
$w(i, \cdot) \in B(E)$ and a real sequence $(\lambda(i))_{i \in \mathbb{N}}$ solving the
time-dependent additive Poisson equation `\eqref{P1}` at all $i \in \mathbb{N}$, such that
$$J_{k,x}^g(V_m^k) = \liminf_{n \to \infty}
  \frac{\sum_{i=k}^{n+k-1} \lambda(i)\phi(i)}{\sum_{i=k}^{n+k-1} \phi(i)}$$
independent of $x \in E$. -/
theorem cor2 {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (u : ℕ → E → U) (hu : ∀ i, Measurable (u i)) :
    ∃ (w : ℕ → BoundedMeasurable E) (lam : ℕ → ℝ),
      (∃ Cw : ℝ, ∀ i x, |w i x| ≤ Cw) ∧
      (∀ i x, w i x = φ i * (c (x, u i x) - lam i) + ∫ y, w (i + 1) y ∂P (x, u i x)) ∧
      (∀ (k : ℕ) (x : E),
        avgDiscountedReward P φ c k x (AdmissibleStrategy.ofMarkov k u hu) =
          liminf (fun n : ℕ ↦ (discountPartialSum φ k n)⁻¹ *
            ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)) atTop) := by
  have hcontr := contractingWith_poissonDiscountOp hA1 hφ c u hu
  let w_star : TimeSpanBM E := hcontr.fixedPoint (poissonDiscountOp P hφ c u hu)
  have hfix : poissonDiscountOp P hφ c u hu w_star = w_star := hcontr.fixedPoint_isFixedPt
  let lam : ℕ → ℝ := fun i ↦
    (poissonDiscountSlice P hφ c u hu w_star i (Classical.arbitrary E)) / φ i
  have hlam_mul : ∀ i : ℕ,
      lam i * φ i = poissonDiscountSlice P hφ c u hu w_star i (Classical.arbitrary E) := fun i ↦
    div_mul_cancel₀ _ (ne_of_gt (hφ.pos i))
  have hpois : ∀ (i : ℕ) (x : E), w_star.toSeq i x =
      φ i * (c (x, u i x) - lam i) + ∫ y, w_star.toSeq (i + 1) y ∂P (x, u i x) := by
    intro i x
    have hfix_ix : (poissonDiscountOp P hφ c u hu w_star).toSeq i x = w_star.toSeq i x :=
      congrArg (fun z : TimeSpanBM E ↦ z.toSeq i x) hfix
    rw [← hfix_ix, poissonDiscountOp_toSeq_apply, ← hlam_mul]
    unfold poissonDiscountSlice
    dsimp only
    ring
  let Cw : ℝ := w_star.spanSupNorm
  have hCw0 : 0 ≤ Cw := w_star.spanSupNorm_nonneg
  have hbw : ∀ (j : ℕ) (y : E), |w_star.toSeq j y| ≤ Cw := fun j y ↦
    ((w_star.toSeq j).abs_coe_le_supNorm y).trans (w_star.supNorm_toSeq_le_spanSupNorm j)
  refine ⟨fun i ↦ w_star.toSeq i, lam, ⟨Cw, hbw⟩, hpois, fun k x ↦ ?_⟩
  let V := AdmissibleStrategy.ofMarkov k u hu
  have hint_w_bd : ∀ m : ℕ, |∫ ω, w_star.toSeq (k + m) (ω m).1 ∂trajMeasure P x V| ≤ Cw := by
    intro m
    have hm : Measurable (fun ω : ℕ → E × U ↦ w_star.toSeq (k + m) (ω m).1) :=
      (w_star.toSeq (k + m)).measurable_toFun.comp (measurable_pi_apply m).fst
    have hint_m : Integrable (fun ω : ℕ → E × U ↦ w_star.toSeq (k + m) (ω m).1)
        (trajMeasure P x V) :=
      Integrable.of_bound hm.aestronglyMeasurable Cw (ae_of_all _ fun ω ↦ hbw (k + m) (ω m).1)
    exact (abs_integral_le_integral_abs).trans
      ((integral_mono hint_m.abs (integrable_const Cw) (fun ω ↦ hbw (k + m) (ω m).1)).trans
        (by simp))
  let B : ℝ := ‖c‖ + 2 * Cw * (φ k)⁻¹
  have hB_rew : ∀ n : ℕ,
      |(discountPartialSum φ k n)⁻¹ *
        ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V| ≤ B := fun n ↦ by
    refine (abs_normalized_avgDiscountedReward_le hφ c k x V n).trans ?_
    have : 0 ≤ 2 * Cw * (φ k)⁻¹ :=
      mul_nonneg (mul_nonneg zero_le_two hCw0) (inv_nonneg.mpr (hφ.pos k).le)
    linarith
  have hB_lam : ∀ n : ℕ,
      |(discountPartialSum φ k n)⁻¹ * ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)| ≤ B := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [discountPartialSum_zero, inv_zero, zero_mul, abs_zero]
      have : 0 ≤ ‖c‖ := norm_nonneg c
      have : 0 ≤ 2 * Cw * (φ k)⁻¹ :=
        mul_nonneg (mul_nonneg zero_le_two hCw0) (inv_nonneg.mpr (hφ.pos k).le)
      linarith
    have hpos := hφ.partialSum_pos k hn
    have hsum_ge : φ k ≤ discountPartialSum φ k n := by
      have h1 : discountPartialSum φ k 1 ≤ discountPartialSum φ k n := hφ.partialSum_mono k hn
      rwa [discountPartialSum_one] at h1
    have htele := integral_sum_weighted_reward_eq_ofMarkov (P := P) c (fun j ↦ φ (k + j))
      (fun j ↦ lam (k + j)) (fun j ↦ w_star.toSeq (k + j))
      (fun j ↦ (w_star.toSeq (k + j)).measurable_toFun)
      (fun j y ↦ hbw (k + j) y) k n u hu
      (fun j _ y ↦ by simpa [Nat.add_assoc] using (hpois (k + j) y).symm) x
    have hc_bd := abs_normalized_avgDiscountedReward_le (P := P) hφ c k x V n
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)] at hc_bd ⊢
    have hdiff_bd : |∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)| ≤
        |∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V| + 2 * Cw := by
      have h_eq : ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j) =
          (∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V) -
          (w_star.toSeq (k + 0)) x +
          ∫ ω, (w_star.toSeq (k + n)) (ω n).1 ∂trajMeasure P x V := by linarith
      rw [h_eq]
      calc
        |(∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V) -
          (w_star.toSeq (k + 0)) x +
          ∫ ω, (w_star.toSeq (k + n)) (ω n).1 ∂trajMeasure P x V|
          ≤ |(∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V) -
            (w_star.toSeq (k + 0)) x| +
            |∫ ω, (w_star.toSeq (k + n)) (ω n).1 ∂trajMeasure P x V| := abs_add_le _ _
        _ ≤ |∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V| +
            |(w_star.toSeq (k + 0)) x| +
            |∫ ω, (w_star.toSeq (k + n)) (ω n).1 ∂trajMeasure P x V| :=
            add_le_add_left (abs_sub _ _) _
        _ ≤ |∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V| + 2 * Cw := by
            linarith [hbw (k + 0) x, hint_w_bd n]
    have hinv_le : (discountPartialSum φ k n)⁻¹ ≤ (φ k)⁻¹ :=
      inv_anti₀ (hφ.pos k) hsum_ge
    calc
      (discountPartialSum φ k n)⁻¹ * |∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)|
        ≤ (discountPartialSum φ k n)⁻¹ *
            (|∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V| + 2 * Cw) :=
          mul_le_mul_of_nonneg_left hdiff_bd (inv_nonneg.mpr hpos.le)
      _ = (discountPartialSum φ k n)⁻¹ *
            |∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V| +
          (2 * Cw) * (discountPartialSum φ k n)⁻¹ := by ring
      _ ≤ ‖c‖ + 2 * Cw * (φ k)⁻¹ := by
          nlinarith [mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ 2 * Cw by linarith)]
  refine liminf_eq_liminf_of_eventually_abs_sub_le hB_rew hB_lam
    (tendsto_const_mul_inv_of_tendsto_atTop (hφ.tendsto_partialSum_atTop k) (2 * Cw)) ?_
  refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hpos := hφ.partialSum_pos k hn
  have htele := integral_sum_weighted_reward_eq_ofMarkov (P := P) c (fun j ↦ φ (k + j))
    (fun j ↦ lam (k + j)) (fun j ↦ w_star.toSeq (k + j))
    (fun j ↦ (w_star.toSeq (k + j)).measurable_toFun)
    (fun j y ↦ hbw (k + j) y) k n u hu
    (fun j _ y ↦ by simpa [Nat.add_assoc] using (hpois (k + j) y).symm) x
  have hdiff_eq :
      (discountPartialSum φ k n)⁻¹ *
        ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V -
      (discountPartialSum φ k n)⁻¹ * ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j) =
      (discountPartialSum φ k n)⁻¹ *
        (w_star.toSeq (k + 0) x -
          ∫ ω, w_star.toSeq (k + n) (ω n).1 ∂trajMeasure P x V) := by
    rw [htele]; ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hpos.le)
  calc
    |w_star.toSeq (k + 0) x - ∫ ω, w_star.toSeq (k + n) (ω n).1 ∂trajMeasure P x V|
      ≤ |w_star.toSeq (k + 0) x| + |∫ ω, w_star.toSeq (k + n) (ω n).1 ∂trajMeasure P x V| :=
        abs_sub _ _
    _ ≤ 2 * Cw := by linarith [hbw (k + 0) x, hint_w_bd n]

/-- **Corollary 3** (`Ge.tex`, `\label{cor3}`): Under `(A.1)`, for any stationary Markov control
$u : E \to U$, there exist $w^u \in B(E)$ and $\lambda^u \in \mathbb{R}$ solving the stationary
Poisson equation `\eqref{P3}` with sharp span bound $\|w^u\|_{sp} \le \|c\|_{sp} / (1 - \Delta)$
and $\lambda^u = J_x(u) = \lim_{n \to \infty} \frac{1}{n}
\mathbb{E}_x^u[\sum_{i=0}^{n-1} c(X_i, u(X_i))]$ for all $x \in E$. -/
theorem cor3 {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (c : (E × U) →ᵇ ℝ)
    (u : E → U) (hu : Measurable u) :
    ∃ (w : BoundedMeasurable E) (lam : ℝ),
      rawSpan w ≤ rawSpan c / (1 - Δ) ∧
      (∀ x, w x = c (x, u x) - lam + ∫ y, w y ∂P (x, u x)) ∧
      (∀ x,
        avgReward P c x (AdmissibleStrategy.ofStationary u hu) = lam ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
          ∫ ω, ∑ i ∈ Finset.range n, c (ω i)
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu)) atTop (𝓝 lam)) := by
  let φ₁ : ℕ → ℝ := fun _ ↦ 1
  have hcontr := contractingWith_poissonDiscountOp hA1 isGeneralDiscount_const_one c
    (fun _ ↦ u) (fun _ ↦ hu)
  let w_star : TimeSpanBM E :=
    hcontr.fixedPoint (poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu))
  have hfix :
      poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu) w_star =
        w_star := hcontr.fixedPoint_isFixedPt
  have hiter_const : ∀ (n i : ℕ),
      ((poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu))^[n] 0).toSeq
        i =
      ((poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu))^[n] 0).toSeq
        0 := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      simp only [Function.iterate_succ_apply']
      ext x
      simp only [poissonDiscountOp_toSeq_apply, poissonDiscountSlice, one_mul, ih (i + 1), ih 1]
  have htends := hcontr.tendsto_iterate_fixedPoint (0 : TimeSpanBM E)
  have hw_const : ∀ i : ℕ, w_star.toSeq i = w_star.toSeq 0 := by
    intro i
    ext x
    have hlim_i : Tendsto (fun n ↦
        ((poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu))^[n] 0).toSeq
          i x) atTop (𝓝 (w_star.toSeq i x)) := by
      rw [Metric.tendsto_nhds] at htends ⊢
      intro ε hε
      filter_upwards [htends ε hε] with n hn
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hn
      exact (((poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu))^[n] 0 -
        w_star).toSeq i).abs_coe_le_supNorm x |>.trans_lt
        ((((poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu))^[n] 0 -
          w_star).supNorm_toSeq_le_spanSupNorm i).trans_lt hn)
    have hlim_0 : Tendsto (fun n ↦
        ((poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu))^[n] 0).toSeq
          0 x) atTop (𝓝 (w_star.toSeq 0 x)) := by
      rw [Metric.tendsto_nhds] at htends ⊢
      intro ε hε
      filter_upwards [htends ε hε] with n hn
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hn
      exact (((poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu))^[n] 0 -
        w_star).toSeq 0).abs_coe_le_supNorm x |>.trans_lt
        ((((poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu))^[n] 0 -
          w_star).supNorm_toSeq_le_spanSupNorm 0).trans_lt hn)
    have heq_seq :
        (fun n ↦ ((poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u)
          (fun _ ↦ hu))^[n] 0).toSeq i x) =
        fun n ↦ ((poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u)
          (fun _ ↦ hu))^[n] 0).toSeq 0 x := by
      ext n; rw [hiter_const n i]
    rw [heq_seq] at hlim_i
    exact tendsto_nhds_unique hlim_i hlim_0
  let w : BoundedMeasurable E := w_star.toSeq 0
  let lam : ℝ :=
    poissonDiscountSlice P isGeneralDiscount_const_one c (fun _ ↦ u) (fun _ ↦ hu) w_star 0
      (Classical.arbitrary E)
  have hpois : ∀ x : E, w x = c (x, u x) - lam + ∫ y, w y ∂P (x, u x) := by
    intro x
    have hfix_0x :
        (poissonDiscountOp P isGeneralDiscount_const_one c (fun _ ↦ u)
          (fun _ ↦ hu) w_star).toSeq 0 x = w x :=
      congrArg (fun z : TimeSpanBM E ↦ z.toSeq 0 x) hfix
    rw [← hfix_0x, poissonDiscountOp_toSeq_apply]
    simp only [poissonDiscountSlice, one_mul, hw_const 1, w, lam]
    ring
  have hspan_w : rawSpan w ≤ rawSpan c / (1 - Δ) := by
    have h1m : 0 < 1 - Δ := sub_pos.mpr hA1.lt_one
    rw [le_div_iff₀ h1m]
    have hsub_le : rawSpan w ≤ rawSpan c + Δ * rawSpan w := by
      refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
      have hx := hpois x
      have hx' := hpois x'
      have hc_diff : c (x, u x) - c (x', u x') ≤ rawSpan c :=
        sub_le_rawSpan c.isBounded_range.bddAbove c.isBounded_range.bddBelow _ _
      have hint_diff := integral_sub_integral_le_dobrushin_mul_rawSpan
        (fun {B} hB ↦ hA1.measure_sub_le x x' (u x) (u x') hB)
        w.measurable_toFun w.bddAbove_range w.bddBelow_range
      linarith
    linarith
  refine ⟨w, lam, hspan_w, hpois, fun x ↦ ?_⟩
  let V := AdmissibleStrategy.ofStationary u hu
  let Cw : ℝ := w.supNorm
  have hbw : ∀ (j : ℕ) (y : E), |w y| ≤ Cw := fun _ y ↦ w.abs_coe_le_supNorm y
  have hint_w_bd : ∀ m : ℕ, |∫ ω, w (ω m).1 ∂trajMeasure P x V| ≤ Cw := by
    intro m
    have hm : Measurable (fun ω : ℕ → E × U ↦ w (ω m).1) :=
      w.measurable_toFun.comp (measurable_pi_apply m).fst
    have hint_m : Integrable (fun ω : ℕ → E × U ↦ w (ω m).1) (trajMeasure P x V) :=
      Integrable.of_bound hm.aestronglyMeasurable Cw
        (ae_of_all _ fun ω ↦ w.abs_coe_le_supNorm (ω m).1)
    exact (abs_integral_le_integral_abs).trans
      ((integral_mono hint_m.abs (integrable_const Cw)
        (fun ω ↦ w.abs_coe_le_supNorm (ω m).1)).trans (by simp))
  have htends_lam : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∫ ω, ∑ i ∈ Finset.range n, c (ω i) ∂trajMeasure P x V) atTop (𝓝 lam) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      tendsto_const_mul_inv_of_tendsto_atTop tendsto_natCast_atTop_atTop (2 * Cw)
      |>.eventually (Metric.ball_mem_nhds 0 hε)
      |> eventually_atTop.mp
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn1)
    have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnpos.le
    have _hne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have htele := integral_sum_weighted_reward_eq_ofMarkov (P := P) c (fun _ ↦ 1) (fun _ ↦ lam)
      (fun _ ↦ w) (fun _ ↦ w.measurable_toFun) hbw 0 n (fun _ ↦ u) (fun _ ↦ hu)
      (fun _ _ y ↦ by simpa using (hpois y).symm) x
    simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele
    have hdiff_eq :
        (n : ℝ)⁻¹ * ∫ ω, ∑ i ∈ Finset.range n, c (ω i) ∂trajMeasure P x V - lam =
          (n : ℝ)⁻¹ * (w x - ∫ ω, w (ω n).1 ∂trajMeasure P x V) := by
      change (n : ℝ)⁻¹ * ∫ ω, ∑ i ∈ Finset.range n, c (ω i)
          ∂trajMeasure P x (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u) (fun _ ↦ hu)) - lam =
        (n : ℝ)⁻¹ * (w x - ∫ ω, w (ω n).1
          ∂trajMeasure P x (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u) (fun _ ↦ hu)))
      rw [htele]
      field_simp
      ring
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_nonneg hinv_nn, mul_comm]
    have hball := hN n hnN
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two w.supNorm_nonneg) hinv_nn)] at hball
    calc
      |w x - ∫ ω, w (ω n).1 ∂trajMeasure P x V| * (n : ℝ)⁻¹
        ≤ (|w x| + |∫ ω, w (ω n).1 ∂trajMeasure P x V|) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) hinv_nn
      _ ≤ (2 * Cw) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith [hbw 0 x, hint_w_bd n]) hinv_nn
      _ < ε := hball
  have havg_eq : avgReward P c x V = lam := by
    rw [avgReward_def, avgDiscountedReward_def]
    have heq_fn : (fun n : ℕ ↦ (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
        ∫ ω, ∑ j ∈ Finset.range n, (1 : ℝ) * c (ω j) ∂trajMeasure P x V) =
        fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, ∑ i ∈ Finset.range n, c (ω i) ∂trajMeasure P x V := by
      ext n
      simp [discountPartialSum_const_one]
    rw [heq_fn]
    exact htends_lam.liminf_eq
  exact ⟨havg_eq, htends_lam⟩

/-- Specialization of `cor3` when $\|c\|_{sp} \le 1$, matching the literal bound
$\|w^u\|_{sp} \le \frac{1}{1 - \Delta}$ stated in `Ge.tex` line 286. -/
lemma cor3_unit_span {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) {c : (E × U) →ᵇ ℝ} (hc : rawSpan c ≤ 1)
    (u : E → U) (hu : Measurable u) :
    ∃ (w : BoundedMeasurable E) (lam : ℝ),
      rawSpan w ≤ 1 / (1 - Δ) ∧
      (∀ x, w x = c (x, u x) - lam + ∫ y, w y ∂P (x, u x)) ∧
      (∀ x, avgReward P c x (AdmissibleStrategy.ofStationary u hu) = lam) := by
  obtain ⟨w, lam, hspan, hpois, hval⟩ := cor3 hA1 c u hu
  exact ⟨w, lam, hspan.trans (div_le_div_of_nonneg_right hc (sub_pos.mpr hA1.lt_one).le),
    hpois, fun x ↦ (hval x).1⟩

/-- **Corollary 4** (`Ge.tex`, `\label{cor4}`): Under `(A.1)`, for any stationary Markov control
$V_m = (u(X_0), u(X_1), \dots)$ and any general discount factor $\phi$,
$$J_{k,x}^g(V_m) = \lambda^u = J_x(V_m)$$
for all $k \in \mathbb{N}$ and $x \in E$. -/
theorem cor4 {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    (u : E → U) (hu : Measurable u) (k : ℕ) (x : E) :
    avgDiscountedReward P φ c k x (AdmissibleStrategy.ofStationary u hu) =
      avgReward P c x (AdmissibleStrategy.ofStationary u hu) := by
  obtain ⟨w, lam, _, hpois, hval⟩ := cor3 hA1 c u hu
  rw [(hval x).1]
  let m : ℝ := ⨅ y : E, w y
  let w_pos : BoundedMeasurable E := w - BoundedMeasurable.const E m
  have hw_pos_nonneg : ∀ y : E, 0 ≤ w_pos y := fun y ↦ by
    simp only [w_pos, BoundedMeasurable.sub_apply, BoundedMeasurable.const_apply]
    exact sub_nonneg.mpr (ciInf_le w.bddBelow_range y)
  have hpois_pos : ∀ y : E, c (y, u y) - lam + ∫ z, w_pos z ∂P (y, u y) = w_pos y := by
    intro y
    have hint : ∫ z, w_pos z ∂P (y, u y) = (∫ z, w z ∂P (y, u y)) - m := by
      have h1 := integral_sub (f := fun z ↦ w z) (g := fun _ ↦ m)
        (w.integrable (P (y, u y))) (integrable_const m)
      rw [integral_const] at h1
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at h1
      exact h1
    rw [hint]
    simp only [w_pos, BoundedMeasurable.sub_apply, BoundedMeasurable.const_apply]
    linarith [hpois y]
  let V := AdmissibleStrategy.ofStationary u hu
  let μ := trajMeasure P x V
  let Cw : ℝ := w_pos.supNorm
  have hCw0 : 0 ≤ Cw := w_pos.supNorm_nonneg
  have habel_succ : ∀ (g : ℕ → ℝ) (r : ℕ),
      ∑ j ∈ Finset.range (r + 1), φ (k + j) * (g j - g (j + 1)) =
        φ k * g 0 - (∑ j ∈ Finset.range r, (φ (k + j) - φ (k + j + 1)) * g (j + 1)) -
          φ (k + r) * g (r + 1) := by
    intro g r
    induction r with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.add_zero,
        Finset.range_zero, Finset.sum_empty]
      ring
    | succ s ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hidx : k + (s + 1) = k + s + 1 := by omega
      rw [hidx]
      ring
  have hsum_phi : ∀ n : ℕ, ∑ j ∈ Finset.range n, φ (k + j) = discountPartialSum φ k n := by
    intro n
    induction n with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, ih, discountPartialSum_succ, Nat.add_comm k s]
  have hab_bounds : ∀ n : ℕ,
      discountPartialSum φ k n * lam - φ k * Cw ≤
        ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂μ ∧
      ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂μ ≤
        discountPartialSum φ k n * lam + φ k * w_pos x := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [discountPartialSum_zero, zero_mul, Finset.range_zero, Finset.sum_empty,
        integral_zero, zero_add]
      exact ⟨by linarith [mul_nonneg (hφ.nonneg k) hCw0],
        mul_nonneg (hφ.nonneg k) (hw_pos_nonneg x)⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hint_c : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ φ (k + j) * c (ω j)) μ := fun j ↦
      Integrable.of_bound ((c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
        |>.aestronglyMeasurable) (φ (k + j) * ‖c‖) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg _)]
          exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _))
    have hint_w : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ w_pos (ω j).1) μ := fun j ↦
      Integrable.of_bound ((w_pos.measurable_toFun.comp
        (measurable_fst.comp (measurable_pi_apply j))).aestronglyMeasurable) Cw
        (ae_of_all _ fun ω ↦ w_pos.abs_coe_le_supNorm (ω j).1)
    have hstep : ∀ j : ℕ,
        ∫ ω, φ (k + j) * c (ω j) ∂μ =
          φ (k + j) * lam +
            φ (k + j) * ((∫ ω, w_pos (ω j).1 ∂μ) - (∫ ω, w_pos (ω (j + 1)).1 ∂μ)) := by
      intro j
      have htower := integral_trajMeasure_mul_state P x V j
        (G := fun _ ↦ (1 : ℝ)) measurable_const (CG := 1) (fun _ ↦ by norm_num)
        w_pos.measurable_toFun (fun y ↦ w_pos.abs_coe_le_supNorm y)
      simp only [one_mul] at htower
      have hint_intw : Integrable (fun ω : ℕ → E × U ↦ ∫ y, w_pos y ∂P (ω j)) μ :=
        Integrable.of_bound ((w_pos.measurable_toFun.stronglyMeasurable.integral_kernel.measurable
          |>.comp (measurable_pi_apply j)).aestronglyMeasurable) Cw (ae_of_all _ fun ω ↦
            (abs_integral_le_integral_abs).trans
              ((integral_mono (w_pos.integrable (P (ω j))).abs
                (integrable_const Cw) (fun y ↦ w_pos.abs_coe_le_supNorm y)).trans (by simp)))
      have hae_act := trajMeasure_ae_ofMarkov P x 0 (fun _ ↦ u) (fun _ ↦ hu) j
      have hae_eq : ∀ᵐ ω ∂μ,
          φ (k + j) * c (ω j) =
            φ (k + j) * lam + φ (k + j) * (w_pos (ω j).1 - ∫ y, w_pos y ∂P (ω j)) := by
        filter_upwards [hae_act] with ω hact
        have hq : ω j = ((ω j).1, u (ω j).1) := Prod.ext rfl hact
        rw [hq]
        have h1 : c ((ω j).1, u (ω j).1) =
            lam + (w_pos (ω j).1 - ∫ y, w_pos y ∂P ((ω j).1, u (ω j).1)) := by
          linarith [hpois_pos (ω j).1]
        rw [h1]; ring
      have hint_eq := integral_congr_ae hae_eq
      have hint_rhs :
          ∫ ω : ℕ → E × U,
              (φ (k + j) * lam + φ (k + j) * (w_pos (ω j).1 - ∫ y, w_pos y ∂P (ω j))) ∂μ =
            φ (k + j) * lam +
              φ (k + j) * ((∫ ω, w_pos (ω j).1 ∂μ) - (∫ ω, w_pos (ω (j + 1)).1 ∂μ)) := by
        rw [integral_add (f := fun _ : ℕ → E × U ↦ φ (k + j) * lam)
            (g := fun ω : ℕ → E × U ↦ φ (k + j) * (w_pos (ω j).1 - ∫ y, w_pos y ∂P (ω j)))
            (integrable_const _) (((hint_w j).sub hint_intw).const_mul _),
          integral_const, integral_const_mul, integral_sub (hint_w j) hint_intw, ← htower]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, μ]
      exact hint_eq.trans hint_rhs
    rw [integral_finset_sum_real _ (fun j _ ↦ hint_c j)]
    have hsum_eq : ∑ j ∈ Finset.range (r + 1), ∫ ω, φ (k + j) * c (ω j) ∂μ =
        (∑ j ∈ Finset.range (r + 1), φ (k + j)) * lam +
          ∑ j ∈ Finset.range (r + 1),
            φ (k + j) * ((∫ ω, w_pos (ω j).1 ∂μ) - (∫ ω, w_pos (ω (j + 1)).1 ∂μ)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hstep j
    rw [hsum_phi (r + 1), habel_succ (fun j ↦ ∫ ω, w_pos (ω j).1 ∂μ) r] at hsum_eq
    have h0 : ∫ ω, w_pos (ω 0).1 ∂μ = w_pos x :=
      integral_trajMeasure_state_zero P x V w_pos.measurable_toFun
    have hw_int_le : ∀ s : ℕ, ∫ ω, w_pos (ω s).1 ∂μ ≤ Cw := fun s ↦
      (integral_mono (hint_w s) (integrable_const Cw)
        (fun ω ↦ (le_abs_self (w_pos (ω s).1)).trans (w_pos.abs_coe_le_supNorm (ω s).1))).trans
        (by simp)
    have hrem1_nn : 0 ≤ ∑ j ∈ Finset.range r,
        (φ (k + j) - φ (k + j + 1)) * ∫ ω, w_pos (ω (j + 1)).1 ∂μ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (sub_nonneg.mpr (hφ.antitone (Nat.le_succ (k + j))))
        (integral_nonneg fun ω ↦ hw_pos_nonneg (ω (j + 1)).1)
    have hrem1_le : ∑ j ∈ Finset.range r,
        (φ (k + j) - φ (k + j + 1)) * ∫ ω, w_pos (ω (j + 1)).1 ∂μ ≤
        Cw * (φ k - φ (k + r)) := by
      have hshift : ∀ j : ℕ, φ (k + j + 1) = φ (k + (j + 1)) := fun j ↦ by rw [Nat.add_assoc]
      calc
        ∑ j ∈ Finset.range r,
            (φ (k + j) - φ (k + j + 1)) * ∫ ω, w_pos (ω (j + 1)).1 ∂μ
          ≤ ∑ j ∈ Finset.range r, (φ (k + j) - φ (k + j + 1)) * Cw := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw_int_le (j + 1))
              (sub_nonneg.mpr (hφ.antitone (Nat.le_succ (k + j))))
        _ = (∑ j ∈ Finset.range r, (φ (k + j) - φ (k + (j + 1)))) * Cw := by
            simp_rw [hshift]; exact (Finset.sum_mul _ _ _).symm
        _ = (φ (k + 0) - φ (k + r)) * Cw := by
            rw [Finset.sum_range_sub' (fun j ↦ φ (k + j)) r]
        _ = Cw * (φ k - φ (k + r)) := by rw [Nat.add_zero]; ring
    have hrem2_nn : 0 ≤ φ (k + r) * ∫ ω, w_pos (ω (r + 1)).1 ∂μ :=
      mul_nonneg (hφ.nonneg _) (integral_nonneg fun ω ↦ hw_pos_nonneg (ω (r + 1)).1)
    have hrem2_le : φ (k + r) * ∫ ω, w_pos (ω (r + 1)).1 ∂μ ≤ Cw * φ (k + r) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hw_int_le (r + 1)) (hφ.nonneg _)
    have hwx_nn : 0 ≤ φ k * w_pos x := mul_nonneg (hφ.nonneg k) (hw_pos_nonneg x)
    rw [h0] at hsum_eq
    exact ⟨by linarith, by linarith⟩
  have hconst_lim : liminf (fun _ : ℕ ↦ lam) atTop = lam := tendsto_const_nhds.liminf_eq
  rw [← hconst_lim]
  let B : ℝ := ‖c‖ + |lam| + φ k * Cw
  refine liminf_eq_liminf_of_eventually_abs_sub_le (B := B)
    (fun n ↦ (abs_normalized_avgDiscountedReward_le hφ c k x V n).trans (by
      have : 0 ≤ |lam| := abs_nonneg lam
      have : 0 ≤ φ k * Cw := mul_nonneg (hφ.nonneg k) hCw0
      linarith))
    (fun _ ↦ by
      have : 0 ≤ ‖c‖ := norm_nonneg c
      have : 0 ≤ φ k * Cw := mul_nonneg (hφ.nonneg k) hCw0
      linarith [le_abs_self lam])
    (tendsto_const_mul_inv_of_tendsto_atTop (hφ.tendsto_partialSum_atTop k) (φ k * Cw)) ?_
  refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hpos := hφ.partialSum_pos k hn
  have hne : discountPartialSum φ k n ≠ 0 := ne_of_gt hpos
  obtain ⟨hlow, hhigh⟩ := hab_bounds n
  have hwx_le : φ k * w_pos x ≤ φ k * Cw :=
    mul_le_mul_of_nonneg_left ((le_abs_self (w_pos x)).trans (w_pos.abs_coe_le_supNorm x))
      (hφ.nonneg k)
  rw [abs_le]
  constructor
  · calc
      -((φ k * Cw) * (discountPartialSum φ k n)⁻¹)
        = (discountPartialSum φ k n)⁻¹ *
            (discountPartialSum φ k n * lam - φ k * Cw) - lam := by
          field_simp [hne]; ring
      _ ≤ (discountPartialSum φ k n)⁻¹ *
            ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V - lam := by
          gcongr
  · calc
      (discountPartialSum φ k n)⁻¹ *
          ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V - lam
        ≤ (discountPartialSum φ k n)⁻¹ * (discountPartialSum φ k n * lam + φ k * Cw) - lam := by
          gcongr
          linarith
      _ = (φ k * Cw) * (discountPartialSum φ k n)⁻¹ := by
          field_simp [hne]; ring

end PoissonCorollaries

end Papers.arxiv_2306_14224
