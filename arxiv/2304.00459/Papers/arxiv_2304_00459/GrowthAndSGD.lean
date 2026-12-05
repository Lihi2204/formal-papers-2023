module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Christos Thrampoulidis, Mark
   Schmidt, "Fast Convergence of Random Reshuffling under Over-Parameterization and the
   Polyak-\L ojasiewicz Condition", arXiv:2304.00459 (v1), https://arxiv.org/abs/2304.00459.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GrowthConditions
public import Papers.arxiv_2304_00459.ProbabilityMeasures
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Growth Conditions for Linearly Separable Losses and SGD Convergence

This module formalizes the structural growth-condition results (Section 3 and Appendix A,
Propositions 1–3) and the Stochastic Gradient Descent (SGD) convergence analysis (Appendix B,
Theorem 3) from Fan, Thrampoulidis, and Schmidt (`arXiv:2304.00459v1`):

* `hasFDerivAt_linear_separable_loss`, `hasStrongGrowth_monotone_linear_separable`,
  `hasStrongGrowth_monotone_linear_separable_of_monotone`,
  `hasStrongGrowth_linear_separable_of_exists_margin`, and
  `exists_nontrivial_linear_separable_sgc_witness`: Fréchet derivative of linearly separable
  losses, strong growth with constant $\rho \le n / \tau^2$ under monotone smooth losses on
  binary linearly separable data with normalized features and margin $\tau > 0$, and a concrete
  witness realizing $n < \rho$.
* `isInterpolatingFiniteSum_of_hasStrongGrowth`, `hasWeakGrowth_of_hasStrongGrowth`,
  `div_le_of_isPolyakLojasiewicz_hasWeakGrowth`,
  `exists_const_isPolyakLojasiewicz_hasWeakGrowth_lt`,
  `hasWeakGrowth_of_isInterpolatingFiniteSum_of_invex`,
  `hasStrongGrowth_of_isInterpolatingFiniteSum_of_invex`,
  `hasStrongGrowth_of_hasWeakGrowth_of_isPolyakLojasiewicz`, and
  `growthConditions_tfae_of_invex`: structural implications, TFAE equivalence under invexity and
  the Polyak–Łojasiewicz condition, and sharpness witness relating SGC, WGC, interpolation,
  invexity, and the Polyak–Łojasiewicz condition.
* `sgdStep_expected_sub_le`, `integral_finiteSumObj_sgdRun_sub_le`, and
  `integral_finiteSumObj_sgdRun_succ_sub_le`: one-step expected descent and linear convergence
  of constant-step-size SGD with $\eta = \mu / (L^2 \alpha)$ at rate $(1 - \mu^2 / (L^2 \alpha))^K$.

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_00459

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Private algebraic and optimization helpers -/

private lemma sum_sq_le_sq_sum_of_mul_nonneg {n : ℕ} {c : Fin n → ℝ}
    (hmono : ∀ i j : Fin n, 0 ≤ c i * c j) :
    ∑ i : Fin n, c i ^ 2 ≤ (∑ i : Fin n, c i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hmono i j)

private lemma tau_sq_mul_sq_sum_le {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {c m : Fin n → ℝ}
    (hm : ∀ i : Fin n, τ ≤ m i) (hmono : ∀ i j : Fin n, 0 ≤ c i * c j) :
    τ ^ 2 * (∑ i : Fin n, c i) ^ 2 ≤ (∑ i : Fin n, c i * m i) ^ 2 := by
  by_cases hall : ∀ i : Fin n, 0 ≤ c i
  · have hsum_nn : 0 ≤ ∑ i : Fin n, c i := Finset.sum_nonneg fun i _ ↦ hall i
    have hlin : τ * ∑ i : Fin n, c i ≤ ∑ i : Fin n, c i * m i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc τ * c i = c i * τ := mul_comm τ (c i)
        _ ≤ c i * m i := mul_le_mul_of_nonneg_left (hm i) (hall i)
    have hprod_nn : 0 ≤ τ * ∑ i : Fin n, c i := mul_nonneg hτ.le hsum_nn
    nlinarith
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hnonpos : ∀ j : Fin n, c j ≤ 0 := fun j ↦ by
      have hprod : 0 ≤ c i₀ * c j := hmono i₀ j
      nlinarith
    have hsum_np : ∑ i : Fin n, c i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnonpos i
    have hlin : ∑ i : Fin n, c i * m i ≤ τ * ∑ i : Fin n, c i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc c i * m i ≤ c i * τ := mul_le_mul_of_nonpos_left (hm i) (hnonpos i)
        _ = τ * c i := mul_comm (c i) τ
    have hprod_np : τ * ∑ i : Fin n, c i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ.le hsum_np
    nlinarith

private lemma avg_norm_sq_le_two_mul_componentLipMax
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hinvex : ∀ i : Fin n, ∀ z : E, g i z = 0 → IsMinOn (f i) Set.univ z)
    (hinterp : Optimization.IsInterpolatingFiniteSum g) (x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤
      2 * componentLipMax hn L_i * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) := by
  have hgrad_zero : TauCeti.finiteSumGrad g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hmin_i : ∀ i : Fin n, IsMinOn (f i) Set.univ xStar := fun i ↦
    hinvex i xStar (hinterp.grad_eq_zero hgrad_zero i)
  have hcomp : ∀ i : Fin n, ‖g i x‖ ^ 2 ≤ 2 * componentLipMax hn L_i * (f i x - f i xStar) :=
    fun i ↦ by
      have hbd := (hsmooth_i i).norm_grad_sq_le_two_mul_sub_of_isMin (hmin_i i) x
      have hsub_nn : 0 ≤ f i x - f i xStar := sub_nonneg.2 (hmin_i i (Set.mem_univ x))
      have hcoef : 2 * L_i i ≤ 2 * componentLipMax hn L_i :=
        mul_le_mul_of_nonneg_left (le_componentLipMax hn L_i i) zero_le_two
      exact hbd.trans (mul_le_mul_of_nonneg_right hcoef hsub_nn)
  have hsum :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * componentLipMax hn L_i * (f i x - f i xStar) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcomp i)
      (inv_nonneg.2 (Nat.cast_nonneg n))
  refine hsum.trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, TauCeti.finiteSumObj_def]
  ring

/-! ### Strong growth condition for linearly separable monotone losses -/

section LinearSeparableSGC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of the linearly separable component loss
$z \mapsto \ell(y_i \langle a_i, z\rangle)$ at $x$: its gradient is
$(\ell'(y_i \langle a_i, x\rangle) y_i) a_i$. -/
theorem hasFDerivAt_linear_separable_loss
    {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ)
    {ℓ ℓ' : ℝ → ℝ} (hderiv : ∀ t : ℝ, HasDerivAt ℓ (ℓ' t) t)
    (i : Fin n) (x : E) :
    HasFDerivAt (fun z : E ↦ ℓ (y i * ⟪a i, z⟫))
      (innerSL ℝ ((ℓ' (y i * ⟪a i, x⟫) * y i) • a i)) x := by
  have hlin : HasFDerivAt (fun z : E ↦ y i * ⟪a i, z⟫) (y i • innerSL ℝ (a i)) x := by
    refine (((innerSL ℝ (a i)).hasFDerivAt).const_smul (y i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hcomp := (hderiv (y i * ⟪a i, x⟫)).comp_hasFDerivAt x hlin
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, mul_assoc]

/-- Binary linearly separable data $(a_i, y_i)_{i < n}$ with normalized features
$\|a_i\| \le 1$, labels $y_i \in \{1, -1\}$, and margin $\tau > 0$ along unit vector $w^\star$
satisfies the strong growth condition with constant $\rho = n / \tau^2$ for any smooth loss whose
derivative $\ell'$ has constant sign ($\ell'(t_1)\ell'(t_2) \ge 0$). -/
theorem hasStrongGrowth_monotone_linear_separable
    {n : ℕ} (hn : 0 < n) (a : Fin n → E) (y : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (wStar : E) (hwStar : ‖wStar‖ = 1)
    (hsep : ∀ i : Fin n, τ ≤ y i * ⟪a i, wStar⟫)
    (hnorm : ∀ i : Fin n, ‖a i‖ ≤ 1)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    (ℓ' : ℝ → ℝ) (hmono : ∀ t₁ t₂ : ℝ, 0 ≤ ℓ' t₁ * ℓ' t₂) :
    Optimization.HasStrongGrowth ((n : ℝ) / τ ^ 2)
      (fun (i : Fin n) (x : E) ↦ (ℓ' (y i * ⟪a i, x⟫) * y i) • a i) := by
  set g : Fin n → E → E := fun i x ↦ (ℓ' (y i * ⟪a i, x⟫) * y i) • a i
  have hτ_le_one : τ ≤ 1 := by
    let i₀ : Fin n := ⟨0, hn⟩
    have hy0 : |y i₀| ≤ 1 := by
      rcases hy i₀ with h | h <;> simp [h]
    calc τ ≤ y i₀ * ⟪a i₀, wStar⟫ := hsep i₀
      _ ≤ |y i₀ * ⟪a i₀, wStar⟫| := le_abs_self _
      _ = |y i₀| * |⟪a i₀, wStar⟫| := abs_mul _ _
      _ ≤ 1 * (‖a i₀‖ * ‖wStar‖) :=
          mul_le_mul hy0 (abs_real_inner_le_norm (a i₀) wStar) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (1 * 1) := by
          rw [hwStar, mul_one, mul_one]
          exact mul_le_mul_of_nonneg_left (hnorm i₀) zero_le_one
      _ = 1 := by norm_num
  have hτ_sq_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hρ_ge_one : 1 ≤ (n : ℝ) / τ ^ 2 := by
    rw [le_div_iff₀ hτ_sq_pos]
    nlinarith
  refine ⟨hρ_ge_one, fun x ↦ ?_⟩
  let c : Fin n → ℝ := fun i ↦ ℓ' (y i * ⟪a i, x⟫)
  have hmono_c : ∀ i j : Fin n, 0 ≤ c i * c j := fun i j ↦ hmono _ _
  have hinner_sq : ⟪TauCeti.finiteSumGrad g x, wStar⟫ ^ 2 ≤ ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
    have habs : |⟪TauCeti.finiteSumGrad g x, wStar⟫| ≤ ‖TauCeti.finiteSumGrad g x‖ := by
      simpa [hwStar] using abs_real_inner_le_norm (TauCeti.finiteSumGrad g x) wStar
    nlinarith [sq_abs ⟪TauCeti.finiteSumGrad g x, wStar⟫,
      abs_nonneg ⟪TauCeti.finiteSumGrad g x, wStar⟫,
      norm_nonneg (TauCeti.finiteSumGrad g x)]
  have hinner_eq :
      ⟪TauCeti.finiteSumGrad g x, wStar⟫ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, c i * (y i * ⟪a i, wStar⟫) := by
    rw [TauCeti.finiteSumGrad_def, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [g, c, real_inner_smul_left]
    ring
  have hgi_sq : ∀ i : Fin n, ‖g i x‖ ^ 2 ≤ c i ^ 2 := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hy2 : y i ^ 2 = 1 := by
      rcases hy i with h | h <;> simp [h]
    have ha2 : ‖a i‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (a i), hnorm i]
    calc (c i * y i) ^ 2 * ‖a i‖ ^ 2
        = c i ^ 2 * y i ^ 2 * ‖a i‖ ^ 2 := by ring
      _ = c i ^ 2 * ‖a i‖ ^ 2 := by rw [hy2, mul_one]
      _ ≤ c i ^ 2 * 1 := mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)
      _ = c i ^ 2 := mul_one _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hmain :
      τ ^ 2 * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ (n : ℝ) ^ 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
    calc τ ^ 2 * ∑ i : Fin n, ‖g i x‖ ^ 2
        ≤ τ ^ 2 * ∑ i : Fin n, c i ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hgi_sq i) hτ_sq_pos.le
      _ ≤ τ ^ 2 * (∑ i : Fin n, c i) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_mul_nonneg hmono_c) hτ_sq_pos.le
      _ ≤ (∑ i : Fin n, c i * (y i * ⟪a i, wStar⟫)) ^ 2 :=
          tau_sq_mul_sq_sum_le hτ hsep hmono_c
      _ = (n : ℝ) ^ 2 * ⟪TauCeti.finiteSumGrad g x, wStar⟫ ^ 2 := by
          rw [hinner_eq]
          have hcancel : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn0
          calc (∑ i : Fin n, c i * (y i * ⟪a i, wStar⟫)) ^ 2
              = (((n : ℝ) * (n : ℝ)⁻¹) * ∑ i : Fin n, c i * (y i * ⟪a i, wStar⟫)) ^ 2 := by
                  rw [hcancel, one_mul]
            _ = (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, c i * (y i * ⟪a i, wStar⟫)) ^ 2 := by
                  ring
      _ ≤ (n : ℝ) ^ 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hinner_sq (sq_nonneg _)
  have hscale_nn : 0 ≤ (n : ℝ)⁻¹ * (τ ^ 2)⁻¹ :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (inv_nonneg.2 hτ_sq_pos.le)
  have hscaled := mul_le_mul_of_nonneg_left hmain hscale_nn
  have hlhs :
      (n : ℝ)⁻¹ * (τ ^ 2)⁻¹ * (τ ^ 2 * ∑ i : Fin n, ‖g i x‖ ^ 2) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 := by
    calc (n : ℝ)⁻¹ * (τ ^ 2)⁻¹ * (τ ^ 2 * ∑ i : Fin n, ‖g i x‖ ^ 2)
        = (n : ℝ)⁻¹ * ((τ ^ 2)⁻¹ * τ ^ 2) * ∑ i : Fin n, ‖g i x‖ ^ 2 := by ring
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 := by
          rw [inv_mul_cancel₀ hτ_sq_pos.ne', mul_one]
  have hrhs :
      (n : ℝ)⁻¹ * (τ ^ 2)⁻¹ * ((n : ℝ) ^ 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2) =
        ((n : ℝ) / τ ^ 2) * ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
    calc (n : ℝ)⁻¹ * (τ ^ 2)⁻¹ * ((n : ℝ) ^ 2 * ‖TauCeti.finiteSumGrad g x‖ ^ 2)
        = ((n : ℝ)⁻¹ * (n : ℝ)) * ((n : ℝ) / τ ^ 2) * ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
            rw [div_eq_mul_inv]
            ring
      _ = ((n : ℝ) / τ ^ 2) * ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
            rw [inv_mul_cancel₀ hn0, one_mul]
  rwa [hlhs, hrhs] at hscaled

/-- Specialization of `hasStrongGrowth_monotone_linear_separable` to a differentiable loss
$\ell : \mathbb{R} \to \mathbb{R}$ that is either monotone or antitone. -/
theorem hasStrongGrowth_monotone_linear_separable_of_monotone
    {n : ℕ} (hn : 0 < n) (a : Fin n → E) (y : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (wStar : E) (hwStar : ‖wStar‖ = 1)
    (hsep : ∀ i : Fin n, τ ≤ y i * ⟪a i, wStar⟫)
    (hnorm : ∀ i : Fin n, ‖a i‖ ≤ 1)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    {ℓ ℓ' : ℝ → ℝ} (hℓ : Monotone ℓ ∨ Antitone ℓ)
    (hderiv : ∀ t : ℝ, HasDerivAt ℓ (ℓ' t) t) :
    Optimization.HasStrongGrowth ((n : ℝ) / τ ^ 2)
      (fun (i : Fin n) (x : E) ↦ (ℓ' (y i * ⟪a i, x⟫) * y i) • a i) := by
  refine hasStrongGrowth_monotone_linear_separable hn a y hτ wStar hwStar hsep hnorm hy ℓ'
    fun t₁ t₂ ↦ ?_
  rcases hℓ with hmon | hant
  · have h1 : 0 ≤ ℓ' t₁ := by
      simpa [(hderiv t₁).deriv] using hmon.deriv_nonneg (x := t₁)
    have h2 : 0 ≤ ℓ' t₂ := by
      simpa [(hderiv t₂).deriv] using hmon.deriv_nonneg (x := t₂)
    exact mul_nonneg h1 h2
  · have h1 : ℓ' t₁ ≤ 0 := by
      simpa [(hderiv t₁).deriv] using hant.deriv_nonpos (x := t₁)
    have h2 : ℓ' t₂ ≤ 0 := by
      simpa [(hderiv t₂).deriv] using hant.deriv_nonpos (x := t₂)
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2

/-- Existential formulation of Proposition 1: under the hypotheses of
`hasStrongGrowth_monotone_linear_separable_of_monotone`, there exists $\rho \le n / \tau^2$
satisfying the strong growth condition. -/
theorem hasStrongGrowth_linear_separable_of_exists_margin
    {n : ℕ} (hn : 0 < n) (a : Fin n → E) (y : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (wStar : E) (hwStar : ‖wStar‖ = 1)
    (hsep : ∀ i : Fin n, τ ≤ y i * ⟪a i, wStar⟫)
    (hnorm : ∀ i : Fin n, ‖a i‖ ≤ 1)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    {ℓ ℓ' : ℝ → ℝ} (hℓ : Monotone ℓ ∨ Antitone ℓ)
    (hderiv : ∀ t : ℝ, HasDerivAt ℓ (ℓ' t) t) :
    ∃ ρ ≤ (n : ℝ) / τ ^ 2,
      Optimization.HasStrongGrowth ρ
        (fun (i : Fin n) (x : E) ↦ (ℓ' (y i * ⟪a i, x⟫) * y i) • a i) :=
  ⟨(n : ℝ) / τ ^ 2, le_rfl,
    hasStrongGrowth_monotone_linear_separable_of_monotone
      hn a y hτ wStar hwStar hsep hnorm hy hℓ hderiv⟩

end LinearSeparableSGC

/-- Concrete non-degenerate witness on $\mathbb{R}^2$ for Proposition 1: with
orthonormal features $a_0 = (1, 0)$, $a_1 = (0, 1)$, labels $y_0 = y_1 = 1$, unit separator
$w^\star = (1/\sqrt{2}, 1/\sqrt{2})$, margin $\tau = 1/\sqrt{2}$, and exponential loss
$\ell(t) = e^{-t}$, the strong growth condition holds with $\rho = 2 / \tau^2 = 4 > 2 = n$. -/
theorem exists_nontrivial_linear_separable_sgc_witness :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ) (τ : ℝ)
      (wStar : EuclideanSpace ℝ (Fin 2)) (ℓ ℓ' : ℝ → ℝ),
      0 < τ ∧ ‖wStar‖ = 1 ∧
      (∀ i : Fin 2, τ ≤ y i * ⟪a i, wStar⟫) ∧
      (∀ i : Fin 2, ‖a i‖ ≤ 1) ∧
      (∀ i : Fin 2, y i = 1 ∨ y i = -1) ∧
      (Monotone ℓ ∨ Antitone ℓ) ∧
      (∀ t : ℝ, HasDerivAt ℓ (ℓ' t) t) ∧
      (2 : ℝ) < (2 : ℝ) / τ ^ 2 ∧
      Optimization.HasStrongGrowth ((2 : ℝ) / τ ^ 2)
        (fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) ↦
          (ℓ' (y i * ⟪a i, x⟫) * y i) • a i) := by
  let a0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let a1 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![a0, a1]
  let y : Fin 2 → ℝ := ![1, 1]
  let τ : ℝ := 1 / Real.sqrt 2
  let wStar : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  let ℓ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let ℓ' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have hτ : 0 < τ := by positivity
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hwStar : ‖wStar‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [wStar, Real.norm_eq_abs, sq_abs]
    change Real.sqrt ((1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2) = 1
    have hsum : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
      rw [div_pow, one_pow, hsqrt2_sq]
      norm_num
    rw [hsum, Real.sqrt_one]
  have hsep : ∀ i : Fin 2, τ ≤ y i * ⟪a i, wStar⟫ := by
    rw [Fin.forall_fin_two]
    constructor
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [a, a0, y, wStar, star_trivial]
      change τ ≤ 1 * (1 / Real.sqrt 2 * 1 + 1 / Real.sqrt 2 * 0)
      simp [τ]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [a, a1, y, wStar, star_trivial]
      change τ ≤ 1 * (1 / Real.sqrt 2 * 0 + 1 / Real.sqrt 2 * 1)
      simp [τ]
  have hnorm : ∀ i : Fin 2, ‖a i‖ ≤ 1 := by
    rw [Fin.forall_fin_two]
    constructor
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [a, a0, Real.norm_eq_abs, sq_abs]
      change Real.sqrt (1 ^ 2 + 0 ^ 2) ≤ 1
      norm_num
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [a, a1, Real.norm_eq_abs, sq_abs]
      change Real.sqrt (0 ^ 2 + 1 ^ 2) ≤ 1
      norm_num
  have hy : ∀ i : Fin 2, y i = 1 ∨ y i = -1 := by
    rw [Fin.forall_fin_two]
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hℓ : Monotone ℓ ∨ Antitone ℓ :=
    Or.inr fun s t hst ↦ Real.exp_le_exp.2 (neg_le_neg hst)
  have hderiv : ∀ t : ℝ, HasDerivAt ℓ (ℓ' t) t := fun t ↦ by
    simpa [ℓ, ℓ', Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have hgt : (2 : ℝ) < (2 : ℝ) / τ ^ 2 := by
    have hτ2 : τ ^ 2 = 1 / 2 := by
      simp only [τ, div_pow, one_pow, hsqrt2_sq]
    rw [hτ2]
    norm_num
  have hsgc :
      Optimization.HasStrongGrowth ((2 : ℝ) / τ ^ 2)
        (fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) ↦
          (ℓ' (y i * ⟪a i, x⟫) * y i) • a i) :=
    hasStrongGrowth_monotone_linear_separable_of_monotone
      (by norm_num : 0 < 2) a y hτ wStar hwStar hsep hnorm hy hℓ hderiv
  exact ⟨a, y, τ, wStar, ℓ, ℓ', hτ, hwStar, hsep, hnorm, hy, hℓ, hderiv, hgt, hsgc⟩

/-! ### Structural relations between SGC, WGC, interpolation, and the PL condition -/

section GrowthRelations

/-- If $0 < n$, the strong growth condition implies finite-sum interpolation. -/
theorem isInterpolatingFiniteSum_of_hasStrongGrowth
    {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) {ρ : ℝ} {g : Fin n → E → E}
    (hsgc : Optimization.HasStrongGrowth ρ g) :
    Optimization.IsInterpolatingFiniteSum g :=
  hsgc.isInterpolatingFiniteSum hn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If an $L$-smooth finite-sum objective attains its global minimum at $x^\star$ and satisfies
the strong growth condition with constant $\rho$, then it satisfies the weak growth condition
with some constant $\alpha \le \rho$. -/
theorem hasWeakGrowth_of_hasStrongGrowth
    {n : ℕ} {ρ L : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hsgc : Optimization.HasStrongGrowth ρ g) :
    ∃ α ≤ ρ, Optimization.HasWeakGrowth α L (TauCeti.finiteSumObj f xStar) f g :=
  ⟨ρ, le_rfl, hsgc.hasWeakGrowth hsmooth hmin⟩

/-- If an $L$-smooth ($L > 0$) $\mu$-Polyak–Łojasiewicz finite-sum objective satisfies the weak
growth condition with parameter $\alpha$ and is not identically equal to $f^\star$, then
$\mu / L \le \alpha$. -/
theorem div_le_of_isPolyakLojasiewicz_hasWeakGrowth
    {n : ℕ} (hn : 0 < n) {α μ L fStar : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g)
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x) :
    μ / L ≤ α :=
  hwgc.le_of_isPolyakLojasiewicz hn hL hpl hne

/-- Concrete sharpness witness on $\mathbb{R}$ ($f \equiv 0$, $g \equiv 0$, $L = 1$, $\mu = 1$,
$\alpha = 0$) showing that the non-constancy hypothesis $\exists x,\, f^\star < F(x)$ is necessary
in `div_le_of_isPolyakLojasiewicz_hasWeakGrowth`. -/
theorem exists_const_isPolyakLojasiewicz_hasWeakGrowth_lt :
    ∃ (f : Fin 1 → ℝ → ℝ) (g : Fin 1 → ℝ → ℝ) (α μ L fStar : ℝ),
      0 < L ∧
      TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      Optimization.HasWeakGrowth α L fStar f g ∧
      α < μ / L := by
  refine ⟨0, 0, 0, 1, 1, 0, zero_lt_one, ?_, ?_, ?_, by norm_num⟩
  · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hobj : TauCeti.finiteSumObj (0 : Fin 1 → ℝ → ℝ) = fun _ ↦ 0 := by
        ext z
        simp [TauCeti.finiteSumObj_def]
      have hgrad : TauCeti.finiteSumGrad (0 : Fin 1 → ℝ → ℝ) x = 0 := by
        simp [TauCeti.finiteSumGrad_def]
      rw [hobj, hgrad, map_zero]
      exact hasFDerivAt_const (0 : ℝ) x
    · simp [TauCeti.finiteSumGrad_def]
  · refine ⟨zero_lt_one, fun x ↦ ?_⟩
    simp [TauCeti.finiteSumObj_def, TauCeti.finiteSumGrad_def]
  · refine ⟨le_rfl, fun x ↦ ?_⟩
    simp [TauCeti.finiteSumObj_def]

/-- Under finite-sum interpolation and invexity of each component $f_i$, an $L$-smooth ($L > 0$)
finite-sum objective attaining its global minimum at $x^\star$ satisfies the weak growth condition
with parameter $\alpha = L_{\max} / L$. -/
theorem hasWeakGrowth_of_isInterpolatingFiniteSum_of_invex
    {n : ℕ} (hn : 0 < n) {L : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} {xStar : E}
    (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hinvex : ∀ i : Fin n, ∀ z : E, g i z = 0 → IsMinOn (f i) Set.univ z)
    (hinterp : Optimization.IsInterpolatingFiniteSum g) :
    Optimization.HasWeakGrowth (componentLipMax hn L_i / L) L
      (TauCeti.finiteSumObj f xStar) f g := by
  have hLmax_nn : 0 ≤ componentLipMax hn L_i :=
    componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg
  refine ⟨div_nonneg hLmax_nn hL.le, fun x ↦ ?_⟩
  refine (avg_norm_sq_le_two_mul_componentLipMax
    hn hsmooth hsmooth_i hmin hinvex hinterp x).trans_eq ?_
  have hL0 : L ≠ 0 := hL.ne'
  field_simp [hL0]

/-- Under finite-sum interpolation and invexity of each component $f_i$, an $L$-smooth
$\mu$-Polyak–Łojasiewicz finite-sum objective attaining its global minimum at $x^\star$ that is
not identically equal to $f(x^\star)$ satisfies the strong growth condition with parameter
$\rho = L_{\max} / \mu$. -/
theorem hasStrongGrowth_of_isInterpolatingFiniteSum_of_invex
    {n : ℕ} (hn : 0 < n) {μ L : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hinvex : ∀ i : Fin n, ∀ z : E, g i z = 0 → IsMinOn (f i) Set.univ z)
    (hinterp : Optimization.IsInterpolatingFiniteSum g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (TauCeti.finiteSumObj f xStar)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hne : ∃ x : E, TauCeti.finiteSumObj f xStar < TauCeti.finiteSumObj f x) :
    Optimization.HasStrongGrowth (componentLipMax hn L_i / μ) g := by
  have hsmooth_max := hasLipschitzGrad_finiteSumObj_componentLipMax hn hsmooth_i
  have hμ_le : μ ≤ componentLipMax hn L_i := mu_le_lip_of_isPolyakLojasiewicz hsmooth_max hpl hne
  have hρ_ge_one : 1 ≤ componentLipMax hn L_i / μ := (one_le_div hpl.pos).2 hμ_le
  have hLmax_nn : 0 ≤ componentLipMax hn L_i :=
    componentLipMax_nonneg hn fun i ↦ (hsmooth_i i).nonneg
  refine ⟨hρ_ge_one, fun x ↦ ?_⟩
  have havg := avg_norm_sq_le_two_mul_componentLipMax hn hsmooth hsmooth_i hmin hinvex hinterp x
  have hsub_le :
      TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar ≤
        ‖TauCeti.finiteSumGrad g x‖ ^ 2 / (2 * μ) :=
    (le_div_iff₀ (mul_pos two_pos hpl.pos)).2 (by linarith [hpl.two_mul_sub_le_norm_sq x])
  have hstep := havg.trans (mul_le_mul_of_nonneg_left hsub_le (mul_nonneg zero_le_two hLmax_nn))
  refine hstep.trans_eq ?_
  have hμ0 : μ ≠ 0 := hpl.pos.ne'
  field_simp [hμ0]

/-- If an $L$-smooth ($L > 0$) $\mu$-Polyak–Łojasiewicz finite-sum objective satisfies the weak
growth condition with parameter $\alpha$ and is not identically equal to $f^\star$, then it
satisfies the strong growth condition with parameter $\rho = \alpha L / \mu$. -/
theorem hasStrongGrowth_of_hasWeakGrowth_of_isPolyakLojasiewicz
    {n : ℕ} (hn : 0 < n) {α μ L fStar : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g)
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x) :
    Optimization.HasStrongGrowth (α * L / μ) g := by
  have hdiv : μ / L ≤ α := div_le_of_isPolyakLojasiewicz_hasWeakGrowth hn hL hpl hwgc hne
  have hμ_le : μ ≤ α * L := (div_le_iff₀ hL).1 hdiv
  have hρ_ge_one : 1 ≤ α * L / μ := (one_le_div hpl.pos).2 hμ_le
  refine ⟨hρ_ge_one, fun x ↦ ?_⟩
  have hsub_le :
      TauCeti.finiteSumObj f x - fStar ≤ ‖TauCeti.finiteSumGrad g x‖ ^ 2 / (2 * μ) :=
    (le_div_iff₀ (mul_pos two_pos hpl.pos)).2 (by linarith [hpl.two_mul_sub_le_norm_sq x])
  have hcoef_nn : 0 ≤ 2 * α * L := mul_nonneg (mul_nonneg zero_le_two hwgc.nonneg) hL.le
  have hstep := (hwgc.bound x).trans (mul_le_mul_of_nonneg_left hsub_le hcoef_nn)
  refine hstep.trans_eq ?_
  have hμ0 : μ ≠ 0 := hpl.pos.ne'
  field_simp [hμ0]

/-- Equivalence of the strong growth condition, finite-sum interpolation, and the weak growth
condition (Section 3) for $L$-smooth ($L > 0$) $\mu$-Polyak–Łojasiewicz finite-sum objectives
attaining their global minimum at $x^\star$ whose component functions $f_i$ are invex. -/
theorem growthConditions_tfae_of_invex
    {n : ℕ} (hn : 0 < n) {μ L : ℝ} {L_i : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} {xStar : E}
    (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hinvex : ∀ i : Fin n, ∀ z : E, g i z = 0 → IsMinOn (f i) Set.univ z)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (TauCeti.finiteSumObj f xStar)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g)) :
    List.TFAE
      [ ∃ ρ : ℝ, Optimization.HasStrongGrowth ρ g,
        Optimization.IsInterpolatingFiniteSum g,
        ∃ α : ℝ, Optimization.HasWeakGrowth α L (TauCeti.finiteSumObj f xStar) f g ] := by
  tfae_have 1 → 2 := fun ⟨_, hsgc⟩ ↦ isInterpolatingFiniteSum_of_hasStrongGrowth hn hsgc
  tfae_have 2 → 3 := fun hinterp ↦
    ⟨_, hasWeakGrowth_of_isInterpolatingFiniteSum_of_invex
      hn hL hsmooth hsmooth_i hmin hinvex hinterp⟩
  tfae_have 3 → 1 := by
    rintro ⟨α, hwgc⟩
    by_cases hne : ∃ x : E, TauCeti.finiteSumObj f xStar < TauCeti.finiteSumObj f x
    · exact ⟨_, hasStrongGrowth_of_hasWeakGrowth_of_isPolyakLojasiewicz hn hL hpl hwgc hne⟩
    · refine ⟨1, ⟨le_rfl, fun x ↦ ?_⟩⟩
      have hg : ∀ i : Fin n, g i x = 0 := fun i ↦
        hwgc.grad_eq_zero hn hL.le (not_lt.1 fun h ↦ hne ⟨x, h⟩) i
      simp [TauCeti.finiteSumGrad_def, hg]
  tfae_finish

end GrowthRelations

/-! ### Linear convergence of SGD under WGC and the Polyak–Łojasiewicz condition -/

section SGDConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step expected suboptimality descent for constant-step-size SGD ($\eta \ge 0$) on an
$L$-smooth $\mu$-Polyak–Łojasiewicz finite-sum objective satisfying the weak growth condition
with parameter $\alpha$. -/
theorem sgdStep_expected_sub_le
    {n : ℕ} (hn : 0 < n) [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    {α μ L fStar η : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g)
    (hη0 : 0 ≤ η) (x : E) :
    ∫ i : Fin n, (TauCeti.finiteSumObj f (sgdStep g η i x) - fStar) ∂sgdUniformIndex n ≤
      (1 - 2 * μ * η + L ^ 2 * η ^ 2 * α) * (TauCeti.finiteSumObj f x - fStar) := by
  rw [integral_sgdUniformIndex]
  have hpoint : ∀ i : Fin n,
      TauCeti.finiteSumObj f (sgdStep g η i x) - fStar ≤
        (TauCeti.finiteSumObj f x - fStar) -
          η * ⟪TauCeti.finiteSumGrad g x, g i x⟫ + L / 2 * η ^ 2 * ‖g i x‖ ^ 2 := by
    intro i
    rw [sgdStep_def]
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - η • g i x)
    have hsub : (x - η • g i x) - x = -(η • g i x) := sub_sub_cancel_left x (η • g i x)
    rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hdesc
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hinv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 hn_pos.le
  have havg :
      (n : ℝ)⁻¹ * ∑ i : Fin n, (TauCeti.finiteSumObj f (sgdStep g η i x) - fStar) ≤
        (TauCeti.finiteSumObj f x - fStar) -
          η * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
            L / 2 * η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2) := by
    have hsum_le :
        ∑ i : Fin n, (TauCeti.finiteSumObj f (sgdStep g η i x) - fStar) ≤
          ∑ i : Fin n, ((TauCeti.finiteSumObj f x - fStar) -
            η * ⟪TauCeti.finiteSumGrad g x, g i x⟫ + L / 2 * η ^ 2 * ‖g i x‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hpoint i
    have hsplit :
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((TauCeti.finiteSumObj f x - fStar) -
            η * ⟪TauCeti.finiteSumGrad g x, g i x⟫ + L / 2 * η ^ 2 * ‖g i x‖ ^ 2) =
          (TauCeti.finiteSumObj f x - fStar) -
            η * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
              L / 2 * η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hinner_avg :
          (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪TauCeti.finiteSumGrad g x, g i x⟫ =
            ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
        rw [← inner_sum, ← real_inner_smul_right, ← TauCeti.finiteSumGrad_def,
          real_inner_self_eq_norm_sq]
      calc (n : ℝ)⁻¹ *
              ((n : ℝ) * TauCeti.finiteSumObj f x - (n : ℝ) * fStar -
                η * ∑ i : Fin n, ⟪TauCeti.finiteSumGrad g x, g i x⟫ +
                L / 2 * η ^ 2 * ∑ i : Fin n, ‖g i x‖ ^ 2)
          = ((n : ℝ)⁻¹ * (n : ℝ)) * (TauCeti.finiteSumObj f x - fStar) -
              η * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪TauCeti.finiteSumGrad g x, g i x⟫) +
              L / 2 * η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2) := by ring
        _ = (TauCeti.finiteSumObj f x - fStar) -
              η * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
              L / 2 * η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2) := by
            rw [inv_mul_cancel₀ hn_pos.ne', one_mul, hinner_avg]
    exact (mul_le_mul_of_nonneg_left hsum_le hinv_nn).trans_eq hsplit
  have hpl_term :
      η * (2 * μ * (TauCeti.finiteSumObj f x - fStar)) ≤ η * ‖TauCeti.finiteSumGrad g x‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq x) hη0
  have hwgc_coef_nn : 0 ≤ L / 2 * η ^ 2 :=
    mul_nonneg (div_nonneg hsmooth.nonneg zero_le_two) (sq_nonneg η)
  have hwgc_term :
      L / 2 * η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2) ≤
        L / 2 * η ^ 2 * (2 * α * L * (TauCeti.finiteSumObj f x - fStar)) :=
    mul_le_mul_of_nonneg_left (hwgc.bound x) hwgc_coef_nn
  have hfactor :
      (TauCeti.finiteSumObj f x - fStar) -
        η * (2 * μ * (TauCeti.finiteSumObj f x - fStar)) +
        L / 2 * η ^ 2 * (2 * α * L * (TauCeti.finiteSumObj f x - fStar)) =
      (1 - 2 * μ * η + L ^ 2 * η ^ 2 * α) * (TauCeti.finiteSumObj f x - fStar) := by
    ring
  linarith

/-- Linear convergence of $K$-step constant-step-size SGD with learning rate
$\eta = \mu / (L^2 \alpha)$ on an $L$-smooth ($L > 0$) $\mu$-Polyak–Łojasiewicz finite-sum
objective satisfying the weak growth condition with parameter $\alpha$. -/
theorem integral_finiteSumObj_sgdRun_sub_le
    {n : ℕ} (hn : 0 < n) [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    {α μ L fStar : ℝ} (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g)
    (x₀ : E) (K : ℕ) :
    ∫ ξ : Fin K → Fin n,
        (TauCeti.finiteSumObj f (sgdRun g (μ / (L ^ 2 * α)) x₀ K ξ) - fStar)
        ∂sgdProductMeasure K n ≤
      (1 - μ ^ 2 / (L ^ 2 * α)) ^ K * (TauCeti.finiteSumObj f x₀ - fStar) := by
  by_cases hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x
  · have hμ_le_L : μ ≤ L := mu_le_lip_of_isPolyakLojasiewicz hsmooth hpl hne
    have hdiv_le_α : μ / L ≤ α :=
      div_le_of_isPolyakLojasiewicz_hasWeakGrowth hn hL hpl hwgc hne
    have hα : 0 < α := (div_pos hpl.pos hL).trans_le hdiv_le_α
    have hμ_le_Lα : μ ≤ L * α := mul_comm α L ▸ (div_le_iff₀ hL).1 hdiv_le_α
    have hden_pos : 0 < L ^ 2 * α := mul_pos (sq_pos_of_pos hL) hα
    have hratio_le_one : μ ^ 2 / (L ^ 2 * α) ≤ 1 := by
      rw [div_le_one hden_pos]
      nlinarith [hpl.pos]
    have hbase_nn : 0 ≤ 1 - μ ^ 2 / (L ^ 2 * α) := sub_nonneg.2 hratio_le_one
    set η : ℝ := μ / (L ^ 2 * α)
    have hη0 : 0 ≤ η := div_nonneg hpl.pos.le hden_pos.le
    have hrate_eq : 1 - 2 * μ * η + L ^ 2 * η ^ 2 * α = 1 - μ ^ 2 / (L ^ 2 * α) := by
      have hL0 : L ≠ 0 := hL.ne'
      have hα0 : α ≠ 0 := hα.ne'
      simp only [η]
      field_simp [hL0, hα0]
      ring
    induction K with
    | zero =>
      rw [integral_sgdProductMeasure_zero hn]
      simp [sgdRun_zero]
    | succ K ih =>
      rw [integral_sgdProductMeasure_succ hn]
      have hstep_ae :
          ∀ ξ' : Fin K → Fin n,
            (∫ i : Fin n,
              (TauCeti.finiteSumObj f (sgdRun g η x₀ (K + 1) (Fin.snoc ξ' i)) - fStar)
              ∂sgdUniformIndex n) ≤
            (1 - μ ^ 2 / (L ^ 2 * α)) *
              (TauCeti.finiteSumObj f (sgdRun g η x₀ K ξ') - fStar) := by
        intro ξ'
        simp only [sgdRun_snoc]
        exact (sgdStep_expected_sub_le hn hsmooth hpl hwgc hη0
          (sgdRun g η x₀ K ξ')).trans_eq (by rw [hrate_eq])
      have hint_lhs :
          Integrable
            (fun ξ' : Fin K → Fin n ↦
              ∫ i : Fin n,
                (TauCeti.finiteSumObj f (sgdRun g η x₀ (K + 1) (Fin.snoc ξ' i)) - fStar)
                ∂sgdUniformIndex n)
            (sgdProductMeasure K n) :=
        integrable_sgdProductMeasure hn _
      have hint_rhs :
          Integrable
            (fun ξ' : Fin K → Fin n ↦
              (1 - μ ^ 2 / (L ^ 2 * α)) *
                (TauCeti.finiteSumObj f (sgdRun g η x₀ K ξ') - fStar))
            (sgdProductMeasure K n) :=
        integrable_sgdProductMeasure hn _
      calc ∫ ξ' : Fin K → Fin n,
              (∫ i : Fin n,
                (TauCeti.finiteSumObj f (sgdRun g η x₀ (K + 1) (Fin.snoc ξ' i)) - fStar)
                ∂sgdUniformIndex n)
              ∂sgdProductMeasure K n
          ≤ ∫ ξ' : Fin K → Fin n,
              ((1 - μ ^ 2 / (L ^ 2 * α)) *
                (TauCeti.finiteSumObj f (sgdRun g η x₀ K ξ') - fStar))
              ∂sgdProductMeasure K n :=
            MeasureTheory.integral_mono hint_lhs hint_rhs hstep_ae
        _ = (1 - μ ^ 2 / (L ^ 2 * α)) *
              ∫ ξ' : Fin K → Fin n,
                (TauCeti.finiteSumObj f (sgdRun g η x₀ K ξ') - fStar)
                ∂sgdProductMeasure K n :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (1 - μ ^ 2 / (L ^ 2 * α)) *
              ((1 - μ ^ 2 / (L ^ 2 * α)) ^ K * (TauCeti.finiteSumObj f x₀ - fStar)) :=
            mul_le_mul_of_nonneg_left ih hbase_nn
        _ = (1 - μ ^ 2 / (L ^ 2 * α)) ^ (K + 1) * (TauCeti.finiteSumObj f x₀ - fStar) := by
            rw [pow_succ']
            ring
  · have hconst : ∀ x : E, TauCeti.finiteSumObj f x = fStar := fun x ↦
      le_antisymm (not_lt.1 fun h ↦ hne ⟨x, h⟩) (hpl.le_apply x)
    simp [hconst]

/-- $(K + 1)$-iterate form of `integral_finiteSumObj_sgdRun_sub_le` matching the $x^{K+1}$ display
index in Appendix B Theorem 3. -/
theorem integral_finiteSumObj_sgdRun_succ_sub_le
    {n : ℕ} (hn : 0 < n) [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    {α μ L fStar : ℝ} (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : Optimization.HasWeakGrowth α L fStar f g)
    (x₀ : E) (K : ℕ) :
    ∫ ξ : Fin (K + 1) → Fin n,
        (TauCeti.finiteSumObj f (sgdRun g (μ / (L ^ 2 * α)) x₀ (K + 1) ξ) - fStar)
        ∂sgdProductMeasure (K + 1) n ≤
      (1 - μ ^ 2 / (L ^ 2 * α)) ^ K * (TauCeti.finiteSumObj f x₀ - fStar) := by
  by_cases hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x
  · have hμ_le_L : μ ≤ L := mu_le_lip_of_isPolyakLojasiewicz hsmooth hpl hne
    have hdiv_le_α : μ / L ≤ α :=
      div_le_of_isPolyakLojasiewicz_hasWeakGrowth hn hL hpl hwgc hne
    have hα : 0 < α := (div_pos hpl.pos hL).trans_le hdiv_le_α
    have hμ_le_Lα : μ ≤ L * α := mul_comm α L ▸ (div_le_iff₀ hL).1 hdiv_le_α
    have hden_pos : 0 < L ^ 2 * α := mul_pos (sq_pos_of_pos hL) hα
    have hratio_nn : 0 ≤ μ ^ 2 / (L ^ 2 * α) := div_nonneg (sq_nonneg μ) hden_pos.le
    have hratio_le_one : μ ^ 2 / (L ^ 2 * α) ≤ 1 := by
      rw [div_le_one hden_pos]
      nlinarith [hpl.pos]
    have hbase_nn : 0 ≤ 1 - μ ^ 2 / (L ^ 2 * α) := sub_nonneg.2 hratio_le_one
    have hbase_le_one : 1 - μ ^ 2 / (L ^ 2 * α) ≤ 1 := sub_le_self 1 hratio_nn
    have hpow_le : (1 - μ ^ 2 / (L ^ 2 * α)) ^ (K + 1) ≤ (1 - μ ^ 2 / (L ^ 2 * α)) ^ K := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hbase_nn K) hbase_le_one
    exact (integral_finiteSumObj_sgdRun_sub_le hn hL hsmooth hpl hwgc x₀ (K + 1)).trans
      (mul_le_mul_of_nonneg_right hpow_le (hpl.sub_nonneg x₀))
  · have hconst : ∀ x : E, TauCeti.finiteSumObj f x = fStar := fun x ↦
      le_antisymm (not_lt.1 fun h ↦ hne ⟨x, h⟩) (hpl.le_apply x)
    simp [hconst]

end SGDConvergence

end Papers.arxiv_2304_00459

end
