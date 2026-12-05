module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Bakherad, Monire Hajmohamadi,
   Rahmatollah Lashkaripour, Satyajit Sahoo, "Some extensions of Berezin number inequalities on
   operators", arXiv:2301.06603, https://arxiv.org/abs/2301.06603. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06603.Defs

/-!
# Power and Norm Inequalities for the Berezin Number (`arXiv:2301.06603`, Section 3, Part 2)

This module formalizes the second half of Section 3 of Bakherad, Hajmohamadi, Lashkaripour, and
Sahoo, *Some extensions of Berezin number inequalities on operators* (`arXiv:2301.06603v1`), under
standard Lean axioms:

* Refinement of the Cauchy–Schwarz inequality and Buzano's inequality
  (`schwarz_refinement`, `buzano_inequality`).
* Proposition 3.8 (`norm_berezinSymbol_rpow_two_mul_le`, `proposition3_8`) and Remark 3.9
  (`remark3_9`): upper bounds on $\mathbf{ber}^{2r}(T)$ in terms of $\mathbf{ber}^r(T^2)$ and
  $\|T\|^{2r}$.
* Theorem 3.10 (`theorem3_10`): functional-calculus power bound on $\mathbf{ber}^{2r}(T)$ via
  Kato's inequality, Young's inequality, and the Hölder–McCarthy inequality.
* Dragomir's vector inequality (`dragomir_vector_ineq`, `dragomir_vector_norm_sq_le`).
* Theorem 3.11 counterexample and sharp repairs:
  * Counterexample (`theorem3_11_counterexample`, `theorem3_11_not_true`) showing that the literal
    operator-norm inequality with $\mathbf{ber}^2(T)$ fails on `EuclideanSpace ℂ (Fin 2)`.
  * Sharp Repair A (`theorem3_11_berezinNorm`, `theorem3_11_berezinNorm_opNorm`): the valid
    Berezin-norm inequality $\|T\|_{\mathrm{ber}}^2 \le \dots$.
  * Sharp Repair B (`theorem3_11_numericalRadius`): the valid operator-norm inequality with the
    numerical radius $w(T)^2$ replacing $\mathbf{ber}^2(T)$.
* Joint non-vacuity witness (`section3_part2_nonvacuity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06603

open scoped ComplexConjugate ENNReal InnerProductSpace Real
open ContinuousLinearMap

/-! ### 1. Refinement of Cauchy–Schwarz and Buzano's Inequality -/

section SchwarzAndBuzano

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Refinement of the Cauchy–Schwarz inequality: for vectors $a, b, e \in \mathcal{H}$ with
$\|e\| = 1$,
$|\langle a, b \rangle| \le |\langle a, b \rangle - \langle a, e \rangle \langle e, b \rangle|
+ |\langle a, e \rangle \langle e, b \rangle| \le \|a\| \|b\|$. -/
theorem schwarz_refinement (a b e : E) (he : ‖e‖ = 1) :
    ‖⟪a, b⟫_ℂ‖ ≤ ‖⟪a, b⟫_ℂ - ⟪a, e⟫_ℂ * ⟪e, b⟫_ℂ‖ + ‖⟪a, e⟫_ℂ * ⟪e, b⟫_ℂ‖ ∧
      ‖⟪a, b⟫_ℂ - ⟪a, e⟫_ℂ * ⟪e, b⟫_ℂ‖ + ‖⟪a, e⟫_ℂ * ⟪e, b⟫_ℂ‖ ≤ ‖a‖ * ‖b‖ := by
  refine ⟨?_, ?_⟩
  · simpa only [sub_add_cancel] using
      norm_add_le (⟪a, b⟫_ℂ - ⟪a, e⟫_ℂ * ⟪e, b⟫_ℂ) (⟪a, e⟫_ℂ * ⟪e, b⟫_ℂ)
  · set a' : E := a - ⟪e, a⟫_ℂ • e
    set b' : E := b - ⟪e, b⟫_ℂ • e
    have hee : ⟪e, e⟫_ℂ = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, he]
      simp
    have hinner : ⟪a', b'⟫_ℂ = ⟪a, b⟫_ℂ - ⟪a, e⟫_ℂ * ⟪e, b⟫_ℂ := by
      simp only [a', b', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        hee, mul_one, inner_conj_symm]
      ring
    have ha_sq : ‖a'‖ ^ 2 + ‖⟪a, e⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2 := by
      have hre : RCLike.re ⟪a, ⟪e, a⟫_ℂ • e⟫_ℂ = ‖⟪a, e⟫_ℂ‖ ^ 2 := by
        rw [inner_smul_right, ← inner_conj_symm e a]
        change (starRingEnd ℂ ⟪a, e⟫_ℂ * ⟪a, e⟫_ℂ).re = ‖⟪a, e⟫_ℂ‖ ^ 2
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hnorm_smul : ‖⟪e, a⟫_ℂ • e‖ ^ 2 = ‖⟪a, e⟫_ℂ‖ ^ 2 := by
        rw [norm_smul, he, mul_one, norm_inner_symm]
      have hsub := norm_sub_sq (𝕜 := ℂ) a (⟪e, a⟫_ℂ • e)
      rw [hre, hnorm_smul] at hsub
      linarith
    have hb_sq : ‖b'‖ ^ 2 + ‖⟪e, b⟫_ℂ‖ ^ 2 = ‖b‖ ^ 2 := by
      have hre : RCLike.re ⟪b, ⟪e, b⟫_ℂ • e⟫_ℂ = ‖⟪e, b⟫_ℂ‖ ^ 2 := by
        rw [inner_smul_right, ← inner_conj_symm b e]
        change (⟪e, b⟫_ℂ * starRingEnd ℂ ⟪e, b⟫_ℂ).re = ‖⟪e, b⟫_ℂ‖ ^ 2
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hnorm_smul : ‖⟪e, b⟫_ℂ • e‖ ^ 2 = ‖⟪e, b⟫_ℂ‖ ^ 2 := by
        rw [norm_smul, he, mul_one]
      have hsub := norm_sub_sq (𝕜 := ℂ) b (⟪e, b⟫_ℂ • e)
      rw [hre, hnorm_smul] at hsub
      linarith
    have hcs : ‖⟪a', b'⟫_ℂ‖ ≤ ‖a'‖ * ‖b'‖ := norm_inner_le_norm a' b'
    rw [hinner] at hcs
    have hmul_le : ‖a'‖ * ‖b'‖ + ‖⟪a, e⟫_ℂ‖ * ‖⟪e, b⟫_ℂ‖ ≤ ‖a‖ * ‖b‖ := by
      have hsq : (‖a'‖ * ‖b'‖ + ‖⟪a, e⟫_ℂ‖ * ‖⟪e, b⟫_ℂ‖) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
        have hdiff : (‖a'‖ ^ 2 + ‖⟪a, e⟫_ℂ‖ ^ 2) * (‖b'‖ ^ 2 + ‖⟪e, b⟫_ℂ‖ ^ 2) -
            (‖a'‖ * ‖b'‖ + ‖⟪a, e⟫_ℂ‖ * ‖⟪e, b⟫_ℂ‖) ^ 2 =
            (‖a'‖ * ‖⟪e, b⟫_ℂ‖ - ‖⟪a, e⟫_ℂ‖ * ‖b'‖) ^ 2 := by ring
        rw [ha_sq, hb_sq] at hdiff
        nlinarith [sq_nonneg (‖a'‖ * ‖⟪e, b⟫_ℂ‖ - ‖⟪a, e⟫_ℂ‖ * ‖b'‖)]
      have hX : 0 ≤ ‖a'‖ * ‖b'‖ + ‖⟪a, e⟫_ℂ‖ * ‖⟪e, b⟫_ℂ‖ := by positivity
      have hY : 0 ≤ ‖a‖ * ‖b‖ := by positivity
      nlinarith
    rw [norm_mul]
    linarith

/-- Buzano's inequality: for vectors $a, b, e \in \mathcal{H}$ with $\|e\| \le 1$,
$|\langle a, e \rangle \langle e, b \rangle| \le \frac{1}{2}(\|a\|\|b\| + |\langle a, b \rangle|)$.
-/
theorem buzano_inequality (a b e : E) (he : ‖e‖ ≤ 1) :
    ‖⟪a, e⟫_ℂ * ⟪e, b⟫_ℂ‖ ≤ (1 / 2 : ℝ) * (‖a‖ * ‖b‖ + ‖⟪a, b⟫_ℂ‖) := by
  have hb := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := ℂ) a b e
  have he2 : ‖e‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg e]
  have hnonneg : 0 ≤ (‖a‖ * ‖b‖ + ‖⟪a, b⟫_ℂ‖) / 2 := by positivity
  calc ‖⟪a, e⟫_ℂ * ⟪e, b⟫_ℂ‖
      ≤ (‖a‖ * ‖b‖ + ‖⟪a, b⟫_ℂ‖) / 2 * ‖e‖ ^ 2 := hb
    _ ≤ (‖a‖ * ‖b‖ + ‖⟪a, b⟫_ℂ‖) / 2 * 1 := mul_le_mul_of_nonneg_left he2 hnonneg
    _ = (1 / 2 : ℝ) * (‖a‖ * ‖b‖ + ‖⟪a, b⟫_ℂ‖) := by ring

end SchwarzAndBuzano

/-! ### 2. Proposition 3.8, Remark 3.9, and Theorem 3.10 -/

section PowerBounds

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H Ω ℂ]

/-- Pointwise Buzano-based power inequality for the Berezin symbol: for any bounded operator $T$,
$r \ge 1$, and $\lambda \in \Omega$,
$|\widetilde{T}(\lambda)|^{2r} \le \frac{1}{2}(\|T \hat{k}_\lambda\|^r \|T^* \hat{k}_\lambda\|^r
+ |\widetilde{T^2}(\lambda)|^r)$. -/
theorem norm_berezinSymbol_rpow_two_mul_le (T : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r) (x : Ω) :
    ‖berezinSymbol T x‖ ^ (2 * r) ≤
      (1 / 2 : ℝ) * (‖T (normalizedKernel H x)‖ ^ r * ‖T.adjoint (normalizedKernel H x)‖ ^ r +
        ‖berezinSymbol (T ^ 2) x‖ ^ r) := by
  set e : H := normalizedKernel H x
  have he : ‖e‖ ≤ 1 := norm_normalizedKernel_le_one (H := H) x
  have hb := buzano_inequality (T e) (T.adjoint e) e he
  have hlhs : ‖⟪T e, e⟫_ℂ * ⟪e, T.adjoint e⟫_ℂ‖ = ‖berezinSymbol T x‖ ^ 2 := by
    rw [norm_mul, adjoint_inner_right, norm_inner_symm (T e) e, berezinSymbol_apply, sq]
  have hrhs_inner : ‖⟪T e, T.adjoint e⟫_ℂ‖ = ‖berezinSymbol (T ^ 2) x‖ := by
    rw [adjoint_inner_right, norm_inner_symm, berezinSymbol_apply, pow_two, mul_apply_eq_comp]
  rw [hlhs, hrhs_inner] at hb
  have h1 := (rpow_mul_rpow_le_weighted_add_le_rpow
    (mul_nonneg (norm_nonneg (T e)) (norm_nonneg (T.adjoint e)))
    (norm_nonneg (berezinSymbol (T ^ 2) x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hr).2
  have hhalf_eq : (1 / 2 : ℝ) * (‖T e‖ * ‖T.adjoint e‖) +
      (1 - 1 / 2 : ℝ) * ‖berezinSymbol (T ^ 2) x‖ =
      (1 / 2 : ℝ) * (‖T e‖ * ‖T.adjoint e‖ + ‖berezinSymbol (T ^ 2) x‖) := by ring
  have hrhs_eq : (1 / 2 : ℝ) * (‖T e‖ * ‖T.adjoint e‖) ^ r +
      (1 - 1 / 2 : ℝ) * ‖berezinSymbol (T ^ 2) x‖ ^ r =
      (1 / 2 : ℝ) * (‖T e‖ ^ r * ‖T.adjoint e‖ ^ r + ‖berezinSymbol (T ^ 2) x‖ ^ r) := by
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    ring
  rw [hhalf_eq, hrhs_eq] at h1
  have hstep : ‖berezinSymbol T x‖ ^ 2 ≤
      ((1 / 2 : ℝ) * (‖T e‖ ^ r * ‖T.adjoint e‖ ^ r + ‖berezinSymbol (T ^ 2) x‖ ^ r)) ^ (1 / r) :=
    hb.trans h1
  have hr_pos : 0 < r := by linarith
  have hC_nonneg : 0 ≤ (1 / 2 : ℝ) *
      (‖T e‖ ^ r * ‖T.adjoint e‖ ^ r + ‖berezinSymbol (T ^ 2) x‖ ^ r) := by positivity
  have hrpow := Real.rpow_le_rpow (sq_nonneg ‖berezinSymbol T x‖) hstep hr_pos.le
  rw [← Real.rpow_mul hC_nonneg, one_div_mul_cancel hr_pos.ne', Real.rpow_one] at hrpow
  have hlhs_rpow : (‖berezinSymbol T x‖ ^ 2) ^ r = ‖berezinSymbol T x‖ ^ (2 * r) := by
    rw [← Real.rpow_natCast ‖berezinSymbol T x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rwa [hlhs_rpow] at hrpow

/-- Proposition 3.8: for any $T \in \mathcal{B}(\mathcal{H})$ and $r \ge 1$,
$\mathbf{ber}^{2r}(T) \le \frac{1}{2}(\mathbf{ber}^r(T^2) + \|T\|^{2r})$. -/
theorem proposition3_8 (T : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r) :
    (berezinNumber T) ^ (2 * r) ≤
      (1 / 2 : ℝ) * ((berezinNumber (T ^ 2)) ^ r + ‖T‖ ^ (2 * r)) := by
  have hr_pos : 0 < r := by linarith
  have h2r_pos : 0 < 2 * r := by linarith
  set C : ℝ := (1 / 2 : ℝ) * ((berezinNumber (T ^ 2)) ^ r + ‖T‖ ^ (2 * r))
  have hC_nonneg : 0 ≤ C := by
    have h1 : 0 ≤ (berezinNumber (T ^ 2)) ^ r := Real.rpow_nonneg (berezinNumber_nonneg _) r
    have h2 : 0 ≤ ‖T‖ ^ (2 * r) := Real.rpow_nonneg (norm_nonneg T) (2 * r)
    positivity
  have hpt : ∀ x : Ω, ‖berezinSymbol T x‖ ≤ C ^ (1 / (2 * r)) := by
    intro x
    have h1 := norm_berezinSymbol_rpow_two_mul_le T hr x
    have hTe : ‖T (normalizedKernel H x)‖ ^ r ≤ ‖T‖ ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_apply_normalizedKernel_le_opNorm T x) hr_pos.le
    have hTadj : ‖T.adjoint (normalizedKernel H x)‖ ^ r ≤ ‖T‖ ^ r := by
      have hle := norm_apply_normalizedKernel_le_opNorm T.adjoint x
      rw [LinearIsometryEquiv.norm_map] at hle
      exact Real.rpow_le_rpow (norm_nonneg _) hle hr_pos.le
    have hmul : ‖T (normalizedKernel H x)‖ ^ r * ‖T.adjoint (normalizedKernel H x)‖ ^ r ≤
        ‖T‖ ^ (2 * r) := by
      calc ‖T (normalizedKernel H x)‖ ^ r * ‖T.adjoint (normalizedKernel H x)‖ ^ r
          ≤ ‖T‖ ^ r * ‖T‖ ^ r :=
            mul_le_mul hTe hTadj (Real.rpow_nonneg (norm_nonneg _) r)
              (Real.rpow_nonneg (norm_nonneg _) r)
        _ = (‖T‖ * ‖T‖) ^ r := (Real.mul_rpow (norm_nonneg T) (norm_nonneg T)).symm
        _ = (‖T‖ ^ (2 : ℕ)) ^ r := by rw [sq]
        _ = ‖T‖ ^ (2 * r) := by
            rw [← Real.rpow_natCast ‖T‖ 2, ← Real.rpow_mul (norm_nonneg T)]
            norm_num
    have hT2 : ‖berezinSymbol (T ^ 2) x‖ ^ r ≤ (berezinNumber (T ^ 2)) ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_berezinSymbol_le_berezinNumber (T ^ 2) x) hr_pos.le
    have hbound : ‖berezinSymbol T x‖ ^ (2 * r) ≤ C := by
      calc ‖berezinSymbol T x‖ ^ (2 * r)
          ≤ (1 / 2 : ℝ) * (‖T (normalizedKernel H x)‖ ^ r *
              ‖T.adjoint (normalizedKernel H x)‖ ^ r + ‖berezinSymbol (T ^ 2) x‖ ^ r) := h1
        _ ≤ (1 / 2 : ℝ) * (‖T‖ ^ (2 * r) + (berezinNumber (T ^ 2)) ^ r) := by linarith
        _ = C := by ring
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) (2 * r)) hbound
      (by positivity : 0 ≤ 1 / (2 * r))
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h2r_pos.ne', Real.rpow_one] at hrpow
    exact hrpow
  have hber : berezinNumber T ≤ C ^ (1 / (2 * r)) :=
    (berezinNumber_le_iff (Real.rpow_nonneg hC_nonneg _)).mpr hpt
  have hfinal := Real.rpow_le_rpow (berezinNumber_nonneg T) hber h2r_pos.le
  rwa [← Real.rpow_mul hC_nonneg, one_div_mul_cancel h2r_pos.ne', Real.rpow_one] at hfinal

/-- Remark 3.9: the chain of upper bounds
$\mathbf{ber}^{2r}(T) \le \frac{1}{2}(\mathbf{ber}^r(T^2) + \|T\|^{2r})
\le \frac{1}{2}(\|T\|^{2r} + \|T\|^{2r}) \le \|T\|^{2r}$ for $r \ge 1$. -/
theorem remark3_9 (T : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r) :
    (berezinNumber T) ^ (2 * r) ≤
        (1 / 2 : ℝ) * ((berezinNumber (T ^ 2)) ^ r + ‖T‖ ^ (2 * r)) ∧
      (1 / 2 : ℝ) * ((berezinNumber (T ^ 2)) ^ r + ‖T‖ ^ (2 * r)) ≤
        (1 / 2 : ℝ) * (‖T‖ ^ (2 * r) + ‖T‖ ^ (2 * r)) ∧
      (1 / 2 : ℝ) * (‖T‖ ^ (2 * r) + ‖T‖ ^ (2 * r)) ≤ ‖T‖ ^ (2 * r) := by
  refine ⟨proposition3_8 T hr, ?_, by linarith⟩
  have hr_pos : 0 < r := by linarith
  have hT2_le : berezinNumber (T ^ 2) ≤ ‖T‖ ^ 2 := by
    calc berezinNumber (T ^ 2)
        ≤ ‖T ^ 2‖ := berezinNumber_le_opNorm (T ^ 2)
      _ ≤ ‖T‖ ^ 2 := norm_pow_le' T (by norm_num)
  have hT2_rpow : (berezinNumber (T ^ 2)) ^ r ≤ ‖T‖ ^ (2 * r) := by
    calc (berezinNumber (T ^ 2)) ^ r
        ≤ (‖T‖ ^ 2) ^ r := Real.rpow_le_rpow (berezinNumber_nonneg _) hT2_le hr_pos.le
      _ = ‖T‖ ^ (2 * r) := by
          rw [← Real.rpow_natCast ‖T‖ 2, ← Real.rpow_mul (norm_nonneg T)]
          norm_num
  linarith

/-- Helper: functional-calculus power identity `(cfc (fun t ↦ f t ^ 2) A) ^ s = cfc (fun t ↦
f t ^ (2 * s)) A` for a positive operator `A ≥ 0`, nonnegative continuous `f` on `[0, ∞)`, and
`s ≥ 0`. -/
private theorem cfc_sq_rpow_eq_cfc_rpow {A : H →L[ℂ] H} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t)
    {s : ℝ} (hs : 0 ≤ s) :
    (cfc (fun t ↦ f t ^ 2) A) ^ s = cfc (fun t ↦ f t ^ (2 * s)) A := by
  have hspec : spectrum ℝ A ⊆ Set.Ici (0 : ℝ) := fun _ ht ↦ spectrum_nonneg_of_nonneg hA ht
  have hf2_cont : ContinuousOn (fun t : ℝ ↦ f t ^ 2) (spectrum ℝ A) :=
    (hf_cont.mono hspec).pow 2
  have hP_nonneg : 0 ≤ cfc (fun t ↦ f t ^ 2) A :=
    cfc_nonneg fun t _ ↦ sq_nonneg (f t)
  rw [CFC.rpow_eq_cfc_real hP_nonneg]
  have hpow_cont : ContinuousOn (fun u : ℝ ↦ u ^ s) ((fun t ↦ f t ^ 2) '' spectrum ℝ A) :=
    (Real.continuous_rpow_const hs).continuousOn
  rw [← cfc_comp (fun u : ℝ ↦ u ^ s) (fun t ↦ f t ^ 2) A (hg := hpow_cont) (hf := hf2_cont)]
  refine cfc_congr fun t ht ↦ ?_
  have hft : 0 ≤ f t := hf_nonneg t (hspec ht)
  change (f t ^ 2) ^ s = f t ^ (2 * s)
  rw [← Real.rpow_natCast (f t) 2, ← Real.rpow_mul hft]
  norm_num

/-- Theorem 3.10: for any $T \in \mathcal{B}(\mathcal{H})$, nonnegative continuous functions
$f, g : [0, \infty) \to [0, \infty)$ satisfying $f(t) g(t) = t$, and exponents $r \ge 1$,
$p \ge q > 1$ with $\frac{1}{p} + \frac{1}{q} = 1$ and $qr \ge 2$,
$\mathbf{ber}^{2r}(T) \le \frac{1}{2}\left(\|T\|^{2r} + \mathbf{ber}\left(\frac{1}{p}
f^{pr}(|T^2|) + \frac{1}{q} g^{qr}(|(T^2)^*|)\right)\right)$. -/
theorem theorem3_10 (T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hfg : ∀ t ≥ 0, f t * g t = t)
    {r p q : ℝ} (hr : 1 ≤ r) (hq : 1 < q) (hqp : q ≤ p) (hpq : 1 / p + 1 / q = 1)
    (hqr : 2 ≤ q * r) :
    (berezinNumber T) ^ (2 * r) ≤
      (1 / 2 : ℝ) * (‖T‖ ^ (2 * r) +
        berezinNumber ((1 / p : ℝ) • cfc (fun t ↦ f t ^ (p * r)) (T ^ 2).modulus +
          (1 / q : ℝ) • cfc (fun t ↦ g t ^ (q * r)) ((T ^ 2).adjoint).modulus)) := by
  have hp : 1 < p := lt_of_lt_of_le hq hqp
  have hr_pos : 0 < r := by linarith
  have h2r_pos : 0 < 2 * r := by linarith
  have hqr2 : 1 ≤ q * r / 2 := by linarith
  have hpr2 : 1 ≤ p * r / 2 := by nlinarith
  set S : H →L[ℂ] H := T ^ 2
  set M : H →L[ℂ] H :=
    (1 / p : ℝ) • cfc (fun t ↦ f t ^ (p * r)) S.modulus +
      (1 / q : ℝ) • cfc (fun t ↦ g t ^ (q * r)) (S.adjoint).modulus
  set C : ℝ := (1 / 2 : ℝ) * (‖T‖ ^ (2 * r) + berezinNumber M)
  have hC_nonneg : 0 ≤ C := by
    have h1 : 0 ≤ ‖T‖ ^ (2 * r) := Real.rpow_nonneg (norm_nonneg T) (2 * r)
    have h2 : 0 ≤ berezinNumber M := berezinNumber_nonneg M
    positivity
  set P : H →L[ℂ] H := cfc (fun t ↦ f t ^ 2) S.modulus
  set Q : H →L[ℂ] H := cfc (fun t ↦ g t ^ 2) (S.adjoint).modulus
  have hP_nonneg : 0 ≤ P := cfc_nonneg fun t _ ↦ sq_nonneg (f t)
  have hQ_nonneg : 0 ≤ Q := cfc_nonneg fun t _ ↦ sq_nonneg (g t)
  have hP_rpow : P ^ (p * r / 2) = cfc (fun t ↦ f t ^ (p * r)) S.modulus := by
    have h := cfc_sq_rpow_eq_cfc_rpow S.modulus_nonneg hf_cont hf_nonneg
      (by linarith : 0 ≤ p * r / 2)
    have hexp : (2 : ℝ) * (p * r / 2) = p * r := by ring
    simpa [P, hexp] using h
  have hQ_rpow : Q ^ (q * r / 2) = cfc (fun t ↦ g t ^ (q * r)) (S.adjoint).modulus := by
    have h := cfc_sq_rpow_eq_cfc_rpow (S.adjoint).modulus_nonneg hg_cont hg_nonneg
      (by linarith : 0 ≤ q * r / 2)
    have hexp : (2 : ℝ) * (q * r / 2) = q * r := by ring
    simpa [Q, hexp] using h
  have hpt : ∀ x : Ω, ‖berezinSymbol T x‖ ≤ C ^ (1 / (2 * r)) := by
    intro x
    set e : H := normalizedKernel H x
    have he : ‖e‖ ≤ 1 := norm_normalizedKernel_le_one (H := H) x
    have hkato : ‖berezinSymbol S x‖ ≤
        √(RCLike.re ⟪e, P e⟫_ℂ * RCLike.re ⟪e, Q e⟫_ℂ) := by
      have hk := ContinuousLinearMap.norm_inner_le_sqrt_re_inner_cfc_modulus S hf_cont hg_cont
        hfg e e
      have hsym : ‖berezinSymbol S x‖ = ‖⟪S e, e⟫_ℂ‖ := by
        rw [berezinSymbol_apply, norm_inner_symm]
      have hreP : RCLike.re ⟪P e, e⟫_ℂ = RCLike.re ⟪e, P e⟫_ℂ := by
        rw [← inner_conj_symm (P e) e]
        exact Complex.conj_re _
      have hreQ : RCLike.re ⟪Q e, e⟫_ℂ = RCLike.re ⟪e, Q e⟫_ℂ := by
        rw [← inner_conj_symm (Q e) e]
        exact Complex.conj_re _
      rw [hsym]
      simpa only [P, Q, hreP, hreQ] using hk
    have ha_nonneg : 0 ≤ RCLike.re ⟪e, P e⟫_ℂ :=
      (nonneg_iff_isPositive.mp hP_nonneg).re_inner_nonneg_right e
    have hb_nonneg : 0 ≤ RCLike.re ⟪e, Q e⟫_ℂ :=
      (nonneg_iff_isPositive.mp hQ_nonneg).re_inner_nonneg_right e
    have hS_rpow : ‖berezinSymbol S x‖ ^ r ≤
        (RCLike.re ⟪e, P e⟫_ℂ) ^ (r / 2) * (RCLike.re ⟪e, Q e⟫_ℂ) ^ (r / 2) := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hkato hr_pos.le
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg ha_nonneg hb_nonneg),
        Real.mul_rpow ha_nonneg hb_nonneg] at h1
      have hhalf : (1 / 2 : ℝ) * r = r / 2 := by ring
      simpa only [hhalf] using h1
    have hyoung := (mul_le_young_le_rpow
      (Real.rpow_nonneg ha_nonneg (r / 2)) (Real.rpow_nonneg hb_nonneg (r / 2))
      le_rfl hp hq hpq).1
    rw [← Real.rpow_mul ha_nonneg, ← Real.rpow_mul hb_nonneg] at hyoung
    have hmul_p : r / 2 * p = p * r / 2 := by ring
    have hmul_q : r / 2 * q = q * r / 2 := by ring
    rw [hmul_p, hmul_q] at hyoung
    have hhmP : (RCLike.re ⟪e, P e⟫_ℂ) ^ (p * r / 2) ≤
        RCLike.re ⟪e, (P ^ (p * r / 2)) e⟫_ℂ := by
      have h1 := ContinuousLinearMap.re_inner_rpow_mul_norm_le hP_nonneg hpr2 e
      have hpos_Pr : 0 ≤ RCLike.re ⟪e, (P ^ (p * r / 2)) e⟫_ℂ :=
        (nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := P) (y := p * r / 2))).re_inner_nonneg_right
          e
      have hnorm_le : ‖e‖ ^ (2 * (p * r / 2 - 1)) ≤ 1 :=
        Real.rpow_le_one (norm_nonneg e) he (by linarith)
      calc (RCLike.re ⟪e, P e⟫_ℂ) ^ (p * r / 2)
          ≤ RCLike.re ⟪e, (P ^ (p * r / 2)) e⟫_ℂ * ‖e‖ ^ (2 * (p * r / 2 - 1)) := h1
        _ ≤ RCLike.re ⟪e, (P ^ (p * r / 2)) e⟫_ℂ * 1 :=
            mul_le_mul_of_nonneg_left hnorm_le hpos_Pr
        _ = RCLike.re ⟪e, (P ^ (p * r / 2)) e⟫_ℂ := mul_one _
    have hhmQ : (RCLike.re ⟪e, Q e⟫_ℂ) ^ (q * r / 2) ≤
        RCLike.re ⟪e, (Q ^ (q * r / 2)) e⟫_ℂ := by
      have h1 := ContinuousLinearMap.re_inner_rpow_mul_norm_le hQ_nonneg hqr2 e
      have hpos_Qr : 0 ≤ RCLike.re ⟪e, (Q ^ (q * r / 2)) e⟫_ℂ :=
        (nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := Q) (y := q * r / 2))).re_inner_nonneg_right
          e
      have hnorm_le : ‖e‖ ^ (2 * (q * r / 2 - 1)) ≤ 1 :=
        Real.rpow_le_one (norm_nonneg e) he (by linarith)
      calc (RCLike.re ⟪e, Q e⟫_ℂ) ^ (q * r / 2)
          ≤ RCLike.re ⟪e, (Q ^ (q * r / 2)) e⟫_ℂ * ‖e‖ ^ (2 * (q * r / 2 - 1)) := h1
        _ ≤ RCLike.re ⟪e, (Q ^ (q * r / 2)) e⟫_ℂ * 1 :=
            mul_le_mul_of_nonneg_left hnorm_le hpos_Qr
        _ = RCLike.re ⟪e, (Q ^ (q * r / 2)) e⟫_ℂ := mul_one _
    have hM_re : RCLike.re (berezinSymbol M x) =
        RCLike.re ⟪e, (P ^ (p * r / 2)) e⟫_ℂ / p +
          RCLike.re ⟪e, (Q ^ (q * r / 2)) e⟫_ℂ / q := by
      rw [berezinSymbol_apply]
      simp only [M, hP_rpow, hQ_rpow, add_apply, smul_apply, inner_add_right,
        ← Complex.coe_smul, inner_smul_right, map_add, RCLike.re_to_complex,
        Complex.re_ofReal_mul]
      change (1 / p) * (⟪e, (cfc (fun t ↦ f t ^ (p * r)) S.modulus) e⟫_ℂ).re +
          (1 / q) * (⟪e, (cfc (fun t ↦ g t ^ (q * r)) (S.adjoint).modulus) e⟫_ℂ).re =
        (⟪e, (cfc (fun t ↦ f t ^ (p * r)) S.modulus) e⟫_ℂ).re / p +
          (⟪e, (cfc (fun t ↦ g t ^ (q * r)) (S.adjoint).modulus) e⟫_ℂ).re / q
      ring
    have hS_le_berM : ‖berezinSymbol S x‖ ^ r ≤ berezinNumber M := by
      calc ‖berezinSymbol S x‖ ^ r
          ≤ (RCLike.re ⟪e, P e⟫_ℂ) ^ (p * r / 2) / p +
              (RCLike.re ⟪e, Q e⟫_ℂ) ^ (q * r / 2) / q := hS_rpow.trans hyoung
        _ ≤ RCLike.re ⟪e, (P ^ (p * r / 2)) e⟫_ℂ / p +
              RCLike.re ⟪e, (Q ^ (q * r / 2)) e⟫_ℂ / q :=
            add_le_add (div_le_div_of_nonneg_right hhmP (by linarith))
              (div_le_div_of_nonneg_right hhmQ (by linarith))
        _ = RCLike.re (berezinSymbol M x) := hM_re.symm
        _ ≤ ‖berezinSymbol M x‖ := Complex.re_le_norm _
        _ ≤ berezinNumber M := norm_berezinSymbol_le_berezinNumber M x
    have hTe : ‖T e‖ ^ r ≤ ‖T‖ ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_apply_normalizedKernel_le_opNorm T x) hr_pos.le
    have hTadj : ‖T.adjoint e‖ ^ r ≤ ‖T‖ ^ r := by
      have hle := norm_apply_normalizedKernel_le_opNorm T.adjoint x
      rw [LinearIsometryEquiv.norm_map] at hle
      exact Real.rpow_le_rpow (norm_nonneg _) hle hr_pos.le
    have hmul : ‖T e‖ ^ r * ‖T.adjoint e‖ ^ r ≤ ‖T‖ ^ (2 * r) := by
      calc ‖T e‖ ^ r * ‖T.adjoint e‖ ^ r
          ≤ ‖T‖ ^ r * ‖T‖ ^ r :=
            mul_le_mul hTe hTadj (Real.rpow_nonneg (norm_nonneg _) r)
              (Real.rpow_nonneg (norm_nonneg _) r)
        _ = (‖T‖ * ‖T‖) ^ r := (Real.mul_rpow (norm_nonneg T) (norm_nonneg T)).symm
        _ = (‖T‖ ^ (2 : ℕ)) ^ r := by rw [sq]
        _ = ‖T‖ ^ (2 * r) := by
            rw [← Real.rpow_natCast ‖T‖ 2, ← Real.rpow_mul (norm_nonneg T)]
            norm_num
    have hbound : ‖berezinSymbol T x‖ ^ (2 * r) ≤ C := by
      calc ‖berezinSymbol T x‖ ^ (2 * r)
          ≤ (1 / 2 : ℝ) * (‖T e‖ ^ r * ‖T.adjoint e‖ ^ r + ‖berezinSymbol S x‖ ^ r) :=
            norm_berezinSymbol_rpow_two_mul_le T hr x
        _ ≤ (1 / 2 : ℝ) * (‖T‖ ^ (2 * r) + berezinNumber M) := by linarith
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) (2 * r)) hbound
      (by positivity : 0 ≤ 1 / (2 * r))
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h2r_pos.ne', Real.rpow_one] at hrpow
    exact hrpow
  have hber : berezinNumber T ≤ C ^ (1 / (2 * r)) :=
    (berezinNumber_le_iff (Real.rpow_nonneg hC_nonneg _)).mpr hpt
  have hfinal := Real.rpow_le_rpow (berezinNumber_nonneg T) hber h2r_pos.le
  rwa [← Real.rpow_mul hC_nonneg, one_div_mul_cancel h2r_pos.ne', Real.rpow_one] at hfinal

end PowerBounds

/-! ### 3. Dragomir Vector Inequality and Theorem 3.11 (Counterexample and Sharp Repairs) -/

section DragomirAndTheorem3_11

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Dragomir's vector inequality: for any vectors $a, b \in \mathcal{H}$ and scalars
$\nu, t \in \mathbb{R}$,
$\|a\|^2 \|b\|^2 - ((1 - \nu) \mathrm{Im}\langle b, a \rangle + \nu \mathrm{Re}\langle b, a
\rangle)^2 \le (\nu \|tb - a\|^2 + (1 - \nu) \|itb - a\|^2) \|b\|^2$. -/
theorem dragomir_vector_ineq (a b : E) (ν t : ℝ) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 - ((1 - ν) * (⟪b, a⟫_ℂ).im + ν * (⟪b, a⟫_ℂ).re) ^ 2 ≤
      (ν * ‖(t : ℂ) • b - a‖ ^ 2 + (1 - ν) * ‖(Complex.I * (t : ℂ)) • b - a‖ ^ 2) * ‖b‖ ^ 2 := by
  have h1 : ‖(t : ℂ) • b - a‖ ^ 2 =
      t ^ 2 * ‖b‖ ^ 2 - 2 * t * (⟪b, a⟫_ℂ).re + ‖a‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ) ((t : ℂ) • b) a, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_left]
    have hre : RCLike.re (starRingEnd ℂ (t : ℂ) * ⟪b, a⟫_ℂ) = t * (⟪b, a⟫_ℂ).re := by
      simp [Complex.conj_ofReal]
    rw [hre]
    ring
  have h2 : ‖(Complex.I * (t : ℂ)) • b - a‖ ^ 2 =
      t ^ 2 * ‖b‖ ^ 2 - 2 * t * (⟪b, a⟫_ℂ).im + ‖a‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ) ((Complex.I * (t : ℂ)) • b) a, norm_smul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left]
    have hre : RCLike.re (starRingEnd ℂ (Complex.I * (t : ℂ)) * ⟪b, a⟫_ℂ) = t * (⟪b, a⟫_ℂ).im := by
      change ((starRingEnd ℂ (Complex.I * (t : ℂ))) * ⟪b, a⟫_ℂ).re = t * (⟪b, a⟫_ℂ).im
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hre]
    ring
  rw [h1, h2]
  have hsq : 0 ≤ (t * ‖b‖ ^ 2 - ((1 - ν) * (⟪b, a⟫_ℂ).im + ν * (⟪b, a⟫_ℂ).re)) ^ 2 := sq_nonneg _
  nlinarith

/-- Consequence of Dragomir's vector inequality: for $a, b \in \mathcal{H}$ and
$\nu, t \in \mathbb{R}$,
$\|a\|^2 \|b\|^2 \le ((1 - \nu)^2 + \nu^2) |\langle b, a \rangle|^2 + (\nu \|tb - a\|^2 +
(1 - \nu) \|itb - a\|^2) \|b\|^2$. -/
theorem dragomir_vector_norm_sq_le (a b : E) (ν t : ℝ) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤
      ((1 - ν) ^ 2 + ν ^ 2) * ‖⟪b, a⟫_ℂ‖ ^ 2 +
        (ν * ‖(t : ℂ) • b - a‖ ^ 2 + (1 - ν) * ‖(Complex.I * (t : ℂ)) • b - a‖ ^ 2) *
          ‖b‖ ^ 2 := by
  have h1 := dragomir_vector_ineq a b ν t
  have hnorm_sq : (⟪b, a⟫_ℂ).re ^ 2 + (⟪b, a⟫_ℂ).im ^ 2 = ‖⟪b, a⟫_ℂ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hcs : ((1 - ν) * (⟪b, a⟫_ℂ).im + ν * (⟪b, a⟫_ℂ).re) ^ 2 ≤
      ((1 - ν) ^ 2 + ν ^ 2) * ((⟪b, a⟫_ℂ).re ^ 2 + (⟪b, a⟫_ℂ).im ^ 2) := by
    nlinarith [sq_nonneg ((1 - ν) * (⟪b, a⟫_ℂ).re - ν * (⟪b, a⟫_ℂ).im)]
  rw [hnorm_sq] at hcs
  linarith

/-- Sharp Repair B of Theorem 3.11 (operator norm with numerical radius): for any bounded linear
operator $T$ on a complex inner product space, $\nu \in [0, 1]$, and $t \in \mathbb{R}$,
$\|T\|^2 \le ((1 - \nu)^2 + \nu^2) w(T)^2 + \nu \|T - tI\|^2 + (1 - \nu) \|T - itI\|^2$. -/
theorem theorem3_11_numericalRadius (T : E →L[ℂ] E) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) :
    ‖T‖ ^ 2 ≤
      ((1 - ν) ^ 2 + ν ^ 2) * T.numericalRadius ^ 2 +
        ν * ‖T - (t : ℂ) • (1 : E →L[ℂ] E)‖ ^ 2 +
        (1 - ν) * ‖T - (Complex.I * (t : ℂ)) • (1 : E →L[ℂ] E)‖ ^ 2 := by
  have hν₀ : 0 ≤ ν := hν.1
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
  set C : ℝ := ((1 - ν) ^ 2 + ν ^ 2) * T.numericalRadius ^ 2 +
    ν * ‖T - (t : ℂ) • (1 : E →L[ℂ] E)‖ ^ 2 +
    (1 - ν) * ‖T - (Complex.I * (t : ℂ)) • (1 : E →L[ℂ] E)‖ ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  have hnorm_le : ‖T‖ ≤ √C := by
    refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg C) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
      have hd := dragomir_vector_norm_sq_le (T x) x ν t
      have hinner : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ T.numericalRadius ^ 2 * (‖x‖ ^ 2) ^ 2 := by
        have h := T.norm_inner_apply_self_le_numericalRadius x
        have hsq := mul_self_le_mul_self (norm_nonneg _) h
        nlinarith [sq_nonneg (T.numericalRadius * ‖x‖ ^ 2)]
      have hsub1 : ‖(t : ℂ) • x - T x‖ ^ 2 ≤ ‖T - (t : ℂ) • (1 : E →L[ℂ] E)‖ ^ 2 * ‖x‖ ^ 2 := by
        have heq : ‖(t : ℂ) • x - T x‖ = ‖(T - (t : ℂ) • (1 : E →L[ℂ] E)) x‖ := by
          rw [sub_apply, smul_apply, one_apply_eq_self, norm_sub_rev]
        rw [heq]
        have h := (T - (t : ℂ) • (1 : E →L[ℂ] E)).le_opNorm x
        nlinarith [norm_nonneg ((T - (t : ℂ) • (1 : E →L[ℂ] E)) x),
          norm_nonneg (T - (t : ℂ) • (1 : E →L[ℂ] E)), norm_nonneg x]
      have hsub2 : ‖(Complex.I * (t : ℂ)) • x - T x‖ ^ 2 ≤
          ‖T - (Complex.I * (t : ℂ)) • (1 : E →L[ℂ] E)‖ ^ 2 * ‖x‖ ^ 2 := by
        have heq : ‖(Complex.I * (t : ℂ)) • x - T x‖ =
            ‖(T - (Complex.I * (t : ℂ)) • (1 : E →L[ℂ] E)) x‖ := by
          rw [sub_apply, smul_apply, one_apply_eq_self, norm_sub_rev]
        rw [heq]
        have h := (T - (Complex.I * (t : ℂ)) • (1 : E →L[ℂ] E)).le_opNorm x
        nlinarith [norm_nonneg ((T - (Complex.I * (t : ℂ)) • (1 : E →L[ℂ] E)) x),
          norm_nonneg (T - (Complex.I * (t : ℂ)) • (1 : E →L[ℂ] E)), norm_nonneg x]
      have hbound : ‖T x‖ ^ 2 * ‖x‖ ^ 2 ≤ (C * ‖x‖ ^ 2) * ‖x‖ ^ 2 := by
        have hcoeff : 0 ≤ (1 - ν) ^ 2 + ν ^ 2 := by positivity
        have h1 : ((1 - ν) ^ 2 + ν ^ 2) * ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤
            ((1 - ν) ^ 2 + ν ^ 2) * (T.numericalRadius ^ 2 * (‖x‖ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hinner hcoeff
        have h2 : ν * ‖(t : ℂ) • x - T x‖ ^ 2 ≤
            ν * (‖T - (t : ℂ) • (1 : E →L[ℂ] E)‖ ^ 2 * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsub1 hν₀
        have h3 : (1 - ν) * ‖(Complex.I * (t : ℂ)) • x - T x‖ ^ 2 ≤
            (1 - ν) * (‖T - (Complex.I * (t : ℂ)) • (1 : E →L[ℂ] E)‖ ^ 2 * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsub2 h1ν
        have h4 : (ν * ‖(t : ℂ) • x - T x‖ ^ 2 +
            (1 - ν) * ‖(Complex.I * (t : ℂ)) • x - T x‖ ^ 2) * ‖x‖ ^ 2 ≤
            (ν * (‖T - (t : ℂ) • (1 : E →L[ℂ] E)‖ ^ 2 * ‖x‖ ^ 2) +
              (1 - ν) * (‖T - (Complex.I * (t : ℂ)) • (1 : E →L[ℂ] E)‖ ^ 2 * ‖x‖ ^ 2)) *
              ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (add_le_add h2 h3) hx2_pos.le
        calc ‖T x‖ ^ 2 * ‖x‖ ^ 2
            ≤ ((1 - ν) ^ 2 + ν ^ 2) * (T.numericalRadius ^ 2 * (‖x‖ ^ 2) ^ 2) +
                (ν * (‖T - (t : ℂ) • (1 : E →L[ℂ] E)‖ ^ 2 * ‖x‖ ^ 2) +
                  (1 - ν) * (‖T - (Complex.I * (t : ℂ)) • (1 : E →L[ℂ] E)‖ ^ 2 * ‖x‖ ^ 2)) *
                  ‖x‖ ^ 2 := hd.trans (add_le_add h1 h4)
          _ = (C * ‖x‖ ^ 2) * ‖x‖ ^ 2 := by ring
      have hTx2 : ‖T x‖ ^ 2 ≤ (√C * ‖x‖) ^ 2 := by
        have hcancel : ‖T x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := le_of_mul_le_mul_right hbound hx2_pos
        rw [mul_pow, Real.sq_sqrt hC_nonneg]
        exact hcancel
      have hrhs_nonneg : 0 ≤ √C * ‖x‖ := mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)
      nlinarith [norm_nonneg (T x)]
  have hsq := mul_self_le_mul_self (norm_nonneg T) hnorm_le
  rwa [← sq, ← sq, Real.sq_sqrt hC_nonneg] at hsq

section BerezinNormRepair

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H Ω ℂ]

/-- Sharp Repair A of Theorem 3.11 (Berezin norm): for any $T \in \mathcal{B}(\mathcal{H})$,
$\nu \in [0, 1]$, and $t \in \mathbb{R}$,
$\|T\|_{\mathrm{ber}}^2 \le ((1 - \nu)^2 + \nu^2) \mathbf{ber}^2(T) +
\nu \|T - tI\|_{\mathrm{ber}}^2 + (1 - \nu) \|T - itI\|_{\mathrm{ber}}^2$. -/
theorem theorem3_11_berezinNorm (T : H →L[ℂ] H) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    berezinNorm T ^ 2 ≤
      ((1 - ν) ^ 2 + ν ^ 2) * berezinNumber T ^ 2 +
        ν * berezinNorm (T - (t : ℂ) • (1 : H →L[ℂ] H)) ^ 2 +
        (1 - ν) * berezinNorm (T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)) ^ 2 := by
  have hν₀ : 0 ≤ ν := hν.1
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
  set C : ℝ := ((1 - ν) ^ 2 + ν ^ 2) * berezinNumber T ^ 2 +
    ν * berezinNorm (T - (t : ℂ) • (1 : H →L[ℂ] H)) ^ 2 +
    (1 - ν) * berezinNorm (T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)) ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  have hber_le : berezinNorm T ≤ √C := by
    refine (berezinNorm_le_iff (Real.sqrt_nonneg C)).mpr fun x ↦ ?_
    set e : H := normalizedKernel H x
    have hsq_le : ‖T e‖ ^ 2 ≤ C := by
      rcases norm_normalizedKernel_eq_zero_or_one (H := H) x with h0 | h1
      · have he0 : e = 0 := norm_eq_zero.mp h0
        simp [he0, hC_nonneg]
      · have hd := dragomir_vector_norm_sq_le (T e) e ν t
        rw [h1, one_pow, mul_one, mul_one] at hd
        have hsym : ‖⟪e, T e⟫_ℂ‖ ^ 2 ≤ berezinNumber T ^ 2 := by
          have h := norm_berezinSymbol_le_berezinNumber T x
          rw [berezinSymbol_apply] at h
          nlinarith [norm_nonneg ⟪e, T e⟫_ℂ, berezinNumber_nonneg T]
        have hsub1 : ‖(t : ℂ) • e - T e‖ ^ 2 ≤
            berezinNorm (T - (t : ℂ) • (1 : H →L[ℂ] H)) ^ 2 := by
          have heq : ‖(t : ℂ) • e - T e‖ = ‖(T - (t : ℂ) • (1 : H →L[ℂ] H)) e‖ := by
            rw [sub_apply, smul_apply, one_apply_eq_self, norm_sub_rev]
          rw [heq]
          have h := norm_apply_normalizedKernel_le_berezinNorm (T - (t : ℂ) • (1 : H →L[ℂ] H)) x
          nlinarith [norm_nonneg ((T - (t : ℂ) • (1 : H →L[ℂ] H)) e),
            berezinNorm_nonneg (T - (t : ℂ) • (1 : H →L[ℂ] H))]
        have hsub2 : ‖(Complex.I * (t : ℂ)) • e - T e‖ ^ 2 ≤
            berezinNorm (T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)) ^ 2 := by
          have heq : ‖(Complex.I * (t : ℂ)) • e - T e‖ =
              ‖(T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)) e‖ := by
            rw [sub_apply, smul_apply, one_apply_eq_self, norm_sub_rev]
          rw [heq]
          have h := norm_apply_normalizedKernel_le_berezinNorm
            (T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)) x
          nlinarith [norm_nonneg ((T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)) e),
            berezinNorm_nonneg (T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H))]
        have hcoeff : 0 ≤ (1 - ν) ^ 2 + ν ^ 2 := by positivity
        calc ‖T e‖ ^ 2
            ≤ ((1 - ν) ^ 2 + ν ^ 2) * ‖⟪e, T e⟫_ℂ‖ ^ 2 +
                (ν * ‖(t : ℂ) • e - T e‖ ^ 2 +
                  (1 - ν) * ‖(Complex.I * (t : ℂ)) • e - T e‖ ^ 2) := hd
          _ ≤ ((1 - ν) ^ 2 + ν ^ 2) * berezinNumber T ^ 2 +
                (ν * berezinNorm (T - (t : ℂ) • (1 : H →L[ℂ] H)) ^ 2 +
                  (1 - ν) * berezinNorm (T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hsym hcoeff)
              (add_le_add (mul_le_mul_of_nonneg_left hsub1 hν₀)
                (mul_le_mul_of_nonneg_left hsub2 h1ν))
          _ = C := by ring
    have hsq_sqrt : ‖T e‖ ^ 2 ≤ √C ^ 2 := by
      rwa [Real.sq_sqrt hC_nonneg]
    nlinarith [norm_nonneg (T e), Real.sqrt_nonneg C]
  have hsq := mul_self_le_mul_self (berezinNorm_nonneg T) hber_le
  rwa [← sq, ← sq, Real.sq_sqrt hC_nonneg] at hsq

/-- Sharp Repair A of Theorem 3.11 with operator-norm right-hand side:
$\|T\|_{\mathrm{ber}}^2 \le ((1 - \nu)^2 + \nu^2) \mathbf{ber}^2(T) +
\nu \|T - tI\|^2 + (1 - \nu) \|T - itI\|^2$. -/
theorem theorem3_11_berezinNorm_opNorm (T : H →L[ℂ] H) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) :
    berezinNorm T ^ 2 ≤
      ((1 - ν) ^ 2 + ν ^ 2) * berezinNumber T ^ 2 +
        ν * ‖T - (t : ℂ) • (1 : H →L[ℂ] H)‖ ^ 2 +
        (1 - ν) * ‖T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)‖ ^ 2 := by
  have hν₀ : 0 ≤ ν := hν.1
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
  have h1 := theorem3_11_berezinNorm T hν t
  have hb1 : berezinNorm (T - (t : ℂ) • (1 : H →L[ℂ] H)) ^ 2 ≤
      ‖T - (t : ℂ) • (1 : H →L[ℂ] H)‖ ^ 2 :=
    pow_le_pow_left₀ (berezinNorm_nonneg _) (berezinNorm_le_opNorm _) 2
  have hb2 : berezinNorm (T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)) ^ 2 ≤
      ‖T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)‖ ^ 2 :=
    pow_le_pow_left₀ (berezinNorm_nonneg _) (berezinNorm_le_opNorm _) 2
  calc berezinNorm T ^ 2
      ≤ ((1 - ν) ^ 2 + ν ^ 2) * berezinNumber T ^ 2 +
          ν * berezinNorm (T - (t : ℂ) • (1 : H →L[ℂ] H)) ^ 2 +
          (1 - ν) * berezinNorm (T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)) ^ 2 := h1
    _ ≤ ((1 - ν) ^ 2 + ν ^ 2) * berezinNumber T ^ 2 +
          ν * ‖T - (t : ℂ) • (1 : H →L[ℂ] H)‖ ^ 2 +
          (1 - ν) * ‖T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)‖ ^ 2 :=
        add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb1 hν₀))
          (mul_le_mul_of_nonneg_left hb2 h1ν)

end BerezinNormRepair

section Theorem3_11Counterexample

/-- Concrete counterexample refuting the literal statement of Theorem 3.11 on
`EuclideanSpace ℂ (Fin 2)`: taking the rank-one matrix $T = \begin{pmatrix} 1 & 1 \\ 1 & 1
\end{pmatrix}$ with $\nu = 1$ and $t = 1$ gives $\mathbf{ber}(T) = 1$, $\|T - I\| = 1$, and
$\|T\|^2 = 4 > 2 = ((1 - \nu)^2 + \nu^2)\mathbf{ber}^2(T) + \nu\|T - tI\|^2 +
(1 - \nu)\|T - itI\|^2$. -/
theorem theorem3_11_counterexample :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (ν t : ℝ),
      ν ∈ Set.Icc (0 : ℝ) 1 ∧
        ((1 - ν) ^ 2 + ν ^ 2) * berezinNumber T ^ 2 +
          ν * ‖T - (t : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2 +
          (1 - ν) * ‖T - (Complex.I * (t : ℂ)) •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2 < ‖T‖ ^ 2 := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let v : EuclideanSpace ℂ (Fin 2) := e0 + e1
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ v v
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he0_norm : ‖e0‖ = 1 := horth.1 0
  have he1_norm : ‖e1‖ = 1 := horth.1 1
  have h01 : ⟪e0, e1⟫_ℂ = 0 := horth.2 (by decide)
  have h10 : ⟪e1, e0⟫_ℂ = 0 := horth.2 (by decide)
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    have h := norm_add_sq (𝕜 := ℂ) e0 e1
    rw [he0_norm, he1_norm, h01] at h
    norm_num at h
    linarith
  have hnormT : ‖T‖ = 2 := by
    rw [InnerProductSpace.norm_rankOne, ← sq, hv_sq]
  have hberT : berezinNumber T = 1 := by
    apply le_antisymm
    · refine (berezinNumber_le_iff zero_le_one).mpr fun i ↦ ?_
      rw [berezinSymbol_apply, normalizedKernel_euclideanSpace]
      fin_cases i
      · change ‖⟪e0, T e0⟫_ℂ‖ ≤ 1
        have hTe0 : T e0 = v := by
          simp only [T, InnerProductSpace.rankOne_apply, v, inner_add_left,
            inner_self_eq_norm_sq_to_K, he0_norm, h10]
          norm_num
        rw [hTe0]
        simp only [v, inner_add_right, inner_self_eq_norm_sq_to_K, he0_norm, h01]
        norm_num
      · change ‖⟪e1, T e1⟫_ℂ‖ ≤ 1
        have hTe1 : T e1 = v := by
          simp only [T, InnerProductSpace.rankOne_apply, v, inner_add_left,
            inner_self_eq_norm_sq_to_K, he1_norm, h01]
          norm_num
        rw [hTe1]
        simp only [v, inner_add_right, inner_self_eq_norm_sq_to_K, he1_norm, h10]
        norm_num
    · have hle := norm_berezinSymbol_le_berezinNumber T (0 : Fin 2)
      rw [berezinSymbol_apply, normalizedKernel_euclideanSpace] at hle
      change 1 ≤ berezinNumber T
      have hTe0 : T e0 = v := by
        simp only [T, InnerProductSpace.rankOne_apply, v, inner_add_left,
          inner_self_eq_norm_sq_to_K, he0_norm, h10]
        norm_num
      have hval : ‖⟪e0, T e0⟫_ℂ‖ = 1 := by
        rw [hTe0]
        simp only [v, inner_add_right, inner_self_eq_norm_sq_to_K, he0_norm, h01]
        norm_num
      linarith
  have hnorm_sub : ‖T - (1 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤
      1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hinner_v : ⟪v, x⟫_ℂ = x.ofLp 0 + x.ofLp 1 := by
      simp only [v, e0, e1, inner_add_left, EuclideanSpace.inner_single_left, map_one, one_mul]
    have hcoord0 : ((T - (1 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) x).ofLp 0 = x.ofLp 1 := by
      simp only [sub_apply, one_smul, T, InnerProductSpace.rankOne_apply,
        hinner_v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simp [v, e0, e1]
    have hcoord1 : ((T - (1 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) x).ofLp 1 = x.ofLp 0 := by
      simp only [sub_apply, one_smul, T, InnerProductSpace.rankOne_apply,
        hinner_v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simp [v, e0, e1]
    have hsq_eq : ‖(T - (1 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        hcoord0, hcoord1, add_comm]
    nlinarith [norm_nonneg ((T - (1 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2))) x), norm_nonneg x]
  refine ⟨T, 1, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  have hsub_sq : ‖T - (1 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (T - (1 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2)))]
  rw [one_smul] at hsub_sq
  rw [hberT, hnormT]
  norm_num
  linarith

/-- Formal refutation of the universal literal statement of Theorem 3.11 (under all Section 1
standing assumptions: nonempty domain $\Omega$ and non-vanishing reproducing kernels
$k_\lambda \ne 0$). -/
theorem theorem3_11_not_true :
    ¬ (∀ (H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [RKHS ℂ H Ω ℂ] [Nonempty Ω],
        (∀ x : Ω, reproducingKernelVec H x ≠ 0) →
        ∀ (T : H →L[ℂ] H) (ν : ℝ), ν ∈ Set.Icc (0 : ℝ) 1 → ∀ t : ℝ,
        ‖T‖ ^ 2 ≤ ((1 - ν) ^ 2 + ν ^ 2) * berezinNumber T ^ 2 +
          ν * ‖T - (t : ℂ) • (1 : H →L[ℂ] H)‖ ^ 2 +
          (1 - ν) * ‖T - (Complex.I * (t : ℂ)) • (1 : H →L[ℂ] H)‖ ^ 2) := by
  intro hall
  rcases theorem3_11_counterexample with ⟨T, ν, t, hν, hlt⟩
  have hker : ∀ i : Fin 2, reproducingKernelVec (EuclideanSpace ℂ (Fin 2)) i ≠ 0 := fun i ↦ by
    intro h0
    have hn := norm_reproducingKernelVec_euclideanSpace i
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hle := hall (EuclideanSpace ℂ (Fin 2)) (Fin 2) hker T ν hν t
  linarith

end Theorem3_11Counterexample

end DragomirAndTheorem3_11

/-! ### 4. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity witness instantiating Proposition 3.8, Theorem 3.10, and both sharp repairs
of Theorem 3.11 on a nonzero, non-normal operator $T$ on `EuclideanSpace ℂ (Fin 2)` with strictly
positive Berezin number and Berezin norm. -/
theorem section3_part2_nonvacuity :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      T ≠ 0 ∧
      T.adjoint ∘L T ≠ T ∘L T.adjoint ∧
      0 < berezinNumber T ∧
      0 < berezinNorm T ∧
      (berezinNumber T) ^ (2 * (2 : ℝ)) ≤
        (1 / 2 : ℝ) * ((berezinNumber (T ^ 2)) ^ (2 : ℝ) + ‖T‖ ^ (2 * (2 : ℝ))) ∧
      (berezinNumber T) ^ (2 * (2 : ℝ)) ≤
        (1 / 2 : ℝ) * (‖T‖ ^ (2 * (2 : ℝ)) +
          berezinNumber ((1 / (2 : ℝ) : ℝ) •
              cfc (fun t : ℝ ↦ (t ^ (1 / 2 : ℝ)) ^ ((2 : ℝ) * 2)) (T ^ 2).modulus +
            (1 / (2 : ℝ) : ℝ) •
              cfc (fun t : ℝ ↦ (t ^ (1 / 2 : ℝ)) ^ ((2 : ℝ) * 2)) ((T ^ 2).adjoint).modulus)) ∧
      berezinNorm T ^ 2 ≤
        ((1 - (1 / 2 : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ 2) * berezinNumber T ^ 2 +
          (1 / 2 : ℝ) * berezinNorm (T - (1 : ℂ) •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ^ 2 +
          (1 - (1 / 2 : ℝ)) * berezinNorm (T - (Complex.I * (1 : ℂ)) •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ^ 2 ∧
      ‖T‖ ^ 2 ≤
        ((1 - (1 / 2 : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ 2) * T.numericalRadius ^ 2 +
          (1 / 2 : ℝ) * ‖T - (1 : ℂ) •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2 +
          (1 - (1 / 2 : ℝ)) * ‖T - (Complex.I * (1 : ℂ)) •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ^ 2 := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e0 e1
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) + J
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he0_norm : ‖e0‖ = 1 := horth.1 0
  have he1_norm : ‖e1‖ = 1 := horth.1 1
  have h10 : ⟪e1, e0⟫_ℂ = 0 := horth.2 (by decide)
  have hTe0 : T e0 = e0 := by
    simp only [T, J, add_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply]
    rw [h10, zero_smul, add_zero]
  have hber_pos : 0 < berezinNumber T := by
    have hle := norm_berezinSymbol_le_berezinNumber T (0 : Fin 2)
    rw [berezinSymbol_apply, normalizedKernel_euclideanSpace] at hle
    change ‖⟪e0, T e0⟫_ℂ‖ ≤ berezinNumber T at hle
    rw [hTe0, inner_self_eq_norm_sq_to_K, he0_norm] at hle
    norm_num at hle
    linarith
  have hbnorm_pos : 0 < berezinNorm T :=
    lt_of_lt_of_le hber_pos (berezinNumber_le_berezinNorm T)
  have hT_ne : T ≠ 0 := by
    intro h0
    rw [h0, berezinNumber_zero] at hber_pos
    exact lt_irrefl 0 hber_pos
  have hnonnormal : T.adjoint ∘L T ≠ T ∘L T.adjoint := by
    intro heq
    have happ := DFunLike.congr_fun heq e0
    have hadj_J : J.adjoint = InnerProductSpace.rankOne ℂ e1 e0 := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left]
      simp only [J, InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
        inner_conj_symm]
      ring
    have hadj_one :
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint = 1 := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left]
      simp
    have hTadj_e0 : T.adjoint e0 = e0 + e1 := by
      simp only [T, map_add, hadj_one, hadj_J, add_apply, one_apply_eq_self,
        InnerProductSpace.rankOne_apply]
      rw [inner_self_eq_norm_sq_to_K, he0_norm]
      simp
    have hTe1 : T e1 = e1 + e0 := by
      simp only [T, J, add_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply]
      rw [inner_self_eq_norm_sq_to_K, he1_norm]
      simp
    have hlhs : (T.adjoint ∘L T) e0 = e0 + e1 := by
      rw [comp_apply, hTe0, hTadj_e0]
    have hrhs : (T ∘L T.adjoint) e0 = e0 + (e1 + e0) := by
      rw [comp_apply, hTadj_e0, map_add, hTe0, hTe1]
    rw [hlhs, hrhs] at happ
    have hcoord := congr_arg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 0) happ
    simp [e0, e1] at hcoord
  have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (Set.Ici 0) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousOn
  have hf_nonneg : ∀ t : ℝ, t ≥ 0 → 0 ≤ t ^ (1 / 2 : ℝ) := fun t ht ↦ Real.rpow_nonneg ht _
  have hfg : ∀ t : ℝ, t ≥ 0 → t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
    intro t ht
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt ht]
  have hν : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨T, hT_ne, hnonnormal, hber_pos, hbnorm_pos,
    proposition3_8 T (by norm_num),
    theorem3_10 T hf_cont hf_cont hf_nonneg hf_nonneg hfg
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    theorem3_11_berezinNorm T hν 1,
    theorem3_11_numericalRadius T hν 1⟩

end NonVacuity

end Papers.arxiv_2301_06603
