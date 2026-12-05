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

public import Papers.arxiv_2302_12613.FiniteDimFundamental

/-!
# Basic Reproduction Number and Threshold Stability for Finite-Dimensional FDEs

Formalization of the next-generation matrix $\hat{F}\hat{V}^{-1}$, the basic reproduction number
$\mathcal{R}_0 = r(\hat{F}\hat{V}^{-1})$, **Theorem 2.2**, **Theorem 2.3**,
and **Remarks 2.1–2.2** for finite-dimensional autonomous linear FDEs $u'(t) = F(u_t) - V(u_t)$
in Section 2 of Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction Numbers for Autonomous
FDEs* (`arXiv:2302.12613v1`), under standard Lean axioms.

## Main declarations

* `fdeNextGenMatrix`, `fdeBasicReprodNumber`: next-generation matrix $\hat{F}\hat{V}^{-1}$ and
  basic reproduction number $\mathcal{R}_0 = r(\hat{F}\hat{V}^{-1})$ (`\eqref{ratio}`).
* `integral_extendCLM_internalEvolution_eq_nextGenMatrix_mulVec`: next-generation integral link
  $\int_0^\infty \widetilde{F}(\tilde{u}_t)\,dt = (\hat{F}\hat{V}^{-1}) x$.
* `fdeBasicReprodNumber_lt_one_iff`, `fdeBasicReprodNumber_eq_one_iff`,
  `one_lt_fdeBasicReprodNumber_iff`, `sign_fdeBasicReprodNumber_sub_one_eq`,
  `realSign_fdeBasicReprodNumber_sub_one_eq`: **Theorem 2.2**.
* `gelfandRadius_scaledFdeSemigroup_eq_one_iff`, `fdeStabilityModulus_scaled_eq_zero_iff`,
  `existsUnique_pos_gelfandRadius_scaledFdeSemigroup_eq_one`,
  `existsUnique_pos_fdeStabilityModulus_scaled_eq_zero`: **Theorem 2.3**.
* `sign_fdeBasicReprodNumber_sub_one_eq_ode`, `fdeBasicReprodNumber_zero_delay`,
  `fdeBasicReprodNumber_of_evalZero`: **Remarks 2.1 and 2.2**.
* `exists_delayed_fdeR0_witness`: concrete delayed $2$-compartment FDE witness jointly
  satisfying `(A1)`–`(A2)` with $\tau = 1$ and $\mathcal{R}_0 = 5 / 4 > 1$.

## Source correspondence

* `main.tex`, Section 2 (lines 270–367):
  assumptions `(A1)`–`(A2)`, `\eqref{ratio}`, Theorem 2.2, equation
  `\eqref{eqn2}`, Theorem 2.3, and Remarks 2.1–2.2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2302_12613

/-! ### Helper lemmas for `(A1)` and `(A2)` -/

section Assumptions

/-- If $F$ maps $C_+$ into $\mathbb{R}^m_+$ and $-V$ satisfies `(K)`, then $F - V$ satisfies
`(K)`. -/
theorem isQuasimonotoneK_sub_of_pos_of_isQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ) (hV : IsQuasimonotoneK hτ (-V)) :
    IsQuasimonotoneK hτ (F - V) := fun ϕ hϕ i hi ↦ by
  rw [sub_apply, Pi.sub_apply, sub_eq_add_neg]
  exact add_nonneg (hF ϕ hϕ i) (hV ϕ hϕ i hi)

/-- Positive operators preserve positivity under nonnegative scalar multiplication. -/
theorem nonneg_smul_of_pos {τ : ℝ} {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {F : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ) :
    ∀ ϕ, 0 ≤ ϕ → 0 ≤ (c • F) ϕ := fun ϕ hϕ i ↦
  mul_nonneg hc (hF ϕ hϕ i)

/-- Under `(A2)`, the constant-evaluation matrix $-\hat{V}$ is Metzler with
$s(-\hat{V}) < 0$. -/
theorem neg_constEvalMatrix_isMetzler_and_stabilityModulus_neg {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    [NeZero m] {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hV : IsQuasimonotoneK hτ (-V)) (hsV : fdeStabilityModulus hτ (-V) < 0) :
    (-constEvalMatrix V).IsMetzler ∧ matrixStabilityModulus (-constEvalMatrix V) < 0 := by
  have hmetz : (-constEvalMatrix V).IsMetzler := by
    rw [← constEvalMatrix_neg]
    exact isMetzler_constEvalMatrix_of_isQuasimonotoneK hτ hV
  have hstab : matrixStabilityModulus (-constEvalMatrix V) < 0 := by
    rw [← constEvalMatrix_neg]
    exact (fdeStabilityModulus_lt_zero_iff_of_isQuasimonotoneK hτ hV).mp hsV
  exact ⟨hmetz, hstab⟩

end Assumptions

/-! ### Next-generation matrix and basic reproduction number -/

section NextGenAndR0

/-- Next-generation matrix $\hat{F}\hat{V}^{-1}$ for the linear compartmental FDE
$u'(t) = F(u_t) - V(u_t)$. -/
def fdeNextGenMatrix {τ : ℝ} {m : ℕ}
    (F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  constEvalMatrix F * (constEvalMatrix V)⁻¹

theorem fdeNextGenMatrix_def {τ : ℝ} {m : ℕ}
    (F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    fdeNextGenMatrix F V = constEvalMatrix F * (constEvalMatrix V)⁻¹ := rfl

@[simp]
theorem fdeNextGenMatrix_smul_left {τ : ℝ} {m : ℕ} (c : ℝ)
    (F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    fdeNextGenMatrix (c • F) V = c • fdeNextGenMatrix F V := by
  rw [fdeNextGenMatrix, fdeNextGenMatrix, constEvalMatrix_smul, smul_mul_assoc]

/-- Basic reproduction number $\mathcal{R}_0 = r(\hat{F}\hat{V}^{-1})$ (`\eqref{ratio}`). -/
def fdeBasicReprodNumber {τ : ℝ} {m : ℕ}
    (F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : ℝ :=
  matrixSpectralRadius (fdeNextGenMatrix F V)

theorem fdeBasicReprodNumber_def {τ : ℝ} {m : ℕ}
    (F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    fdeBasicReprodNumber F V = matrixSpectralRadius (fdeNextGenMatrix F V) := rfl

theorem fdeBasicReprodNumber_nonneg {τ : ℝ} {m : ℕ}
    (F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    0 ≤ fdeBasicReprodNumber F V :=
  matrixSpectralRadius_nonneg _

/-- Scaling law $\mathcal{R}_0(\mu) = \mu^{-1} \mathcal{R}_0$ for $\mu > 0$ (`main.tex`
line 341). -/
theorem fdeBasicReprodNumber_smul_left {τ : ℝ} {m : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    fdeBasicReprodNumber (μ⁻¹ • F) V = μ⁻¹ * fdeBasicReprodNumber F V := by
  rw [fdeBasicReprodNumber, fdeBasicReprodNumber, fdeNextGenMatrix_smul_left,
    matrixSpectralRadius_smul, abs_of_pos (inv_pos.mpr hμ)]

/-- Under $s(-V) < 0$ ($m \ge 1$), the total new infection over $[0, \infty)$ produced by
initial distribution $x$ under internal evolution equals $(\hat{F}\hat{V}^{-1}) x$. -/
theorem integral_extendCLM_internalEvolution_eq_nextGenMatrix_mulVec {τ : ℝ} (hτ : 0 ≤ τ)
    {m : ℕ} [NeZero m] (F : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hs : fdeStabilityModulus hτ (-V) < 0)
    (x : Fin m → ℝ) :
    ∫ t in Ici 0, extendCLM F (fun θ ↦ internalEvolution hτ V x (t + θ.1)) =
      fdeNextGenMatrix F V *ᵥ x :=
  integral_extendCLM_internalEvolution_eq_mulVec hτ F hs x

/-- Under `(A1)` and `(A2)`, $\hat{V}$ is invertible with entrywise nonnegative inverse, and
$\hat{F}\hat{V}^{-1}$ is entrywise nonnegative. -/
theorem fdeNextGenMatrix_isEntrywiseNonneg {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    {F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ) (hV : IsQuasimonotoneK hτ (-V))
    (hsV : fdeStabilityModulus hτ (-V) < 0) :
    IsUnit (constEvalMatrix V) ∧ (constEvalMatrix V)⁻¹.IsEntrywiseNonneg ∧
      (fdeNextGenMatrix F V).IsEntrywiseNonneg := by
  obtain ⟨hmetz, hstab⟩ := neg_constEvalMatrix_isMetzler_and_stabilityModulus_neg hτ hV hsV
  obtain ⟨hunit, hinv_nn, -⟩ :=
    isUnit_and_inv_nonneg_of_neg_isMetzler_of_stabilityModulus_neg hmetz hstab
  exact ⟨hunit, hinv_nn, (constEvalMatrix_nonneg_of_positive hF).mul hinv_nn⟩

end NextGenAndR0

/-! ### Theorem 2.2 and Theorem 2.3 -/

section MainTheorems

variable {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
  {F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}

/-- **Theorem 2.2 (`\label{thm-1}`, `< 1` branch)**: under `(A1)`–`(A2)`,
$\mathcal{R}_0 < 1 \iff s(F - V) < 0$. -/
theorem fdeBasicReprodNumber_lt_one_iff (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ)
    (hV : IsQuasimonotoneK hτ (-V)) (hsV : fdeStabilityModulus hτ (-V) < 0) :
    fdeBasicReprodNumber F V < 1 ↔ fdeStabilityModulus hτ (F - V) < 0 := by
  obtain ⟨hmetz, hstab⟩ := neg_constEvalMatrix_isMetzler_and_stabilityModulus_neg hτ hV hsV
  have hFV : IsQuasimonotoneK hτ (F - V) := isQuasimonotoneK_sub_of_pos_of_isQuasimonotoneK hτ hF hV
  rw [fdeBasicReprodNumber, fdeNextGenMatrix,
    matrixSpectralRadius_mul_inv_lt_one_iff (constEvalMatrix_nonneg_of_positive hF) hmetz hstab,
    ← constEvalMatrix_sub, ← fdeStabilityModulus_lt_zero_iff_of_isQuasimonotoneK hτ hFV]

/-- **Theorem 2.2 (`\label{thm-1}`, `= 1` branch)**: under `(A1)`–`(A2)`,
$\mathcal{R}_0 = 1 \iff s(F - V) = 0$. -/
theorem fdeBasicReprodNumber_eq_one_iff (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ)
    (hV : IsQuasimonotoneK hτ (-V)) (hsV : fdeStabilityModulus hτ (-V) < 0) :
    fdeBasicReprodNumber F V = 1 ↔ fdeStabilityModulus hτ (F - V) = 0 := by
  obtain ⟨hmetz, hstab⟩ := neg_constEvalMatrix_isMetzler_and_stabilityModulus_neg hτ hV hsV
  have hFV : IsQuasimonotoneK hτ (F - V) := isQuasimonotoneK_sub_of_pos_of_isQuasimonotoneK hτ hF hV
  rw [fdeBasicReprodNumber, fdeNextGenMatrix,
    matrixSpectralRadius_mul_inv_eq_one_iff (constEvalMatrix_nonneg_of_positive hF) hmetz hstab,
    ← constEvalMatrix_sub, ← fdeStabilityModulus_eq_zero_iff_of_isQuasimonotoneK hτ hFV]

/-- **Theorem 2.2 (`\label{thm-1}`, `> 1` branch)**: under `(A1)`–`(A2)`,
$1 < \mathcal{R}_0 \iff 0 < s(F - V)$. -/
theorem one_lt_fdeBasicReprodNumber_iff (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ)
    (hV : IsQuasimonotoneK hτ (-V)) (hsV : fdeStabilityModulus hτ (-V) < 0) :
    1 < fdeBasicReprodNumber F V ↔ 0 < fdeStabilityModulus hτ (F - V) := by
  obtain ⟨hmetz, hstab⟩ := neg_constEvalMatrix_isMetzler_and_stabilityModulus_neg hτ hV hsV
  have hFV : IsQuasimonotoneK hτ (F - V) := isQuasimonotoneK_sub_of_pos_of_isQuasimonotoneK hτ hF hV
  rw [fdeBasicReprodNumber, fdeNextGenMatrix,
    one_lt_matrixSpectralRadius_mul_inv_iff (constEvalMatrix_nonneg_of_positive hF) hmetz hstab,
    ← constEvalMatrix_sub, ← zero_lt_fdeStabilityModulus_iff_of_isQuasimonotoneK hτ hFV]

/-- **Theorem 2.2 (`\label{thm-1}`, `SignType.sign` form)**: under `(A1)`–`(A2)`,
$\mathrm{sign}(\mathcal{R}_0 - 1) = \mathrm{sign}(s(F - V))$. -/
theorem sign_fdeBasicReprodNumber_sub_one_eq (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ)
    (hV : IsQuasimonotoneK hτ (-V)) (hsV : fdeStabilityModulus hτ (-V) < 0) :
    SignType.sign (fdeBasicReprodNumber F V - 1) =
      SignType.sign (fdeStabilityModulus hτ (F - V)) := by
  obtain ⟨hmetz, hstab⟩ := neg_constEvalMatrix_isMetzler_and_stabilityModulus_neg hτ hV hsV
  have hFV : IsQuasimonotoneK hτ (F - V) := isQuasimonotoneK_sub_of_pos_of_isQuasimonotoneK hτ hF hV
  rw [fdeBasicReprodNumber, fdeNextGenMatrix,
    sign_matrixSpectralRadius_mul_inv_sub_one_eq
      (constEvalMatrix_nonneg_of_positive hF) hmetz hstab,
    ← constEvalMatrix_sub, ← sign_fdeStabilityModulus_eq_of_isQuasimonotoneK hτ hFV]

/-- **Theorem 2.2 (`\label{thm-1}`, `Real.sign` form)**: under `(A1)`–`(A2)`,
`Real.sign (R₀ - 1) = Real.sign (s(F - V))`. -/
theorem realSign_fdeBasicReprodNumber_sub_one_eq (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ)
    (hV : IsQuasimonotoneK hτ (-V)) (hsV : fdeStabilityModulus hτ (-V) < 0) :
    Real.sign (fdeBasicReprodNumber F V - 1) =
      Real.sign (fdeStabilityModulus hτ (F - V)) := by
  obtain ⟨hmetz, hstab⟩ := neg_constEvalMatrix_isMetzler_and_stabilityModulus_neg hτ hV hsV
  have hFV : IsQuasimonotoneK hτ (F - V) := isQuasimonotoneK_sub_of_pos_of_isQuasimonotoneK hτ hF hV
  rw [fdeBasicReprodNumber, fdeNextGenMatrix,
    realSign_matrixSpectralRadius_mul_inv_sub_one_eq
      (constEvalMatrix_nonneg_of_positive hF) hmetz hstab,
    ← constEvalMatrix_sub, ← realSign_fdeStabilityModulus_eq_of_isQuasimonotoneK hτ hFV]

/-- Sign identity linking the scaled FDE $Q_\mu(t)$ (`\eqref{eqn2}`), its stability modulus
$\lambda^*(\mu) = s(\mu^{-1} F - V)$, and $\mathcal{R}_0(\mu) = \mu^{-1} \mathcal{R}_0$ for
$\mu > 0$ and $t_0 > 0$. -/
theorem sign_fdeBasicReprodNumber_scaled_eq (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ)
    (hV : IsQuasimonotoneK hτ (-V)) (hsV : fdeStabilityModulus hτ (-V) < 0)
    {μ t₀ : ℝ} (hμ : 0 < μ) (ht₀ : 0 < t₀) :
    SignType.sign (fdeBasicReprodNumber (μ⁻¹ • F) V - 1) =
        SignType.sign (fdeStabilityModulus hτ (μ⁻¹ • F - V)) ∧
      SignType.sign (fdeStabilityModulus hτ (μ⁻¹ • F - V)) =
        SignType.sign (gelfandRadius ((fdeSemigroup hτ (μ⁻¹ • F - V)).realOperator t₀) - 1) := by
  have hsign1 := sign_fdeBasicReprodNumber_sub_one_eq hτ
    (nonneg_smul_of_pos (inv_pos.mpr hμ).le hF) hV hsV
  refine ⟨hsign1, ?_⟩
  rw [gelfandRadius_fdeSemigroup_eq_exp hτ (μ⁻¹ • F - V) ht₀]
  rcases lt_trichotomy (fdeStabilityModulus hτ (μ⁻¹ • F - V)) 0 with hs | hs | hs
  · rw [sign_neg hs,
      sign_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hs ht₀)))]
  · rw [hs, zero_mul, Real.exp_zero, sub_self, sign_zero]
  · rw [sign_pos hs, sign_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hs ht₀)))]

/-- **Theorem 2.3 (stability-modulus root characterization)**: for $\mu > 0$,
$\lambda^*(\mu) = 0 \iff \mu = \mathcal{R}_0$. -/
theorem fdeStabilityModulus_scaled_eq_zero_iff (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ)
    (hV : IsQuasimonotoneK hτ (-V)) (hsV : fdeStabilityModulus hτ (-V) < 0)
    {μ : ℝ} (hμ : 0 < μ) :
    fdeStabilityModulus hτ (μ⁻¹ • F - V) = 0 ↔ μ = fdeBasicReprodNumber F V := by
  rw [← fdeBasicReprodNumber_eq_one_iff hτ (nonneg_smul_of_pos (inv_pos.mpr hμ).le hF) hV hsV,
    fdeBasicReprodNumber_smul_left hμ, inv_mul_eq_one₀ hμ.ne', eq_comm]

/-- **Theorem 2.3 (spectral-radius root characterization)**: for $\mu > 0$ and $t_0 > 0$,
$r(Q_\mu(t_0)) = 1 \iff \mu = \mathcal{R}_0$. -/
theorem gelfandRadius_scaledFdeSemigroup_eq_one_iff (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ)
    (hV : IsQuasimonotoneK hτ (-V)) (hsV : fdeStabilityModulus hτ (-V) < 0)
    {μ t₀ : ℝ} (hμ : 0 < μ) (ht₀ : 0 < t₀) :
    gelfandRadius ((fdeSemigroup hτ (μ⁻¹ • F - V)).realOperator t₀) = 1 ↔
      μ = fdeBasicReprodNumber F V := by
  rw [gelfandRadius_fdeSemigroup_eq_exp hτ (μ⁻¹ • F - V) ht₀, Real.exp_eq_one_iff,
    mul_eq_zero, or_iff_left ht₀.ne']
  exact fdeStabilityModulus_scaled_eq_zero_iff hτ hF hV hsV hμ

/-- **Theorem 2.3 (unique positive solution of $r(Q_\mu(t_0)) = 1$)**: under `(A1)`–`(A2)`, if
$\mathcal{R}_0 > 0$, then $\mu = \mathcal{R}_0$ is the unique positive solution of
$r(Q_\mu(t_0)) = 1$ for any given $t_0 > 0$. -/
theorem existsUnique_pos_gelfandRadius_scaledFdeSemigroup_eq_one
    (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ) (hV : IsQuasimonotoneK hτ (-V))
    (hsV : fdeStabilityModulus hτ (-V) < 0) (hR₀ : 0 < fdeBasicReprodNumber F V)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃! μ : ℝ, 0 < μ ∧
      gelfandRadius ((fdeSemigroup hτ (μ⁻¹ • F - V)).realOperator t₀) = 1 :=
  ⟨fdeBasicReprodNumber F V,
    ⟨hR₀, (gelfandRadius_scaledFdeSemigroup_eq_one_iff hτ hF hV hsV hR₀ ht₀).mpr rfl⟩,
    fun _μ ⟨hμ, hr⟩ ↦ (gelfandRadius_scaledFdeSemigroup_eq_one_iff hτ hF hV hsV hμ ht₀).mp hr⟩

/-- **Theorem 2.3 (unique positive solution of $\lambda^*(\mu) = 0$)**: under `(A1)`–`(A2)`, if
$\mathcal{R}_0 > 0$, then $\mu = \mathcal{R}_0$ is the unique positive solution of
$\lambda^*(\mu) = 0$. -/
theorem existsUnique_pos_fdeStabilityModulus_scaled_eq_zero
    (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ) (hV : IsQuasimonotoneK hτ (-V))
    (hsV : fdeStabilityModulus hτ (-V) < 0) (hR₀ : 0 < fdeBasicReprodNumber F V) :
    ∃! μ : ℝ, 0 < μ ∧ fdeStabilityModulus hτ (μ⁻¹ • F - V) = 0 :=
  ⟨fdeBasicReprodNumber F V,
    ⟨hR₀, (fdeStabilityModulus_scaled_eq_zero_iff hτ hF hV hsV hR₀).mpr rfl⟩,
    fun _μ ⟨hμ, hs⟩ ↦ (fdeStabilityModulus_scaled_eq_zero_iff hτ hF hV hsV hμ).mp hs⟩

end MainTheorems

/-! ### Remarks 2.1 and 2.2: ODE Equivalence, Zero Delay, and Non-Delayed Internal Transition -/

section Remarks

/-- Evaluation at $\theta = 0$ as a continuous linear map
$C([-\tau, 0], \mathbb{R}^m) \to \mathbb{R}^m$. -/
def evalZeroHist {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) :
    C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ϕ ↦ ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun ϕ ↦ by rw [one_mul]; exact ϕ.norm_coe_le_norm _)

@[simp, grind =]
theorem evalZeroHist_apply {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) :
    evalZeroHist hτ m ϕ = ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ := rfl

@[simp, grind =]
theorem constEvalMatrix_comp_evalZeroHist {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    constEvalMatrix ((matrixToCLM A).comp (evalZeroHist hτ m)) = A := by
  ext i j
  rw [constEvalMatrix_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Remark 2.1 (`main.tex` L353–360)**: $\mathcal{R}_0$ for the FDE $u'(t) = F(u_t) - V(u_t)$
equals the Driessche–Watmough ODE basic reproduction number $r(\hat{F}\hat{V}^{-1})$ of the
associated delay-free ODE $u'(t) = (\hat{F} - \hat{V}) u(t)$, and shares the threshold sign with
$s(\hat{F} - \hat{V})$. -/
theorem sign_fdeBasicReprodNumber_sub_one_eq_ode {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    {F V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hF : ∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ) (hV : IsQuasimonotoneK hτ (-V))
    (hsV : fdeStabilityModulus hτ (-V) < 0) :
    fdeBasicReprodNumber F V = matrixSpectralRadius (constEvalMatrix F * (constEvalMatrix V)⁻¹) ∧
      SignType.sign (fdeBasicReprodNumber F V - 1) =
        SignType.sign (matrixStabilityModulus (constEvalMatrix F - constEvalMatrix V)) := by
  obtain ⟨hmetz, hstab⟩ := neg_constEvalMatrix_isMetzler_and_stabilityModulus_neg hτ hV hsV
  refine ⟨rfl, ?_⟩
  rw [fdeBasicReprodNumber, fdeNextGenMatrix]
  exact sign_matrixSpectralRadius_mul_inv_sub_one_eq
    (constEvalMatrix_nonneg_of_positive hF) hmetz hstab

/-- **Remark 2.2 (zero-delay reduction, `main.tex` L362–364)**: when $\tau = 0$, any
$L \in \mathcal{L}(C([0, 0], \mathbb{R}^m), \mathbb{R}^m)$ satisfies $L(\phi) = \hat{L} \phi(0)$,
and $\mathcal{R}_0$ reduces to $r(\hat{F}\hat{V}^{-1})$ for the ODE
$u'(t) = (\hat{F} - \hat{V})u(t)$ with $s(F - V) = s(\hat{F} - \hat{V})$. -/
theorem fdeBasicReprodNumber_zero_delay {m : ℕ}
    (F V : C(Icc (-(0 : ℝ)) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    (∀ ϕ : C(Icc (-(0 : ℝ)) 0, Fin m → ℝ),
        F ϕ = constEvalMatrix F *ᵥ ϕ ⟨0, neg_zero.le, le_rfl⟩ ∧
        V ϕ = constEvalMatrix V *ᵥ ϕ ⟨0, neg_zero.le, le_rfl⟩) ∧
      fdeBasicReprodNumber F V =
        matrixSpectralRadius (constEvalMatrix F * (constEvalMatrix V)⁻¹) ∧
      fdeStabilityModulus (le_rfl : (0 : ℝ) ≤ 0) (F - V) =
        matrixStabilityModulus (constEvalMatrix F - constEvalMatrix V) := by
  have hconst : ∀ (L : C(Icc (-(0 : ℝ)) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
      (ϕ : C(Icc (-(0 : ℝ)) 0, Fin m → ℝ)),
      L ϕ = constEvalMatrix L *ᵥ ϕ ⟨0, neg_zero.le, le_rfl⟩ := fun L ϕ ↦ by
    have hϕ : ϕ = constHistory 0 m (ϕ ⟨0, neg_zero.le, le_rfl⟩) := by
      ext θ i
      have hθ0 : θ = ⟨0, neg_zero.le, le_rfl⟩ :=
        Subtype.ext (le_antisymm θ.2.2 (by linarith [θ.2.1]))
      rw [hθ0, constHistory_apply]
    conv_lhs => rw [hϕ]
    rw [mulVec_constEvalMatrix, constEval_apply]
  have heig : ∀ lam : ℂ, IsFdeEigenvalue (le_rfl : (0 : ℝ) ≤ 0) (F - V) lam ↔
      IsComplexMatrixEigenvalue (constEvalMatrix F - constEvalMatrix V) lam := fun lam ↦ by
    rw [isFdeEigenvalue_iff_exists_mulVec_eq_zero, isComplexMatrixEigenvalue_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    have heq_mat : TauCeti.Complexification.equivPi (Fin m)
        ((F - V).complexify (expHistory 0 m lam v)) =
        ((constEvalMatrix F - constEvalMatrix V).map Complex.ofReal) *ᵥ v := by
      let u_re : Fin m → ℝ := fun i ↦ (v i).re
      let u_im : Fin m → ℝ := fun i ↦ (v i).im
      have hu_eq : expHistory 0 m lam v =
          TauCeti.Complexification.ofReal (constHistory 0 m u_re) +
            Complex.I • TauCeti.Complexification.ofReal (constHistory 0 m u_im) := by
        refine TauCeti.Complexification.ext ?_ ?_
        · ext θ i
          have hθ0 : θ.1 = 0 := le_antisymm θ.2.2 (by linarith [θ.2.1])
          simp [hθ0, u_re]
        · ext θ i
          have hθ0 : θ.1 = 0 := le_antisymm θ.2.2 (by linarith [θ.2.1])
          simp [hθ0, u_im]
      rw [hu_eq, map_add, map_smul, ContinuousLinearMap.complexify_ofReal,
        ContinuousLinearMap.complexify_ofReal, ← constEval_apply, ← constEval_apply,
        ← mulVec_constEvalMatrix, ← mulVec_constEvalMatrix, constEvalMatrix_sub,
        map_add, map_smul]
      ext i
      apply Complex.ext
      · simp [Matrix.mulVec, dotProduct, u_re, u_im]
      · simp [Matrix.mulVec, dotProduct, u_re, u_im]
    have hmul : (fdeCharMatrix (le_rfl : (0 : ℝ) ≤ 0) (F - V) lam) *ᵥ v =
        lam • v - ((constEvalMatrix F - constEvalMatrix V).map Complex.ofReal) *ᵥ v := by
      rw [fdeCharMatrix_mulVec, heq_mat]
    rw [hmul, sub_eq_zero, eq_comm]
  have hset : fdeEigenvalueReSet (le_rfl : (0 : ℝ) ≤ 0) (F - V) =
      matrixEigenvalueReSet (constEvalMatrix F - constEvalMatrix V) := by
    ext r
    simp only [mem_fdeEigenvalueReSet_iff, mem_matrixEigenvalueReSet_iff, heig]
  refine ⟨fun ϕ ↦ ⟨hconst F ϕ, hconst V ϕ⟩, rfl, ?_⟩
  rw [fdeStabilityModulus_def, matrixStabilityModulus_def, hset]

/-- **Remark 2.2 (non-delayed internal transition, `main.tex` L364–367)**: when
$V(\phi) = V_0 \phi(0)$ for a square matrix $V_0$, $\hat{V} = V_0$ and $\mathcal{R}_0$ equals
$r(\hat{F} V_0^{-1})$ (Zhao 2017, Corollary 2.1). -/
theorem fdeBasicReprodNumber_of_evalZero {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (F : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (V₀ : Matrix (Fin m) (Fin m) ℝ) :
    let V : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (matrixToCLM V₀).comp (evalZeroHist hτ m)
    constEvalMatrix V = V₀ ∧
      fdeBasicReprodNumber F V = matrixSpectralRadius (constEvalMatrix F * V₀⁻¹) := by
  intro V
  have hV : constEvalMatrix V = V₀ := constEvalMatrix_comp_evalZeroHist hτ V₀
  exact ⟨hV, by rw [fdeBasicReprodNumber, fdeNextGenMatrix, hV]⟩

end Remarks

/-! ### Concrete 2-compartment delayed FDE non-vacuity witness -/

section Witness

private def witnessF : C(Icc (-(1 : ℝ)) 0, Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ϕ ↦ ![0, 10 * ϕ ⟨-1, le_rfl, by norm_num⟩ 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
    10
    (fun ϕ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      fin_cases i
      · change |(0 : ℝ)| ≤ 10 * ‖ϕ‖
        rw [abs_zero]
        exact mul_nonneg (by norm_num) (norm_nonneg ϕ)
      · change |10 * ϕ ⟨-1, le_rfl, by norm_num⟩ 0| ≤ 10 * ‖ϕ‖
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        exact mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (ϕ _) 0).trans (ϕ.norm_coe_le_norm _)) (by norm_num))

private def witnessV : C(Icc (-(1 : ℝ)) 0, Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ϕ ↦
        ![2 * ϕ ⟨0, by norm_num, le_rfl⟩ 0 - (1 / 2 : ℝ) * ϕ ⟨-(1 / 2), by norm_num, by norm_num⟩ 1,
          2 * ϕ ⟨0, by norm_num, le_rfl⟩ 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
    3
    (fun ϕ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      fin_cases i
      · change |2 * ϕ ⟨0, by norm_num, le_rfl⟩ 0 -
            (1 / 2 : ℝ) * ϕ ⟨-(1 / 2), by norm_num, by norm_num⟩ 1| ≤ 3 * ‖ϕ‖
        have h0 : |ϕ ⟨0, by norm_num, le_rfl⟩ 0| ≤ ‖ϕ‖ :=
          (norm_le_pi_norm (ϕ _) 0).trans (ϕ.norm_coe_le_norm _)
        have h1 : |ϕ ⟨-(1 / 2), by norm_num, by norm_num⟩ 1| ≤ ‖ϕ‖ :=
          (norm_le_pi_norm (ϕ _) 1).trans (ϕ.norm_coe_le_norm _)
        have hnn := norm_nonneg ϕ
        exact (abs_sub _ _).trans <| by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith
      · change |2 * ϕ ⟨0, by norm_num, le_rfl⟩ 1| ≤ 3 * ‖ϕ‖
        have h1 : |ϕ ⟨0, by norm_num, le_rfl⟩ 1| ≤ ‖ϕ‖ :=
          (norm_le_pi_norm (ϕ _) 1).trans (ϕ.norm_coe_le_norm _)
        have hnn := norm_nonneg ϕ
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith)

private lemma witnessF_pos : ∀ ϕ : C(Icc (-(1 : ℝ)) 0, Fin 2 → ℝ), 0 ≤ ϕ → 0 ≤ witnessF ϕ :=
  fun ϕ hϕ i ↦ by
    fin_cases i
    · change (0 : ℝ) ≤ 0; exact le_rfl
    · change 0 ≤ 10 * ϕ ⟨-1, le_rfl, by norm_num⟩ 0
      exact mul_nonneg (by norm_num) (hϕ _ 0)

private lemma witnessNegV_K : IsQuasimonotoneK (zero_le_one : (0 : ℝ) ≤ 1) (-witnessV) :=
  fun ϕ hϕ i hi ↦ by
    fin_cases i
    · have hi' : ϕ ⟨0, by norm_num, le_rfl⟩ 0 = 0 := by simpa using hi
      change 0 ≤ -(2 * ϕ ⟨0, by norm_num, le_rfl⟩ 0 -
        (1 / 2 : ℝ) * ϕ ⟨-(1 / 2), by norm_num, by norm_num⟩ 1)
      rw [hi', mul_zero, zero_sub, neg_neg]
      exact mul_nonneg (by norm_num) (hϕ _ 1)
    · have hi' : ϕ ⟨0, by norm_num, le_rfl⟩ 1 = 0 := by simpa using hi
      change 0 ≤ -(2 * ϕ ⟨0, by norm_num, le_rfl⟩ 1)
      rw [hi']; simp

private lemma constEvalMatrix_witnessF :
    constEvalMatrix witnessF = !![0, 0; 10, 0] := by
  ext i j
  rw [constEvalMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [witnessF]

private lemma constEvalMatrix_witnessV :
    constEvalMatrix witnessV = !![2, -(1 / 2 : ℝ); 0, 2] := by
  ext i j
  rw [constEvalMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [witnessV]

private lemma inv_constEvalMatrix_witnessV :
    (constEvalMatrix witnessV)⁻¹ = !![(1 / 2 : ℝ), 1 / 8; 0, 1 / 2] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [constEvalMatrix_witnessV]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- **Intended-domain non-vacuity witness** for finite-dimensional delayed FDEs: a genuine
$2$-compartment delayed system ($\tau = 1$) with off-diagonal delay in both $F$ and $V$ jointly
satisfying `(A1)` and `(A2)` with $\mathcal{R}_0 = 5 / 4 > 1$, $0 < s(F - V)$, and unique
positive root $\mu = 5 / 4$ of $r(Q_\mu(t_0)) = 1$ for every $t_0 > 0$. -/
theorem exists_delayed_fdeR0_witness :
    ∃ (F V : C(Icc (-(1 : ℝ)) 0, Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)),
      (∀ ϕ, 0 ≤ ϕ → 0 ≤ F ϕ) ∧
      IsQuasimonotoneK zero_le_one (-V) ∧
      fdeStabilityModulus zero_le_one (-V) < 0 ∧
      fdeBasicReprodNumber F V = 5 / 4 ∧
      1 < fdeBasicReprodNumber F V ∧
      0 < fdeStabilityModulus zero_le_one (F - V) ∧
      (∀ t₀ : ℝ, 0 < t₀ →
        ∃! μ : ℝ, 0 < μ ∧
          gelfandRadius ((fdeSemigroup zero_le_one (μ⁻¹ • F - V)).realOperator t₀) = 1) := by
  have hnegV_stab : matrixStabilityModulus (-constEvalMatrix witnessV) = -2 := by
    have heig_iff : ∀ z : ℂ, IsComplexMatrixEigenvalue (-constEvalMatrix witnessV) z ↔ z = -2 :=
      fun z ↦ by
        rw [isComplexMatrixEigenvalue_iff_det_eq_zero, constEvalMatrix_witnessV, Matrix.det_fin_two]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
          ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul, mul_one,
          Matrix.map_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub, mul_zero]
        norm_num
        exact ⟨fun hz ↦ eq_neg_of_add_eq_zero_left hz, fun h ↦ by rw [h]; ring⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨z, hz, hz_re⟩ :=
        exists_isComplexMatrixEigenvalue_re_eq_matrixStabilityModulus (-constEvalMatrix witnessV)
      rw [← hz_re, (heig_iff z).mp hz]; norm_num
    · have hmem := le_matrixStabilityModulus_of_isComplexMatrixEigenvalue ((heig_iff (-2)).mpr rfl)
      norm_num at hmem; exact hmem
  have hsV_neg : fdeStabilityModulus zero_le_one (-witnessV) < 0 := by
    rw [fdeStabilityModulus_lt_zero_iff_of_isQuasimonotoneK zero_le_one witnessNegV_K,
      constEvalMatrix_neg, hnegV_stab]
    norm_num
  have hng_eq : fdeNextGenMatrix witnessF witnessV = !![0, 0; 5, 5 / 4] := by
    rw [fdeNextGenMatrix, constEvalMatrix_witnessF, inv_constEvalMatrix_witnessV]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hR0_eq : fdeBasicReprodNumber witnessF witnessV = 5 / 4 := by
    rw [fdeBasicReprodNumber, hng_eq]
    have heig_iff : ∀ z : ℂ, IsComplexMatrixEigenvalue !![(0 : ℝ), 0; 5, 5 / 4] z ↔
        z = 0 ∨ z = 5 / 4 := fun z ↦ by
      rw [isComplexMatrixEigenvalue_iff_det_eq_zero, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
        ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul, mul_one,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub, mul_zero]
      norm_num
      constructor
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (sub_eq_zero.mp h)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (by norm_num)
    refine le_antisymm ?_ ?_
    · obtain ⟨z, hz, hz_norm⟩ :=
        (isGreatest_norm_matrixSpectralRadius !![(0 : ℝ), 0; 5, 5 / 4]).1
      dsimp only at hz_norm
      rw [← hz_norm]
      rcases (heig_iff z).mp hz with rfl | rfl <;> norm_num
    · have hle := le_matrixSpectralRadius_of_isComplexMatrixEigenvalue
        ((heig_iff (5 / 4)).mpr (Or.inr rfl))
      norm_num at hle; exact hle
  have hR0_gt1 : 1 < fdeBasicReprodNumber witnessF witnessV := by linarith
  have hFV_pos : 0 < fdeStabilityModulus zero_le_one (witnessF - witnessV) :=
    (one_lt_fdeBasicReprodNumber_iff zero_le_one witnessF_pos witnessNegV_K hsV_neg).mp hR0_gt1
  exact ⟨witnessF, witnessV, witnessF_pos, witnessNegV_K, hsV_neg, hR0_eq, hR0_gt1, hFV_pos,
    fun t₀ ht₀ ↦ existsUnique_pos_gelfandRadius_scaledFdeSemigroup_eq_one zero_le_one
      witnessF_pos witnessNegV_K hsV_neg (by linarith) ht₀⟩

end Witness

end Papers.arxiv_2302_12613
