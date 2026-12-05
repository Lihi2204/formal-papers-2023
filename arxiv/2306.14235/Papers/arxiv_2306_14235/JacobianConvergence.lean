module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14235.JacobianBounds

import Mathlib.Algebra.Order.Star.Real

/-!
# Jacobian Convergence Analysis for `arXiv:2306.14235`

Formalizes the finite-horizon Jacobian stability and geometric convergence bounds (Lemma 22,
Remark 7, and Lemma 4) under standard Lean axioms:

- Perturbation threshold `epsJacobian`, switch horizon `T0Nat`, pre-threshold Lyapunov growth rate
  `tlambdaRate`, disturbance coefficient `thetaConst`, ratios `phiRate` and `tphiRate`, and
  Algorithm 1 Jacobian constants `Gamma1Const` and `Gamma2Const`, with positivity and comparison
  lemmas.
- Post-threshold perturbation control `spectralNorm_DeltaMat_le_epsJacobian` (`‖Δ_{k,t}‖ ≤ ε_k`
  for `t ≥ T_k^0`).
- **Lemma 22 (`lemma:Stab_dyn`) & Remark 7**: post-threshold contraction `XMat_sq_norm_ge_T0` for
  `t ≥ T_k^0` and global pre-threshold growth bound `XMat_sq_norm_le_T0` for all `t : ℕ`.
- **Lemma 4 (`lemma:ConvgRate-Jacobian`)**: geometric convergence `spectralNorm_XMat_sq_le` and
  Algorithm 1 specialization `errR_le` (`ε_R^{k,t} ≤ λ_k^t (Γ_{1k} + Γ_{2k} ε_h^{k,0})`).
-/

public section

namespace Papers.arxiv_2306_14235

open scoped InnerProductSpace Matrix

section ConvergenceConstants

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Threshold `ε_k = min(C_k^Δ (D̄_KL^{max})^{1/2}, ε̄_k)` for Jacobian perturbation control. -/
noncomputable def epsJacobian (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  min (CDeltaConst P αk * Real.sqrt (klMaxBound ι β P.Ωg P.η)) (epsBar P αk)

/-- Definitional unfolding of `epsJacobian`. -/
theorem epsJacobian_def (P : ProblemData ι β α) (αk : ℝ) :
    epsJacobian P αk =
      min (CDeltaConst P αk * Real.sqrt (klMaxBound ι β P.Ωg P.η)) (epsBar P αk) := (rfl)

/-- Upper bound `epsJacobian P αk ≤ epsBar P αk`. -/
theorem epsJacobian_le_epsBar (P : ProblemData ι β α) (αk : ℝ) :
    epsJacobian P αk ≤ epsBar P αk :=
  min_le_right _ _

/-- Upper bound `epsJacobian P αk ≤ C_k^Δ (D̄_KL^{max})^{1/2}`. -/
theorem epsJacobian_le_CDelta_sqrt (P : ProblemData ι β α) (αk : ℝ) :
    epsJacobian P αk ≤ CDeltaConst P αk * Real.sqrt (klMaxBound ι β P.Ωg P.η) :=
  min_le_left _ _

/-- Strict positivity `0 < epsJacobian P αk` for `0 < α_k ≤ ᾱ`. -/
theorem epsJacobian_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : 0 < epsJacobian P αk := by
  have hα_lmi := hα_le.trans P.barAlpha_le_lmi_bound
  have h1 := one_sub_eta_mul_pos P hα_lmi
  have hCD := CDeltaConst_pos P hα_pos h1
  have hkl := klMaxBound_pos ι β P.hΩg_pos P.hη_pos
  have heps := epsBar_pos P hα_pos hα_lmi
  rw [epsJacobian_def]
  exact lt_min (mul_pos hCD (Real.sqrt_pos.mpr hkl)) heps

/-- Finite-horizon switch time `T_k^0 = ⌈2 ln(C_k^Δ (D̄_KL^{max})^{1/2} / ε_k) / (η α_k)⌉`. -/
noncomputable def T0Nat (P : ProblemData ι β α) (αk : ℝ) : ℕ :=
  Nat.ceil (2 * Real.log (CDeltaConst P αk * Real.sqrt (klMaxBound ι β P.Ωg P.η) /
    epsJacobian P αk) / (P.η * αk))

/-- Definitional unfolding of `T0Nat`. -/
theorem T0Nat_def (P : ProblemData ι β α) (αk : ℝ) :
    T0Nat P αk = Nat.ceil (2 * Real.log (CDeltaConst P αk * Real.sqrt (klMaxBound ι β P.Ωg P.η) /
      epsJacobian P αk) / (P.η * αk)) := (rfl)

/-- Pre-threshold Lyapunov growth rate
`λ̃_k = λ_k + ((C_k^Δ)^2 D̄_KL^{max} - ε_k^2) / ((ε_k^2 / 4) C_k^P)`. -/
noncomputable def tlambdaRate (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  lambdaRate P αk + ((CDeltaConst P αk) ^ 2 * klMaxBound ι β P.Ωg P.η -
    (epsJacobian P αk) ^ 2) / (((epsJacobian P αk) ^ 2 / 4) * CPConst P αk)

/-- Definitional unfolding of `tlambdaRate`. -/
theorem tlambdaRate_def (P : ProblemData ι β α) (αk : ℝ) :
    tlambdaRate P αk = lambdaRate P αk +
      ((CDeltaConst P αk) ^ 2 * klMaxBound ι β P.Ωg P.η - (epsJacobian P αk) ^ 2) /
        (((epsJacobian P αk) ^ 2 / 4) * CPConst P αk) := (rfl)

/-- Monotonicity `λ_k ≤ λ̃_k` for `0 < α_k ≤ ᾱ`. -/
theorem lambdaRate_le_tlambdaRate (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : lambdaRate P αk ≤ tlambdaRate P αk := by
  have hε_pos := epsJacobian_pos P hα_pos hα_le
  have hε_le := epsJacobian_le_CDelta_sqrt P αk
  have hCP_pos := CPConst_pos P hα_pos
  have hkl_nn := (klMaxBound_pos ι β P.hΩg_pos P.hη_pos).le
  have hsq : (epsJacobian P αk) ^ 2 ≤ (CDeltaConst P αk) ^ 2 * klMaxBound ι β P.Ωg P.η := by
    calc (epsJacobian P αk) ^ 2
        ≤ (CDeltaConst P αk * Real.sqrt (klMaxBound ι β P.Ωg P.η)) ^ 2 :=
          pow_le_pow_left₀ hε_pos.le hε_le 2
      _ = (CDeltaConst P αk) ^ 2 * klMaxBound ι β P.Ωg P.η := by
          rw [mul_pow, Real.sq_sqrt hkl_nn]
  rw [tlambdaRate_def]
  have hterm : 0 ≤ ((CDeltaConst P αk) ^ 2 * klMaxBound ι β P.Ωg P.η -
      (epsJacobian P αk) ^ 2) / (((epsJacobian P αk) ^ 2 / 4) * CPConst P αk) :=
    div_nonneg (sub_nonneg.mpr hsq) (by positivity)
  linarith

/-- Strict positivity `0 < λ̃_k` for `0 < α_k ≤ ᾱ`. -/
theorem tlambdaRate_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : 0 < tlambdaRate P αk :=
  lt_of_lt_of_le (lambdaRate_pos P (hα_le.trans P.barAlpha_le_lmi_bound))
    (lambdaRate_le_tlambdaRate P hα_pos hα_le)

/-- Disturbance scaling constant `θ_k = (C_k^U + C₀ C_k^Δ)^2 ω_k / C_k^P`. -/
noncomputable def thetaConst (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  (CUConst P αk + P.C0Const * CDeltaConst P αk) ^ 2 * omegaConst P αk / CPConst P αk

/-- Definitional unfolding of `thetaConst`. -/
theorem thetaConst_def (P : ProblemData ι β α) (αk : ℝ) :
    thetaConst P αk =
      (CUConst P αk + P.C0Const * CDeltaConst P αk) ^ 2 * omegaConst P αk / CPConst P αk :=
  (rfl)

/-- Strict positivity `0 < θ_k` for `0 < α_k ≤ ᾱ`. -/
theorem thetaConst_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : 0 < thetaConst P αk := by
  have h1 := one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hCU := CUConst_pos P hα_pos h1
  have hCD := CDeltaConst_pos P hα_pos h1
  have hC0 := P.C0Const_pos
  have hω := omegaConst_pos P hα_pos
  have hCP := CPConst_pos P hα_pos
  rw [thetaConst_def]
  positivity

/-- Post-threshold decay ratio `φ_k = (1 - η α_k) / λ_k`. -/
noncomputable def phiRate (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  (1 - P.η * αk) / lambdaRate P αk

/-- Definitional unfolding of `phiRate`. -/
theorem phiRate_def (P : ProblemData ι β α) (αk : ℝ) :
    phiRate P αk = (1 - P.η * αk) / lambdaRate P αk := (rfl)

/-- Strict positivity `0 < φ_k` for `α_k ≤ ᾱ`. -/
theorem phiRate_pos (P : ProblemData ι β α) {αk : ℝ} (hα_le : αk ≤ P.barAlpha) :
    0 < phiRate P αk := by
  have hα_lmi := hα_le.trans P.barAlpha_le_lmi_bound
  rw [phiRate_def]
  exact div_pos (one_sub_eta_mul_pos P hα_lmi) (lambdaRate_pos P hα_lmi)

/-- Contraction ratio bound `φ_k < 1` for `0 < α_k ≤ ᾱ`. -/
theorem phiRate_lt_one (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : phiRate P αk < 1 := by
  have hlam_pos := lambdaRate_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  rw [phiRate_def, div_lt_one hlam_pos, lambdaRate_def]
  linarith [mul_pos P.hη_pos hα_pos]

/-- Pre-threshold decay ratio `φ̃_k = (1 - η α_k) / λ̃_k`. -/
noncomputable def tphiRate (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  (1 - P.η * αk) / tlambdaRate P αk

/-- Definitional unfolding of `tphiRate`. -/
theorem tphiRate_def (P : ProblemData ι β α) (αk : ℝ) :
    tphiRate P αk = (1 - P.η * αk) / tlambdaRate P αk := (rfl)

/-- Strict positivity `0 < φ̃_k` for `0 < α_k ≤ ᾱ`. -/
theorem tphiRate_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : 0 < tphiRate P αk := by
  rw [tphiRate_def]
  exact div_pos (one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound))
    (tlambdaRate_pos P hα_pos hα_le)

/-- Comparison `φ̃_k ≤ φ_k` for `0 < α_k ≤ ᾱ`. -/
theorem tphiRate_le_phiRate (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : tphiRate P αk ≤ phiRate P αk := by
  have h1_pos := one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hlam_pos := lambdaRate_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  rw [tphiRate_def, phiRate_def]
  exact div_le_div_of_nonneg_left h1_pos.le hlam_pos (lambdaRate_le_tlambdaRate P hα_pos hα_le)

/-- Contraction ratio bound `φ̃_k < 1` for `0 < α_k ≤ ᾱ`. -/
theorem tphiRate_lt_one (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : tphiRate P αk < 1 :=
  lt_of_le_of_lt (tphiRate_le_phiRate P hα_pos hα_le) (phiRate_lt_one P hα_pos hα_le)

/-- First Jacobian convergence constant `Γ_{1k} = C₀^2 (λ̃_k / λ_k)^{T_k^0} / (ν^{min})^2`. -/
noncomputable def Gamma1Const (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  P.C0Const ^ 2 * (tlambdaRate P αk / lambdaRate P αk) ^ (T0Nat P αk) /
    (nuMin ι β P.Ωg P.η) ^ 2

/-- Definitional unfolding of `Gamma1Const`. -/
theorem Gamma1Const_def (P : ProblemData ι β α) (αk : ℝ) :
    Gamma1Const P αk = P.C0Const ^ 2 * (tlambdaRate P αk / lambdaRate P αk) ^ (T0Nat P αk) /
      (nuMin ι β P.Ωg P.η) ^ 2 := (rfl)

/-- Strict positivity `0 < Γ_{1k}` for `0 < α_k ≤ ᾱ`. -/
theorem Gamma1Const_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : 0 < Gamma1Const P αk := by
  have hC0 := P.C0Const_pos
  have htlam := tlambdaRate_pos P hα_pos hα_le
  have hlam := lambdaRate_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hν : 0 < nuMin ι β P.Ωg P.η := nuMin_pos ι β
  rw [Gamma1Const_def]
  positivity

/-- Second Jacobian convergence constant `Γ_{2k}` from Lemma 4. -/
noncomputable def Gamma2Const (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  (thetaConst P αk / lambdaRate P αk) *
    ((if T0Nat P αk = 0 then 0 else
      (tlambdaRate P αk / lambdaRate P αk) ^ (T0Nat P αk - 1) /
        nuMin ι β P.Ωg P.η / (1 - tphiRate P αk)) +
      1 / (1 - phiRate P αk))

/-- Definitional unfolding of `Gamma2Const`. -/
theorem Gamma2Const_def (P : ProblemData ι β α) (αk : ℝ) :
    Gamma2Const P αk = (thetaConst P αk / lambdaRate P αk) *
      ((if T0Nat P αk = 0 then 0 else
        (tlambdaRate P αk / lambdaRate P αk) ^ (T0Nat P αk - 1) /
          nuMin ι β P.Ωg P.η / (1 - tphiRate P αk)) +
        1 / (1 - phiRate P αk)) := (rfl)

/-- Strict positivity `0 < Γ_{2k}` for `0 < α_k ≤ ᾱ`. -/
theorem Gamma2Const_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) : 0 < Gamma2Const P αk := by
  have hθ := thetaConst_pos P hα_pos hα_le
  have hlam := lambdaRate_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have htlam := tlambdaRate_pos P hα_pos hα_le
  have hν : 0 < nuMin ι β P.Ωg P.η := nuMin_pos ι β
  have hφ : 0 < 1 - phiRate P αk := sub_pos.mpr (phiRate_lt_one P hα_pos hα_le)
  have htφ : 0 < 1 - tphiRate P αk := sub_pos.mpr (tphiRate_lt_one P hα_pos hα_le)
  rw [Gamma2Const_def]
  have hfirst : 0 ≤ if T0Nat P αk = 0 then 0 else
      (tlambdaRate P αk / lambdaRate P αk) ^ (T0Nat P αk - 1) /
        nuMin ι β P.Ωg P.η / (1 - tphiRate P αk) := by
    split_ifs <;> positivity
  exact mul_pos (div_pos hθ hlam) (add_pos_of_nonneg_of_pos hfirst (div_pos one_pos hφ))

end ConvergenceConstants

section StabilityAndConvergence

private lemma posSemidef_sq_sub_transpose_mul_self {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₂] {R : Matrix κ₁ κ₂ ℝ} {c : ℝ} (hR : Matrix.spectralNorm R ≤ c) :
    (c ^ 2 • (1 : Matrix κ₂ κ₂ ℝ) - Rᵀ * R).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · let v : EuclideanSpace ℝ κ₂ := WithLp.toLp 2 x
    have hnorm : ‖R.toEuclideanLin v‖ ≤ c * ‖v‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm R v).trans
        (mul_le_mul_of_nonneg_right hR (norm_nonneg v))
    have hsq : ‖R.toEuclideanLin v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow c ‖v‖ 2)
    have hdot_v : x ⬝ᵥ x = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    have hdot_R : x ⬝ᵥ ((Rᵀ * R) *ᵥ x) = ‖R.toEuclideanLin v‖ ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        EuclideanSpace.norm_sq_eq, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]; rfl
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, hdot_v, hdot_R, sub_nonneg]
    exact hsq

private lemma dotProduct_transpose_mul_self {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₂] (R : Matrix κ₁ κ₂ ℝ) (v : EuclideanSpace ℝ κ₂) :
    v.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ v.ofLp) = ‖R.toEuclideanLin v‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]; rfl

private lemma unroll_quad_rec (q w : ℕ → ℝ) (t₀ : ℕ) {r ω : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ s, t₀ ≤ s → q (s + 1) ≤ r * q s + ω * w s) (m : ℕ) :
    q (t₀ + m) ≤ r ^ m * q t₀ + ω * ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * w (t₀ + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hs := hstep (t₀ + m) (Nat.le_add_right t₀ m)
      have hmul := mul_le_mul_of_nonneg_left ih hr
      have hsum : r * ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * w (t₀ + j) + w (t₀ + m) =
          ∑ j ∈ Finset.range (m + 1), r ^ (m + 1 - 1 - j) * w (t₀ + j) := by
        rw [Finset.mul_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
          one_mul]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hexp : m - 1 - j + 1 = m - j := by omega
        calc r * (r ^ (m - 1 - j) * w (t₀ + j))
            = (r ^ (m - 1 - j) * r) * w (t₀ + j) := by ring
          _ = r ^ (m - 1 - j + 1) * w (t₀ + j) := by rw [← pow_succ]
          _ = r ^ (m - j) * w (t₀ + j) := by rw [hexp]
      calc q (t₀ + (m + 1))
          = q (t₀ + m + 1) := by ring_nf
        _ ≤ r * q (t₀ + m) + ω * w (t₀ + m) := hs
        _ ≤ r * (r ^ m * q t₀ + ω * ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * w (t₀ + j)) +
              ω * w (t₀ + m) := add_le_add hmul le_rfl
        _ = r ^ (m + 1) * q t₀ +
              ω * (r * ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * w (t₀ + j) + w (t₀ + m)) := by
            rw [pow_succ']; ring
        _ = r ^ (m + 1) * q t₀ +
              ω * ∑ j ∈ Finset.range (m + 1), r ^ (m + 1 - 1 - j) * w (t₀ + j) := by
            rw [hsum]

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Post-threshold perturbation bound `‖Δ_{k,t}‖ ≤ ε_k` for `t ≥ T_k^0`. -/
theorem spectralNorm_DeltaMat_le_epsJacobian (P : ProblemData ι β α) {αk : ℝ}
    (hα_pos : 0 < αk) (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C)
    {hk0 : LowerSpace ι β} (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η)
    {t : ℕ} (ht : T0Nat P αk ≤ t) :
    Matrix.spectralNorm (DeltaMat P αk y hk0 t) ≤ epsJacobian P αk := by
  have h1 := spectralNorm_DeltaMat_le_klMaxBound P hα_pos hα_le hy hhk0 t
  have hε_pos := epsJacobian_pos P hα_pos hα_le
  have h1ηα_pos : 0 < 1 - P.η * αk :=
    one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hCD_pos := CDeltaConst_pos P hα_pos h1ηα_pos
  have hkl_pos := klMaxBound_pos ι β P.hΩg_pos P.hη_pos
  set M := CDeltaConst P αk * Real.sqrt (klMaxBound ι β P.Ωg P.η)
  have hM_pos : 0 < M := mul_pos hCD_pos (Real.sqrt_pos.mpr hkl_pos)
  have h_exp : 1 - P.η * αk ≤ Real.exp (-(P.η * αk)) := by
    linarith [Real.add_one_le_exp (-(P.η * αk))]
  have h_rpow : (1 - P.η * αk) ^ ((t : ℝ) / 2) ≤ Real.exp (-(P.η * αk) * ((t : ℝ) / 2)) := by
    calc (1 - P.η * αk) ^ ((t : ℝ) / 2)
        ≤ (Real.exp (-(P.η * αk))) ^ ((t : ℝ) / 2) :=
          Real.rpow_le_rpow h1ηα_pos.le h_exp (by positivity)
      _ = Real.exp (-(P.η * αk) * ((t : ℝ) / 2)) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have ht_real : 2 * Real.log (M / epsJacobian P αk) / (P.η * αk) ≤ (t : ℝ) := by
    have hceil : 2 * Real.log (M / epsJacobian P αk) / (P.η * αk) ≤ (T0Nat P αk : ℝ) := by
      rw [T0Nat_def]; exact Nat.le_ceil _
    exact hceil.trans (by exact_mod_cast ht)
  have hηα_pos : 0 < P.η * αk := mul_pos P.hη_pos hα_pos
  have hlog_le : Real.log (M / epsJacobian P αk) ≤ (P.η * αk) * ((t : ℝ) / 2) := by
    have hmul := mul_le_mul_of_nonneg_left ht_real (div_pos hηα_pos two_pos).le
    calc Real.log (M / epsJacobian P αk)
        = (P.η * αk / 2) * (2 * Real.log (M / epsJacobian P αk) / (P.η * αk)) := by
          field_simp [P.hη_pos.ne', hα_pos.ne']
      _ ≤ (P.η * αk / 2) * (t : ℝ) := hmul
      _ = (P.η * αk) * ((t : ℝ) / 2) := by ring
  have hexp_le : Real.exp (-(P.η * αk) * ((t : ℝ) / 2)) ≤ epsJacobian P αk / M := by
    have hneg : -(P.η * αk) * ((t : ℝ) / 2) ≤ -Real.log (M / epsJacobian P αk) := by linarith
    refine (Real.exp_le_exp.mpr hneg).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (div_pos hM_pos hε_pos), inv_div]
  calc Matrix.spectralNorm (DeltaMat P αk y hk0 t)
      ≤ M * (1 - P.η * αk) ^ ((t : ℝ) / 2) := h1
    _ ≤ M * Real.exp (-(P.η * αk) * ((t : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h_rpow hM_pos.le
    _ ≤ M * (epsJacobian P αk / M) := mul_le_mul_of_nonneg_left hexp_le hM_pos.le
    _ = epsJacobian P αk := mul_div_cancel₀ _ hM_pos.ne'

private lemma XMat_PMat_step_ge_T0 (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) {t : ℕ} (ht : T0Nat P αk ≤ t) :
    ((lambdaRate P αk • ((XMat P αk y hk0 t)ᵀ * PMat P αk (hStar P y) * XMat P αk y hk0 t) +
        omegaConst P αk • ((WMat P αk y hk0 t)ᵀ * WMat P αk y hk0 t)) -
      (XMat P αk y hk0 (t + 1))ᵀ * PMat P αk (hStar P y) *
        XMat P αk y hk0 (t + 1)).PosSemidef := by
  set ε := epsJacobian P αk
  have hε_pos := epsJacobian_pos P hα_pos hα_le
  set Xt := XMat P αk y hk0 t
  set Xt1 := XMat P αk y hk0 (t + 1)
  set Δt := DeltaMat P αk y hk0 t
  set Wt := WMat P αk y hk0 t
  set Pm := PMat P αk (hStar P y)
  set Ω := ε⁻¹ • (Δt * Xt)
  have hq := robust_Q_stability_quad P hα_pos (hα_le.trans P.barAlpha_le_lmi_bound) hε_pos
    (epsJacobian_le_epsBar P αk) (hStar_mem_interiorSimplexProd P hy) hy Xt Ω Wt Xt Xt Xt1
    (by dsimp only [Xt1, Xt, Δt, Wt, Ω, ε]
        rw [XMat_succ P αk (P.hUy_cov hy) hk0 t, MStar_def]
        simp only [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul])
    rfl rfl
  have hΔ := spectralNorm_DeltaMat_le_epsJacobian P hα_pos hα_le hy hhk0 ht
  have hpsd_Δ : (ε ^ 2 • (Xtᵀ * Xt) - Xtᵀ * (Δtᵀ * Δt) * Xt).PosSemidef := by
    have h1 := (posSemidef_sq_sub_transpose_mul_self hΔ).conjTranspose_mul_mul_same Xt
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h1
    dsimp only [Δt]
    simpa only [Matrix.mul_assoc] using h1
  have hΩ_eq : Ωᵀ * Ω = (ε ^ 2)⁻¹ • (Xtᵀ * (Δtᵀ * Δt) * Xt) := by
    dsimp only [Ω]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, ← sq]
    simp only [Matrix.mul_assoc]
  have hscaled : (sConst • (Xtᵀ * Xt) - sConst • (Ωᵀ * Ω)).PosSemidef := by
    have hs_pos : 0 ≤ sConst / ε ^ 2 := div_nonneg sConst_pos.le (sq_nonneg ε)
    convert hpsd_Δ.smul hs_pos using 1
    rw [hΩ_eq, smul_sub, smul_smul, smul_smul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hε_pos.ne'), div_eq_mul_inv]
  have hXX : (Xtᵀ * Xt).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Xt
  convert (hq.add hscaled).add hXX using 1
  dsimp only [Xt, Xt1, Wt, Pm]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma XMat_PMat_step_all (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) (t : ℕ) :
    ((tlambdaRate P αk • ((XMat P αk y hk0 t)ᵀ * PMat P αk (hStar P y) * XMat P αk y hk0 t) +
        omegaConst P αk • ((WMat P αk y hk0 t)ᵀ * WMat P αk y hk0 t)) -
      (XMat P αk y hk0 (t + 1))ᵀ * PMat P αk (hStar P y) *
        XMat P αk y hk0 (t + 1)).PosSemidef := by
  set ε := epsJacobian P αk
  have hε_pos := epsJacobian_pos P hα_pos hα_le
  set Xt := XMat P αk y hk0 t
  set Xt1 := XMat P αk y hk0 (t + 1)
  set Δt := DeltaMat P αk y hk0 t
  set Wt := WMat P αk y hk0 t
  set Pm := PMat P αk (hStar P y)
  set Ω := ε⁻¹ • (Δt * Xt)
  have hq := robust_Q_stability_quad P hα_pos (hα_le.trans P.barAlpha_le_lmi_bound) hε_pos
    (epsJacobian_le_epsBar P αk) (hStar_mem_interiorSimplexProd P hy) hy Xt Ω Wt Xt Xt Xt1
    (by dsimp only [Xt1, Xt, Δt, Wt, Ω, ε]
        rw [XMat_succ P αk (P.hUy_cov hy) hk0 t, MStar_def]
        simp only [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul])
    rfl rfl
  set B := CDeltaConst P αk * Real.sqrt (klMaxBound ι β P.Ωg P.η)
  have hΔ := spectralNorm_DeltaMat_le_uniform P hα_pos hα_le hy hhk0 t
  have hB_sq : B ^ 2 = (CDeltaConst P αk) ^ 2 * klMaxBound ι β P.Ωg P.η := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt (klMaxBound_pos ι β P.hΩg_pos P.hη_pos).le]
  have hpsd_Δ : (B ^ 2 • (Xtᵀ * Xt) - Xtᵀ * (Δtᵀ * Δt) * Xt).PosSemidef := by
    have h1 := (posSemidef_sq_sub_transpose_mul_self hΔ).conjTranspose_mul_mul_same Xt
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h1
    dsimp only [Δt]
    simpa only [Matrix.mul_assoc] using h1
  have hΩ_eq : Ωᵀ * Ω = (ε ^ 2)⁻¹ • (Xtᵀ * (Δtᵀ * Δt) * Xt) := by
    dsimp only [Ω]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, ← sq]
    simp only [Matrix.mul_assoc]
  have hscaled : ((sConst * B ^ 2 / ε ^ 2) • (Xtᵀ * Xt) - sConst • (Ωᵀ * Ω)).PosSemidef := by
    have hs_pos : 0 ≤ sConst / ε ^ 2 := div_nonneg sConst_pos.le (sq_nonneg ε)
    convert hpsd_Δ.smul hs_pos using 1
    rw [hΩ_eq, smul_sub, smul_smul, smul_smul, div_mul_eq_mul_div, ← div_eq_mul_inv]
  have hs_pos : hStar P y ∈ posSimplexProd ι β := hStar_mem_posSimplexProd P (P.hUy_cov hy)
  have hPm_lo : (Xtᵀ * Pm * Xt - CPConst P αk • (Xtᵀ * Xt)).PosSemidef := by
    have h1 := (posSemidef_PMat_sub P hα_pos hs_pos).conjTranspose_mul_mul_same Xt
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h1
  set δ : ℝ := (B ^ 2 - ε ^ 2) / ((ε ^ 2 / 4) * CPConst P αk)
  have hδ_nn : 0 ≤ δ := by
    have hε_le_B : ε ≤ B := epsJacobian_le_CDelta_sqrt P αk
    have hsq : ε ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le_B 2
    have hCP_pos := CPConst_pos P hα_pos
    exact div_nonneg (sub_nonneg.mpr hsq) (by positivity)
  have hPm_scaled := hPm_lo.smul hδ_nn
  have hXX : (Xtᵀ * Xt).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Xt
  convert ((hq.add hscaled).add hPm_scaled).add hXX using 1
  dsimp only [Xt, Xt1, Wt, Pm, δ, ε]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [tlambdaRate_def, hB_sq, sConst_def]
  field_simp [hε_pos.ne', (CPConst_pos P hα_pos).ne']
  ring

private lemma XMat_sq_norm_unroll (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) {r : ℝ} (hr_pos : 0 < r)
    (hr_gt : 1 - P.η * αk < r) (t₀ m : ℕ)
    (hstep : ∀ s, t₀ ≤ s →
      ((r • ((XMat P αk y hk0 s)ᵀ * PMat P αk (hStar P y) * XMat P αk y hk0 s) +
          omegaConst P αk • ((WMat P αk y hk0 s)ᵀ * WMat P αk y hk0 s)) -
        (XMat P αk y hk0 (s + 1))ᵀ * PMat P αk (hStar P y) *
          XMat P αk y hk0 (s + 1)).PosSemidef) :
    let φ := (1 - P.η * αk) / r
    Matrix.spectralNorm (XMat P αk y hk0 (t₀ + m)) ^ 2 ≤
      (r ^ m / nuMin ι β P.Ωg P.η) * Matrix.spectralNorm (XMat P αk y hk0 t₀) ^ 2 +
        (thetaConst P αk * klDivProd (hStar P y) hk0 / (1 - φ)) *
          (1 - φ ^ m) * r ^ (t₀ + m - 1) := by
  dsimp only
  set φ : ℝ := (1 - P.η * αk) / r
  set X := XMat P αk y hk0
  set W := WMat P αk y hk0
  set Pm := PMat P αk (hStar P y)
  set kl := klDivProd (hStar P y) hk0
  set ν := nuMin ι β P.Ωg P.η
  have h1ηα_pos : 0 < 1 - P.η * αk := one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hφ_pos : 0 < φ := div_pos h1ηα_pos hr_pos
  have hφ_lt1 : φ < 1 := (div_lt_one hr_pos).mpr hr_gt
  have h1φ_pos : 0 < 1 - φ := sub_pos.mpr hφ_lt1
  have hCP_pos := CPConst_pos P hα_pos
  have hω_pos := omegaConst_pos P hα_pos
  have hν_pos : 0 < ν := nuMin_pos ι β
  have hkl_nn : 0 ≤ kl := by
    have hhk0_pos := nuMinSimplexProd_subset_posSimplexProd hν_pos
      (by rwa [← interiorSimplexProd_def])
    exact klDivProd_nonneg (hStar_mem_simplexProd P y) hhk0_pos
  have hs_int : hStar P y ∈ interiorSimplexProd ι β P.Ωg P.η := hStar_mem_interiorSimplexProd P hy
  have hs_pos : hStar P y ∈ posSimplexProd ι β := hStar_mem_posSimplexProd P (P.hUy_cov hy)
  have hPm_lo_mat : ((X (t₀ + m))ᵀ * Pm * X (t₀ + m) -
      CPConst P αk • ((X (t₀ + m))ᵀ * X (t₀ + m))).PosSemidef := by
    have h1 := (posSemidef_PMat_sub P hα_pos hs_pos).conjTranspose_mul_mul_same (X (t₀ + m))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h1
  have hPm_hi_mat :
      ((CPConst P αk / ν) • ((X t₀)ᵀ * X t₀) - (X t₀)ᵀ * Pm * X t₀).PosSemidef := by
    have h1 := (posSemidef_sub_PMat P hα_pos hs_int).conjTranspose_mul_mul_same (X t₀)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h1
  set CW : ℝ := (CUConst P αk + P.C0Const * CDeltaConst P αk) ^ 2
  have hCW_nn : 0 ≤ CW := sq_nonneg _
  have hsum_bound : ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * (1 - P.η * αk) ^ (t₀ + j) ≤
      ((1 - φ ^ m) / (1 - φ)) * r ^ (t₀ + m - 1) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hterm (j : ℕ) (hj : j ∈ Finset.range m) :
          r ^ (m - 1 - j) * (1 - P.η * αk) ^ (t₀ + j) =
            r ^ (t₀ + m - 1) * φ ^ t₀ * φ ^ j := by
        have hjm : j < m := Finset.mem_range.mp hj
        have h1 : 1 - P.η * αk = φ * r := (div_mul_cancel₀ _ hr_pos.ne').symm
        have hexp : m - 1 - j + (t₀ + j) = t₀ + m - 1 := by omega
        calc r ^ (m - 1 - j) * (1 - P.η * αk) ^ (t₀ + j)
            = r ^ (m - 1 - j) * (φ * r) ^ (t₀ + j) := by rw [h1]
          _ = (r ^ (m - 1 - j) * r ^ (t₀ + j)) * φ ^ (t₀ + j) := by rw [mul_pow]; ring
          _ = r ^ (m - 1 - j + (t₀ + j)) * (φ ^ t₀ * φ ^ j) := by
              rw [← pow_add r, pow_add φ]
          _ = r ^ (t₀ + m - 1) * φ ^ t₀ * φ ^ j := by rw [hexp]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        geom_sum_eq hφ_lt1.ne m, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hφt0_le : φ ^ t₀ ≤ 1 := pow_le_one₀ hφ_pos.le hφ_lt1.le
      have h1m_nn : 0 ≤ (1 - φ ^ m) / (1 - φ) :=
        div_nonneg (sub_nonneg.mpr (pow_le_one₀ hφ_pos.le hφ_lt1.le)) h1φ_pos.le
      calc r ^ (t₀ + m - 1) * φ ^ t₀ * ((1 - φ ^ m) / (1 - φ))
          ≤ r ^ (t₀ + m - 1) * 1 * ((1 - φ ^ m) / (1 - φ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hφt0_le (pow_nonneg hr_pos.le _)) h1m_nn
        _ = ((1 - φ ^ m) / (1 - φ)) * r ^ (t₀ + m - 1) := by ring
  set R : ℝ := (r ^ m / ν) * Matrix.spectralNorm (X t₀) ^ 2 +
    (thetaConst P αk * kl / (1 - φ)) * (1 - φ ^ m) * r ^ (t₀ + m - 1)
  have h1φm_nn : 0 ≤ 1 - φ ^ m := sub_nonneg.mpr (pow_le_one₀ hφ_pos.le hφ_lt1.le)
  have hθ_pos : 0 < thetaConst P αk := thetaConst_pos P hα_pos hα_le
  have hR_nn : 0 ≤ R := by positivity
  have hvec (v : UpperSpace α) : ‖(X (t₀ + m)).toEuclideanLin v‖ ^ 2 ≤ R * ‖v‖ ^ 2 := by
    let q : ℕ → ℝ := fun s ↦ v.ofLp ⬝ᵥ (((X s)ᵀ * Pm * X s) *ᵥ v.ofLp)
    let w : ℕ → ℝ := fun s ↦ v.ofLp ⬝ᵥ (((W s)ᵀ * W s) *ᵥ v.ofLp)
    have hq_step (s : ℕ) (hs : t₀ ≤ s) : q (s + 1) ≤ r * q s + omegaConst P αk * w s := by
      have hnn := (hstep s hs).dotProduct_mulVec_nonneg v.ofLp
      rw [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, sub_nonneg] at hnn
      exact hnn
    have hunroll := unroll_quad_rec q w t₀ hr_pos.le hq_step m
    have hlo : CPConst P αk * ‖(X (t₀ + m)).toEuclideanLin v‖ ^ 2 ≤ q (t₀ + m) := by
      have hnn := hPm_lo_mat.dotProduct_mulVec_nonneg v.ofLp
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, dotProduct_transpose_mul_self, sub_nonneg] at hnn
      exact hnn
    have hhi : q t₀ ≤ (CPConst P αk / ν) * (Matrix.spectralNorm (X t₀) ^ 2 * ‖v‖ ^ 2) := by
      have hnn := hPm_hi_mat.dotProduct_mulVec_nonneg v.ofLp
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, dotProduct_transpose_mul_self, sub_nonneg] at hnn
      have hXv : ‖(X t₀).toEuclideanLin v‖ ^ 2 ≤ Matrix.spectralNorm (X t₀) ^ 2 * ‖v‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm _ v)
          2).trans_eq (mul_pow _ _ 2)
      exact hnn.trans (mul_le_mul_of_nonneg_left hXv (div_nonneg hCP_pos.le hν_pos.le))
    have hw_le (s : ℕ) : w s ≤ CW * kl * (1 - P.η * αk) ^ s * ‖v‖ ^ 2 := by
      have hw_eq : w s = ‖(W s).toEuclideanLin v‖ ^ 2 := dotProduct_transpose_mul_self (W s) v
      have hWv : ‖(W s).toEuclideanLin v‖ ^ 2 ≤ Matrix.spectralNorm (W s) ^ 2 * ‖v‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm _ v)
          2).trans_eq (mul_pow _ _ 2)
      have hW_sq := spectralNorm_WMat_sq_le P hα_pos hα_le hy hhk0 s
      rw [hw_eq]
      exact hWv.trans (mul_le_mul_of_nonneg_right hW_sq (sq_nonneg ‖v‖))
    have hsum_w : ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * w (t₀ + j) ≤
        CW * kl * (((1 - φ ^ m) / (1 - φ)) * r ^ (t₀ + m - 1)) * ‖v‖ ^ 2 := by
      calc ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * w (t₀ + j)
          ≤ ∑ j ∈ Finset.range m, r ^ (m - 1 - j) *
              (CW * kl * (1 - P.η * αk) ^ (t₀ + j) * ‖v‖ ^ 2) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hw_le (t₀ + j)) (pow_nonneg hr_pos.le _)
        _ = (CW * kl * ‖v‖ ^ 2) *
              ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * (1 - P.η * αk) ^ (t₀ + j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ ≤ (CW * kl * ‖v‖ ^ 2) * (((1 - φ ^ m) / (1 - φ)) * r ^ (t₀ + m - 1)) :=
            mul_le_mul_of_nonneg_left hsum_bound (by positivity)
        _ = CW * kl * (((1 - φ ^ m) / (1 - φ)) * r ^ (t₀ + m - 1)) * ‖v‖ ^ 2 := by ring
    have hcomb : CPConst P αk * ‖(X (t₀ + m)).toEuclideanLin v‖ ^ 2 ≤
        CPConst P αk * (R * ‖v‖ ^ 2) := by
      calc CPConst P αk * ‖(X (t₀ + m)).toEuclideanLin v‖ ^ 2
          ≤ q (t₀ + m) := hlo
        _ ≤ r ^ m * q t₀ +
              omegaConst P αk * ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * w (t₀ + j) :=
            hunroll
        _ ≤ r ^ m * ((CPConst P αk / ν) * (Matrix.spectralNorm (X t₀) ^ 2 * ‖v‖ ^ 2)) +
              omegaConst P αk *
                (CW * kl * (((1 - φ ^ m) / (1 - φ)) * r ^ (t₀ + m - 1)) * ‖v‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hhi (pow_nonneg hr_pos.le m))
              (mul_le_mul_of_nonneg_left hsum_w hω_pos.le)
        _ = CPConst P αk * (R * ‖v‖ ^ 2) := by
            dsimp only [R]; rw [thetaConst_def]; dsimp only [CW]
            field_simp [hCP_pos.ne', hν_pos.ne', h1φ_pos.ne']
    exact le_of_mul_le_mul_left hcomb hCP_pos
  have hspec : Matrix.spectralNorm (X (t₀ + m)) ≤ Real.sqrt R := by
    refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg R)).mpr fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg v))).mp ?_
    rw [mul_pow, Real.sq_sqrt hR_nn]
    exact hvec v
  exact (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hspec 2).trans_eq (Real.sq_sqrt hR_nn)

/-- **Lemma 22(a) (`lemma:Stab_dyn`)**: post-threshold geometric bound for `‖X_{k,t}‖²` when
`t ≥ T_k^0`. -/
theorem XMat_sq_norm_ge_T0 (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) {t : ℕ} (ht : T0Nat P αk ≤ t) :
    Matrix.spectralNorm (XMat P αk y hk0 t) ^ 2 ≤
      (lambdaRate P αk ^ (t - T0Nat P αk) / nuMin ι β P.Ωg P.η) *
          Matrix.spectralNorm (XMat P αk y hk0 (T0Nat P αk)) ^ 2 +
        (thetaConst P αk * klDivProd (hStar P y) hk0 / (1 - phiRate P αk)) *
          (1 - phiRate P αk ^ (t - T0Nat P αk)) * lambdaRate P αk ^ (t - 1) := by
  have hlam_pos := lambdaRate_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hlam_gt : 1 - P.η * αk < lambdaRate P αk := by
    rw [lambdaRate_def]; linarith [mul_pos P.hη_pos hα_pos]
  have hu := XMat_sq_norm_unroll P hα_pos hα_le hy hhk0 hlam_pos hlam_gt (T0Nat P αk)
    (t - T0Nat P αk) fun s hs ↦ XMat_PMat_step_ge_T0 P hα_pos hα_le hy hhk0 hs
  dsimp only at hu
  rwa [Nat.add_sub_of_le ht, ← phiRate_def] at hu

/-- **Lemma 22(b) (`lemma:Stab_dyn`)**: pre-threshold growth bound for `‖X_{k,t}‖²` valid for
all `t : ℕ`. -/
theorem XMat_sq_norm_le_T0 (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) (t : ℕ) :
    Matrix.spectralNorm (XMat P αk y hk0 t) ^ 2 ≤
      (tlambdaRate P αk ^ t / nuMin ι β P.Ωg P.η) * P.C0Const ^ 2 +
        (thetaConst P αk * klDivProd (hStar P y) hk0 / (1 - tphiRate P αk)) *
          (1 - tphiRate P αk ^ t) * tlambdaRate P αk ^ (t - 1) := by
  have htlam_pos := tlambdaRate_pos P hα_pos hα_le
  have htlam_gt : 1 - P.η * αk < tlambdaRate P αk := by
    have hlam_gt : 1 - P.η * αk < lambdaRate P αk := by
      rw [lambdaRate_def]; linarith [mul_pos P.hη_pos hα_pos]
    exact lt_of_lt_of_le hlam_gt (lambdaRate_le_tlambdaRate P hα_pos hα_le)
  have hu := XMat_sq_norm_unroll P hα_pos hα_le hy hhk0 htlam_pos htlam_gt 0 t
    fun s _ ↦ XMat_PMat_step_all P hα_pos hα_le hy hhk0 s
  dsimp only at hu
  rw [zero_add, ← tphiRate_def] at hu
  have hX0 : Matrix.spectralNorm (XMat P αk y hk0 0) ^ 2 ≤ P.C0Const ^ 2 := by
    rw [XMat_zero, Matrix.spectralNorm_neg]
    exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) (spectralNorm_RStar_le P hy) 2
  have hν_pos : 0 < nuMin ι β P.Ωg P.η := nuMin_pos ι β
  have hfirst : (tlambdaRate P αk ^ t / nuMin ι β P.Ωg P.η) *
      Matrix.spectralNorm (XMat P αk y hk0 0) ^ 2 ≤
      (tlambdaRate P αk ^ t / nuMin ι β P.Ωg P.η) * P.C0Const ^ 2 :=
    mul_le_mul_of_nonneg_left hX0 (div_nonneg (pow_nonneg htlam_pos.le t) hν_pos.le)
  exact hu.trans (add_le_add hfirst le_rfl)

/-- **Lemma 4 (`lemma:ConvgRate-Jacobian`)** for inner iterates: geometric bound on `‖X_{k,t}‖²`
for `t ≥ T_k^0`. -/
theorem spectralNorm_XMat_sq_le (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) {t : ℕ} (ht : T0Nat P αk ≤ t) :
    Matrix.spectralNorm (XMat P αk y hk0 t) ^ 2 ≤
      lambdaRate P αk ^ t *
        (Gamma1Const P αk + Gamma2Const P αk * klDivProd (hStar P y) hk0) := by
  set T0 := T0Nat P αk
  set lam := lambdaRate P αk
  set tlam := tlambdaRate P αk
  set ν := nuMin ι β P.Ωg P.η
  set θ := thetaConst P αk
  set φ := phiRate P αk
  set tφ := tphiRate P αk
  set kl := klDivProd (hStar P y) hk0
  have hlam_pos := lambdaRate_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have htlam_pos := tlambdaRate_pos P hα_pos hα_le
  have hν_pos : 0 < ν := nuMin_pos ι β
  have hθ_pos := thetaConst_pos P hα_pos hα_le
  have hφ_pos := phiRate_pos P hα_le
  have hφ_lt1 := phiRate_lt_one P hα_pos hα_le
  have h1φ_pos : 0 < 1 - φ := sub_pos.mpr hφ_lt1
  have htφ_pos := tphiRate_pos P hα_pos hα_le
  have htφ_lt1 := tphiRate_lt_one P hα_pos hα_le
  have h1tφ_pos : 0 < 1 - tφ := sub_pos.mpr htφ_lt1
  have hkl_nn : 0 ≤ kl := by
    have hhk0_pos := nuMinSimplexProd_subset_posSimplexProd hν_pos
      (by rwa [← interiorSimplexProd_def])
    exact klDivProd_nonneg (hStar_mem_simplexProd P y) hhk0_pos
  have ha := XMat_sq_norm_ge_T0 P hα_pos hα_le hy hhk0 ht
  have hb := XMat_sq_norm_le_T0 P hα_pos hα_le hy hhk0 T0
  have hcomb : Matrix.spectralNorm (XMat P αk y hk0 t) ^ 2 ≤
      (lam ^ (t - T0) / ν) * ((tlam ^ T0 / ν) * P.C0Const ^ 2 +
        (θ * kl / (1 - tφ)) * (1 - tφ ^ T0) * tlam ^ (T0 - 1)) +
        (θ * kl / (1 - φ)) * (1 - φ ^ (t - T0)) * lam ^ (t - 1) :=
    ha.trans (add_le_add
      (mul_le_mul_of_nonneg_left hb (div_nonneg (pow_nonneg hlam_pos.le _) hν_pos.le)) le_rfl)
  have hterm1 : (lam ^ (t - T0) / ν) * ((tlam ^ T0 / ν) * P.C0Const ^ 2) =
      lam ^ t * Gamma1Const P αk := by
    have hpow_t : lam ^ t = lam ^ (t - T0) * lam ^ T0 := by
      rw [← pow_add, Nat.sub_add_cancel ht]
    rw [Gamma1Const_def]
    dsimp only [T0, lam, tlam, ν]
    rw [div_pow, hpow_t]
    field_simp [hlam_pos.ne', hν_pos.ne']
    ring
  have htermA : (lam ^ (t - T0) / ν) * ((θ * kl / (1 - tφ)) * (1 - tφ ^ T0) * tlam ^ (T0 - 1)) ≤
      lam ^ t * ((θ / lam) * (if T0 = 0 then 0 else
        (tlam / lam) ^ (T0 - 1) / ν / (1 - tφ)) * kl) := by
    split_ifs with hT0
    · simp [hT0]
    · have hT0_pos : 0 < T0 := Nat.pos_of_ne_zero hT0
      have h1tφ_le : 1 - tφ ^ T0 ≤ 1 := by
        linarith [pow_nonneg htφ_pos.le T0]
      have hpow_t : lam ^ t = lam ^ (t - T0) * lam ^ T0 := by
        rw [← pow_add, Nat.sub_add_cancel ht]
      have hpow_T0 : lam ^ T0 = lam ^ (T0 - 1) * lam := by
        rw [← pow_succ, Nat.sub_add_cancel hT0_pos]
      have hid : (lam ^ (t - T0) / ν) * ((θ * kl / (1 - tφ)) * 1 * tlam ^ (T0 - 1)) =
          lam ^ t * ((θ / lam) * ((tlam / lam) ^ (T0 - 1) / ν / (1 - tφ)) * kl) := by
        dsimp only [T0, lam, tlam, ν, θ, tφ, kl]
        rw [hpow_t, hpow_T0, div_pow]
        field_simp [hlam_pos.ne', hν_pos.ne', h1tφ_pos.ne']
        ring
      refine le_trans ?_ hid.le
      gcongr
  have htermB : (θ * kl / (1 - φ)) * (1 - φ ^ (t - T0)) * lam ^ (t - 1) ≤
      lam ^ t * ((θ / lam) * (1 / (1 - φ)) * kl) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hT0 : T0 = 0 := Nat.le_zero.mp ht
      rw [hT0, Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul]
      positivity
    · have h1φ_le : 1 - φ ^ (t - T0) ≤ 1 := by
        linarith [pow_nonneg hφ_pos.le (t - T0)]
      have hpow_t : lam ^ t = lam ^ (t - 1) * lam := by
        rw [← pow_succ, Nat.sub_add_cancel ht_pos]
      have hid : (θ * kl / (1 - φ)) * 1 * lam ^ (t - 1) =
          lam ^ t * ((θ / lam) * (1 / (1 - φ)) * kl) := by
        rw [hpow_t]
        dsimp only [lam]
        field_simp [hlam_pos.ne', h1φ_pos.ne']
      refine le_trans ?_ hid.le
      gcongr
  refine hcomb.trans ?_
  calc (lam ^ (t - T0) / ν) * ((tlam ^ T0 / ν) * P.C0Const ^ 2 +
          (θ * kl / (1 - tφ)) * (1 - tφ ^ T0) * tlam ^ (T0 - 1)) +
        (θ * kl / (1 - φ)) * (1 - φ ^ (t - T0)) * lam ^ (t - 1)
      = (lam ^ (t - T0) / ν) * ((tlam ^ T0 / ν) * P.C0Const ^ 2) +
          ((lam ^ (t - T0) / ν) * ((θ * kl / (1 - tφ)) * (1 - tφ ^ T0) * tlam ^ (T0 - 1)) +
          (θ * kl / (1 - φ)) * (1 - φ ^ (t - T0)) * lam ^ (t - 1)) := by ring
    _ ≤ lam ^ t * Gamma1Const P αk +
          (lam ^ t * ((θ / lam) * (if T0 = 0 then 0 else
            (tlam / lam) ^ (T0 - 1) / ν / (1 - tφ)) * kl) +
          lam ^ t * ((θ / lam) * (1 / (1 - φ)) * kl)) :=
        add_le_add hterm1.le (add_le_add htermA htermB)
    _ = lam ^ t * (Gamma1Const P αk + Gamma2Const P αk * kl) := by
        rw [Gamma2Const_def]; dsimp only [T0, lam, tlam, ν, θ, φ, tφ, kl]; ring

/-- **Lemma 4 (`lemma:ConvgRate-Jacobian`)**: geometric convergence of the Algorithm 1 Jacobian
error `ε_R^{k,t} ≤ λ_k^t (Γ_{1k} + Γ_{2k} ε_h^{k,0})` for `0 < α_k ≤ ᾱ` and `t ≥ T_k^0`. -/
theorem errR_le (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    {h0 : LowerSpace ι β} {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) (hα0 : ∀ j, 0 ≤ αstep j)
    (hα1 : ∀ j, P.η * αstep j ≤ 1) {k : ℕ} (hk_pos : 0 < αstep k)
    (hk_le : αstep k ≤ P.barAlpha) {t : ℕ} (ht : T0Nat P (αstep k) ≤ t) :
    errR P D αstep βstep h0 y0 k t ≤
      lambdaRate P (αstep k) ^ t *
        (Gamma1Const P (αstep k) + Gamma2Const P (αstep k) * errH P D αstep βstep h0 y0 k 0) := by
  have h1 := spectralNorm_XMat_sq_le P hk_pos hk_le (algoY_mem_C P D αstep βstep h0 hy0 k)
    (algoH0_mem_interiorSimplexProd P D αstep βstep hy0 hh0 hα0 hα1 k) ht
  rwa [XMat_def, ← algoR_def, ← errR_eq_spectralNorm_sub_sq,
    ← algoH_zero P D αstep βstep h0 y0 k, ← errH_def] at h1

end StabilityAndConvergence

end Papers.arxiv_2306_14235
