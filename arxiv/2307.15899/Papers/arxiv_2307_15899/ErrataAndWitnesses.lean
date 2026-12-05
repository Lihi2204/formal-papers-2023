module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Xue Hong, "Exponential
   DG methods for Vlasov equations", arXiv:2307.15899, https://arxiv.org/abs/2307.15899.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15899.DGApproximation
public import Papers.arxiv_2307_15899.DGMatrix
public import Papers.arxiv_2307_15899.DGMatrixKernel
public import Papers.arxiv_2307_15899.DGMatrixSpectrum
public import Papers.arxiv_2307_15899.DGTransportError
public import Papers.arxiv_2307_15899.FourierVlasovMaxwell1D2V
public import Papers.arxiv_2307_15899.LawsonCore
public import Papers.arxiv_2307_15899.VlasovAmpere
public import Papers.arxiv_2307_15899.VlasovMaxwell1D2V
public import Papers.arxiv_2307_15899.VlasovMaxwell2D

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Normed

/-!
# Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module serves two verification roles for the formalization of `arXiv:2307.15899`:

1. **Machine-checked counterexamples for `README.md#formalization-notes`**:
   - **Erratum 1 (Euclidean vs. $L^2$/$\mathcal{M}$-orthogonal projection $\Pi$ onto $\ker(A)$ for
     $k \ge 2$, Remark 4 L714–722 and Appendix C L2385–2419)**: At $k = 2, N = 3, \Delta x = 1$
     (odd case $(k+1)N = 9$, $\ker(A) = \mathrm{span}\{u_1\}$), the literal Euclidean orthogonal
     projection $\Pi_{\mathrm{euc}} = \frac{1}{3} u_1 u_1^T$ onto $\ker(A)$ satisfies
     $(\Pi_{\mathrm{euc}} A)_{(0,0),(0,1)} = -5/6 \ne 0$. Consequently
     $(I - \Pi_{\mathrm{euc}}) A \ne A$, breaking eq. (528) and the discrete Poisson invariance of
     Proposition 3 under the linear Vlasov–Ampère flow. Replacing $\Pi_{\mathrm{euc}}$ by the
     $L^2$-orthogonal ($\mathcal{M}$-orthogonal) projection `dgProjection` restores
     $\Pi A = A \Pi = 0$ and Propositions 3–6 identically. We also verify the Appendix C
     normalization/orthogonality discrepancies for $u_1$ and $u_2$ at $k = 2, N = 2$.
   - **Erratum 2 (Missing $\Delta t$ in Appendix D Proposition formula for ${}_e\mathcal{E}_{1,k}$,
     L2544)**: The stated formula $(i\Delta v_1\Delta v_2/k)(1 - e^{-ik v_{1,j_1}})$ omits
     $\Delta t$ (present in the proof at L2623). At $k = 1, \Delta v_1 = \Delta v_2 = 1,
     v_{1,1} = 1/2, \Delta t = 4\pi > 0$, the exact exponential entry is $0$ whereas the stated
     expression is nonzero.

2. **Intended-domain joint non-vacuity witnesses**:
   - Concrete non-degenerate instantiations verifying joint satisfiability of hypotheses for
     Proposition 1, Remarks 1–2, Appendix B (Lemmas B.1–B.2, Theorems B.1–B.2), Proposition 2
     (with $u_0(x) = \sin x$ on $[0, 2\pi]$), an explicit 3-stage, 3rd-order `ButcherTableau`
     (`rk33Tableau`, RK(3,3) from Section 5), Propositions 3, 4, 5, 6 (with a genuinely
     time-evolving `IsSemiDiscreteDG2DSol`), 7 (with a genuinely time-evolving
     `IsSemiDiscreteFourier2DSol`), 8, and Appendix D.

## Main declarations

- `eucProj_k2_N3`, `eucProj_k2_N3_is_euc_proj`, `eucProj_k2_N3_mul_dgMatrix_entry`,
  `eucProj_k2_N3_mul_dgMatrix_ne_zero`, `eucProj_k2_N3_breaks_poisson_invariance`
- `appendixC_u2_k2_not_orthogonal_to_u1`
- `appendixD_stated_E1k`, `appendixD_stated_E1k_ne_exp_entry`
- `rk33Tableau`, `rk33Tableau_isExplicit`
- `witness_prop1_and_appendixC`, `witness_prop2_sin`, `witness_prop3_va_rk33_CD4`,
  `witness_prop4_and_prop5_vm1D2V_rk33_CD4`, `witness_prop6_dg2D_sol`,
  `witness_prop7_and_prop8_fourier2D`, `witness_appendixD_fourier1D2V`
-/

namespace Papers.arxiv_2307_15899

open Matrix
open scoped Kronecker

public section

noncomputable section

/-! ### 1. Erratum 1: Euclidean vs. `L²` (`ℳ`-Orthogonal) Projection for `k = 2, N = 3` -/

/-- Explicit inverse of the local mass matrix $M_2$ at degree $k = 2$:
$M_2^{-1} = \begin{pmatrix} 9/4 & 0 & -15 \\ 0 & 12 & 0 \\ -15 & 0 & 180 \end{pmatrix}$. -/
private def localMassMatrix2Inv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(9 / 4 : ℝ), 0, -15;
     0, 12, 0;
     -15, 0, 180]

private lemma localMassMatrix_two_inv_eq : (localMassMatrix 2)⁻¹ = localMassMatrix2Inv := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [localMassMatrix_apply, localMassMatrix2Inv] <;> norm_num

/-- Literal Euclidean orthogonal projection $\Pi_{\mathrm{euc}} = \frac{1}{3} u_1 u_1^T$ onto
$\ker(A) = \mathrm{span}\{u_1\}$ at $k = 2, N = 3$. -/
def eucProj_k2_N3 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun r c ↦ if r.2.1 = 0 ∧ c.2.1 = 0 then (1 / 3 : ℝ) else 0

/-- Entry formula for `eucProj_k2_N3`. -/
@[simp]
lemma eucProj_k2_N3_apply (r c : Fin 3 × Fin 3) :
    eucProj_k2_N3 r c = if r.2.1 = 0 ∧ c.2.1 = 0 then (1 / 3 : ℝ) else 0 := by
  rfl

/-- `eucProj_k2_N3` is indeed the exact Euclidean orthogonal projection onto $\ker(A)$ for
$k = 2, N = 3$: symmetric, idempotent, fixing $u_1$, and with range $\ker(A)$. -/
theorem eucProj_k2_N3_is_euc_proj :
    eucProj_k2_N3.IsSymm ∧
    eucProj_k2_N3 * eucProj_k2_N3 = eucProj_k2_N3 ∧
    eucProj_k2_N3 *ᵥ dgConstVec 2 3 = dgConstVec 2 3 ∧
    dgMatrix 2 3 1 * eucProj_k2_N3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨i, l⟩ ⟨j, m⟩
    simp only [transpose_apply, eucProj_k2_N3_apply, and_comm]
  · ext ⟨i, l⟩ ⟨j, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [eucProj_k2_N3_apply]
    fin_cases i <;> fin_cases l <;> fin_cases j <;> fin_cases m <;> simp
  · ext ⟨i, l⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, eucProj_k2_N3_apply, dgConstVec_apply]
    fin_cases i <;> fin_cases l <;> simp
  · ext ⟨i, l⟩ ⟨j, m⟩
    have hmul : (dgMatrix 2 3 1 * eucProj_k2_N3) (i, l) (j, m) =
        if m.1 = 0 then (1 / 3 : ℝ) * (dgMatrix 2 3 1 *ᵥ dgConstVec 2 3) (i, l) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [eucProj_k2_N3_apply, mulVec, dotProduct, Fintype.sum_prod_type, dgConstVec_apply]
      by_cases hm : m.1 = 0
      · simp only [hm, and_true, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs <;> ring
      · simp [hm]
    rw [hmul, dgMatrix_mulVec_dgConstVec]
    simp

/-- Exact entry evaluation: $(\Pi_{\mathrm{euc}} A)_{(0,0),(0,1)} = -5/6$ at $k = 2, N = 3,
\Delta x = 1$. -/
theorem eucProj_k2_N3_mul_dgMatrix_entry :
    (eucProj_k2_N3 * dgMatrix 2 3 1) (0, 0) (0, 1) = -(5 / 6 : ℝ) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrow : ∀ j : Fin 3,
      ∑ l : Fin 3, eucProj_k2_N3 (0, 0) (j, l) * dgMatrix 2 3 1 (j, l) (0, 1) =
        (1 / 3 : ℝ) * dgMatrix 2 3 1 (j, 0) (0, 1) := by
    intro j
    rw [Fin.sum_univ_three]
    simp [eucProj_k2_N3_apply]
  simp_rw [hrow, ← Finset.mul_sum]
  have hA : ∀ j : Fin 3,
      dgMatrix 2 3 1 (j, 0) (0, 1) =
        ∑ m : Fin 3, localMassMatrix2Inv 0 m *
          ((if j = 0 then localStiffFlux1 2 m 1 else 0) +
           (if 0 = j + 1 then localFluxRight 2 m 1 else 0) +
           (if j = 0 + 1 then localFluxLeft 2 m 1 else 0)) := by
    intro j
    rw [dgMatrix_def, dgMatrixUnit_def, inv_one, one_smul, globalMassMatrix_inv,
      localMassMatrix_two_inv_eq, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [kroneckerMap_apply, globalFluxMatrix_def, cyclicShiftMatrix_apply, Matrix.one_apply]
    · intro a _ ha
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [kroneckerMap_apply, ha.symm]
    · simp
  simp_rw [hA, Fin.sum_univ_three]
  simp only [localMassMatrix2Inv, localStiffFlux1_apply, localFluxRight_apply,
    localFluxLeft_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- Erratum 1 counterexample: at $k = 2, N = 3, \Delta x = 1$, the Euclidean orthogonal projection
$\Pi_{\mathrm{euc}}$ onto $\ker(A)$ does NOT satisfy $\Pi_{\mathrm{euc}} A = 0$. -/
theorem eucProj_k2_N3_mul_dgMatrix_ne_zero :
    eucProj_k2_N3 * dgMatrix 2 3 1 ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_fun h (0, 0)) (0, 1)
  rw [eucProj_k2_N3_mul_dgMatrix_entry] at h0
  norm_num at h0

/-- Erratum 1 impact on eq. (528) and Proposition 3: using $\Pi_{\mathrm{euc}}$ at
$k = 2, N = 3, \Delta x = 1$, the time derivative of the discrete Poisson residual along the
linear Vlasov–Ampère flow with $N_v = 1, \Delta v = 1, v_1 = 1$ fails to vanish at the concrete
modal vector $f_0 = e_{(0,1)}$ (where it evaluates to $5/6 \ne 0$). In contrast, the
$L^2$-orthogonal projection `dgProjection 2 3` satisfies `dgProjection 2 3 * dgMatrix 2 3 1 = 0`. -/
theorem eucProj_k2_N3_breaks_poisson_invariance :
    let A := dgMatrix 2 3 1
    let Pe := eucProj_k2_N3
    let f₀ : Fin 3 × Fin 3 → ℝ := fun p ↦ if p = (0, 1) then 1 else 0
    (((A + Pe) *ᵥ (-((1 - Pe) *ᵥ f₀)) + (1 - Pe) *ᵥ (A *ᵥ f₀)) : Fin 3 × Fin 3 → ℝ) (0, 0) =
        (5 / 6 : ℝ) ∧
    ((A + Pe) *ᵥ (-((1 - Pe) *ᵥ f₀)) + (1 - Pe) *ᵥ (A *ᵥ f₀)) ≠ 0 ∧
    dgProjection 2 3 * A = 0 := by
  intro A Pe f₀
  have hAe : A * Pe = 0 := eucProj_k2_N3_is_euc_proj.2.2.2
  have hPe2 : Pe * Pe = Pe := eucProj_k2_N3_is_euc_proj.2.1
  have hsimp : (A + Pe) *ᵥ (-((1 - Pe) *ᵥ f₀)) + (1 - Pe) *ᵥ (A *ᵥ f₀) = -(Pe * A) *ᵥ f₀ := by
    rw [Matrix.mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← Matrix.neg_mulVec, ← Matrix.add_mulVec]
    congr 1
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, mul_one, mul_one, hAe, hPe2,
      sub_zero, sub_self, add_zero, Matrix.sub_mul, one_mul]
    abel
  have hentry : (-(Pe * A) *ᵥ f₀) (0, 0) = (5 / 6 : ℝ) := by
    rw [Matrix.neg_mulVec, Pi.neg_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single (0, 1)]
    · simp only [f₀, ↓reduceIte, mul_one, Pe, A]
      rw [eucProj_k2_N3_mul_dgMatrix_entry]
      norm_num
    · intro b _ hb; simp [f₀, hb]
    · simp
  refine ⟨by rw [hsimp, hentry], ?_, dgProjection_mul_dgMatrix 2 3 1⟩
  intro h0
  have hc := congr_fun h0 (0, 0)
  rw [hsimp, hentry] at hc
  norm_num at hc

/-- Appendix C (L2400–2419) normalization and orthogonality discrepancy:
at $k = 2, N = 2$, $u_1$ is unnormalized ($u_1 \cdot u_1 = 2 \ne 1$) and the listed second kernel
vector $u_2$ (`appendixC_u2_k2 2`) is not orthogonal to $u_1$ in either the Euclidean or the
$\mathcal{M}$-inner product (inner product $-1/6 \ne 0$ in both), whereas the Legendre kernel
vector `dgLegendreKernelVec 2 2` is strictly $\mathcal{M}$-orthogonal to $u_1$. -/
theorem appendixC_u2_k2_not_orthogonal_to_u1 :
    dgConstVec 2 2 ⬝ᵥ dgConstVec 2 2 = 2 ∧
    dgConstVec 2 2 ⬝ᵥ appendixC_u2_k2 2 = -(1 / 6 : ℝ) ∧
    dgConstVec 2 2 ⬝ᵥ (globalMassMatrix 2 2 *ᵥ appendixC_u2_k2 2) = -(1 / 6 : ℝ) ∧
    dgConstVec 2 2 ⬝ᵥ (globalMassMatrix 2 2 *ᵥ dgLegendreKernelVec 2 2) = 0 := by
  refine ⟨?_, ?_, ?_, dgConstVec_mass_orthogonal_dgLegendreKernelVec (k := 2) (N := 2) (by decide)⟩
  · simp [dotProduct, Fintype.sum_prod_type, dgConstVec_apply]
  · simp [dotProduct, Fintype.sum_prod_type, dgConstVec_apply, appendixC_u2_k2_apply,
      Fin.sum_univ_two]
    norm_num
  · simp only [dotProduct, mulVec, Fintype.sum_prod_type, globalMassMatrix_def, kroneckerMap_apply,
      Matrix.one_apply, dgConstVec_apply, appendixC_u2_k2_apply, localMassMatrix_apply,
      Fin.sum_univ_two]
    simp [Fin.sum_univ_succ]
    norm_num

/-! ### 2. Erratum 2: Missing `Δt` in Appendix D Proposition Formula for `_e E_{1,k}` -/

/-- Literal expression stated in the Appendix D Proposition (L2544) for the `(E_1, f_{j1, j2})`
block entry ${}_e\mathcal{E}_{1,k}$, omitting $\Delta t$. -/
def appendixD_stated_E1k (kmode dv1 dv2 v1val : ℝ) : ℂ :=
  (Complex.I * (dv1 : ℂ) * (dv2 : ℂ) / (kmode : ℂ)) *
    (1 - Complex.exp (-(Complex.I * (kmode : ℂ) * (v1val : ℂ))))

/-- Erratum 2 counterexample (Appendix D Proposition, L2544): at $k = 1$,
$\Delta v_1 = \Delta v_2 = 1$, $v_{1,0} = 1/2$, $\Delta t = 4\pi > 0$ (satisfying $k \ne 0$ and
$v_{1,0} \ne \pm 1$), the true `(Sum.inr 2, Sum.inl (0, 0))` entry of $\exp(\Delta t L)$ is $0$
(by `appendixD_exp_fourier1D2V`), whereas the stated formula omitting $\Delta t$ is nonzero. -/
theorem appendixD_stated_E1k_ne_exp_entry :
    let v1 : Fin 1 → ℝ := ![1 / 2]
    let v2 : Fin 1 → ℝ := ![0]
    let dt : ℝ := 4 * Real.pi
    0 < dt ∧
    (NormedSpace.exp (dt • fourier1D2VLinearMatrix 1 1 1 v1 v2)) (Sum.inr 2) (Sum.inl (0, 0)) = 0 ∧
    appendixD_stated_E1k 1 1 1 (v1 0) ≠ 0 ∧
    (NormedSpace.exp (dt • fourier1D2VLinearMatrix 1 1 1 v1 v2)) (Sum.inr 2) (Sum.inl (0, 0)) ≠
      appendixD_stated_E1k 1 1 1 (v1 0) := by
  intro v1 v2 dt
  have hdt : 0 < dt := by positivity
  have hv1 : ∀ j1 : Fin 1, v1 j1 ≠ 1 ∧ v1 j1 ≠ -1 := by
    intro j1; fin_cases j1; simp [v1]; norm_num
  have hexp := appendixD_exp_fourier1D2V (kmode := 1) one_ne_zero 1 1 v1 v2 hv1 dt
  have htrue : (NormedSpace.exp (dt • fourier1D2VLinearMatrix 1 1 1 v1 v2))
      (Sum.inr 2) (Sum.inl (0, 0)) = 0 := by
    rw [hexp, fourier1D2VExpMatrix_inr2_inl]
    simp only [v1, dt, Matrix.cons_val_zero, Complex.ofReal_one, mul_one, div_one]
    have harg : -(Complex.I * ((4 * Real.pi : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
        -(2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, sub_self, mul_zero]
  have hne : appendixD_stated_E1k 1 1 1 (v1 0) ≠ 0 := by
    unfold appendixD_stated_E1k
    simp only [v1, Matrix.cons_val_zero, Complex.ofReal_one, mul_one, div_one, ne_eq,
      mul_eq_zero, Complex.I_ne_zero, false_or, sub_eq_zero]
    intro h1
    have hre := congr_arg Complex.re h1.symm
    have hexpre : (Complex.exp (-(Complex.I * ((1 / 2 : ℝ) : ℂ)))).re = Real.cos (1 / 2) := by
      have harg : -(Complex.I * ((1 / 2 : ℝ) : ℂ)) = (((-(1 / 2) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
      simp only [mul_zero, mul_one, sub_zero, add_zero, Real.cos_neg]
    rw [hexpre, Complex.one_re] at hre
    have hlt : Real.cos (1 / 2) < 1 := by
      have h1_lt : (0 : ℝ) < 1 / 2 := by norm_num
      have h2_lt : (1 / 2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      have hsin : 0 < Real.sin (1 / 2) := Real.sin_pos_of_pos_of_lt_pi h1_lt h2_lt
      have hsq : Real.cos (1 / 2) ^ 2 = 1 - Real.sin (1 / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (1 / 2)]
      nlinarith
    linarith
  exact ⟨hdt, htrue, hne, by rw [htrue]; exact hne.symm⟩

/-! ### 3. Intended-Domain Non-Vacuity Witnesses for All Main Theorems -/

/-- Explicit 3-stage, 3rd-order Runge–Kutta Butcher tableau RK(3,3) (Heun's third-order method,
Section 5 of the paper). -/
def rk33Tableau : ButcherTableau 3 where
  matrix := ![![0, 0, 0],
              ![1 / 3, 0, 0],
              ![0, 2 / 3, 0]]
  weights := ![1 / 4, 0, 3 / 4]
  nodes := ![0, 1 / 3, 2 / 3]

/-- `rk33Tableau` is strictly explicit (`IsExplicit`). -/
theorem rk33Tableau_isExplicit : rk33Tableau.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rk33Tableau]

/-- Intended-domain witness for Proposition 1, Remark 1, Remark 2, and Appendix C at
$k = 2, N = 3$ (odd) and $k = 2, N = 2$ (even). -/
theorem witness_prop1_and_appendixC :
    dgMassOpNorm 2 3 (NormedSpace.exp ((1 : ℝ) • dgMatrix 2 3 1)) = 1 ∧
    (∃ C > 0, ∀ t : ℝ, Matrix.l2OpNorm (NormedSpace.exp (t • dgMatrix 2 3 1)) ≤ C) ∧
    Module.finrank ℝ (LinearMap.ker (dgMatrix 2 3 1).mulVecLin) = 1 ∧
    Module.finrank ℝ (LinearMap.ker (dgMatrix 2 2 1).mulVecLin) = 2 := by
  obtain ⟨C, hC, hbound⟩ := proposition1_l2OpNorm 2
  refine ⟨dgMassOpNorm_exp_dgMatrix 2 3 1 1, ⟨C, hC, fun t ↦ hbound 3 1 t⟩, ?_, ?_⟩
  · rw [finrank_ker_dgMatrix 2 3 one_ne_zero]; decide
  · rw [finrank_ker_dgMatrix 2 2 one_ne_zero]; decide

/-- Intended-domain witness for Appendix B and Proposition 2 using the genuine smooth periodic
advection solution $u(t, x) = \sin(x - t)$ on $[0, 2\pi]$ at degree $k = 2$. -/
theorem witness_prop2_sin :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] {dt : ℝ} (_ : 0 < dt) (n : ℕ),
      (n : ℝ) * dt ≤ 1 →
      dgL2Norm 0 ((2 * Real.pi) / N)
        (fun j x ↦ Real.sin (x - 1 * ((n : ℝ) * dt)) -
          dgModalReconstruct 0 ((2 * Real.pi) / N)
            (expDGTransportIter 2 N 1 ((2 * Real.pi) / N) dt
              (dgL2ProjCoeff 2 N 0 ((2 * Real.pi) / N) Real.sin) n) j x) ≤
        C * ((2 * Real.pi) / N) ^ 2 :=
  proposition2_expDG_L2_error 2 (xa := 0) (a := 1) (by positivity) zero_lt_one
    (Real.contDiff_sin.of_le le_top) Real.sin_periodic

/-- Intended-domain witness for Proposition 3 (Section 3.1 Vlasov–Ampère) with $k = 2, N_x = 3,
N_v = 2$, RK(3,3) (`rk33Tableau`), CD4 (`centralDiff4`), and nontrivial initial state satisfying
the discrete Poisson equation ($E^0 \ne 0$). -/
theorem witness_prop3_va_rk33_CD4 :
    ∃ U₀ : VlasovAmpereIdx 2 3 2 → ℝ,
      vaFieldPart U₀ ≠ 0 ∧
      (dgMatrix 2 3 1 + dgProjection 2 3) *ᵥ vaFieldPart U₀ =
        -((1 : ℝ) • ∑ j : Fin 2, (1 - dgProjection 2 3) *ᵥ vaDistPart U₀ j) ∧
      ∀ n : ℕ,
        let Un := lawsonRKIter rk33Tableau (vaLinearMatrix 2 3 2 1 1 ![-1 / 2, 1 / 2])
          (vaNonlinear 2 3 2 (centralDiff4 1)) (1 / 10) U₀ n
        (dgMatrix 2 3 1 + dgProjection 2 3) *ᵥ vaFieldPart Un =
          -((1 : ℝ) • ∑ j : Fin 2, (1 - dgProjection 2 3) *ᵥ vaDistPart Un j) := by
  let f₀ : Fin 2 → Fin 3 × Fin 3 → ℝ := fun j p ↦ if j = 0 ∧ p = (0, 1) then 1 else 0
  have hinit := vaPoisson_initial_exists (k := 2) (Nx := 3) (Nv := 2) one_ne_zero 1 f₀
  let E₀ := -((1 : ℝ) • ((dgMatrix 2 3 1 + dgProjection 2 3)⁻¹ *ᵥ
    ∑ j : Fin 2, (1 - dgProjection 2 3) *ᵥ f₀ j))
  let U₀ := vaState f₀ E₀
  refine ⟨U₀, ?_, hinit.1, fun n ↦
    proposition3_va_lawsonRK_CD4 rk33Tableau 2 3 2 1 1 ![-1 / 2, 1 / 2] (1 / 10) U₀ hinit.1 n⟩
  intro hE0
  have hzero : (dgMatrix 2 3 1 + dgProjection 2 3) *ᵥ vaFieldPart U₀ = 0 := by
    rw [hE0, Matrix.mulVec_zero]
  have hinit1 : (dgMatrix 2 3 1 + dgProjection 2 3) *ᵥ vaFieldPart U₀ =
      -((1 : ℝ) • ∑ j : Fin 2, (1 - dgProjection 2 3) *ᵥ vaDistPart U₀ j) := hinit.1
  rw [hinit1, one_smul, neg_eq_zero] at hzero
  have hsum : (∑ j : Fin 2, (1 - dgProjection 2 3) *ᵥ vaDistPart U₀ j) =
      (1 - dgProjection 2 3) *ᵥ f₀ 0 := by
    rw [Fin.sum_univ_two]
    have hf0 : vaDistPart U₀ 0 = f₀ 0 := vaDistPart_vaState f₀ E₀ 0
    have hf1 : vaDistPart U₀ 1 = 0 := by
      rw [vaDistPart_vaState]
      ext p; simp [f₀]
    rw [hf0, hf1, Matrix.mulVec_zero, add_zero]
  rw [hsum] at hzero
  have hPfix : dgProjection 2 3 *ᵥ f₀ 0 = f₀ 0 := by
    rw [Matrix.sub_mulVec, one_mulVec, sub_eq_zero] at hzero
    exact hzero.symm
  have hAf0 : dgMatrix 2 3 1 *ᵥ f₀ 0 = 0 :=
    (dgProjection_mulVec_eq_self_iff (k := 2) (N := 3) one_ne_zero (f₀ 0)).mp hPfix
  have hAentry : (eucProj_k2_N3 * dgMatrix 2 3 1) (0, 0) (0, 1) = 0 := by
    have hmul : (eucProj_k2_N3 *ᵥ (dgMatrix 2 3 1 *ᵥ f₀ 0)) (0, 0) = 0 := by
      rw [hAf0, Matrix.mulVec_zero]; rfl
    rw [mulVec_mulVec] at hmul
    simpa [mulVec, dotProduct, f₀] using hmul
  rw [eucProj_k2_N3_mul_dgMatrix_entry] at hAentry
  norm_num at hAentry

/-- Intended-domain witness for Propositions 4 and 5 (Section 3.2 1dx-2dv Vlasov–Maxwell) at
$k = 2, N_x = 3, N_{v_1} = 2, N_{v_2} = 2$ with non-resonant $v_1 = (-1/2, 1/2)$, RK(3,3), CD4,
and nontrivial initial state satisfying the discrete Poisson equation ($E_1^0 \ne 0$). -/
theorem witness_prop4_and_prop5_vm1D2V_rk33_CD4 :
    let v1 : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    let v2 : Fin 2 → ℝ := ![-1, 1]
    NormedSpace.exp ((1 / 10 : ℝ) • vm1D2VLinearMatrix 2 3 2 2 1 1 1 v1 v2) =
      vm1D2VExpMatrix 2 3 2 2 1 1 1 v1 v2 (1 / 10) ∧
    ∃ U₀ : VM1D2VIdx 2 3 2 2 → ℝ,
      vm1D2VE1Part U₀ ≠ 0 ∧
      ∀ n : ℕ,
        let Un := lawsonRKIter rk33Tableau (vm1D2VLinearMatrix 2 3 2 2 1 1 1 v1 v2)
          (vm1D2VNonlinear 2 3 2 2 v1 v2 (centralDiff4 1) (centralDiff4 1)) (1 / 10) U₀ n
        (dgMatrix 2 3 1 + dgProjection 2 3) *ᵥ vm1D2VE1Part Un =
          -((1 * 1 : ℝ) • ∑ j2 : Fin 2, ∑ j1 : Fin 2,
            (1 - dgProjection 2 3) *ᵥ vm1D2VDistPart Un (j2, j1)) := by
  intro v1 v2
  have hv1 : ∀ j1 : Fin 2, v1 j1 ≠ 1 ∧ v1 j1 ≠ -1 := by
    intro j1; fin_cases j1 <;> simp [v1] <;> norm_num
  refine ⟨proposition4_exp_vm1D2V one_ne_zero 1 1 hv1 v2 (1 / 10), ?_⟩
  let f₀ : Fin 2 × Fin 2 → Fin 3 × Fin 3 → ℝ :=
    fun jj p ↦ if jj = (0, 0) ∧ p = (0, 1) then 1 else 0
  have hinit := vm1D2VPoisson_initial_exists (k := 2) (Nx := 3) (Nv1 := 2) (Nv2 := 2)
    one_ne_zero 1 1 f₀ 0 0
  let E1₀ := -((1 * 1 : ℝ) • ((dgMatrix 2 3 1 + dgProjection 2 3)⁻¹ *ᵥ
    ∑ j2 : Fin 2, ∑ j1 : Fin 2, (1 - dgProjection 2 3) *ᵥ f₀ (j2, j1)))
  let U₀ := vm1D2VState f₀ 0 0 E1₀
  refine ⟨U₀, ?_, fun n ↦
    proposition5_vm1D2V_lawsonRK_CD4 rk33Tableau 2 3 2 2 1 1 1 v1 v2 (1 / 10) U₀ hinit.1 n⟩
  intro hE0
  have hzero : (dgMatrix 2 3 1 + dgProjection 2 3) *ᵥ vm1D2VE1Part U₀ = 0 := by
    rw [hE0, Matrix.mulVec_zero]
  have hinit1 : (dgMatrix 2 3 1 + dgProjection 2 3) *ᵥ vm1D2VE1Part U₀ =
      -((1 * 1 : ℝ) • ∑ j2 : Fin 2, ∑ j1 : Fin 2,
        (1 - dgProjection 2 3) *ᵥ vm1D2VDistPart U₀ (j2, j1)) := hinit.1
  rw [hinit1, mul_one, one_smul, neg_eq_zero] at hzero
  have hsum : (∑ j2 : Fin 2, ∑ j1 : Fin 2,
      (1 - dgProjection 2 3) *ᵥ vm1D2VDistPart U₀ (j2, j1)) =
      (1 - dgProjection 2 3) *ᵥ f₀ (0, 0) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : vm1D2VDistPart U₀ (0, 0) = f₀ (0, 0) := vm1D2VDistPart_vm1D2VState f₀ 0 0 E1₀ (0, 0)
    have h01 : vm1D2VDistPart U₀ (0, 1) = 0 := by
      rw [vm1D2VDistPart_vm1D2VState]
      ext p; simp [f₀]
    have h10 : vm1D2VDistPart U₀ (1, 0) = 0 := by
      rw [vm1D2VDistPart_vm1D2VState]
      ext p; simp [f₀]
    have h11 : vm1D2VDistPart U₀ (1, 1) = 0 := by
      rw [vm1D2VDistPart_vm1D2VState]
      ext p; simp [f₀]
    rw [h00, h01, h10, h11, Matrix.mulVec_zero, add_zero, add_zero, add_zero]
  rw [hsum] at hzero
  have hPfix : dgProjection 2 3 *ᵥ f₀ (0, 0) = f₀ (0, 0) := by
    rw [Matrix.sub_mulVec, one_mulVec, sub_eq_zero] at hzero
    exact hzero.symm
  have hAf0 : dgMatrix 2 3 1 *ᵥ f₀ (0, 0) = 0 :=
    (dgProjection_mulVec_eq_self_iff (k := 2) (N := 3) one_ne_zero (f₀ (0, 0))).mp hPfix
  have hAentry : (eucProj_k2_N3 * dgMatrix 2 3 1) (0, 0) (0, 1) = 0 := by
    have hmul : (eucProj_k2_N3 *ᵥ (dgMatrix 2 3 1 *ᵥ f₀ (0, 0))) (0, 0) = 0 := by
      rw [hAf0, Matrix.mulVec_zero]; rfl
    rw [mulVec_mulVec] at hmul
    simpa [mulVec, dotProduct, f₀] using hmul
  rw [eucProj_k2_N3_mul_dgMatrix_entry] at hAentry
  norm_num at hAentry

/-- Linear 2dx-2dv DG Vlasov–Maxwell block operator for constructing a genuine time-evolving
`IsSemiDiscreteDG2DSol` witness for Proposition 6. -/
private def dg2DLinearBlock {k Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy dv1 dv2 v1val v2val : ℝ) :
    Matrix (Fin 4 × DG2DIdx k Nx Ny) (Fin 4 × DG2DIdx k Nx Ny) ℝ :=
  Matrix.of fun r c ↦
    match r.1.1, c.1.1 with
    | 0, 0 => (v1val • dg2DOpX k Nx Ny dx + v2val • dg2DOpY k Nx Ny dy) r.2 c.2
    | 1, 2 => -(dg2DOpY k Nx Ny dy r.2 c.2)
    | 1, 3 => dg2DOpX k Nx Ny dx r.2 c.2
    | 2, 1 => -(dg2DOpY k Nx Ny dy r.2 c.2)
    | 2, 0 => -((dv1 * dv2 * v1val) * dg2DProj k Nx Ny r.2 c.2)
    | 3, 1 => dg2DOpX k Nx Ny dx r.2 c.2
    | 3, 0 => -((dv1 * dv2 * v2val) * dg2DProj k Nx Ny r.2 c.2)
    | _, _ => 0

/-- Intended-domain non-vacuity witness for Proposition 6 (Section 4.1 2dx-2dv DG Vlasov–Maxwell):
a genuinely time-evolving, nontrivial `IsSemiDiscreteDG2DSol` with $k = 2, N_x = 3, N_y = 3$,
$v_1 = 1/2, v_2 = 1/3$, and nonzero initial state $(f(0), E_1(0))$ satisfying the discrete 2D
Poisson equation for all $t \in \mathbb{R}$. -/
theorem witness_prop6_dg2D_sol :
    ∃ (f : ℝ → Fin 1 → Fin 1 → DG2DIdx 2 3 3 → ℝ)
      (B E1 E2 : ℝ → DG2DIdx 2 3 3 → ℝ),
      E1 0 ≠ 0 ∧
      IsSemiDiscreteDG2DSol (k := 2) (Nx := 3) (Ny := 3) 1 1 1 1 ![1 / 2] ![1 / 3]
        f B E1 E2 (fun _ _ _ ↦ 0) ∧
      ∀ t : ℝ,
        dg2DOpX 2 3 3 1 *ᵥ E1 t + dg2DOpY 2 3 3 1 *ᵥ E2 t =
          -((1 * 1 : ℝ) • ∑ j1 : Fin 1, ∑ j2 : Fin 1, dg2DProj 2 3 3 *ᵥ f t j1 j2) := by
  let L := dg2DLinearBlock (k := 2) (Nx := 3) (Ny := 3) 1 1 1 1 (1 / 2) (1 / 3)
  let g : Fin 3 × Fin 3 → ℝ := fun p ↦ if p = (0, 1) then 1 else 0
  let f₀ : DG2DIdx 2 3 3 → ℝ := fun pq ↦ g pq.1 * g pq.2
  let E1₀ : DG2DIdx 2 3 3 → ℝ :=
    -(((1 - dgProjection 2 3) ⊗ₖ (dgMatrix 2 3 1 + dgProjection 2 3)⁻¹) *ᵥ f₀)
  let U₀ : Fin 4 × DG2DIdx 2 3 3 → ℝ := fun r ↦
    match r.1.1 with
    | 0 => f₀ r.2
    | 2 => E1₀ r.2
    | _ => 0
  let U : ℝ → Fin 4 × DG2DIdx 2 3 3 → ℝ := fun t ↦ NormedSpace.exp (t • L) *ᵥ U₀
  let f : ℝ → Fin 1 → Fin 1 → DG2DIdx 2 3 3 → ℝ := fun t _ _ pq ↦ U t (0, pq)
  let B : ℝ → DG2DIdx 2 3 3 → ℝ := fun t pq ↦ U t (1, pq)
  let E1 : ℝ → DG2DIdx 2 3 3 → ℝ := fun t pq ↦ U t (2, pq)
  let E2 : ℝ → DG2DIdx 2 3 3 → ℝ := fun t pq ↦ U t (3, pq)
  have hUderiv : ∀ t : ℝ, HasDerivAt U (L *ᵥ U t) t := by
    intro t
    open scoped Matrix.Norms.Operator in
    let ψ : Matrix (Fin 4 × DG2DIdx 2 3 3) (Fin 4 × DG2DIdx 2 3 3) ℝ →ₗ[ℝ]
        (Fin 4 × DG2DIdx 2 3 3 → ℝ) :=
      { toFun := fun M ↦ M *ᵥ U₀
        map_add' := fun A B ↦ Matrix.add_mulVec A B U₀
        map_smul' := fun r A ↦ Matrix.smul_mulVec r A U₀ }
    let ψc : Matrix (Fin 4 × DG2DIdx 2 3 3) (Fin 4 × DG2DIdx 2 3 3) ℝ →L[ℝ]
        (Fin 4 × DG2DIdx 2 3 3 → ℝ) := ⟨ψ, LinearMap.continuous_of_finiteDimensional ψ⟩
    have hd := ψc.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_real_smul_left L t)
    exact hd.congr_deriv (mulVec_mulVec U₀ L (NormedSpace.exp (t • L))).symm
  have hproj_deriv : ∀ (idx : Fin 4) (t : ℝ),
      HasDerivAt (fun s pq ↦ U s (idx, pq)) (fun pq ↦ (L *ᵥ U t) (idx, pq)) t := by
    intro idx t
    let π : (Fin 4 × DG2DIdx 2 3 3 → ℝ) →ₗ[ℝ] (DG2DIdx 2 3 3 → ℝ) :=
      { toFun := fun v pq ↦ v (idx, pq)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let πc : (Fin 4 × DG2DIdx 2 3 3 → ℝ) →L[ℝ] (DG2DIdx 2 3 3 → ℝ) :=
      ⟨π, LinearMap.continuous_of_finiteDimensional π⟩
    exact πc.hasFDerivAt.comp_hasDerivAt t (hUderiv t)
  have hfin3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hsol : IsSemiDiscreteDG2DSol (k := 2) (Nx := 3) (Ny := 3) 1 1 1 1 ![1 / 2] ![1 / 3]
      f B E1 E2 (fun _ _ _ ↦ 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t j1 j2
      fin_cases j1; fin_cases j2
      refine (hproj_deriv 0 t).congr_deriv ?_
      ext pq
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, sub_zero, smul_eq_mul,
        mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
        L, dg2DLinearBlock, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hfin3,
        Matrix.add_apply, Matrix.smul_apply, zero_mul, f]
      simp [Finset.mul_sum, Finset.sum_add_distrib, add_mul, mul_assoc]
    · intro t
      refine (hproj_deriv 1 t).congr_deriv ?_
      ext pq
      simp only [Pi.add_apply, Pi.neg_apply, mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_four, L, dg2DLinearBlock, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, hfin3, zero_mul, neg_mul, Finset.sum_neg_distrib, E1, E2]
      simp [Finset.sum_const_zero]
    · intro t
      refine (hproj_deriv 2 t).congr_deriv ?_
      ext pq
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one,
        Matrix.cons_val_zero, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
        L, dg2DLinearBlock, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hfin3,
        zero_mul, neg_mul, Finset.sum_neg_distrib, B, f]
      simp only [Finset.sum_const_zero, add_zero, Finset.mul_sum, mul_assoc, one_mul]
      ring
    · intro t
      refine (hproj_deriv 3 t).congr_deriv ?_
      ext pq
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one,
        Matrix.cons_val_zero, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
        L, dg2DLinearBlock, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hfin3,
        zero_mul, B, f]
      simp only [Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib,
        Finset.mul_sum, mul_assoc, one_mul]
      ring
  have hU0 : U 0 = U₀ := by simp [U, NormedSpace.exp_zero, one_mulVec]
  have hf0 : f 0 0 0 = f₀ := by ext pq; simp [f, hU0, U₀]
  have hE10 : E1 0 = E1₀ := by ext pq; simp [E1, hU0, U₀]
  have hE20 : E2 0 = 0 := by ext pq; simp [E2, hU0, U₀]
  have hinit : dg2DOpX 2 3 3 1 *ᵥ E1 0 + dg2DOpY 2 3 3 1 *ᵥ E2 0 =
      -((1 * 1 : ℝ) • ∑ j1 : Fin 1, ∑ j2 : Fin 1, dg2DProj 2 3 3 *ᵥ f 0 j1 j2) := by
    rw [hE10, hE20, Matrix.mulVec_zero, add_zero, Fin.sum_univ_one, Fin.sum_univ_one, hf0,
      mul_one, one_smul]
    simp only [E1₀, Matrix.mulVec_neg, mulVec_mulVec, dg2DOpX_def, dg2DProj_def,
      ← Matrix.mul_kronecker_mul, one_mul, dgMatrix_mul_dgMatrix_add_dgProjection_inv one_ne_zero]
  have hE10_ne : E1 0 ≠ 0 := by
    intro h0
    have hP0 : dg2DProj 2 3 3 *ᵥ f₀ = 0 := by
      have h1 := hinit
      rw [h0, hE20, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero,
        Fin.sum_univ_one, Fin.sum_univ_one, hf0, mul_one, one_smul] at h1
      exact neg_eq_zero.mp h1.symm
    have hmul : (((eucProj_k2_N3 * dgMatrix 2 3 1) ⊗ₖ (eucProj_k2_N3 * dgMatrix 2 3 1)) *ᵥ f₀)
        ((0, 0), (0, 0)) = 0 := by
      have hprod : ((eucProj_k2_N3 * dgMatrix 2 3 1) ⊗ₖ (eucProj_k2_N3 * dgMatrix 2 3 1)) *
          dg2DProj 2 3 3 =
          (eucProj_k2_N3 * dgMatrix 2 3 1) ⊗ₖ (eucProj_k2_N3 * dgMatrix 2 3 1) := by
        rw [dg2DProj_def, ← Matrix.mul_kronecker_mul]
        have hright : (eucProj_k2_N3 * dgMatrix 2 3 1) * (1 - dgProjection 2 3) =
            eucProj_k2_N3 * dgMatrix 2 3 1 := by
          rw [Matrix.mul_sub, mul_one, Matrix.mul_assoc, dgMatrix_mul_dgProjection,
            Matrix.mul_zero, sub_zero]
        rw [hright]
      have h2 : (((eucProj_k2_N3 * dgMatrix 2 3 1) ⊗ₖ (eucProj_k2_N3 * dgMatrix 2 3 1)) *ᵥ
          (dg2DProj 2 3 3 *ᵥ f₀)) ((0, 0), (0, 0)) = 0 := by
        rw [hP0, Matrix.mulVec_zero]; rfl
      rwa [mulVec_mulVec, hprod] at h2
    have hval : (((eucProj_k2_N3 * dgMatrix 2 3 1) ⊗ₖ (eucProj_k2_N3 * dgMatrix 2 3 1)) *ᵥ f₀)
        ((0, 0), (0, 0)) = (-(5 / 6 : ℝ)) * (-(5 / 6 : ℝ)) := by
      simp only [mulVec, dotProduct, kroneckerMap_apply, f₀]
      rw [Finset.sum_eq_single ((0, 1), (0, 1))]
      · simp only [g, ↓reduceIte, mul_one, eucProj_k2_N3_mul_dgMatrix_entry]
      · intro b _ hb
        have : g b.1 * g b.2 = 0 := by
          by_cases h1 : b.1 = (0, 1)
          · have h2 : b.2 ≠ (0, 1) := fun h2 ↦ hb (Prod.ext h1 h2)
            simp [g, h2]
          · simp [g, h1]
        rw [this, mul_zero]
      · simp
    rw [hval] at hmul
    norm_num at hmul
  exact ⟨f, B, E1, E2, hE10_ne, hsol,
    proposition6_dg2D_poisson 1 1 1 1 ![1 / 2] ![1 / 3] f B E1 E2 (fun _ _ _ ↦ 0)
      hsol (fun _ ↦ by simp) hinit⟩

/-- Intended-domain non-vacuity witness for Propositions 7 and 8 (Section 4.2 2dx-2dv Fourier
Vlasov–Maxwell) with $(k_x, k_y) = (1, 2)$, nontrivial time-evolving `IsSemiDiscreteFourier2DSol`,
RK(3,3) (`rk33Tableau`), and CD4 (`centralDiff4`). -/
theorem witness_prop7_and_prop8_fourier2D :
    (∃ (fHat : ℝ → Fin 1 → Fin 1 → ℂ) (BHat E1Hat E2Hat : ℝ → ℂ),
      E1Hat 0 ≠ 0 ∧
      IsSemiDiscreteFourier2DSol 1 2 1 1 ![1 / 2] ![1 / 3]
        fHat BHat E1Hat E2Hat (fun _ _ _ ↦ 0) ∧
      ∀ t : ℝ,
        Complex.I * (1 : ℂ) * E1Hat t + Complex.I * (2 : ℂ) * E2Hat t =
          ((1 * 1 : ℝ) : ℂ) * ∑ j1 : Fin 1, ∑ j2 : Fin 1, fHat t j1 j2) ∧
    (∃ U₀ : Fourier2DIdx 2 2 → ℂ,
      U₀ (Sum.inr 2) ≠ 0 ∧
      ∀ n : ℕ,
        let F1 : (Fourier2DIdx 2 2 → ℂ) → Fin 2 → ℂ :=
          fun U j2 ↦ U (Sum.inr 2) + ((![-1, 1] : Fin 2 → ℝ) j2 : ℂ) * U (Sum.inr 0)
        let F2 : (Fourier2DIdx 2 2 → ℂ) → Fin 2 → ℂ :=
          fun U j1 ↦ U (Sum.inr 1) - ((![-1 / 2, 1 / 2] : Fin 2 → ℝ) j1 : ℂ) * U (Sum.inr 0)
        let Un := lawsonRKIter rk33Tableau
          (fourier2DLinearMatrix 1 2 1 1 ![-1 / 2, 1 / 2] ![-1, 1])
          (fourier2DNonlinear F1 F2 (centralDiff4 1) (centralDiff4 1)) (1 / 10) U₀ n
        Complex.I * (1 : ℂ) * Un (Sum.inr 2) + Complex.I * (2 : ℂ) * Un (Sum.inr 1) =
          ((1 * 1 : ℝ) : ℂ) * ∑ j2 : Fin 2, ∑ j1 : Fin 2, Un (Sum.inl (j2, j1))) := by
  constructor
  · let L := fourier2DLinearMatrix 1 2 1 1 ![1 / 2] ![1 / 3]
    let U₀ : Fourier2DIdx 1 1 → ℂ := fun r ↦
      match r with
      | Sum.inl _ => 1
      | Sum.inr i =>
          match i.1 with
          | 0 => 1
          | 1 => 0
          | _ => -Complex.I
    let U : ℝ → Fourier2DIdx 1 1 → ℂ := fun t ↦ NormedSpace.exp (t • L) *ᵥ U₀
    let fHat : ℝ → Fin 1 → Fin 1 → ℂ := fun t j1 j2 ↦ U t (Sum.inl (j2, j1))
    let BHat : ℝ → ℂ := fun t ↦ U t (Sum.inr 0)
    let E2Hat : ℝ → ℂ := fun t ↦ U t (Sum.inr 1)
    let E1Hat : ℝ → ℂ := fun t ↦ U t (Sum.inr 2)
    have hUderiv : ∀ t : ℝ, HasDerivAt U (L *ᵥ U t) t := by
      intro t
      open scoped Matrix.Norms.Operator in
      let ψ : Matrix (Fourier2DIdx 1 1) (Fourier2DIdx 1 1) ℂ →ₗ[ℝ]
          (Fourier2DIdx 1 1 → ℂ) :=
        { toFun := fun M ↦ M *ᵥ U₀
          map_add' := fun A B ↦ Matrix.add_mulVec A B U₀
          map_smul' := fun r A ↦ by
            ext i
            simp only [Matrix.smul_mulVec, Pi.smul_apply, RCLike.real_smul_eq_coe_mul]
            rfl }
      let ψc : Matrix (Fourier2DIdx 1 1) (Fourier2DIdx 1 1) ℂ →L[ℝ]
          (Fourier2DIdx 1 1 → ℂ) := ⟨ψ, LinearMap.continuous_of_finiteDimensional ψ⟩
      have hd := ψc.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_real_smul_left L t)
      exact hd.congr_deriv (mulVec_mulVec U₀ L (NormedSpace.exp (t • L))).symm
    have hcoord : ∀ (idx : Fourier2DIdx 1 1) (t : ℝ),
        HasDerivAt (fun s ↦ U s idx) ((L *ᵥ U t) idx) t := by
      intro idx t
      let π : (Fourier2DIdx 1 1 → ℂ) →ₗ[ℝ] ℂ :=
        { toFun := fun v ↦ v idx
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let πc : (Fourier2DIdx 1 1 → ℂ) →L[ℝ] ℂ :=
        ⟨π, LinearMap.continuous_of_finiteDimensional π⟩
      exact πc.hasFDerivAt.comp_hasDerivAt t (hUderiv t)
    have hsol : IsSemiDiscreteFourier2DSol 1 2 1 1 ![1 / 2] ![1 / 3]
        fHat BHat E1Hat E2Hat (fun _ _ _ ↦ 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t j1 j2
        refine (hcoord (Sum.inl (j2, j1)) t).congr_deriv ?_
        rw [fourier2DLinearMatrix_mulVec_inl]
        simp [fHat]
      · intro t
        refine (hcoord (Sum.inr 0) t).congr_deriv ?_
        rw [fourier2DLinearMatrix_mulVec_inr0]
        simp [E1Hat, E2Hat]; ring
      · intro t
        refine (hcoord (Sum.inr 2) t).congr_deriv ?_
        rw [fourier2DLinearMatrix_mulVec_inr2]
        simp [BHat, fHat]
      · intro t
        refine (hcoord (Sum.inr 1) t).congr_deriv ?_
        rw [fourier2DLinearMatrix_mulVec_inr1]
        simp [BHat, fHat]
    have hU0 : U 0 = U₀ := by simp [U, NormedSpace.exp_zero, one_mulVec]
    have hinit : Complex.I * (1 : ℂ) * E1Hat 0 + Complex.I * (2 : ℂ) * E2Hat 0 =
        ((1 * 1 : ℝ) : ℂ) * ∑ j1 : Fin 1, ∑ j2 : Fin 1, fHat 0 j1 j2 := by
      simp [E1Hat, E2Hat, fHat, hU0, U₀]
    refine ⟨fHat, BHat, E1Hat, E2Hat, ?_, hsol,
      proposition7_fourier2D_poisson 1 2 1 1 ![1 / 2] ![1 / 3]
        fHat BHat E1Hat E2Hat (fun _ _ _ ↦ 0) hsol (fun _ ↦ by simp) hinit⟩
    simp [E1Hat, hU0, U₀]
  · let U₀ : Fourier2DIdx 2 2 → ℂ := fun r ↦
      match r with
      | Sum.inl _ => 1
      | Sum.inr i =>
          match i.1 with
          | 2 => -(4 : ℂ) * Complex.I
          | _ => 0
    have hinit : Complex.I * (1 : ℂ) * U₀ (Sum.inr 2) + Complex.I * (2 : ℂ) * U₀ (Sum.inr 1) =
        ((1 * 1 : ℝ) : ℂ) * ∑ j2 : Fin 2, ∑ j1 : Fin 2, U₀ (Sum.inl (j2, j1)) := by
      simp only [U₀, Fin.val_two, Fin.val_one, mul_zero, add_zero, Fin.sum_univ_two,
        Complex.ofReal_one, one_mul]
      calc Complex.I * 1 * (-(4 : ℂ) * Complex.I)
          = -4 * (Complex.I ^ 2) := by ring
        _ = 4 := by rw [Complex.I_sq]; ring
        _ = (1 + 1) + (1 + 1) := by ring
    refine ⟨U₀, ?_, fun n ↦
      proposition8_fourier2D_lawsonRK_CD4 rk33Tableau 1 2 1 1 ![-1 / 2, 1 / 2] ![-1, 1]
        (1 / 10) U₀ hinit n⟩
    simp [U₀]

/-- Intended-domain witness for the repaired Appendix D Proposition (`appendixD_exp_fourier1D2V`)
at $k = 2, v_1 = (-1/2, 1/2), v_2 = (-1, 1), \Delta t = 1/10$. -/
theorem witness_appendixD_fourier1D2V :
    NormedSpace.exp ((1 / 10 : ℝ) •
        fourier1D2VLinearMatrix 2 1 1 ![-1 / 2, 1 / 2] ![-1, 1]) =
      fourier1D2VExpMatrix 2 1 1 ![-1 / 2, 1 / 2] ![-1, 1] (1 / 10) := by
  refine appendixD_exp_fourier1D2V (by norm_num) 1 1 ![-1 / 2, 1 / 2] ![-1, 1] ?_ (1 / 10)
  intro j1; fin_cases j1 <;> simp <;> norm_num

end

end

end Papers.arxiv_2307_15899
