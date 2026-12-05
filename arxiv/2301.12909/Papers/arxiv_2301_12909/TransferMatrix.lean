module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sana, Bankim C. Mandal,
   "Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion Equation in
   Heterogeneous Media", arXiv:2301.12909, https://arxiv.org/abs/2301.12909. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12909.SubdomainSystem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Matrix Inverses and Transfer Matrix for Heterogeneous 1D DNWR

Formalizes the rescaled block-flux equations, explicit upper/lower-bidiagonal matrix inverses
$U_L^{-1}$ and $U_R^{-1}$, block-eliminated interface recurrences, the full Laplace-domain
transfer matrix $\hat{\rho}(s)$, optimal-relaxation cancellations, and odd/even subdomain
specializations for the heterogeneous 1D Dirichlet-Neumann Waveform Relaxation (DNWR) algorithm
from Sana and Mandal (`arXiv:2301.12909v1`), proved under standard Lean axioms.

## Main declarations

* `SplitParams.dnwr21_left`, `SplitParams.dnwr21_right`: rescaled block-flux equations
  $U_L \bar{\mathbf{z}}_L = D_L \bar{\mathbf{w}}_L + E_L \bar{\mathbf{w}}_R$ and
  $U_R \bar{\mathbf{z}}_R = D_R \bar{\mathbf{w}}_R + E_R \bar{\mathbf{w}}_L$.
* `SplitParams.U_L_inv`, `SplitParams.U_R_inv`, `SplitParams.inv_U_L`, `SplitParams.inv_U_R`,
  `SplitParams.P_L_mul_inv_U_L_apply`, `SplitParams.P_R_mul_inv_U_R_apply`: explicit closed-form
  inverses of $U_L, U_R$ and entries of $P_L U_L^{-1}, P_R U_R^{-1}$.
* `SplitParams.wBarL_next_eq`, `SplitParams.wBarR_next_eq`: block-eliminated recurrences for the
  rescaled left and right interface vectors.
* `SplitParams.ρHatLeftRow`, `SplitParams.ρHat`, `SplitParams.ρHat_reflect_symm`,
  `SplitParams.wHatNext_eq_mulVec_ρHat`: explicit Laplace-domain transfer matrix $\hat{\rho}$
  satisfying $\hat{\mathbf{w}}^{(k)} = \hat{\rho} \hat{\mathbf{w}}^{(k-1)}$ and spatial
  reflection symmetry.
* `SplitParams.ρHatOpt`, `SplitParams.ρHatOpt_left_apply`, `SplitParams.ρHatOpt_reflect_symm`:
  optimal-relaxation transfer matrix for $\theta = \theta^*$.
* `SymParams`, `EvenParams`, `transferMatrix_three_subdomain_witness`: odd ($2m+1$) and even
  ($2m$) subdomain specializations and concrete heterogeneous non-vacuity witness.

## Source correspondence

* `Appendix.tex`:
  - `\label{DNWR21}` (`Appendix.tex:60-62`): `SplitParams.dnwr21_left`,
    `SplitParams.dnwr21_right`.
  - `Appendix.tex:107-127`: `SplitParams.wBarL_next_eq`, `SplitParams.wBarR_next_eq`,
    `SplitParams.P_L_mul_inv_U_L_apply`, `SplitParams.P_R_mul_inv_U_R_apply`.
* `Proof_DNWR.tex`:
  - `\label{proof9}` (`Proof_DNWR.tex:37-53`): `SplitParams.ρHat`, `SplitParams.ρHat_reflect_symm`,
    `SplitParams.wHatNext_eq_mulVec_ρHat`.
  - `\label{dij}` (`Proof_DNWR.tex:54-66`): `SplitParams.ρHatOpt`,
    `SplitParams.ρHatOpt_left_apply`, `SplitParams.ρHatOpt_reflect_symm`.
  - `Proof_DNWR.tex:478-480` (even-subdomain remark): `EvenParams`, `EvenParams.two_le`.

## Formalization Notes

Reconciled minor typographical index shifts in `arXiv:2301.12909v1` (determined uniquely by the
algebraic block elimination):
* `Appendix.tex:49` writes $\gamma_{m+1}$ instead of $\gamma_{m+2}$ in the denominator of the
  $\bar{w}_{m+1}^{(k-1)}$ term (already corrected in `Appendix.tex:105` for $(E_L)_{m,1}$).
* `Appendix.tex:123-124` writes $\sqrt{\kappa_{m+i+1}/\kappa_{m+i}}$ on the diagonal of
  $P_R U_R^{-1}$ (instead of $\sqrt{\kappa_{m+i}/\kappa_{m+i+1}}$ from $(P_R)_{i,i}/(U_R)_{i,i}$)
  and shifts off-diagonal $\sigma, \gamma, \kappa$ indices by $1$.
* `Proof_DNWR.tex:47,61` displays $\gamma_i \gamma_{i+1} \cdots \gamma_j$ instead of
  $\gamma_i \gamma_{i+1} \cdots \gamma_{j+1}$ (`prodGamma z i.1 (j.1 + 2)`) in the denominator of
  $\hat{\rho}_{i,j}$ for $i+1 \le j \le m-1$, whereas both $(P_L U_L^{-1})_{i,j} (D_L)_{j,j}$
  and the subsequent kernel estimates (`\label{lemma_2}` (ii), `\label{lemma_1}` (iii)) include
  $\gamma_{j+1}$.
-/

public section

namespace Papers.arxiv_2301_12909

open scoped Matrix

namespace SplitParams

section Helpers

private lemma val_ifaceL (mL mR : ℕ) (i : Fin mL) : (ifaceL mL mR i).1 = i.1 := by rfl

private lemma val_ifaceR (mL mR : ℕ) (r : Fin mR) : (ifaceR mL mR r).1 = mL + r.1 := by rfl

private lemma val_subMid (mL mR : ℕ) : (subMid mL mR).1 = mL := by rfl

private lemma revEquiv_apply (n : ℕ) (i : Fin n) : revEquiv n i = Fin.rev i := by rfl

private lemma submatrix_revEquiv_mulVec {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ)
    (v : Fin b → ℂ) (i : Fin a) :
    ((M.submatrix (revEquiv a) (revEquiv b)).mulVec v) i =
      (M.mulVec (fun k ↦ v (Fin.rev k))) (Fin.rev i) := by
  simp only [Matrix.mulVec, Matrix.submatrix_apply, dotProduct, revEquiv_apply]
  rw [← (revEquiv b).sum_comp (fun k ↦ M (Fin.rev i) k * v (Fin.rev k))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [revEquiv_apply, Fin.rev_rev]

variable {mL mR : ℕ} (p : SplitParams mL mR)

private lemma prodGamma_def (z : ℂ) (a b : ℕ) :
    p.prodGamma z a b =
      ∏ k ∈ Finset.Ico a b, if hk : k < mL + 1 + mR then p.γ ⟨k, hk⟩ z else 1 := by
  rfl

private lemma wBarL_apply (z : ℂ) (w : Fin (mL + mR) → ℂ) (μ : Fin mL) :
    p.wBarL z w μ = p.γ ⟨μ.1, by omega⟩ z * w (ifaceL mL mR μ) := by
  rfl

private lemma wBarR_apply (z : ℂ) (w : Fin (mL + mR) → ℂ) (r : Fin mR) :
    p.wBarR z w r = p.γ ⟨mL + 1 + r.1, by omega⟩ z * w (ifaceR mL mR r) := by
  rfl

private lemma zBarL_apply (z : ℂ) (zFlux : Fin mL → ℂ) (μ : Fin mL) :
    p.zBarL z zFlux μ =
      (p.σ ⟨μ.1, by omega⟩ z * (Real.sqrt (p.κ ⟨μ.1, by omega⟩) : ℂ) / z) * zFlux μ := by
  rfl

private lemma zBarR_apply (z : ℂ) (zFlux : Fin mR → ℂ) (r : Fin mR) :
    p.zBarR z zFlux r =
      (p.σ ⟨mL + 1 + r.1, by omega⟩ z *
        (Real.sqrt (p.κ ⟨mL + 1 + r.1, by omega⟩) : ℂ) / z) * zFlux r := by
  rfl

private lemma T_L_apply (z : ℂ) (θ : Fin (mL + mR) → ℂ) (i j : Fin mL) :
    p.T_L z θ i j =
      if i.1 = j.1 then 1 - θ (ifaceL mL mR i)
      else if i.1 = j.1 + 1 then θ (ifaceL mL mR i) / p.γ ⟨j.1, by omega⟩ z
      else 0 := by
  rfl

private lemma U_L_apply (z : ℂ) (i j : Fin mL) :
    p.U_L z i j =
      if i.1 = j.1 then (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ)
      else if j.1 = i.1 + 1 then
        -((p.κ ⟨i.1 + 2, by have := p.hmR; omega⟩ : ℂ) / (p.κ ⟨i.1 + 1, by omega⟩ : ℂ)) *
          (p.σ ⟨i.1, by omega⟩ z / (p.σ ⟨i.1 + 1, by omega⟩ z * p.γ ⟨i.1 + 1, by omega⟩ z))
      else 0 := by
  rfl

private lemma U_R_def (z : ℂ) :
    p.U_R z = (p.reflect.U_L z).submatrix (revEquiv mR) (revEquiv mR) := by
  rfl

private lemma D_L_def (z : ℂ) :
    p.D_L z = Matrix.diagonal fun i ↦
      if i.1 + 1 < mL then
        -(p.σ ⟨i.1, by omega⟩ z * p.σ ⟨i.1 + 1, by omega⟩ z) /
          (p.γ ⟨i.1, by omega⟩ z * p.γ ⟨i.1 + 1, by omega⟩ z)
      else
        -(p.σ ⟨i.1, by omega⟩ z * p.γ (subMid mL mR) z) /
          (p.γ ⟨i.1, by omega⟩ z * p.σ (subMid mL mR) z) := by
  rfl

private lemma D_R_def (z : ℂ) :
    p.D_R z = (p.reflect.D_L z).submatrix (revEquiv mR) (revEquiv mR) := by
  rfl

private lemma P_L_def (θ : Fin (mL + mR) → ℂ) :
    p.P_L θ = Matrix.diagonal fun i ↦
      θ (ifaceL mL mR i) * ((p.κ ⟨i.1 + 1, by omega⟩ : ℂ) / (p.κ ⟨i.1, by omega⟩ : ℂ)) := by
  rfl

private lemma P_R_def (θ : Fin (mL + mR) → ℂ) :
    p.P_R θ =
      (p.reflect.P_L (fun i ↦ θ ⟨mL + mR - 1 - i.1, by omega⟩)).submatrix
        (revEquiv mR) (revEquiv mR) := by
  rfl

private lemma E_L_apply (z : ℂ) (i : Fin mL) (r : Fin mR) :
    p.E_L z i r =
      if i.1 = mL - 1 ∧ r.1 = 0 then
        p.σ ⟨mL - 1, by have := p.hmL; omega⟩ z /
          (p.σ (subMid mL mR) z * p.γ ⟨mL + 1, by have := p.hmR; omega⟩ z)
      else 0 := by
  rfl

private lemma E_R_def (z : ℂ) :
    p.E_R z = (p.reflect.E_L z).submatrix (revEquiv mR) (revEquiv mL) := by
  rfl

private lemma θStar_apply (i : Fin (mL + mR)) :
    p.θStar i =
      if i.1 < mL then
        1 / (1 + Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩))
      else
        1 / (1 + Real.sqrt (p.κ ⟨i.1, by omega⟩ / p.κ ⟨i.1 + 1, by omega⟩)) := by
  rfl

private lemma wHatNext_apply (z : ℂ) (θ : Fin (mL + mR) → ℂ)
    (wPrev : Fin (mL + mR) → ℂ) (i : Fin (mL + mR)) :
    p.wHatNext z θ wPrev i =
      if hi : i.1 < mL then
        θ i * p.uHatLeft z wPrev (p.zHatL z wPrev) ⟨i.1, hi⟩ (p.rightX ⟨i.1, by omega⟩) +
          (1 - θ i) * wPrev i
      else
        θ i * p.uHatRight z wPrev (p.zHatR z wPrev) ⟨i.1 - mL, by omega⟩
            (p.leftX ⟨i.1 + 1, by omega⟩) +
          (1 - θ i) * wPrev i := by
  rfl

private lemma leftX_apply (j : Fin (mL + 1 + mR)) :
    p.leftX j = p.x ⟨j.1, by omega⟩ := by
  rfl

private lemma reflect_rightX_eq (j : Fin (mR + 1 + mL)) :
    p.reflect.rightX j = -p.x ⟨mL + mR + 1 - (j.1 + 1), by omega⟩ := by
  rfl

/-- Spatial reflection is an involution on `SplitParams mL mR`. -/
@[simp]
theorem reflect_reflect : p.reflect.reflect = p := by
  ext j
  · change p.a ⟨mL + mR - (mR + mL - j.1), by omega⟩ = p.a j
    congr 1; ext; dsimp; omega
  · change p.κ ⟨mL + mR - (mR + mL - j.1), by omega⟩ = p.κ j
    congr 1; ext; dsimp; omega
  · change - -p.x ⟨mL + mR + 1 - (mR + mL + 1 - j.1), by omega⟩ = p.x j
    rw [neg_neg]
    congr 1; ext; dsimp; omega

private lemma sqrt_div_ofReal (a b : Fin (mL + 1 + mR)) :
    (Real.sqrt (p.κ a / p.κ b) : ℂ) =
      (Real.sqrt (p.κ a) : ℂ) / (Real.sqrt (p.κ b) : ℂ) := by
  rw [Real.sqrt_div (p.hκ_pos a).le, Complex.ofReal_div]

private lemma prodGamma_self (z : ℂ) (a : ℕ) : p.prodGamma z a a = 1 := by
  rw [prodGamma_def, Finset.Ico_self, Finset.prod_empty]

private lemma prodGamma_succ_bot (z : ℂ) {a b : ℕ} (hab : a < b) (ha : a < mL + 1 + mR) :
    p.prodGamma z a b = p.γ ⟨a, ha⟩ z * p.prodGamma z (a + 1) b := by
  rw [prodGamma_def, prodGamma_def, Finset.prod_eq_prod_Ico_succ_bot hab]
  simp only [ha, ↓reduceDIte]

private lemma prodGamma_succ_top (z : ℂ) {a b : ℕ} (hab : a ≤ b) (hb : b < mL + 1 + mR) :
    p.prodGamma z a (b + 1) = p.prodGamma z a b * p.γ ⟨b, hb⟩ z := by
  rw [prodGamma_def, prodGamma_def, Finset.prod_Ico_succ_top hab]
  simp only [hb, ↓reduceDIte]

private lemma prodGamma_singleton (z : ℂ) {a : ℕ} (ha : a < mL + 1 + mR) :
    p.prodGamma z a (a + 1) = p.γ ⟨a, ha⟩ z := by
  rw [p.prodGamma_succ_bot z (Nat.lt_succ_self a) ha, p.prodGamma_self, mul_one]

private lemma prodGamma_ne_zero {z : ℂ} (hγ : ∀ j, p.γ j z ≠ 0) (a b : ℕ) :
    p.prodGamma z a b ≠ 0 := by
  rw [prodGamma_def]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  split_ifs
  · exact hγ _
  · exact one_ne_zero

private lemma prodGamma_reflect (z : ℂ) {a b : ℕ} (hb : b ≤ mL + mR + 1) :
    p.reflect.prodGamma z a b = p.prodGamma z (mL + mR + 1 - b) (mL + mR + 1 - a) := by
  rw [prodGamma_def, prodGamma_def]
  have hfun : ∀ k ∈ Finset.Ico a b,
      (if hk : k < mR + 1 + mL then p.reflect.γ ⟨k, hk⟩ z else 1) =
        (if hk : mL + mR - k < mL + 1 + mR then p.γ ⟨mL + mR - k, hk⟩ z else 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h1 : k < mR + 1 + mL := by omega
    have h2 : mL + mR - k < mL + 1 + mR := by omega
    simp [h1, h2]
  rw [Finset.prod_congr rfl hfun]
  exact Finset.prod_Ico_reflect (fun k ↦ if hk : k < mL + 1 + mR then p.γ ⟨k, hk⟩ z else 1)
    a (by omega)

private lemma wBarR_eq_reflect (z : ℂ) (w : Fin (mL + mR) → ℂ) (r : Fin mR) :
    p.wBarR z w r = p.reflect.wBarL z (fun i ↦ w ⟨mL + mR - 1 - i.1, by omega⟩) (Fin.rev r) := by
  rw [wBarR_apply, wBarL_apply, reflect_γ]
  have h1 : (⟨mL + mR - (Fin.rev r).1, by omega⟩ : Fin (mL + 1 + mR)) =
      ⟨mL + 1 + r.1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have h2 : (⟨mL + mR - 1 - (ifaceL mR mL (Fin.rev r)).1, by omega⟩ : Fin (mL + mR)) =
      ifaceR mL mR r := by
    ext; simp [val_ifaceL, val_ifaceR, Fin.val_rev]; omega
  rw [h1, h2]

private lemma wBarL_rev_eq_reflect_wBarR (z : ℂ) (w : Fin (mL + mR) → ℂ) (i : Fin mL) :
    p.wBarL z w (Fin.rev i) =
      p.reflect.wBarR z (fun k ↦ w ⟨mL + mR - 1 - k.1, by omega⟩) i := by
  rw [wBarL_apply, wBarR_apply, reflect_γ]
  have h1 : (⟨(Fin.rev i).1, by omega⟩ : Fin (mL + 1 + mR)) =
      ⟨mL + mR - (mR + 1 + i.1), by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have h2 : ifaceL mL mR (Fin.rev i) =
      ⟨mL + mR - 1 - (ifaceR mR mL i).1, by omega⟩ := by
    ext; simp [val_ifaceL, val_ifaceR, Fin.val_rev]; omega
  rw [h1, h2]

private lemma zBarR_eq_reflect (z : ℂ) (zFlux : Fin mR → ℂ) (r : Fin mR) :
    p.zBarR z zFlux r = p.reflect.zBarL z (fun k ↦ zFlux (Fin.rev k)) (Fin.rev r) := by
  rw [zBarR_apply, zBarL_apply, reflect_σ, Fin.rev_rev]
  have hidx : (⟨mL + mR - (Fin.rev r).1, by omega⟩ : Fin (mL + 1 + mR)) =
      ⟨mL + 1 + r.1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have hκ : p.reflect.κ ⟨(Fin.rev r).1, by omega⟩ = p.κ ⟨mL + 1 + r.1, by omega⟩ := by
    change p.κ _ = _; rw [hidx]
  rw [hidx, hκ]

end Helpers

/-! ### Block flux equations -/

section BlockFlux

variable {mL mR : ℕ} (p : SplitParams mL mR)

/-- Rescaled left block-flux equation relating `U_L`, `zBarL`, `D_L`, `wBarL`, `E_L`, and
`wBarR`. -/
theorem dnwr21_left {z : ℂ} (hz : z ≠ 0) (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (wPrev : Fin (mL + mR) → ℂ) :
    (p.U_L z).mulVec (p.zBarL z (p.zHatL z wPrev)) =
      (p.D_L z).mulVec (p.wBarL z wPrev) + (p.E_L z).mulVec (p.wBarR z wPrev) := by
  ext i
  simp only [Pi.add_apply]
  rw [D_L_def, Matrix.mulVec_diagonal]
  by_cases hi : i.1 + 1 < mL
  · have hi_ne : i.1 ≠ mL - 1 := by omega
    have hE : ((p.E_L z).mulVec (p.wBarR z wPrev)) i = 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hcond : ¬(i.1 = mL - 1 ∧ r.1 = 0) := fun h ↦ hi_ne h.1
      rw [p.E_L_apply, ite_eq_right hcond, zero_mul]
    set i1 : Fin mL := ⟨i.1 + 1, hi⟩
    have hne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
    have hU : ((p.U_L z).mulVec (p.zBarL z (p.zHatL z wPrev))) i =
        p.U_L z i i * p.zBarL z (p.zHatL z wPrev) i +
          p.U_L z i i1 * p.zBarL z (p.zHatL z wPrev) i1 := by
      rw [Matrix.mulVec, dotProduct]
      have hzero : ∀ k : Fin mL, k ∉ ({i, i1} : Finset (Fin mL)) →
          p.U_L z i k * p.zBarL z (p.zHatL z wPrev) k = 0 := by
        intro k hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : i.1 ≠ k.1 := fun heq ↦ hk.1 (Fin.ext heq.symm)
        have h2 : k.1 ≠ i.1 + 1 := fun heq ↦ hk.2 (Fin.ext heq)
        rw [p.U_L_apply, ite_eq_right h1, ite_eq_right h2, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ {i, i1}) (fun k _ hk ↦ hzero k hk),
        Finset.sum_pair hne]
    rw [hU, hE, add_zero, ite_eq_left hi]
    have hUii : p.U_L z i i =
        (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) := by
      rw [p.U_L_apply, ite_eq_left rfl]
    have hUii1 : p.U_L z i i1 =
        -((p.κ ⟨i.1 + 2, by have := p.hmR; omega⟩ : ℂ) / (p.κ ⟨i.1 + 1, by omega⟩ : ℂ)) *
          (p.σ ⟨i.1, by omega⟩ z / (p.σ ⟨i.1 + 1, by omega⟩ z * p.γ ⟨i.1 + 1, by omega⟩ z)) := by
      have h1 : i.1 ≠ i1.1 := by dsimp [i1]; omega
      have h2 : i1.1 = i.1 + 1 := rfl
      rw [p.U_L_apply, ite_eq_right h1, ite_eq_left h2]
    rw [hUii, hUii1, p.sqrt_div_ofReal, p.zBarL_apply, p.zBarL_apply, p.wBarL_apply]
    dsimp only [i1]
    rw [p.zHatL_step z wPrev hi]
    have hσ1 := hσ ⟨i.1 + 1, by omega⟩
    have hγ0 := hγ ⟨i.1, by omega⟩
    have hγ1 := hγ ⟨i.1 + 1, by omega⟩
    have hsk0 := p.sqrt_κ_ne_zero ⟨i.1, by omega⟩
    have hsk1 := p.sqrt_κ_ne_zero ⟨i.1 + 1, by omega⟩
    have hk1 := p.κ_ne_zero ⟨i.1 + 1, by omega⟩
    field_simp [hz, hσ1, hγ0, hγ1, hsk0, hsk1, hk1]
    ring
  · have hi_eq : i = ⟨mL - 1, Nat.sub_lt p.hmL Nat.one_pos⟩ := by ext; dsimp; omega
    subst hi_eq
    have hU : ((p.U_L z).mulVec (p.zBarL z (p.zHatL z wPrev)))
          ⟨mL - 1, Nat.sub_lt p.hmL Nat.one_pos⟩ =
        (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨mL - 1, by have := p.hmL; omega⟩) : ℂ) *
          p.zBarL z (p.zHatL z wPrev) ⟨mL - 1, Nat.sub_lt p.hmL Nat.one_pos⟩ := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨mL - 1, Nat.sub_lt p.hmL Nat.one_pos⟩]
      · rw [p.U_L_apply, ite_eq_left rfl]
        have hmid : (⟨mL - 1 + 1, by have := p.hmL; omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
          ext; rw [val_subMid]; dsimp; have := p.hmL; omega
        rw [hmid]
      · intro k _ hk
        have h1 : mL - 1 ≠ k.1 := fun heq ↦ hk (Fin.ext heq.symm)
        have h2 : k.1 ≠ mL - 1 + 1 := by have := p.hmL; omega
        rw [p.U_L_apply, ite_eq_right h1, ite_eq_right h2, zero_mul]
      · simp
    set r0 : Fin mR := ⟨0, p.hmR⟩
    have hE : ((p.E_L z).mulVec (p.wBarR z wPrev)) ⟨mL - 1, Nat.sub_lt p.hmL Nat.one_pos⟩ =
        (p.σ ⟨mL - 1, by have := p.hmL; omega⟩ z /
          (p.σ (subMid mL mR) z * p.γ ⟨mL + 1, by have := p.hmR; omega⟩ z)) *
          p.wBarR z wPrev r0 := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r0]
      · rw [p.E_L_apply, ite_eq_left ⟨rfl, rfl⟩]
      · intro r _ hr
        have hcond : ¬(mL - 1 = mL - 1 ∧ r.1 = 0) := fun h ↦ hr (Fin.ext h.2)
        rw [p.E_L_apply, ite_eq_right hcond, zero_mul]
      · simp
    rw [hU, hE, ite_eq_right hi, p.sqrt_div_ofReal, p.zBarL_apply, p.wBarL_apply, p.wBarR_apply,
      p.zHatL_last]
    have hiL : ifaceL mL mR ⟨mL - 1, Nat.sub_lt p.hmL Nat.one_pos⟩ =
        ⟨mL - 1, by have := p.hmL; omega⟩ := by
      ext; rw [val_ifaceL]
    have hiR : ifaceR mL mR r0 = ⟨mL, by have := p.hmR; omega⟩ := by
      ext; simp [val_ifaceR, r0]
    have hr0_idx : (⟨mL + 1 + r0.1, by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨mL + 1, by have := p.hmR; omega⟩ := by
      ext; simp [r0]
    rw [hiL, hiR, hr0_idx]
    have hσM := hσ (subMid mL mR)
    have hγL := hγ ⟨mL - 1, by have := p.hmL; omega⟩
    have hγR := hγ ⟨mL + 1, by have := p.hmR; omega⟩
    have hskL := p.sqrt_κ_ne_zero ⟨mL - 1, by have := p.hmL; omega⟩
    have hskM := p.sqrt_κ_ne_zero (subMid mL mR)
    field_simp [hz, hσM, hγL, hγR, hskL, hskM]

/-- Rescaled right block-flux equation relating `U_R`, `zBarR`, `D_R`, `wBarR`, `E_R`, and
`wBarL`. -/
theorem dnwr21_right {z : ℂ} (hz : z ≠ 0) (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (wPrev : Fin (mL + mR) → ℂ) :
    (p.U_R z).mulVec (p.zBarR z (p.zHatR z wPrev)) =
      (p.D_R z).mulVec (p.wBarR z wPrev) + (p.E_R z).mulVec (p.wBarL z wPrev) := by
  ext r
  have hleft := congrFun (p.reflect.dnwr21_left hz
    (fun j ↦ by simp only [reflect_σ]; exact hσ _)
    (fun j ↦ by simp only [reflect_γ]; exact hγ _)
    (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩)) (Fin.rev r)
  simp only [Pi.add_apply] at hleft ⊢
  rw [U_R_def, D_R_def, E_R_def, submatrix_revEquiv_mulVec, submatrix_revEquiv_mulVec,
    submatrix_revEquiv_mulVec]
  have hz_eq : (fun k : Fin mR ↦ p.zBarR z (p.zHatR z wPrev) (Fin.rev k)) =
      p.reflect.zBarL z (p.reflect.zHatL z (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩)) := by
    ext k; rw [p.zBarR_eq_reflect, Fin.rev_rev]
    congr 1; ext j; rw [p.zHatR_eq_zHatL_reflect, Fin.rev_rev]
  have hwR_eq : (fun k : Fin mR ↦ p.wBarR z wPrev (Fin.rev k)) =
      p.reflect.wBarL z (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩) := by
    ext k; rw [p.wBarR_eq_reflect, Fin.rev_rev]
  have hwL_eq : (fun k : Fin mL ↦ p.wBarL z wPrev (Fin.rev k)) =
      p.reflect.wBarR z (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩) := by
    ext k; exact p.wBarL_rev_eq_reflect_wBarR z wPrev k
  rw [hz_eq, hwR_eq, hwL_eq, hleft]

end BlockFlux

/-! ### Explicit inverses of `U_L` and `U_R` and block-eliminated recurrences -/

section BlockInverses

variable {mL mR : ℕ} (p : SplitParams mL mR)

/-- Explicit upper-triangular inverse matrix `U_L_inv` of the left bidiagonal block `U_L`. -/
noncomputable def U_L_inv (z : ℂ) : Matrix (Fin mL) (Fin mL) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then
      (Real.sqrt (p.κ ⟨i.1, by omega⟩ / p.κ ⟨i.1 + 1, by omega⟩) : ℂ)
    else if i.1 < j.1 then
      ((p.κ ⟨i.1, by omega⟩ : ℂ) / (p.κ ⟨i.1 + 1, by omega⟩ : ℂ)) *
        (Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) *
        (p.σ ⟨i.1, by omega⟩ z / (p.prodGamma z (i.1 + 1) (j.1 + 1) * p.σ ⟨j.1, by omega⟩ z))
    else 0

@[simp]
theorem U_L_inv_apply (z : ℂ) (i j : Fin mL) :
    p.U_L_inv z i j =
      if i.1 = j.1 then
        (Real.sqrt (p.κ ⟨i.1, by omega⟩ / p.κ ⟨i.1 + 1, by omega⟩) : ℂ)
      else if i.1 < j.1 then
        ((p.κ ⟨i.1, by omega⟩ : ℂ) / (p.κ ⟨i.1 + 1, by omega⟩ : ℂ)) *
          (Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (p.σ ⟨i.1, by omega⟩ z / (p.prodGamma z (i.1 + 1) (j.1 + 1) * p.σ ⟨j.1, by omega⟩ z))
      else 0 := by
  rfl

/-- Explicit lower-triangular inverse matrix `U_R_inv` of the right bidiagonal block `U_R`. -/
noncomputable def U_R_inv (z : ℂ) : Matrix (Fin mR) (Fin mR) ℂ :=
  (p.reflect.U_L_inv z).submatrix (revEquiv mR) (revEquiv mR)

theorem U_R_inv_def (z : ℂ) :
    p.U_R_inv z = (p.reflect.U_L_inv z).submatrix (revEquiv mR) (revEquiv mR) := by
  rfl

/-- Right inverse identity `U_L * U_L_inv = 1`. -/
theorem U_L_mul_U_L_inv {z : ℂ} (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0) :
    p.U_L z * p.U_L_inv z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · have hij_ne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
    rw [ite_eq_right hij_ne]
    have hi1 : i.1 + 1 < mL := by omega
    set i1 : Fin mL := ⟨i.1 + 1, hi1⟩
    have hne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
    have hzero : ∀ k : Fin mL, k ∉ ({i, i1} : Finset (Fin mL)) →
        p.U_L z i k * p.U_L_inv z k j = 0 := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h1 : i.1 ≠ k.1 := fun heq ↦ hk.1 (Fin.ext heq.symm)
      have h2 : k.1 ≠ i.1 + 1 := fun heq ↦ hk.2 (Fin.ext heq)
      rw [p.U_L_apply, ite_eq_right h1, ite_eq_right h2, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ {i, i1}) (fun k _ hk ↦ hzero k hk),
      Finset.sum_pair hne]
    have hUii : p.U_L z i i =
        (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) := by
      rw [p.U_L_apply, ite_eq_left rfl]
    have hUii1 : p.U_L z i i1 =
        -((p.κ ⟨i.1 + 2, by have := p.hmR; omega⟩ : ℂ) / (p.κ ⟨i.1 + 1, by omega⟩ : ℂ)) *
          (p.σ ⟨i.1, by omega⟩ z / (p.σ ⟨i.1 + 1, by omega⟩ z * p.γ ⟨i.1 + 1, by omega⟩ z)) := by
      have h1 : i.1 ≠ i1.1 := by dsimp [i1]; omega
      have h2 : i1.1 = i.1 + 1 := rfl
      rw [p.U_L_apply, ite_eq_right h1, ite_eq_left h2]
    have hVij : p.U_L_inv z i j =
        ((p.κ ⟨i.1, by omega⟩ : ℂ) / (p.κ ⟨i.1 + 1, by omega⟩ : ℂ)) *
          (Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (p.σ ⟨i.1, by omega⟩ z /
            (p.prodGamma z (i.1 + 1) (j.1 + 1) * p.σ ⟨j.1, by omega⟩ z)) := by
      rw [U_L_inv_apply, ite_eq_right hij.ne, ite_eq_left hij]
    rw [hUii, hUii1, hVij]
    by_cases hj1 : i.1 + 1 = j.1
    · have hi1j : i1 = j := Fin.ext hj1
      subst hi1j
      rw [U_L_inv_apply, ite_eq_left rfl]
      dsimp only [i1]
      have hpg : p.prodGamma z (i.1 + 1) (i.1 + 1 + 1) = p.γ ⟨i.1 + 1, by omega⟩ z :=
        p.prodGamma_singleton z (by omega)
      rw [hpg, p.sqrt_div_ofReal, p.sqrt_div_ofReal, p.sqrt_div_ofReal]
      have hsk0 := p.sqrt_κ_ne_zero ⟨i.1, by omega⟩
      have hsk1 := p.sqrt_κ_ne_zero ⟨i.1 + 1, by omega⟩
      have hsk2 := p.sqrt_κ_ne_zero ⟨i.1 + 2, by have := p.hmR; omega⟩
      have hk1 := p.κ_ne_zero ⟨i.1 + 1, by omega⟩
      have hσ1 := hσ ⟨i.1 + 1, by omega⟩
      have hγ1 := hγ ⟨i.1 + 1, by omega⟩
      have hidx2 : (⟨i.1 + 1 + 1, by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨i.1 + 2, by have := p.hmR; omega⟩ := rfl
      rw [hidx2]
      field_simp [hsk0, hsk1, hsk2, hk1, hσ1, hγ1]
      simp only [p.sqrt_κ_sq]
      ring
    · have hj1_lt : i1.1 < j.1 := by dsimp [i1]; omega
      have hVi1j : p.U_L_inv z i1 j =
          ((p.κ ⟨i.1 + 1, by omega⟩ : ℂ) / (p.κ ⟨i.1 + 2, by omega⟩ : ℂ)) *
            (Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1 + 1, by omega⟩) : ℂ) *
            (p.σ ⟨i.1 + 1, by omega⟩ z /
              (p.prodGamma z (i.1 + 2) (j.1 + 1) * p.σ ⟨j.1, by omega⟩ z)) := by
        rw [U_L_inv_apply, ite_eq_right hj1, ite_eq_left hj1_lt]
      have hpg : p.prodGamma z (i.1 + 1) (j.1 + 1) =
          p.γ ⟨i.1 + 1, by omega⟩ z * p.prodGamma z (i.1 + 2) (j.1 + 1) :=
        p.prodGamma_succ_bot z (by omega) (by omega)
      rw [hVi1j, hpg, p.sqrt_div_ofReal, p.sqrt_div_ofReal, p.sqrt_div_ofReal]
      have hsk0 := p.sqrt_κ_ne_zero ⟨i.1, by omega⟩
      have hsk1 := p.sqrt_κ_ne_zero ⟨i.1 + 1, by omega⟩
      have hk1 := p.κ_ne_zero ⟨i.1 + 1, by omega⟩
      have hk2 := p.κ_ne_zero ⟨i.1 + 2, by omega⟩
      have hσ1 := hσ ⟨i.1 + 1, by omega⟩
      have hσj := hσ ⟨j.1, by omega⟩
      have hγ1 := hγ ⟨i.1 + 1, by omega⟩
      have hpg_ne := p.prodGamma_ne_zero hγ (i.1 + 2) (j.1 + 1)
      field_simp [hsk0, hsk1, hk1, hk2, hσ1, hσj, hγ1, hpg_ne]
      simp only [p.sqrt_κ_sq]
      ring
  · have hij' : i = j := Fin.ext hij
    subst hij'
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · rw [p.U_L_apply, ite_eq_left rfl, U_L_inv_apply, ite_eq_left rfl,
        p.sqrt_div_ofReal, p.sqrt_div_ofReal]
      field_simp [p.sqrt_κ_ne_zero ⟨i.1, by omega⟩, p.sqrt_κ_ne_zero ⟨i.1 + 1, by omega⟩]
    · intro k _ hk
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hki | hik
      · have h1 : i.1 ≠ k.1 := hki.ne'
        have h2 : k.1 ≠ i.1 + 1 := by omega
        rw [p.U_L_apply, ite_eq_right h1, ite_eq_right h2, zero_mul]
      · have h1 : k.1 ≠ i.1 := hik.ne'
        have h2 : ¬(k.1 < i.1) := by omega
        rw [U_L_inv_apply, ite_eq_right h1, ite_eq_right h2, mul_zero]
    · simp
  · have hij_ne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hji
    rw [ite_eq_right hij_ne]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k.1 < i.1
    · have h1 : i.1 ≠ k.1 := hki.ne'
      have h2 : k.1 ≠ i.1 + 1 := by omega
      rw [p.U_L_apply, ite_eq_right h1, ite_eq_right h2, zero_mul]
    · have h1 : k.1 ≠ j.1 := by omega
      have h2 : ¬(k.1 < j.1) := by omega
      rw [U_L_inv_apply, ite_eq_right h1, ite_eq_right h2, mul_zero]

/-- Left inverse identity `U_L_inv * U_L = 1`. -/
theorem U_L_inv_mul_U_L {z : ℂ} (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0) :
    p.U_L_inv z * p.U_L z = 1 :=
  mul_eq_one_comm.mp (p.U_L_mul_U_L_inv hσ hγ)

/-- Nonsingular matrix inverse identity `(U_L)⁻¹ = U_L_inv`. -/
theorem inv_U_L {z : ℂ} (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0) :
    (p.U_L z)⁻¹ = p.U_L_inv z :=
  Matrix.inv_eq_right_inv (p.U_L_mul_U_L_inv hσ hγ)

/-- Right inverse identity `U_R * U_R_inv = 1`. -/
theorem U_R_mul_U_R_inv {z : ℂ} (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0) :
    p.U_R z * p.U_R_inv z = 1 := by
  rw [U_R_def, U_R_inv_def, Matrix.submatrix_mul_equiv,
    p.reflect.U_L_mul_U_L_inv (fun j ↦ by simp only [reflect_σ]; exact hσ _)
      (fun j ↦ by simp only [reflect_γ]; exact hγ _),
    Matrix.submatrix_one_equiv]

/-- Left inverse identity `U_R_inv * U_R = 1`. -/
theorem U_R_inv_mul_U_R {z : ℂ} (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0) :
    p.U_R_inv z * p.U_R z = 1 :=
  mul_eq_one_comm.mp (p.U_R_mul_U_R_inv hσ hγ)

/-- Nonsingular matrix inverse identity `(U_R)⁻¹ = U_R_inv`. -/
theorem inv_U_R {z : ℂ} (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0) :
    (p.U_R z)⁻¹ = p.U_R_inv z :=
  Matrix.inv_eq_right_inv (p.U_R_mul_U_R_inv hσ hγ)

/-- Closed-form entries of the upper-triangular matrix `P_L * U_L⁻¹`. -/
theorem P_L_mul_inv_U_L_apply {z : ℂ} (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (θ : Fin (mL + mR) → ℂ) (i j : Fin mL) :
    (p.P_L θ * (p.U_L z)⁻¹) i j =
      if i.1 = j.1 then
        θ (ifaceL mL mR i) *
          (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ)
      else if i.1 < j.1 then
        θ (ifaceL mL mR i) *
          (Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (p.σ ⟨i.1, by omega⟩ z /
            (p.prodGamma z (i.1 + 1) (j.1 + 1) * p.σ ⟨j.1, by omega⟩ z))
      else 0 := by
  rw [p.inv_U_L hσ hγ, P_L_def, Matrix.diagonal_mul, U_L_inv_apply]
  by_cases hij : i.1 = j.1
  · rw [ite_eq_left hij, ite_eq_left hij, p.sqrt_div_ofReal, p.sqrt_div_ofReal]
    field_simp [p.sqrt_κ_ne_zero ⟨i.1, by omega⟩, p.sqrt_κ_ne_zero ⟨i.1 + 1, by omega⟩,
      p.κ_ne_zero ⟨i.1, by omega⟩]
    rw [p.sqrt_κ_sq ⟨i.1, by omega⟩, p.sqrt_κ_sq ⟨i.1 + 1, by omega⟩]
    ring
  · rw [ite_eq_right hij, ite_eq_right hij]
    by_cases hlt : i.1 < j.1
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      field_simp [p.κ_ne_zero ⟨i.1, by omega⟩, p.κ_ne_zero ⟨i.1 + 1, by omega⟩,
        hσ ⟨j.1, by omega⟩, p.prodGamma_ne_zero hγ (i.1 + 1) (j.1 + 1)]
    · rw [ite_eq_right hlt, ite_eq_right hlt, mul_zero]

/-- Closed-form entries of the lower-triangular matrix `P_R * U_R⁻¹`. -/
theorem P_R_mul_inv_U_R_apply {z : ℂ} (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (θ : Fin (mL + mR) → ℂ) (r c : Fin mR) :
    (p.P_R θ * (p.U_R z)⁻¹) r c =
      if r.1 = c.1 then
        θ (ifaceR mL mR r) *
          (Real.sqrt (p.κ ⟨mL + r.1, by omega⟩ / p.κ ⟨mL + 1 + r.1, by omega⟩) : ℂ)
      else if c.1 < r.1 then
        θ (ifaceR mL mR r) *
          (Real.sqrt (p.κ ⟨mL + c.1, by omega⟩ / p.κ ⟨mL + 1 + r.1, by omega⟩) : ℂ) *
          (p.σ ⟨mL + 1 + r.1, by omega⟩ z /
            (p.prodGamma z (mL + 1 + c.1) (mL + 1 + r.1) * p.σ ⟨mL + 1 + c.1, by omega⟩ z))
      else 0 := by
  have hσ' : ∀ j, p.reflect.σ j z ≠ 0 := fun j ↦ by simp only [reflect_σ]; exact hσ _
  have hγ' : ∀ j, p.reflect.γ j z ≠ 0 := fun j ↦ by simp only [reflect_γ]; exact hγ _
  rw [p.inv_U_R hσ hγ, P_R_def, U_R_inv_def, Matrix.submatrix_mul_equiv,
    ← p.reflect.inv_U_L hσ' hγ']
  simp only [Matrix.submatrix_apply, revEquiv_apply]
  rw [p.reflect.P_L_mul_inv_U_L_apply hσ' hγ']
  simp only [Fin.val_rev, val_ifaceL, reflect_σ]
  have hθ : (⟨mL + mR - 1 - (mR - (r.1 + 1)), by omega⟩ : Fin (mL + mR)) = ifaceR mL mR r := by
    ext; simp [val_ifaceR]; omega
  by_cases hrc : r.1 = c.1
  · have hrev : mR - (r.1 + 1) = mR - (c.1 + 1) := by omega
    rw [ite_eq_left hrev, ite_eq_left hrc, hθ]
    have h1 : p.reflect.κ ⟨mR - (r.1 + 1) + 1, by omega⟩ = p.κ ⟨mL + r.1, by omega⟩ := by
      change p.κ _ = _; congr 1; ext; dsimp; omega
    have h2 : p.reflect.κ ⟨mR - (r.1 + 1), by omega⟩ = p.κ ⟨mL + 1 + r.1, by omega⟩ := by
      change p.κ _ = _; congr 1; ext; dsimp; omega
    rw [h1, h2]
  · have hrev : mR - (r.1 + 1) ≠ mR - (c.1 + 1) := by omega
    rw [ite_eq_right hrev, ite_eq_right hrc]
    by_cases hlt : c.1 < r.1
    · have hlt' : mR - (r.1 + 1) < mR - (c.1 + 1) := by omega
      rw [ite_eq_left hlt', ite_eq_left hlt, hθ]
      have hκ1 : p.reflect.κ ⟨mR - (c.1 + 1) + 1, by omega⟩ = p.κ ⟨mL + c.1, by omega⟩ := by
        change p.κ _ = _; congr 1; ext; dsimp; omega
      have hκ2 : p.reflect.κ ⟨mR - (r.1 + 1), by omega⟩ = p.κ ⟨mL + 1 + r.1, by omega⟩ := by
        change p.κ _ = _; congr 1; ext; dsimp; omega
      have hσ1 : (⟨mL + mR - (mR - (r.1 + 1)), by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨mL + 1 + r.1, by omega⟩ := by
        ext; dsimp; omega
      have hσ2 : (⟨mL + mR - (mR - (c.1 + 1)), by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨mL + 1 + c.1, by omega⟩ := by
        ext; dsimp; omega
      have hpg : p.reflect.prodGamma z (mR - (r.1 + 1) + 1) (mR - (c.1 + 1) + 1) =
          p.prodGamma z (mL + 1 + c.1) (mL + 1 + r.1) := by
        rw [p.prodGamma_reflect z (by omega)]
        congr 1 <;> omega
      rw [hκ1, hκ2, hσ1, hσ2, hpg]
    · have hlt' : ¬(mR - (r.1 + 1) < mR - (c.1 + 1)) := by omega
      rw [ite_eq_right hlt', ite_eq_right hlt]

/-- Block-eliminated recurrence for the left rescaled interface vector `wBarL`. -/
theorem wBarL_next_eq {z : ℂ} (hz : z ≠ 0) (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (θ : Fin (mL + mR) → ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    p.wBarL z (p.wHatNext z θ wPrev) =
      (p.T_L z θ + p.P_L θ * (p.U_L z)⁻¹ * p.D_L z).mulVec (p.wBarL z wPrev) +
        (p.P_L θ * (p.U_L z)⁻¹ * p.E_L z).mulVec (p.wBarR z wPrev) := by
  have h21 := congrArg ((p.U_L z)⁻¹).mulVec (p.dnwr21_left hz hσ hγ wPrev)
  rw [Matrix.mulVec_mulVec, p.inv_U_L hσ hγ, p.U_L_inv_mul_U_L hσ hγ, Matrix.one_mulVec,
    ← p.inv_U_L hσ hγ, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h21
  rw [p.dnwr20_left hz hγ θ wPrev, h21, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, add_assoc]

/-- Block-eliminated recurrence for the right rescaled interface vector `wBarR`. -/
theorem wBarR_next_eq {z : ℂ} (hz : z ≠ 0) (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (θ : Fin (mL + mR) → ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    p.wBarR z (p.wHatNext z θ wPrev) =
      (p.T_R z θ + p.P_R θ * (p.U_R z)⁻¹ * p.D_R z).mulVec (p.wBarR z wPrev) +
        (p.P_R θ * (p.U_R z)⁻¹ * p.E_R z).mulVec (p.wBarL z wPrev) := by
  have h21 := congrArg ((p.U_R z)⁻¹).mulVec (p.dnwr21_right hz hσ hγ wPrev)
  rw [Matrix.mulVec_mulVec, p.inv_U_R hσ hγ, p.U_R_inv_mul_U_R hσ hγ, Matrix.one_mulVec,
    ← p.inv_U_R hσ hγ, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h21
  rw [p.dnwr20_right hz hγ θ wPrev, h21, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, add_assoc]

end BlockInverses

/-! ### Laplace-domain transfer matrix `ρHat` and optimal-relaxation matrix `ρHatOpt` -/

section TransferMatrix

variable {mL mR : ℕ} (p : SplitParams mL mR)

/-- Upper-half entries of the Laplace-domain transfer matrix for left interfaces `i : Fin mL`
and columns `j : Fin (mL + mR)`. -/
noncomputable def ρHatLeftRow (z : ℂ) (θ : Fin (mL + mR) → ℂ)
    (i : Fin mL) (j : Fin (mL + mR)) : ℂ :=
  let iI := ifaceL mL mR i
  if j.1 = i.1 then
    if i.1 + 1 < mL then
      1 - θ iI * (1 + (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ)) +
        θ iI * (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (1 - (p.σ ⟨i.1, by omega⟩ z * p.σ ⟨i.1 + 1, by omega⟩ z) /
            (p.γ ⟨i.1, by omega⟩ z * p.γ ⟨i.1 + 1, by omega⟩ z))
    else
      1 - θ iI * (1 + (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ)) +
        θ iI * (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (1 - (p.σ ⟨i.1, by omega⟩ z * p.γ (subMid mL mR) z) /
            (p.γ ⟨i.1, by omega⟩ z * p.σ (subMid mL mR) z))
  else if i.1 = j.1 + 1 then
    θ iI / p.γ ⟨i.1, by omega⟩ z
  else if i.1 < j.1 ∧ j.1 + 1 < mL then
    θ iI * (Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) *
      (-(p.σ ⟨i.1, by omega⟩ z * p.σ ⟨j.1 + 1, by omega⟩ z) / p.prodGamma z i.1 (j.1 + 2))
  else if i.1 < j.1 ∧ j.1 = mL - 1 then
    θ iI * (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ) *
      (-(p.γ (subMid mL mR) z * p.σ ⟨i.1, by omega⟩ z) /
        (p.prodGamma z i.1 mL * p.σ (subMid mL mR) z))
  else if j.1 = mL then
    θ iI * (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ) *
      (p.σ ⟨i.1, by omega⟩ z / (p.prodGamma z i.1 mL * p.σ (subMid mL mR) z))
  else
    0

theorem ρHatLeftRow_apply (z : ℂ) (θ : Fin (mL + mR) → ℂ) (i : Fin mL) (j : Fin (mL + mR)) :
    p.ρHatLeftRow z θ i j =
      let iI := ifaceL mL mR i
      if j.1 = i.1 then
        if i.1 + 1 < mL then
          1 - θ iI * (1 + (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ)) +
            θ iI * (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) *
              (1 - (p.σ ⟨i.1, by omega⟩ z * p.σ ⟨i.1 + 1, by omega⟩ z) /
                (p.γ ⟨i.1, by omega⟩ z * p.γ ⟨i.1 + 1, by omega⟩ z))
        else
          1 - θ iI * (1 + (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ)) +
            θ iI * (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ) *
              (1 - (p.σ ⟨i.1, by omega⟩ z * p.γ (subMid mL mR) z) /
                (p.γ ⟨i.1, by omega⟩ z * p.σ (subMid mL mR) z))
      else if i.1 = j.1 + 1 then
        θ iI / p.γ ⟨i.1, by omega⟩ z
      else if i.1 < j.1 ∧ j.1 + 1 < mL then
        θ iI * (Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (-(p.σ ⟨i.1, by omega⟩ z * p.σ ⟨j.1 + 1, by omega⟩ z) / p.prodGamma z i.1 (j.1 + 2))
      else if i.1 < j.1 ∧ j.1 = mL - 1 then
        θ iI * (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (-(p.γ (subMid mL mR) z * p.σ ⟨i.1, by omega⟩ z) /
            (p.prodGamma z i.1 mL * p.σ (subMid mL mR) z))
      else if j.1 = mL then
        θ iI * (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (p.σ ⟨i.1, by omega⟩ z / (p.prodGamma z i.1 mL * p.σ (subMid mL mR) z))
      else
        0 := by
  rfl

/-- Full `(mL + mR) × (mL + mR)` Laplace-domain DNWR transfer matrix `ρHat`. -/
noncomputable def ρHat (z : ℂ) (θ : Fin (mL + mR) → ℂ) :
    Matrix (Fin (mL + mR)) (Fin (mL + mR)) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.1 < mL then
      p.ρHatLeftRow z θ ⟨i.1, hi⟩ j
    else
      p.reflect.ρHatLeftRow z (fun k ↦ θ ⟨mL + mR - 1 - k.1, by omega⟩)
        ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩

@[simp]
theorem ρHat_apply (z : ℂ) (θ : Fin (mL + mR) → ℂ) (i j : Fin (mL + mR)) :
    p.ρHat z θ i j =
      if hi : i.1 < mL then
        p.ρHatLeftRow z θ ⟨i.1, hi⟩ j
      else
        p.reflect.ρHatLeftRow z (fun k ↦ θ ⟨mL + mR - 1 - k.1, by omega⟩)
          ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ := by
  rfl

/-- Spatial reflection symmetry of the full transfer matrix `ρHat` across all rows and columns. -/
theorem ρHat_reflect_symm (z : ℂ) (θ : Fin (mL + mR) → ℂ) (i j : Fin (mL + mR)) :
    p.ρHat z θ i j =
      p.reflect.ρHat z (fun k ↦ θ ⟨mL + mR - 1 - k.1, by omega⟩)
        ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ := by
  by_cases hi : i.1 < mL
  · have hi' : ¬(mL + mR - 1 - i.1 < mR) := by omega
    rw [ρHat_apply, dite_eq_left hi, ρHat_apply, dite_eq_right hi', p.reflect_reflect]
    have hθ : (fun k : Fin (mL + mR) ↦
          θ ⟨mL + mR - 1 - (⟨mR + mL - 1 - k.1, by omega⟩ : Fin (mR + mL)).1, by omega⟩) = θ := by
      ext k; congr 1; ext; dsimp; omega
    have hi_eq : (⟨mR + mL - 1 - (mL + mR - 1 - i.1), by omega⟩ : Fin mL) = ⟨i.1, hi⟩ := by
      ext; dsimp; omega
    have hj_eq : (⟨mR + mL - 1 - (mL + mR - 1 - j.1), by omega⟩ : Fin (mL + mR)) = j := by
      ext; dsimp; omega
    rw [hθ, hi_eq, hj_eq]
  · have hi' : mL + mR - 1 - i.1 < mR := by omega
    rw [ρHat_apply, dite_eq_right hi, ρHat_apply, dite_eq_left hi']

private lemma left_col_entry {z : ℂ} (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (θ : Fin (mL + mR) → ℂ) (i k : Fin mL) :
    (p.γ ⟨i.1, by omega⟩ z)⁻¹ *
        (((p.T_L z θ + p.P_L θ * (p.U_L z)⁻¹ * p.D_L z) i k) * p.γ ⟨k.1, by omega⟩ z) =
      p.ρHatLeftRow z θ i (ifaceL mL mR k) := by
  rw [Matrix.add_apply, D_L_def, Matrix.mul_diagonal, p.P_L_mul_inv_U_L_apply hσ hγ,
    ρHatLeftRow_apply]
  dsimp only
  simp only [val_ifaceL]
  have hγi := hγ ⟨i.1, by omega⟩
  have hγk := hγ ⟨k.1, by omega⟩
  rcases lt_trichotomy i.1 k.1 with hik | hik | hki
  · have hki_ne : k.1 ≠ i.1 := hik.ne'
    have hstep : i.1 ≠ k.1 + 1 := by omega
    have hTL : p.T_L z θ i k = 0 := by
      rw [p.T_L_apply, ite_eq_right hik.ne, ite_eq_right hstep]
    rw [hTL, zero_add, ite_eq_right hik.ne, ite_eq_left hik, ite_eq_right hki_ne,
      ite_eq_right hstep]
    by_cases hk1 : k.1 + 1 < mL
    · have hcond1 : i.1 < k.1 ∧ k.1 + 1 < mL := ⟨hik, hk1⟩
      rw [ite_eq_left hk1, ite_eq_left hcond1]
      have hpg1 : p.γ ⟨i.1, by omega⟩ z * p.prodGamma z (i.1 + 1) (k.1 + 1) =
          p.prodGamma z i.1 (k.1 + 1) :=
        (p.prodGamma_succ_bot z (by omega) (by omega)).symm
      have hpg2 : p.prodGamma z i.1 (k.1 + 1) * p.γ ⟨k.1 + 1, by omega⟩ z =
          p.prodGamma z i.1 (k.1 + 2) :=
        (p.prodGamma_succ_top z (by omega) (by omega)).symm
      have hσk := hσ ⟨k.1, by omega⟩
      have hγk1 := hγ ⟨k.1 + 1, by omega⟩
      have hpg_ne := p.prodGamma_ne_zero hγ (i.1 + 1) (k.1 + 1)
      rw [← hpg2, ← hpg1]
      field_simp [hγi, hγk, hγk1, hσk, hpg_ne]
    · have hk_eq : k.1 = mL - 1 := by omega
      have hcond1 : ¬(i.1 < k.1 ∧ k.1 + 1 < mL) := fun h ↦ hk1 h.2
      have hcond2 : i.1 < k.1 ∧ k.1 = mL - 1 := ⟨hik, hk_eq⟩
      rw [ite_eq_right hk1, ite_eq_right hcond1, ite_eq_left hcond2]
      have hk1_mid : (⟨k.1 + 1, by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
        ext; rw [val_subMid]; dsimp; omega
      have hk1_mL : k.1 + 1 = mL := by omega
      rw [hk1_mid, hk1_mL]
      have hpg1 : p.γ ⟨i.1, by omega⟩ z * p.prodGamma z (i.1 + 1) mL = p.prodGamma z i.1 mL :=
        (p.prodGamma_succ_bot z (by omega) (by omega)).symm
      have hσk := hσ ⟨k.1, by omega⟩
      have hσM := hσ (subMid mL mR)
      have hpg_ne := p.prodGamma_ne_zero hγ (i.1 + 1) mL
      rw [← hpg1]
      field_simp [hγi, hγk, hσk, hσM, hpg_ne]
  · have hik' : i = k := Fin.ext hik
    subst hik'
    have hTL : p.T_L z θ i i = 1 - θ (ifaceL mL mR i) := by
      rw [p.T_L_apply, ite_eq_left rfl]
    rw [hTL, ite_eq_left rfl, ite_eq_left rfl]
    by_cases hi1 : i.1 + 1 < mL
    · rw [ite_eq_left hi1, ite_eq_left hi1]
      have hγi1 := hγ ⟨i.1 + 1, by omega⟩
      field_simp [hγi, hγi1]
      ring
    · rw [ite_eq_right hi1, ite_eq_right hi1]
      have hmid : (⟨i.1 + 1, by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
        ext; rw [val_subMid]; dsimp; omega
      rw [hmid]
      have hσM := hσ (subMid mL mR)
      field_simp [hγi, hσM]
      ring
  · have hlt_not : ¬(i.1 < k.1) := by omega
    rw [ite_eq_right hki.ne', ite_eq_right hlt_not, zero_mul, add_zero, ite_eq_right hki.ne]
    by_cases hstep : i.1 = k.1 + 1
    · rw [p.T_L_apply, ite_eq_right hki.ne', ite_eq_left hstep, ite_eq_left hstep]
      field_simp [hγi, hγk]
    · have hc1 : ¬(i.1 < k.1 ∧ k.1 + 1 < mL) := fun h ↦ hlt_not h.1
      have hc2 : ¬(i.1 < k.1 ∧ k.1 = mL - 1) := fun h ↦ hlt_not h.1
      have hc3 : k.1 ≠ mL := by omega
      rw [p.T_L_apply, ite_eq_right hki.ne', ite_eq_right hstep, ite_eq_right hstep,
        ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]
      simp

private lemma right_col_entry {z : ℂ} (hσ : ∀ j, p.σ j z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (θ : Fin (mL + mR) → ℂ) (i : Fin mL) (r : Fin mR) :
    (p.γ ⟨i.1, by omega⟩ z)⁻¹ *
        (((p.P_L θ * (p.U_L z)⁻¹ * p.E_L z) i r) * p.γ ⟨mL + 1 + r.1, by omega⟩ z) =
      p.ρHatLeftRow z θ i (ifaceR mL mR r) := by
  set kLast : Fin mL := ⟨mL - 1, Nat.sub_lt p.hmL Nat.one_pos⟩
  have hmul : (p.P_L θ * (p.U_L z)⁻¹ * p.E_L z) i r =
      (p.P_L θ * (p.U_L z)⁻¹) i kLast * p.E_L z kLast r := by
    rw [Matrix.mul_apply, Finset.sum_eq_single kLast]
    · intro k _ hk
      have hne : k.1 ≠ mL - 1 := fun heq ↦ hk (Fin.ext heq)
      have hcond : ¬(k.1 = mL - 1 ∧ r.1 = 0) := fun h ↦ hne h.1
      rw [p.E_L_apply, ite_eq_right hcond, mul_zero]
    · simp
  rw [hmul, ρHatLeftRow_apply]
  dsimp only
  simp only [val_ifaceR]
  have h1 : mL + r.1 ≠ i.1 := by omega
  have h2 : i.1 ≠ mL + r.1 + 1 := by omega
  have h3 : ¬(i.1 < mL + r.1 ∧ mL + r.1 + 1 < mL) := by omega
  have h4 : ¬(i.1 < mL + r.1 ∧ mL + r.1 = mL - 1) := by have := p.hmL; omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  by_cases hr0 : r.1 = 0
  · have hmL_eq : mL + r.1 = mL := by omega
    rw [ite_eq_left hmL_eq, p.E_L_apply, ite_eq_left ⟨rfl, hr0⟩,
      p.P_L_mul_inv_U_L_apply hσ hγ]
    have hγi := hγ ⟨i.1, by omega⟩
    have hγR := hγ ⟨mL + 1, by have := p.hmR; omega⟩
    have hσM := hσ (subMid mL mR)
    have hr_idx : (⟨mL + 1 + r.1, by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨mL + 1, by have := p.hmR; omega⟩ := by
      ext; dsimp; omega
    rw [hr_idx]
    by_cases hi_last : i.1 = mL - 1
    · have hik : i.1 = kLast.1 := hi_last
      rw [ite_eq_left hik]
      have hmid : (⟨i.1 + 1, by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
        ext; rw [val_subMid]; dsimp; omega
      have hpg : p.prodGamma z i.1 mL = p.γ ⟨i.1, by omega⟩ z :=
        (congrArg (p.prodGamma z i.1) (show mL = i.1 + 1 by omega)).trans
          (p.prodGamma_singleton z (by omega))
      have hσ_eq : (⟨mL - 1, by have := p.hmL; omega⟩ : Fin (mL + 1 + mR)) =
          ⟨i.1, by omega⟩ := by
        ext; dsimp; omega
      rw [hmid, hpg, hσ_eq]
      field_simp [hγi, hγR, hσM]
    · have hik : i.1 ≠ kLast.1 := hi_last
      have hlt : i.1 < kLast.1 := by dsimp [kLast]; omega
      rw [ite_eq_right hik, ite_eq_left hlt]
      dsimp only [kLast]
      have hmid : (⟨mL - 1 + 1, by have := p.hmL; omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
        ext; rw [val_subMid]; dsimp; have := p.hmL; omega
      have hmL_succ : mL - 1 + 1 = mL := by have := p.hmL; omega
      rw [hmid, hmL_succ]
      have hpg1 : p.γ ⟨i.1, by omega⟩ z * p.prodGamma z (i.1 + 1) mL = p.prodGamma z i.1 mL :=
        (p.prodGamma_succ_bot z (by omega) (by omega)).symm
      have hσL := hσ ⟨mL - 1, by have := p.hmL; omega⟩
      have hpg_ne := p.prodGamma_ne_zero hγ (i.1 + 1) mL
      rw [← hpg1]
      field_simp [hγi, hγR, hσM, hσL, hpg_ne]
  · have hmL_ne : mL + r.1 ≠ mL := by omega
    have hcond : ¬(kLast.1 = mL - 1 ∧ r.1 = 0) := fun h ↦ hr0 h.2
    rw [ite_eq_right hmL_ne, p.E_L_apply, ite_eq_right hcond]
    simp

private lemma wHatNext_left_eq_sum {z : ℂ} (hz : z ≠ 0) (hσ : ∀ j, p.σ j z ≠ 0)
    (hγ : ∀ j, p.γ j z ≠ 0) (θ : Fin (mL + mR) → ℂ) (wPrev : Fin (mL + mR) → ℂ) (i : Fin mL) :
    p.wHatNext z θ wPrev (ifaceL mL mR i) =
      ∑ j : Fin (mL + mR), p.ρHatLeftRow z θ i j * wPrev j := by
  have hbar := congrFun (p.wBarL_next_eq hz hσ hγ θ wPrev) i
  rw [p.wBarL_apply, Pi.add_apply] at hbar
  have hγi := hγ ⟨i.1, by omega⟩
  have hw : p.wHatNext z θ wPrev (ifaceL mL mR i) =
      (p.γ ⟨i.1, by omega⟩ z)⁻¹ *
        (((p.T_L z θ + p.P_L θ * (p.U_L z)⁻¹ * p.D_L z).mulVec (p.wBarL z wPrev)) i +
          ((p.P_L θ * (p.U_L z)⁻¹ * p.E_L z).mulVec (p.wBarR z wPrev)) i) := by
    rw [← hbar, inv_mul_cancel_left₀ hγi]
  rw [hw, mul_add, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.mul_sum]
  rw [← finSumFinEquiv.sum_comp (fun j ↦ p.ρHatLeftRow z θ i j * wPrev j), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : finSumFinEquiv (Sum.inl k) = ifaceL mL mR k := by
      ext; simp [val_ifaceL]
    rw [heq, p.wBarL_apply, ← p.left_col_entry hσ hγ θ i k]
    ring
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have heq : finSumFinEquiv (Sum.inr r) = ifaceR mL mR r := by
      ext; simp [val_ifaceR]
    rw [heq, p.wBarR_apply, ← p.right_col_entry hσ hγ θ i r]
    ring

private lemma wHatNext_right_eq_reflect (z : ℂ) (θ : Fin (mL + mR) → ℂ)
    (wPrev : Fin (mL + mR) → ℂ) {i : Fin (mL + mR)} (hi : ¬(i.1 < mL)) :
    p.wHatNext z θ wPrev i =
      p.reflect.wHatNext z (fun k ↦ θ ⟨mL + mR - 1 - k.1, by omega⟩)
        (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩)
        (ifaceL mR mL ⟨mL + mR - 1 - i.1, by omega⟩) := by
  have hi' : (ifaceL mR mL ⟨mL + mR - 1 - i.1, by omega⟩).1 < mR := by
    rw [val_ifaceL]; dsimp; omega
  rw [p.wHatNext_apply, dite_eq_right hi, p.reflect.wHatNext_apply, dite_eq_left hi']
  have hθ : (⟨mL + mR - 1 - (ifaceL mR mL ⟨mL + mR - 1 - i.1, by omega⟩).1, by omega⟩ :
      Fin (mL + mR)) = i := by
    ext; simp [val_ifaceL]; omega
  have hu := p.uHatRight_eq_uHatLeft_reflect z wPrev (p.zHatR z wPrev) ⟨i.1 - mL, by omega⟩
    (p.leftX ⟨i.1 + 1, by omega⟩)
  have hr : (⟨(ifaceL mR mL ⟨mL + mR - 1 - i.1, by omega⟩).1, hi'⟩ : Fin mR) =
      Fin.rev ⟨i.1 - mL, by omega⟩ := by
    ext; simp [val_ifaceL, Fin.val_rev]; omega
  have hx : p.reflect.rightX ⟨(ifaceL mR mL ⟨mL + mR - 1 - i.1, by omega⟩).1, by omega⟩ =
      -p.leftX ⟨i.1 + 1, by omega⟩ := by
    rw [p.reflect_rightX_eq, p.leftX_apply]
    congr 2; ext; simp [val_ifaceL]; omega
  have hz : (fun k : Fin mR ↦ p.zHatR z wPrev (Fin.rev k)) =
      p.reflect.zHatL z (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩) := by
    ext k; rw [p.zHatR_eq_zHatL_reflect, Fin.rev_rev]
  rw [hθ, hr, hx, hu, hz]

/-- Exact Laplace-domain DNWR error recurrence `wHatNext = ρHat *ᵥ wPrev` across all artificial
interfaces. -/
theorem wHatNext_eq_mulVec_ρHat {z : ℂ} (hz : z ≠ 0) (hσ : ∀ j, p.σ j z ≠ 0)
    (hγ : ∀ j, p.γ j z ≠ 0) (θ : Fin (mL + mR) → ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    p.wHatNext z θ wPrev = (p.ρHat z θ).mulVec wPrev := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.1 < mL
  · have hlhs : p.wHatNext z θ wPrev i = p.wHatNext z θ wPrev (ifaceL mL mR ⟨i.1, hi⟩) :=
      congrArg _ (Fin.ext (val_ifaceL mL mR ⟨i.1, hi⟩).symm)
    rw [hlhs, p.wHatNext_left_eq_sum hz hσ hγ θ wPrev ⟨i.1, hi⟩]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ρHat_apply, dite_eq_left hi]
  · rw [p.wHatNext_right_eq_reflect z θ wPrev hi,
      p.reflect.wHatNext_left_eq_sum hz
        (fun j ↦ by simp only [reflect_σ]; exact hσ _)
        (fun j ↦ by simp only [reflect_γ]; exact hγ _) _ _ ⟨mL + mR - 1 - i.1, by omega⟩]
    let e : Fin (mL + mR) ≃ Fin (mR + mL) :=
      { toFun := fun j ↦ ⟨mL + mR - 1 - j.1, by omega⟩
        invFun := fun k ↦ ⟨mL + mR - 1 - k.1, by omega⟩
        left_inv := fun j ↦ by ext; dsimp; omega
        right_inv := fun k ↦ by ext; dsimp; omega }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, ρHat_apply, hi, ↓reduceDIte]
    have hj : (⟨mL + mR - 1 - (mL + mR - 1 - j.1), by omega⟩ : Fin (mL + mR)) = j := by
      ext; dsimp; omega
    rw [hj]

/-- Optimal-relaxation Laplace-domain transfer matrix `ρHatOpt` obtained by setting `θ = θStar`. -/
noncomputable def ρHatOpt (z : ℂ) : Matrix (Fin (mL + mR)) (Fin (mL + mR)) ℂ :=
  p.ρHat z (fun k ↦ (p.θStar k : ℂ))

theorem ρHatOpt_def (z : ℂ) :
    p.ρHatOpt z = p.ρHat z (fun k ↦ (p.θStar k : ℂ)) := by
  rfl

@[simp]
theorem ρHatOpt_apply (z : ℂ) (i j : Fin (mL + mR)) :
    p.ρHatOpt z i j = p.ρHat z (fun k ↦ (p.θStar k : ℂ)) i j := by
  rfl

/-- Explicit upper-half entries of `ρHatOpt`, exhibiting exact cancellation of the constant
relaxation term `1 - θStar_i * (1 + √(κ_{i+1} / κ_i))` on the diagonal. -/
theorem ρHatOpt_left_apply (z : ℂ) (i : Fin mL) (j : Fin (mL + mR)) :
    p.ρHatOpt z (ifaceL mL mR i) j =
      let iI := ifaceL mL mR i
      if j.1 = i.1 then
        if i.1 + 1 < mL then
          (p.θStar iI : ℂ) *
            (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) *
              (1 - (p.σ ⟨i.1, by omega⟩ z * p.σ ⟨i.1 + 1, by omega⟩ z) /
                (p.γ ⟨i.1, by omega⟩ z * p.γ ⟨i.1 + 1, by omega⟩ z))
        else
          (p.θStar iI : ℂ) *
            (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ) *
              (1 - (p.σ ⟨i.1, by omega⟩ z * p.γ (subMid mL mR) z) /
                (p.γ ⟨i.1, by omega⟩ z * p.σ (subMid mL mR) z))
      else if i.1 = j.1 + 1 then
        (p.θStar iI : ℂ) / p.γ ⟨i.1, by omega⟩ z
      else if i.1 < j.1 ∧ j.1 + 1 < mL then
        (p.θStar iI : ℂ) * (Real.sqrt (p.κ ⟨j.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (-(p.σ ⟨i.1, by omega⟩ z * p.σ ⟨j.1 + 1, by omega⟩ z) / p.prodGamma z i.1 (j.1 + 2))
      else if i.1 < j.1 ∧ j.1 = mL - 1 then
        (p.θStar iI : ℂ) * (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (-(p.γ (subMid mL mR) z * p.σ ⟨i.1, by omega⟩ z) /
            (p.prodGamma z i.1 mL * p.σ (subMid mL mR) z))
      else if j.1 = mL then
        (p.θStar iI : ℂ) * (Real.sqrt (p.κ (subMid mL mR) / p.κ ⟨i.1, by omega⟩) : ℂ) *
          (p.σ ⟨i.1, by omega⟩ z / (p.prodGamma z i.1 mL * p.σ (subMid mL mR) z))
      else
        0 := by
  have hi : (ifaceL mL mR i).1 < mL := by rw [val_ifaceL]; exact i.isLt
  rw [ρHatOpt_apply, ρHat_apply, dite_eq_left hi, ρHatLeftRow_apply]
  have hi_eq : (⟨(ifaceL mL mR i).1, hi⟩ : Fin mL) = i := Fin.ext (val_ifaceL mL mR i)
  rw [hi_eq]
  dsimp only
  by_cases hji : j.1 = i.1
  · rw [ite_eq_left hji, ite_eq_left hji]
    have hθ : (p.θStar (ifaceL mL mR i) : ℂ) *
        (1 + (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ)) = 1 := by
      have hpos : 0 < 1 + Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) := by
        positivity
      have hne : (1 : ℂ) + (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ) ≠ 0 := by
        exact_mod_cast hpos.ne'
      rw [p.θStar_apply, ite_eq_left hi]
      have hκ_eq : (⟨(ifaceL mL mR i).1 + 1, by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨i.1 + 1, by omega⟩ := by
        ext; simp [val_ifaceL]
      have hκ_eq0 : (⟨(ifaceL mL mR i).1, by omega⟩ : Fin (mL + 1 + mR)) = ⟨i.1, by omega⟩ := by
        ext; simp [val_ifaceL]
      rw [hκ_eq, hκ_eq0, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add]
      exact div_mul_cancel₀ 1 hne
    by_cases hi1 : i.1 + 1 < mL
    · rw [ite_eq_left hi1, ite_eq_left hi1, hθ, sub_self, zero_add]
    · rw [ite_eq_right hi1, ite_eq_right hi1]
      have hmid : (⟨i.1 + 1, by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
        ext; rw [val_subMid]; dsimp; omega
      rw [hmid] at hθ
      rw [hθ, sub_self, zero_add]
  · rw [ite_eq_right hji, ite_eq_right hji]

/-- Bridges `ρHatOpt z i j` for `i.1 < mL` to `ρHatOpt z (ifaceL mL mR ⟨i.1, hi⟩) j`. -/
theorem ρHatOpt_apply_of_lt (z : ℂ) {i : Fin (mL + mR)} (hi : i.1 < mL) (j : Fin (mL + mR)) :
    p.ρHatOpt z i j = p.ρHatOpt z (ifaceL mL mR ⟨i.1, hi⟩) j :=
  congrArg (fun r ↦ p.ρHatOpt z r j) (Fin.ext (val_ifaceL mL mR ⟨i.1, hi⟩).symm)

/-- Spatial reflection symmetry of the optimal transfer matrix `ρHatOpt`. -/
theorem ρHatOpt_reflect_symm (z : ℂ) (i j : Fin (mL + mR)) :
    p.ρHatOpt z i j =
      p.reflect.ρHatOpt z ⟨mL + mR - 1 - i.1, by omega⟩ ⟨mL + mR - 1 - j.1, by omega⟩ := by
  rw [ρHatOpt_apply, ρHatOpt_apply, p.ρHat_reflect_symm]
  have hθ : (fun k : Fin (mR + mL) ↦ (p.θStar ⟨mL + mR - 1 - k.1, by omega⟩ : ℂ)) =
      fun k ↦ (p.reflect.θStar k : ℂ) := by
    ext k; rw [p.reflect_θStar]
  rw [hθ]

/-- Optimal-relaxation interface error recurrence `wHatNext (θStar) = ρHatOpt *ᵥ wPrev`. -/
theorem wHatNext_θStar_eq_mulVec_ρHatOpt {z : ℂ} (hz : z ≠ 0) (hσ : ∀ j, p.σ j z ≠ 0)
    (hγ : ∀ j, p.γ j z ≠ 0) (wPrev : Fin (mL + mR) → ℂ) :
    p.wHatNext z (fun k ↦ (p.θStar k : ℂ)) wPrev = (p.ρHatOpt z).mulVec wPrev :=
  p.wHatNext_eq_mulVec_ρHat hz hσ hγ (fun k ↦ (p.θStar k : ℂ)) wPrev

end TransferMatrix

end SplitParams

/-! ### Odd ($2m + 1$) and even ($2m$) subdomain specializations and non-vacuity witnesses -/

/-- Odd-subdomain DNWR geometry with `2m + 1` subdomains and `2m` artificial interfaces
(`0 < m`). -/
abbrev SymParams (m : ℕ) := SplitParams m m

/-- Even-subdomain DNWR geometry with `2m` subdomains (`m - 1` left interfaces, one middle
subdomain, and `m` right interfaces, so `2m - 1` interfaces total for `2 ≤ m`). -/
abbrev EvenParams (m : ℕ) := SplitParams (m - 1) m

/-- An even-subdomain two-sided DNWR configuration requires at least `2` half-blocks (`2 ≤ m`),
excluding the degenerate `m = 1` two-subdomain case that lacks a left Neumann block. -/
theorem EvenParams.two_le {m : ℕ} (p : EvenParams m) : 2 ≤ m := by
  have := p.hmL
  omega

/-- Concrete non-vacuity witness on a three-subdomain (`SymParams 1`) heterogeneous medium with
distinct lengths `a = ![1, 2, 3]` and distinct diffusion coefficients `κ = ![1, 4, 9]` at `z = 1`,
verifying block invertibility, the optimal transfer-matrix recurrence, and nontriviality of
`ρHatOpt 1`. -/
theorem transferMatrix_three_subdomain_witness :
    ∃ p : SymParams 1,
      p.a = ![1, 2, 3] ∧
      p.κ = ![1, 4, 9] ∧
      p.U_L 1 * p.U_L_inv 1 = 1 ∧
      p.U_R 1 * p.U_R_inv 1 = 1 ∧
      (∀ wPrev : Fin 2 → ℂ,
        p.wHatNext 1 (fun k ↦ (p.θStar k : ℂ)) wPrev = (p.ρHatOpt 1).mulVec wPrev) ∧
      p.ρHatOpt 1 ≠ 0 := by
  let p : SymParams 1 :=
    { hmL := Nat.one_pos
      hmR := Nat.one_pos
      a := ![1, 2, 3]
      κ := ![1, 4, 9]
      ha_pos := fun j ↦ by fin_cases j <;> norm_num
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num
      x := ![0, 1, 3, 6]
      hx_step := fun j ↦ by fin_cases j <;> norm_num }
  have hre : 0 < (1 : ℂ).re := by simp
  have hσ : ∀ j, p.σ j 1 ≠ 0 := fun j ↦ p.σ_ne_zero_of_re_pos hre
  have hγ : ∀ j, p.γ j 1 ≠ 0 := fun j ↦ p.γ_ne_zero_of_re_pos hre
  refine ⟨p, rfl, rfl, p.U_L_mul_U_L_inv hσ hγ, p.U_R_mul_U_R_inv hσ hγ,
    p.wHatNext_θStar_eq_mulVec_ρHatOpt one_ne_zero hσ hγ, ?_⟩
  intro hzero
  have hentry : p.ρHatOpt 1 (SplitParams.ifaceL 1 1 0) 1 = 0 := by
    rw [hzero]; rfl
  rw [p.ρHatOpt_left_apply] at hentry
  dsimp only at hentry
  have h10 : (1 : Fin 2).1 ≠ (0 : Fin 1).1 := by decide
  have h01 : (0 : Fin 1).1 ≠ (1 : Fin 2).1 + 1 := by decide
  have hc1 : ¬((0 : Fin 1).1 < (1 : Fin 2).1 ∧ (1 : Fin 2).1 + 1 < 1) := by decide
  have hc2 : ¬((0 : Fin 1).1 < (1 : Fin 2).1 ∧ (1 : Fin 2).1 = 1 - 1) := by decide
  have hc3 : (1 : Fin 2).1 = 1 := rfl
  rw [ite_eq_right h10, ite_eq_right h01, ite_eq_right hc1, ite_eq_right hc2,
    ite_eq_left hc3] at hentry
  have hθ_ne : (p.θStar (SplitParams.ifaceL 1 1 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (p.θStar_pos _).ne'
  have hsqrt_ne :
      (Real.sqrt (p.κ (SplitParams.subMid 1 1) / p.κ 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (div_pos (p.hκ_pos (SplitParams.subMid 1 1)) (p.hκ_pos 0))).ne'
  have hpg_ne : p.prodGamma 1 0 1 ≠ 0 := SplitParams.prodGamma_ne_zero p hγ 0 1
  have hdiv_ne : p.σ 0 1 / (p.prodGamma 1 0 1 * p.σ (SplitParams.subMid 1 1) 1) ≠ 0 :=
    div_ne_zero (hσ 0) (mul_ne_zero hpg_ne (hσ (SplitParams.subMid 1 1)))
  exact mul_ne_zero (mul_ne_zero hθ_ne hsqrt_ne) hdiv_ne hentry

/-- Concrete non-vacuity witness on a four-subdomain (`EvenParams 2`) heterogeneous medium with
distinct lengths `a = ![1, 2, 3, 4]` and distinct diffusion coefficients `κ = ![1, 4, 9, 16]` at
`z = 1`, verifying block invertibility and the optimal transfer-matrix recurrence across the three
artificial interfaces. -/
theorem transferMatrix_four_subdomain_even_witness :
    ∃ p : EvenParams 2,
      p.a = ![1, 2, 3, 4] ∧
      p.κ = ![1, 4, 9, 16] ∧
      p.U_L 1 * p.U_L_inv 1 = 1 ∧
      p.U_R 1 * p.U_R_inv 1 = 1 ∧
      (∀ wPrev : Fin 3 → ℂ,
        p.wHatNext 1 (fun k ↦ (p.θStar k : ℂ)) wPrev = (p.ρHatOpt 1).mulVec wPrev) := by
  let p : EvenParams 2 :=
    { hmL := Nat.one_pos
      hmR := by decide
      a := ![1, 2, 3, 4]
      κ := ![1, 4, 9, 16]
      ha_pos := fun j ↦ by fin_cases j <;> norm_num
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num
      x := ![0, 1, 3, 6, 10]
      hx_step := fun j ↦ by fin_cases j <;> norm_num }
  have hre : 0 < (1 : ℂ).re := by simp
  have hσ : ∀ j, p.σ j 1 ≠ 0 := fun j ↦ p.σ_ne_zero_of_re_pos hre
  have hγ : ∀ j, p.γ j 1 ≠ 0 := fun j ↦ p.γ_ne_zero_of_re_pos hre
  exact ⟨p, rfl, rfl, p.U_L_mul_U_L_inv hσ hγ, p.U_R_mul_U_R_inv hσ hγ,
    p.wHatNext_θStar_eq_mulVec_ρHatOpt one_ne_zero hσ hγ⟩

end Papers.arxiv_2301_12909
