module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Wu, Nianhua Li, "Backlund
   transformation of the Geng-Xue system", arXiv:2301.02495 (v1),
   https://arxiv.org/abs/2301.02495. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02495.LaxAndReciprocal
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!
# Degasperis–Procesi Reduction and Bäcklund Transformation

Formalization of Subsection 5.1 (`v = 1`) of Wu and Li (`arXiv:2301.02495v1`):

- GX-to-DP jet reduction (`IsDPJet`, `gx_reduces_to_dp`), DP Lax pair (`dpLaxU`, `dpLaxV`,
  `dpZeroCurvature_iff`), reciprocal transformation (`IsADPJets`, `adpLaxF`, `adpLaxG`,
  `adpZeroCurvature_iff`, `dp_to_adp_solution`), and scalar Kaup–Kupershmidt reduction
  (`adpLax_kk_reduction`).
- **Proposition 4** (`adpDarbouxT`, `adpDarbouxTildeT`, `prop4_adp_darboux_covariance_first`,
  `prop4_adp_darboux_covariance_second`): covariance of the aDP Lax pair under both Darboux
  transformations (`\eqref{adpdt1}` and `\eqref{adpdt2}`).
- **Corollary 1** (`dpBtX`, `dpBtU`, `IsDPBacklundPDE`, `cor1_dp_backlund`): Bäcklund
  transformation and second-order Riccati PDE system for `ϑ = λ₁ / σ₂`.

## Main declarations & source correspondence

* Eqs. `\eqref{dp}`–`\eqref{dplax}`: `IsDPJet`, `gx_reduces_to_dp`, `dpLaxU`, `dpLaxV`,
  `dpZeroCurvature_iff`.
* Eqs. `\eqref{dpre}`–`\eqref{906}`: `IsADPJets`, `adpLaxF`, `adpLaxG`, `adpZeroCurvature_iff`,
  `dp_to_adp_solution`, `adpLax_kk_reduction`.
* Proposition 4, Eqs. `\eqref{adpdt1}`–`\eqref{adpdt2}`: `adpDarbouxT`, `adpDarbouxTildeT`,
  `prop4_adp_darboux_covariance_first`, `prop4_adp_darboux_covariance_second`.
* Corollary 1, Eqs. `\eqref{dptheta}`–`\eqref{962}`: `dpBtX`, `dpBtU`, `IsDPBacklundPDE`,
  `cor1_dp_backlund`.
-/

public section
open Matrix
namespace Papers.arxiv_2301_02495
/-! ### 1. Subsection 5.1: Degasperis–Procesi (DP) reduction (`v = 1`) -/
noncomputable section DegasperisProcesiReduction

/-- Pointwise algebraic relations of the Degasperis–Procesi (DP) equation (`\eqref{dp}`):
`m = u - u_{xx}` and `m_t + u m_x + 3 u_x m = 0`. -/
def IsDPJet (u ux uxx m mx mt : ℝ) : Prop :=
  m = u - uxx ∧ mt + u * mx + 3 * ux * m = 0

/-- **GX-to-DP reduction (`v = 1`)**: the Geng–Xue jet relations specialize at `v = 1, n = 1`
precisely to the Degasperis–Procesi jet relations. -/
theorem gx_reduces_to_dp {u ux uxx m mx mt : ℝ} :
    IsGXJet u ux uxx 1 0 0 m mx mt 1 0 0 ↔ IsDPJet u ux uxx m mx mt := by
  constructor
  · rintro ⟨hm, _, h1, _⟩
    refine ⟨hm, ?_⟩
    linear_combination h1
  · rintro ⟨hm, hdp⟩
    refine ⟨hm, by norm_num, ?_, by norm_num⟩
    linear_combination hdp

/-- Spatial Lax matrix `U_1(λ)` of the DP equation (`\eqref{dplax}`). -/
def dpLaxU (lam m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := gxLaxU lam m 1

/-- Entrywise evaluation of `dpLaxU`. -/
@[simp]
theorem dpLaxU_apply (lam m : ℝ) (i j : Fin 3) :
    dpLaxU lam m i j =
      match i.1, j.1 with
      | 0, 0 => 0 | 0, 1 => lam * m | 0, 2 => 1
      | 1, 0 => 0 | 1, 1 => 0       | 1, 2 => lam
      | 2, 0 => 1 | 2, 1 => 0       | 2, 2 => 0
      | _, _ => 0 := by
  dsimp only [dpLaxU]; fin_cases i <;> fin_cases j <;> simp [gxLaxU_apply]

/-- Temporal Lax matrix `V_1(λ)` of the DP equation (`\eqref{dplax}`). -/
def dpLaxV (lam u ux m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := gxLaxV lam u ux 1 0 m 1

/-- Entrywise evaluation of `dpLaxV`. -/
@[simp]
theorem dpLaxV_apply (lam u ux m : ℝ) (i j : Fin 3) :
    dpLaxV lam u ux m i j =
      match i.1, j.1 with
      | 0, 0 => -ux     | 0, 1 => ux / lam - lam * u * m | 0, 2 => 0
      | 1, 0 => 1 / lam | 1, 1 => -(1 / lam ^ 2) + ux    | 1, 2 => -(lam * u)
      | 2, 0 => -u      | 2, 1 => u / lam                | 2, 2 => 0
      | _, _ => 0 := by
  dsimp only [dpLaxV]; fin_cases i <;> fin_cases j <;> simp [gxLaxV_apply]

/-- Time derivative `U_{1,t}` of the spatial DP Lax matrix. -/
def dpLaxUt (lam mt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := gxLaxUt lam mt 0

/-- Spatial derivative `V_{1,x}` of the temporal DP Lax matrix. -/
def dpLaxVx (lam u ux uxx m mx : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  gxLaxVx lam u ux uxx 1 0 0 m mx 1 0

/-- **Zero-curvature characterization of the DP equation**: for `λ ≠ 0`,
`U_{1,t} - V_{1,x} + [U_1, V_1] = 0` holds if and only if `IsDPJet` holds (`\eqref{dplax}`). -/
theorem dpZeroCurvature_iff {lam u ux uxx m mx mt : ℝ} (hlam : lam ≠ 0) :
    dpLaxUt lam mt - dpLaxVx lam u ux uxx m mx +
        (dpLaxU lam m * dpLaxV lam u ux m - dpLaxV lam u ux m * dpLaxU lam m) = 0 ↔
      IsDPJet u ux uxx m mx mt := by
  constructor
  · intro hzc
    have h00 : (dpLaxUt lam mt - dpLaxVx lam u ux uxx m mx +
          (dpLaxU lam m * dpLaxV lam u ux m - dpLaxV lam u ux m * dpLaxU lam m)) 0 0 = 0 := by
      rw [hzc]; rfl
    have h01 : (dpLaxUt lam mt - dpLaxVx lam u ux uxx m mx +
          (dpLaxU lam m * dpLaxV lam u ux m - dpLaxV lam u ux m * dpLaxU lam m)) 0 1 = 0 := by
      rw [hzc]; rfl
    have hUt00 : dpLaxUt lam mt 0 0 = 0 := rfl
    have hUt01 : dpLaxUt lam mt 0 1 = lam * mt := rfl
    have hVx00 : dpLaxVx lam u ux uxx m mx 0 0 = -(uxx * 1 + ux * 0) := rfl
    have hVx01 : dpLaxVx lam u ux uxx m mx 0 1 =
        uxx / lam - lam * (ux * 1 * m + u * 0 * m + u * 1 * mx) := rfl
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
      hUt00, hUt01, hVx00, hVx01, dpLaxU_apply, dpLaxV_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two] at h00 h01
    have hm : m = u - uxx := by
      field_simp [hlam] at h00
      have h00' : lam * (m - (u - uxx)) = 0 := by linear_combination h00
      exact sub_eq_zero.mp ((mul_eq_zero.mp h00').resolve_left hlam)
    refine ⟨hm, ?_⟩
    rw [hm] at h01
    field_simp [hlam] at h01
    have hmul : lam ^ 2 * (mt + u * mx + 3 * ux * (u - uxx)) = 0 := by
      linear_combination h01
    have h_dp : mt + u * mx + 3 * ux * (u - uxx) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hlam)
    rwa [← hm] at h_dp
  · intro hdp
    exact gxZeroCurvature_iff.mpr (gx_reduces_to_dp.mpr hdp) lam hlam

/-- Pointwise algebraic relations of the associated Degasperis–Procesi (aDP) equation
(`\eqref{aDP}`): `q_τ = -u_y q^2` and `u - q^3 - q (u_y q)_y = 0`. -/
def IsADPJets (q qy qτ u uy uyy : ℝ) : Prop :=
  qτ = -(uy * q ^ 2) ∧ u - q ^ 3 - q * (uyy * q + uy * qy) = 0

/-- Spatial Lax matrix `F_1(λ)` of the aDP equation (`\eqref{adplax}`). -/
def adpLaxF (lam q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 0     | 0, 1 => lam * q ^ 2 | 0, 2 => 1 / q
    | 1, 0 => 0     | 1, 1 => 0           | 1, 2 => lam / q
    | 2, 0 => 1 / q | 2, 1 => 0           | 2, 2 => 0
    | _, _ => 0

/-- Entrywise evaluation of `adpLaxF`. -/
@[simp]
theorem adpLaxF_apply (lam q : ℝ) (i j : Fin 3) :
    adpLaxF lam q i j =
      match i.1, j.1 with
      | 0, 0 => 0     | 0, 1 => lam * q ^ 2 | 0, 2 => 1 / q
      | 1, 0 => 0     | 1, 1 => 0           | 1, 2 => lam / q
      | 2, 0 => 1 / q | 2, 1 => 0           | 2, 2 => 0
      | _, _ => 0 := by simp [adpLaxF]

/-- Reduction of `agxLaxF` to `adpLaxF` at `p = q^2` (`q ≠ 0`). -/
theorem adpLaxF_eq_agxLaxF {lam q : ℝ} (hq : q ≠ 0) :
    adpLaxF lam q = agxLaxF lam (q ^ 2) q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [adpLaxF_apply, agxLaxF_apply]; field_simp [hq]

/-- Temporal Lax matrix `G_1(λ)` of the aDP equation (`\eqref{adplax}`). -/
def adpLaxG (lam u uy q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -(uy * q) | 0, 1 => uy * q / lam           | 0, 2 => u
    | 1, 0 => 1 / lam   | 1, 1 => uy * q - 1 / lam ^ 2   | 1, 2 => 0
    | 2, 0 => 0         | 2, 1 => u / lam                | 2, 2 => 0
    | _, _ => 0

/-- Entrywise evaluation of `adpLaxG`. -/
@[simp]
theorem adpLaxG_apply (lam u uy q : ℝ) (i j : Fin 3) :
    adpLaxG lam u uy q i j =
      match i.1, j.1 with
      | 0, 0 => -(uy * q) | 0, 1 => uy * q / lam           | 0, 2 => u
      | 1, 0 => 1 / lam   | 1, 1 => uy * q - 1 / lam ^ 2   | 1, 2 => 0
      | 2, 0 => 0         | 2, 1 => u / lam                | 2, 2 => 0
      | _, _ => 0 := by simp [adpLaxG]

/-- Reduction of `agxLaxG` to `adpLaxG` at `v = 1, v_y = 0`. -/
theorem adpLaxG_eq_agxLaxG (lam u uy q : ℝ) :
    adpLaxG lam u uy q = agxLaxG lam u uy 1 0 q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [adpLaxG_apply, agxLaxG_apply] <;> ring

/-- Derivative `F_{1,τ}` of the spatial aDP Lax matrix. -/
def adpLaxFτ (lam q qτ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 2 * lam * q * qτ | 0, 2 => -(qτ / q ^ 2)
    | 1, 2 => -(lam * qτ / q ^ 2) | 2, 0 => -(qτ / q ^ 2)
    | _, _ => 0

/-- Derivative `G_{1,y}` of the temporal aDP Lax matrix. -/
def adpLaxGy (lam uy uyy q qy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -(uyy * q + uy * qy) | 0, 1 => (uyy * q + uy * qy) / lam | 0, 2 => uy
    | 1, 1 => uyy * q + uy * qy    | 2, 1 => uy / lam
    | _, _ => 0

/-- **Zero-curvature characterization of the aDP equation**: for `λ ≠ 0` and `q ≠ 0`,
`F_{1,τ} - G_{1,y} + [F_1, G_1] = 0` holds if and only if `IsADPJets` holds (`\eqref{aDP}`). -/
theorem adpZeroCurvature_iff {lam q qy qτ u uy uyy : ℝ}
    (hlam : lam ≠ 0) (hq : q ≠ 0) :
    adpLaxFτ lam q qτ - adpLaxGy lam uy uyy q qy +
        (adpLaxF lam q * adpLaxG lam u uy q - adpLaxG lam u uy q * adpLaxF lam q) = 0 ↔
      IsADPJets q qy qτ u uy uyy := by
  constructor
  · intro hzc
    have h02 : (adpLaxFτ lam q qτ - adpLaxGy lam uy uyy q qy +
          (adpLaxF lam q * adpLaxG lam u uy q -
            adpLaxG lam u uy q * adpLaxF lam q)) 0 2 = 0 := by rw [hzc]; rfl
    have h00 : (adpLaxFτ lam q qτ - adpLaxGy lam uy uyy q qy +
          (adpLaxF lam q * adpLaxG lam u uy q -
            adpLaxG lam u uy q * adpLaxF lam q)) 0 0 = 0 := by rw [hzc]; rfl
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
      adpLaxFτ, adpLaxGy, adpLaxF_apply, adpLaxG_apply, of_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two] at h02 h00
    field_simp [hq] at h02 h00
    refine ⟨?_, ?_⟩
    · linear_combination -h02
    · have h00' : lam * (u - q ^ 3 - q * (uyy * q + uy * qy)) = 0 := by
        linear_combination -h00
      exact (mul_eq_zero.mp h00').resolve_left hlam
  · rintro ⟨hqτ, hu⟩
    have hu' : uyy * q + uy * qy = (u - q ^ 3) / q := by
      field_simp [hq] at hu ⊢; linear_combination -hu
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
        adpLaxFτ, adpLaxGy, adpLaxF_apply, adpLaxG_apply, of_apply, Matrix.zero_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two, hqτ, hu'] <;>
      field_simp [hlam, hq] <;>
      ring

/-- **Forward bridge from DP to aDP**: under the reciprocal transformation `\eqref{dpre}` with
`m = q^3` (`q ≠ 0`), every DP solution yields an aDP solution. -/
theorem dp_to_adp_solution {q qx qt qy qτ u ux uxx uy uyy m mx mt : ℝ}
    (hq : q ≠ 0)
    (hdp : IsDPJet u ux uxx m mx mt)
    (hm : m = q ^ 3)
    (hux : ux = q * uy) (huxx : uxx = q * (qy * uy + q * uyy))
    (hqx : qx = q * qy)
    (hmt : mt = 3 * q ^ 2 * qτ - u * mx)
    (hqt_cons : qt + (ux * q + u * qx) = 0)
    (hqτ : qτ = qt + u * qx) :
    IsADPJets q qy qτ u uy uyy := by
  have hgx : IsGXJet u ux uxx 1 0 0 m mx mt 1 0 0 := gx_reduces_to_dp.mpr hdp
  have hm' : m = q ^ 2 * q := by rw [hm]; ring
  have hn' : (1 : ℝ) = (q ^ 2)⁻¹ * q ^ 2 := by
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    field_simp [hq2]
  have hmt' : mt = (2 * q * qτ) * q + q ^ 2 * qτ - u * 1 * mx := by linear_combination hmt
  have hqt' : qt + (ux * 1 * q + u * 0 * q + u * 1 * qx) = 0 := by linear_combination hqt_cons
  have hqτ' : qτ = qt + u * 1 * qx := by linear_combination hqτ
  have hagx := gx_to_agx_solution (p := q ^ 2) (pτ := 2 * q * qτ)
    (v := 1) (vx := 0) (vxx := 0) (vy := 0) (vyy := 0) (n := 1) (nx := 0) (nt := 0)
    hq hgx hm' hn' hux huxx (by ring) (by ring) hqx hmt' hqt' hqτ'
  obtain ⟨_, hqτ_agx, hu_agx, _⟩ := hagx
  refine ⟨?_, ?_⟩
  · linear_combination hqτ_agx
  · linear_combination -hu_agx

/-- Kaup–Kupershmidt potential `U_1 = -2 q_{yy}/q + (q_y^2 - 1)/q^2` (`\eqref{906}`). -/
def kkPotential (q qy qyy : ℝ) : ℝ :=
  -2 * (qyy / q) + (qy ^ 2 - 1) / q ^ 2

/-- Derivative `U_{1,y}` of the Kaup–Kupershmidt potential. -/
def kkPotentialY (q qy qyy qyyy : ℝ) : ℝ :=
  -2 * ((qyyy * q - qy * qyy) / q ^ 2) +
    (2 * qy * qyy * q ^ 2 - 2 * q * qy * (qy ^ 2 - 1)) / q ^ 4

/-- Third-order scalar Kaup–Kupershmidt spectral operator
`(∂_y^3 + U_1 ∂_y + (1/2) U_{1,y}) χ` (`\eqref{906}`). -/
def kkScalarOp (U1 U1y χ χy χyyy : ℝ) : ℝ :=
  χyyy + U1 * χy + (1 / 2) * U1y * χ

/-- **Scalar Kaup–Kupershmidt spectral problem (`\eqref{906}`)**: eliminating `ψ₁, ψ₃` from
`ψ_y = F_1(λ) ψ` and setting `χ = q ψ₂` converts the linear system into
`(∂_y^3 + U_1 ∂_y + (1/2) U_{1,y}) χ = λ^2 χ`. -/
theorem adpLax_kk_reduction
    {lam q qy qyy qyyy ψ1 ψ1y ψ2 ψ2y ψ2yy ψ2yyy ψ3 ψ3y ψ3yy : ℝ}
    (hq : q ≠ 0)
    (h1 : ψ1y = lam * q ^ 2 * ψ2 + (1 / q) * ψ3)
    (h2 : ψ2y = (lam / q) * ψ3)
    (h3 : ψ3y = (1 / q) * ψ1)
    (h2y : ψ2yy = -((lam * qy) / q ^ 2) * ψ3 + (lam / q) * ψ3y)
    (h2yy : ψ2yyy = -((lam * (qyy * q - 2 * qy ^ 2)) / q ^ 3) * ψ3 -
      2 * ((lam * qy) / q ^ 2) * ψ3y + (lam / q) * ψ3yy)
    (h3y : ψ3yy = -(qy / q ^ 2) * ψ1 + (1 / q) * ψ1y) :
    let χ := q * ψ2
    let χy := q * ψ2y + qy * ψ2
    let χyyy := q * ψ2yyy + 3 * qy * ψ2yy + 3 * qyy * ψ2y + qyyy * ψ2
    kkScalarOp (kkPotential q qy qyy) (kkPotentialY q qy qyy qyyy) χ χy χyyy =
      lam ^ 2 * χ := by
  have hqψ2y : q * ψ2y = lam * ψ3 := by
    field_simp [hq] at h2 ⊢; linear_combination h2
  have hqψ2yy : q * ψ2yy + qy * ψ2y = lam * ψ3y := by
    rw [h2y, h2]; field_simp [hq]; ring
  have hqψ3y : q * ψ3y = ψ1 := by
    field_simp [hq] at h3 ⊢; linear_combination h3
  have hqψ3yy : q * ψ3yy + qy * ψ3y = ψ1y := by
    rw [← hqψ3y] at h3y; field_simp [hq] at h3y ⊢; linear_combination h3y
  have hqψ2yyy : q * ψ2yyy + 2 * qy * ψ2yy + qyy * ψ2y = lam * ψ3yy := by
    have h2yy' : q ^ 3 * ψ2yyy =
        -(lam * (qyy * q - 2 * qy ^ 2) * ψ3) -
          2 * lam * qy * q * ψ3y + lam * q ^ 2 * ψ3yy := by
      field_simp [hq] at h2yy ⊢; linear_combination h2yy
    have hq2_eq : q ^ 2 * (q * ψ2yyy + 2 * qy * ψ2yy + qyy * ψ2y - lam * ψ3yy) = 0 := by
      calc
        q ^ 2 * (q * ψ2yyy + 2 * qy * ψ2yy + qyy * ψ2y - lam * ψ3yy)
            = q ^ 3 * ψ2yyy + 2 * qy * q * (q * ψ2yy + qy * ψ2y) +
                (qyy * q - 2 * qy ^ 2) * (q * ψ2y) - lam * q ^ 2 * ψ3yy := by ring
        _ = q ^ 3 * ψ2yyy + 2 * qy * q * (lam * ψ3y) +
              (qyy * q - 2 * qy ^ 2) * (lam * ψ3) - lam * q ^ 2 * ψ3yy := by
            rw [hqψ2yy, hqψ2y]
        _ = 0 := by linear_combination h2yy'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hq2_eq).resolve_left (pow_ne_zero 2 hq))
  have hmain : q * (q * (q * ψ2yyy + 3 * qy * ψ2yy) + (q * qyy + qy ^ 2 - 1) * ψ2y) =
      q ^ 3 * lam ^ 2 * ψ2 := by
    calc
      q * (q * (q * ψ2yyy + 3 * qy * ψ2yy) + (q * qyy + qy ^ 2 - 1) * ψ2y)
          = q * (q * (q * ψ2yyy + 2 * qy * ψ2yy + qyy * ψ2y) +
              qy * (q * ψ2yy + qy * ψ2y) - ψ2y) := by ring
      _ = q * (q * (lam * ψ3yy) + qy * (lam * ψ3y) - ψ2y) := by rw [hqψ2yyy, hqψ2yy]
      _ = lam * q * (q * ψ3yy + qy * ψ3y) - q * ψ2y := by ring
      _ = lam * q * ψ1y - lam * ψ3 := by rw [hqψ3yy, hqψ2y]
      _ = lam * q * (lam * q ^ 2 * ψ2 + (1 / q) * ψ3) - lam * ψ3 := by rw [h1]
      _ = q ^ 3 * lam ^ 2 * ψ2 := by field_simp [hq]; ring
  have hdiv : q * (q * ψ2yyy + 3 * qy * ψ2yy) + (q * qyy + qy ^ 2 - 1) * ψ2y =
      q ^ 2 * lam ^ 2 * ψ2 := by
    have hq_eq : q * (q * (q * ψ2yyy + 3 * qy * ψ2yy) + (q * qyy + qy ^ 2 - 1) * ψ2y -
        q ^ 2 * lam ^ 2 * ψ2) = 0 := by linear_combination hmain
    exact sub_eq_zero.mp ((mul_eq_zero.mp hq_eq).resolve_left hq)
  dsimp only [kkScalarOp, kkPotential, kkPotentialY]
  field_simp [hq]
  calc
    q ^ 2 * (q * ψ2yyy + 3 * qy * ψ2yy + 3 * qyy * ψ2y + qyyy * ψ2) +
        (-(q * qyy * 2) + (qy ^ 2 - 1)) * (q * ψ2y + qy * ψ2) +
        ψ2 * (-(q * (q * qyyy - qy * qyy)) + qy * (q * qyy - (qy ^ 2 - 1)))
      = q * (q * (q * ψ2yyy + 3 * qy * ψ2yy) + (q * qyy + qy ^ 2 - 1) * ψ2y) := by ring
    _ = q * (q ^ 2 * lam ^ 2 * ψ2) := by rw [hdiv]
    _ = q ^ 3 * ψ2 * lam ^ 2 := by ring

/-! ### 2. Proposition 4 and Corollary 1: Darboux and Bäcklund transformations for DP -/

/-- Darboux gauge matrix `T(λ)` of Proposition 4 (`\eqref{adpdt1}`). -/
def adpDarbouxT (lam lam1 σ1 σ2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Δ := lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2
  let D := (lam ^ 2 + lam1 ^ 2) * (lam1 ^ 2 - σ2 ^ 2)
  let α := lam1 * σ1 - σ2
  let M1 : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => α * (lam1 ^ 2 - σ2 ^ 2) / Δ | 0, 1 => σ2
    | 1, 1 => lam * σ2 | 2, 2 => lam1 | _, _ => 0
  let M2 : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => lam ^ 2  | 0, 1 => lam  | 0, 2 => -(lam ^ 2)
    | 1, 0 => lam1 ^ 2 | 1, 1 => -lam | 1, 2 => -(lam1 ^ 2)
    | 2, 0 => lam1 ^ 2 | 2, 1 => -lam | 2, 2 => -(lam1 ^ 2)
    | _, _ => 0
  let T1 : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 2 * σ2 / D | 1, 1 => 2 * α / D | 2, 2 => 2 * lam1 / D | _, _ => 0
  1 + M1 * M2 * T1

/-- Derivative of `adpDarbouxT` along `(σ1d, σ2d)`. -/
def adpDarbouxTd (lam lam1 σ1 σ1d σ2 σ2d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Δ := lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2
  let Δd := -2 * lam1 * (σ1d * σ2 + σ1 * σ2d) + 2 * σ2 * σ2d
  let D := (lam ^ 2 + lam1 ^ 2) * (lam1 ^ 2 - σ2 ^ 2)
  let Dd := (lam ^ 2 + lam1 ^ 2) * (-2 * σ2 * σ2d)
  let α := lam1 * σ1 - σ2
  let αd := lam1 * σ1d - σ2d
  let c00 := α * (lam1 ^ 2 - σ2 ^ 2) / Δ
  let c00d :=
    ((αd * (lam1 ^ 2 - σ2 ^ 2) + α * (-2 * σ2 * σ2d)) * Δ -
      α * (lam1 ^ 2 - σ2 ^ 2) * Δd) / Δ ^ 2
  let M1 : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => c00 | 0, 1 => σ2 | 1, 1 => lam * σ2 | 2, 2 => lam1 | _, _ => 0
  let M1d : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => c00d | 0, 1 => σ2d | 1, 1 => lam * σ2d | _, _ => 0
  let M2 : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => lam ^ 2  | 0, 1 => lam  | 0, 2 => -(lam ^ 2)
    | 1, 0 => lam1 ^ 2 | 1, 1 => -lam | 1, 2 => -(lam1 ^ 2)
    | 2, 0 => lam1 ^ 2 | 2, 1 => -lam | 2, 2 => -(lam1 ^ 2)
    | _, _ => 0
  let T1 : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 2 * σ2 / D | 1, 1 => 2 * α / D | 2, 2 => 2 * lam1 / D | _, _ => 0
  let T1d : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => (2 * σ2d * D - 2 * σ2 * Dd) / D ^ 2
    | 1, 1 => (2 * αd * D - 2 * α * Dd) / D ^ 2
    | 2, 2 => -(2 * lam1 * Dd) / D ^ 2
    | _, _ => 0
  M1d * M2 * T1 + M1 * M2 * T1d

/-- First Darboux-transformed potential `q_{[1]}` in Proposition 4 (`\eqref{adpdt1}`). -/
def adpDtQ1 (q lam1 σ1 σ2 : ℝ) : ℝ :=
  q * (lam1 ^ 2 - σ2 ^ 2) / (lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2)

/-- First Darboux-transformed potential `u_{[1]}` in Proposition 4 (`\eqref{adpdt1}`, with
`h = q`). -/
def adpDtU1 (u uy q lam1 σ1 σ2 : ℝ) : ℝ :=
  u + 2 * (lam1 ^ 2 * uy * q * σ2 - lam1 ^ 3 * u + lam1 * σ1 - σ2) /
    (lam1 * (lam1 ^ 2 - σ2 ^ 2))

/-- Spatial `y`-derivative `u_{[1],y}` of `adpDtU1`. -/
def adpDtU1y (u uy uyy q qy lam1 σ1 σ1y σ2 σ2y : ℝ) : ℝ :=
  uy + 2 * ((lam1 ^ 2 * (uyy * q + uy * qy) * σ2 + lam1 ^ 2 * uy * q * σ2y -
      lam1 ^ 3 * uy + lam1 * σ1y - σ2y) * (lam1 ^ 2 - σ2 ^ 2) +
    2 * σ2 * σ2y * (lam1 ^ 2 * uy * q * σ2 - lam1 ^ 3 * u + lam1 * σ1 - σ2)) /
      (lam1 * (lam1 ^ 2 - σ2 ^ 2) ^ 2)

/-- Second Darboux gauge matrix `\tilde{T}(λ) = diag[-1, -1, 1] T(λ)` (`\eqref{adpdt2}`). -/
def adpDarbouxTildeT (lam lam1 σ1 σ2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![(-1 : ℝ), -1, 1] * adpDarbouxT lam lam1 σ1 σ2

/-- Derivative of `adpDarbouxTildeT` along `(σ1d, σ2d)`. -/
def adpDarbouxTildeTd (lam lam1 σ1 σ1d σ2 σ2d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![(-1 : ℝ), -1, 1] * adpDarbouxTd lam lam1 σ1 σ1d σ2 σ2d

/-- Second Darboux-transformed potential `q_{[1]}` in Proposition 4 (`\eqref{adpdt2}`). -/
def adpDtQ2 (q lam1 σ1 σ2 : ℝ) : ℝ :=
  -adpDtQ1 q lam1 σ1 σ2

/-- Second Darboux-transformed potential `u_{[1]}` in Proposition 4 (`\eqref{adpdt2}`). -/
def adpDtU2 (u uy q lam1 σ1 σ2 : ℝ) : ℝ :=
  -adpDtU1 u uy q lam1 σ1 σ2

/-- Riccati system satisfied by `σ₁ = g₁ / g₃`, `σ₂ = g₂ / g₃` when `(g₁, g₂, g₃)^T` solves
the aDP Lax pair at `λ = λ₁`. -/
def IsADPDarbouxRiccati (lam1 q u uy σ1 σ1y σ1τ σ2 σ2y σ2τ : ℝ) : Prop :=
  σ1y = lam1 * q ^ 2 * σ2 + (1 - σ1 ^ 2) / q ∧
    σ2y = (lam1 - σ1 * σ2) / q ∧
    σ1τ = -(uy * q * σ1) + (uy * q / lam1) * σ2 + u - (u / lam1) * σ1 * σ2 ∧
    σ2τ = σ1 / lam1 + (uy * q - 1 / lam1 ^ 2) * σ2 - (u / lam1) * σ2 ^ 2

/-- Derivation of `IsADPDarbouxRiccati` from a special solution `(g₁, g₂, g₃)^T` of the aDP Lax
pair at `λ = λ₁` (`q ≠ 0`, `g₃ ≠ 0`). -/
theorem adp_lax_solution_to_riccati
    {lam1 q u uy g1 g1y g1τ g2 g2y g2τ g3 g3y g3τ : ℝ}
    (hq : q ≠ 0) (hg3 : g3 ≠ 0)
    (hgy : (fun i ↦ match i.1 with | 0 => g1y | 1 => g2y | _ => g3y) =
      adpLaxF lam1 q *ᵥ (fun i ↦ match i.1 with | 0 => g1 | 1 => g2 | _ => g3))
    (hgτ : (fun i ↦ match i.1 with | 0 => g1τ | 1 => g2τ | _ => g3τ) =
      adpLaxG lam1 u uy q *ᵥ (fun i ↦ match i.1 with | 0 => g1 | 1 => g2 | _ => g3)) :
    let σ1 := g1 / g3
    let σ2 := g2 / g3
    let σ1y := (g1y * g3 - g1 * g3y) / g3 ^ 2
    let σ2y := (g2y * g3 - g2 * g3y) / g3 ^ 2
    let σ1τ := (g1τ * g3 - g1 * g3τ) / g3 ^ 2
    let σ2τ := (g2τ * g3 - g2 * g3τ) / g3 ^ 2
    IsADPDarbouxRiccati lam1 q u uy σ1 σ1y σ1τ σ2 σ2y σ2τ := by
  have hy0 := congrFun hgy 0
  have hy1 := congrFun hgy 1
  have hy2 := congrFun hgy 2
  have hτ0 := congrFun hgτ 0
  have hτ1 := congrFun hgτ 1
  have hτ2 := congrFun hgτ 2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, adpLaxF_apply, adpLaxG_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two] at hy0 hy1 hy2 hτ0 hτ1 hτ2
  dsimp only [IsADPDarbouxRiccati]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [hy0, hy1, hy2, hτ0, hτ1, hτ2] <;>
    field_simp [hq, hg3] <;>
    ring

private theorem prop4_first_spatial_row0
    {lam lam1 q σ1 σ1y σ2 σ2y : ℝ}
    (hq : q ≠ 0) (hsum : lam ^ 2 + lam1 ^ 2 ≠ 0)
    (hsig : lam1 ^ 2 - σ2 ^ 2 ≠ 0) (hdelta : lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2 ≠ 0)
    (hσ1y : σ1y = lam1 * q ^ 2 * σ2 + (1 - σ1 ^ 2) / q)
    (hσ2y : σ2y = (lam1 - σ1 * σ2) / q) (j : Fin 3) :
    (adpDarbouxTd lam lam1 σ1 σ1y σ2 σ2y + adpDarbouxT lam lam1 σ1 σ2 * adpLaxF lam q) 0 j =
      (adpLaxF lam (adpDtQ1 q lam1 σ1 σ2) * adpDarbouxT lam lam1 σ1 σ2) 0 j := by
  dsimp only [adpDarbouxTd, adpDarbouxT, adpDtQ1]
  fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, of_apply,
    Fin.sum_univ_three, adpLaxF_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_ne_one, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte] <;>
    (rw [hσ1y, hσ2y]
     set D0 := lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2; have hD0 : D0 ≠ 0 := hdelta
     field_simp [hq, hsum, hsig, hD0]; dsimp only [D0]; ring)

private theorem prop4_first_spatial_row1
    {lam lam1 q σ1 σ1y σ2 σ2y : ℝ}
    (hq : q ≠ 0) (hsum : lam ^ 2 + lam1 ^ 2 ≠ 0) (hsig : lam1 ^ 2 - σ2 ^ 2 ≠ 0)
    (hσ1y : σ1y = lam1 * q ^ 2 * σ2 + (1 - σ1 ^ 2) / q)
    (hσ2y : σ2y = (lam1 - σ1 * σ2) / q) (j : Fin 3) :
    (adpDarbouxTd lam lam1 σ1 σ1y σ2 σ2y + adpDarbouxT lam lam1 σ1 σ2 * adpLaxF lam q) 1 j =
      (adpLaxF lam (adpDtQ1 q lam1 σ1 σ2) * adpDarbouxT lam lam1 σ1 σ2) 1 j := by
  dsimp only [adpDarbouxTd, adpDarbouxT, adpDtQ1]
  fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, of_apply,
    Fin.sum_univ_three, adpLaxF_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_ne_one, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte] <;>
    ((try rw [hσ1y]); rw [hσ2y]; field_simp [hq, hsum, hsig]; ring)

private theorem prop4_first_spatial_row2
    {lam lam1 q σ1 σ1y σ2 σ2y : ℝ}
    (hq : q ≠ 0) (hsum : lam ^ 2 + lam1 ^ 2 ≠ 0)
    (hsig : lam1 ^ 2 - σ2 ^ 2 ≠ 0) (hdelta : lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2 ≠ 0)
    (hσ1y : σ1y = lam1 * q ^ 2 * σ2 + (1 - σ1 ^ 2) / q)
    (hσ2y : σ2y = (lam1 - σ1 * σ2) / q) (j : Fin 3) :
    (adpDarbouxTd lam lam1 σ1 σ1y σ2 σ2y + adpDarbouxT lam lam1 σ1 σ2 * adpLaxF lam q) 2 j =
      (adpLaxF lam (adpDtQ1 q lam1 σ1 σ2) * adpDarbouxT lam lam1 σ1 σ2) 2 j := by
  dsimp only [adpDarbouxTd, adpDarbouxT, adpDtQ1]
  fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, of_apply,
    Fin.sum_univ_three, adpLaxF_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_ne_one, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte] <;>
    ((try rw [hσ1y]); rw [hσ2y]
     set D0 := lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2; have hD0 : D0 ≠ 0 := hdelta
     field_simp [hq, hsum, hsig, hD0]; dsimp only [D0]; ring)

private theorem prop4_first_temporal_row0
    {lam lam1 q qy u uy uyy σ1 σ1y σ1τ σ2 σ2y σ2τ : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hq : q ≠ 0) (hsum : lam ^ 2 + lam1 ^ 2 ≠ 0)
    (hsig : lam1 ^ 2 - σ2 ^ 2 ≠ 0) (hdelta : lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2 ≠ 0)
    (hσ1y : σ1y = lam1 * q ^ 2 * σ2 + (1 - σ1 ^ 2) / q) (hσ2y : σ2y = (lam1 - σ1 * σ2) / q)
    (hσ1τ : σ1τ = -(uy * q * σ1) + (uy * q / lam1) * σ2 + u - (u / lam1) * σ1 * σ2)
    (hσ2τ : σ2τ = σ1 / lam1 + (uy * q - 1 / lam1 ^ 2) * σ2 - (u / lam1) * σ2 ^ 2)
    (hu' : uyy * q + uy * qy = (u - q ^ 3) / q) (j : Fin 3) :
    (adpDarbouxTd lam lam1 σ1 σ1τ σ2 σ2τ + adpDarbouxT lam lam1 σ1 σ2 * adpLaxG lam u uy q) 0 j =
      (adpLaxG lam (adpDtU1 u uy q lam1 σ1 σ2) (adpDtU1y u uy uyy q qy lam1 σ1 σ1y σ2 σ2y)
        (adpDtQ1 q lam1 σ1 σ2) * adpDarbouxT lam lam1 σ1 σ2) 0 j := by
  have huyy : uyy = (u - q ^ 3 - q * uy * qy) / q ^ 2 := by
    field_simp [hq] at hu' ⊢; linear_combination hu'
  dsimp only [adpDarbouxTd, adpDarbouxT, adpDtQ1, adpDtU1, adpDtU1y]
  fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, of_apply,
    Fin.sum_univ_three, adpLaxG_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_ne_one, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte] <;>
    (rw [huyy, hσ1y, hσ2y, hσ1τ, hσ2τ]
     set D0 := lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2; have hD0 : D0 ≠ 0 := hdelta
     field_simp [hlam, hlam1, hq, hsum, hsig, hD0]; dsimp only [D0]; ring)

private theorem prop4_first_temporal_row1
    {lam lam1 q qy u uy uyy σ1 σ1y σ1τ σ2 σ2y σ2τ : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hq : q ≠ 0) (hsum : lam ^ 2 + lam1 ^ 2 ≠ 0)
    (hsig : lam1 ^ 2 - σ2 ^ 2 ≠ 0) (hdelta : lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2 ≠ 0)
    (hσ1y : σ1y = lam1 * q ^ 2 * σ2 + (1 - σ1 ^ 2) / q) (hσ2y : σ2y = (lam1 - σ1 * σ2) / q)
    (hσ1τ : σ1τ = -(uy * q * σ1) + (uy * q / lam1) * σ2 + u - (u / lam1) * σ1 * σ2)
    (hσ2τ : σ2τ = σ1 / lam1 + (uy * q - 1 / lam1 ^ 2) * σ2 - (u / lam1) * σ2 ^ 2)
    (hu' : uyy * q + uy * qy = (u - q ^ 3) / q) (j : Fin 3) :
    (adpDarbouxTd lam lam1 σ1 σ1τ σ2 σ2τ + adpDarbouxT lam lam1 σ1 σ2 * adpLaxG lam u uy q) 1 j =
      (adpLaxG lam (adpDtU1 u uy q lam1 σ1 σ2) (adpDtU1y u uy uyy q qy lam1 σ1 σ1y σ2 σ2y)
        (adpDtQ1 q lam1 σ1 σ2) * adpDarbouxT lam lam1 σ1 σ2) 1 j := by
  have huyy : uyy = (u - q ^ 3 - q * uy * qy) / q ^ 2 := by
    field_simp [hq] at hu' ⊢; linear_combination hu'
  dsimp only [adpDarbouxTd, adpDarbouxT, adpDtQ1, adpDtU1, adpDtU1y]
  fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, of_apply,
    Fin.sum_univ_three, adpLaxG_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_ne_one, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte] <;>
    (rw [huyy, hσ1y, hσ2y]; (try rw [hσ1τ]); rw [hσ2τ]
     set D0 := lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2; have hD0 : D0 ≠ 0 := hdelta
     field_simp [hlam, hlam1, hq, hsum, hsig, hD0]; dsimp only [D0]; ring)

private theorem prop4_first_temporal_row2
    {lam lam1 q qy u uy uyy σ1 σ1y σ1τ σ2 σ2y σ2τ : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hsum : lam ^ 2 + lam1 ^ 2 ≠ 0)
    (hsig : lam1 ^ 2 - σ2 ^ 2 ≠ 0)
    (hσ1τ : σ1τ = -(uy * q * σ1) + (uy * q / lam1) * σ2 + u - (u / lam1) * σ1 * σ2)
    (hσ2τ : σ2τ = σ1 / lam1 + (uy * q - 1 / lam1 ^ 2) * σ2 - (u / lam1) * σ2 ^ 2)
    (j : Fin 3) :
    (adpDarbouxTd lam lam1 σ1 σ1τ σ2 σ2τ + adpDarbouxT lam lam1 σ1 σ2 * adpLaxG lam u uy q) 2 j =
      (adpLaxG lam (adpDtU1 u uy q lam1 σ1 σ2) (adpDtU1y u uy uyy q qy lam1 σ1 σ1y σ2 σ2y)
        (adpDtQ1 q lam1 σ1 σ2) * adpDarbouxT lam lam1 σ1 σ2) 2 j := by
  dsimp only [adpDarbouxTd, adpDarbouxT, adpDtQ1, adpDtU1, adpDtU1y]
  fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, of_apply,
    Fin.sum_univ_three, adpLaxG_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_ne_one, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte] <;>
    ((try rw [hσ1τ]); rw [hσ2τ]; field_simp [hlam, hlam1, hsum, hsig]; ring)

/-- **Proposition 4 (First Darboux transformation for the aDP Lax pair, `\eqref{adpdt1}`)**:
under the spectral Riccati equations at `λ = λ₁` and the static aDP equation
`u - q^3 - q (u_y q)_y = 0`, `T_y + T F_1(λ) = F_{1,[1]}(λ) T` and
`T_τ + T G_1(λ) = G_{1,[1]}(λ) T` hold identically. -/
theorem prop4_adp_darboux_covariance_first
    {lam lam1 q qy u uy uyy σ1 σ1y σ1τ σ2 σ2y σ2τ : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hq : q ≠ 0) (hsum : lam ^ 2 + lam1 ^ 2 ≠ 0)
    (hsig : lam1 ^ 2 - σ2 ^ 2 ≠ 0) (hdelta : lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2 ≠ 0)
    (hric : IsADPDarbouxRiccati lam1 q u uy σ1 σ1y σ1τ σ2 σ2y σ2τ)
    (hu : u - q ^ 3 - q * (uyy * q + uy * qy) = 0) :
    let q1 := adpDtQ1 q lam1 σ1 σ2
    let u1 := adpDtU1 u uy q lam1 σ1 σ2
    let u1y := adpDtU1y u uy uyy q qy lam1 σ1 σ1y σ2 σ2y
    adpDarbouxTd lam lam1 σ1 σ1y σ2 σ2y + adpDarbouxT lam lam1 σ1 σ2 * adpLaxF lam q =
      adpLaxF lam q1 * adpDarbouxT lam lam1 σ1 σ2 ∧
    adpDarbouxTd lam lam1 σ1 σ1τ σ2 σ2τ + adpDarbouxT lam lam1 σ1 σ2 * adpLaxG lam u uy q =
      adpLaxG lam u1 u1y q1 * adpDarbouxT lam lam1 σ1 σ2 := by
  obtain ⟨hσ1y, hσ2y, hσ1τ, hσ2τ⟩ := hric
  have hu' : uyy * q + uy * qy = (u - q ^ 3) / q := by
    field_simp [hq] at hu ⊢; linear_combination -hu
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i
    · exact prop4_first_spatial_row0 hq hsum hsig hdelta hσ1y hσ2y j
    · exact prop4_first_spatial_row1 hq hsum hsig hσ1y hσ2y j
    · exact prop4_first_spatial_row2 hq hsum hsig hdelta hσ1y hσ2y j
  · ext i j; fin_cases i
    · exact prop4_first_temporal_row0 hlam hlam1 hq hsum hsig hdelta hσ1y hσ2y hσ1τ hσ2τ hu' j
    · exact prop4_first_temporal_row1 hlam hlam1 hq hsum hsig hdelta hσ1y hσ2y hσ1τ hσ2τ hu' j
    · exact prop4_first_temporal_row2 hlam hlam1 hsum hsig hσ1τ hσ2τ j

/-- **Proposition 4 (Second Darboux transformation for the aDP Lax pair, `\eqref{adpdt2}`)**:
under the same hypotheses, `\tilde{T} = diag[-1, -1, 1] T` satisfies
`\tilde{T}_y + \tilde{T} F_1(λ) = F_{1,[1]}(λ) \tilde{T}` and
`\tilde{T}_τ + \tilde{T} G_1(λ) = G_{1,[1]}(λ) \tilde{T}` for `(q_{[1]}, u_{[1]})` in
`\eqref{adpdt2}`. -/
theorem prop4_adp_darboux_covariance_second
    {lam lam1 q qy u uy uyy σ1 σ1y σ1τ σ2 σ2y σ2τ : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hq : q ≠ 0) (hsum : lam ^ 2 + lam1 ^ 2 ≠ 0)
    (hsig : lam1 ^ 2 - σ2 ^ 2 ≠ 0) (hdelta : lam1 ^ 2 - 2 * lam1 * σ1 * σ2 + σ2 ^ 2 ≠ 0)
    (hric : IsADPDarbouxRiccati lam1 q u uy σ1 σ1y σ1τ σ2 σ2y σ2τ)
    (hu : u - q ^ 3 - q * (uyy * q + uy * qy) = 0) :
    let q2 := adpDtQ2 q lam1 σ1 σ2
    let u2 := adpDtU2 u uy q lam1 σ1 σ2
    let u2y := -adpDtU1y u uy uyy q qy lam1 σ1 σ1y σ2 σ2y
    adpDarbouxTildeTd lam lam1 σ1 σ1y σ2 σ2y +
        adpDarbouxTildeT lam lam1 σ1 σ2 * adpLaxF lam q =
      adpLaxF lam q2 * adpDarbouxTildeT lam lam1 σ1 σ2 ∧
    adpDarbouxTildeTd lam lam1 σ1 σ1τ σ2 σ2τ +
        adpDarbouxTildeT lam lam1 σ1 σ2 * adpLaxG lam u uy q =
      adpLaxG lam u2 u2y q2 * adpDarbouxTildeT lam lam1 σ1 σ2 := by
  obtain ⟨hsp, htm⟩ := prop4_adp_darboux_covariance_first hlam hlam1 hq hsum hsig hdelta hric hu
  have hF : adpLaxF lam (adpDtQ2 q lam1 σ1 σ2) * diagonal ![(-1 : ℝ), -1, 1] =
      diagonal ![(-1 : ℝ), -1, 1] * adpLaxF lam (adpDtQ1 q lam1 σ1 σ2) := by
    dsimp only [adpDtQ2]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, Matrix.mul_apply, adpLaxF_apply, div_neg]
  have hG : adpLaxG lam (adpDtU2 u uy q lam1 σ1 σ2)
      (-adpDtU1y u uy uyy q qy lam1 σ1 σ1y σ2 σ2y)
      (adpDtQ2 q lam1 σ1 σ2) * diagonal ![(-1 : ℝ), -1, 1] =
    diagonal ![(-1 : ℝ), -1, 1] *
      adpLaxG lam (adpDtU1 u uy q lam1 σ1 σ2)
        (adpDtU1y u uy uyy q qy lam1 σ1 σ1y σ2 σ2y)
        (adpDtQ1 q lam1 σ1 σ2) := by
    dsimp only [adpDtU2, adpDtQ2]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, Matrix.mul_apply, adpLaxG_apply, neg_div]
  dsimp only [adpDarbouxTildeTd, adpDarbouxTildeT]
  constructor
  · calc
      diagonal ![(-1 : ℝ), -1, 1] * adpDarbouxTd lam lam1 σ1 σ1y σ2 σ2y +
          diagonal ![(-1 : ℝ), -1, 1] * adpDarbouxT lam lam1 σ1 σ2 * adpLaxF lam q
          = diagonal ![(-1 : ℝ), -1, 1] *
              (adpDarbouxTd lam lam1 σ1 σ1y σ2 σ2y +
                adpDarbouxT lam lam1 σ1 σ2 * adpLaxF lam q) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_add]
      _ = diagonal ![(-1 : ℝ), -1, 1] *
            (adpLaxF lam (adpDtQ1 q lam1 σ1 σ2) * adpDarbouxT lam lam1 σ1 σ2) := by rw [hsp]
      _ = (diagonal ![(-1 : ℝ), -1, 1] * adpLaxF lam (adpDtQ1 q lam1 σ1 σ2)) *
            adpDarbouxT lam lam1 σ1 σ2 := by rw [Matrix.mul_assoc]
      _ = adpLaxF lam (adpDtQ2 q lam1 σ1 σ2) *
            (diagonal ![(-1 : ℝ), -1, 1] * adpDarbouxT lam lam1 σ1 σ2) := by
          rw [← hF, Matrix.mul_assoc]
  · calc
      diagonal ![(-1 : ℝ), -1, 1] * adpDarbouxTd lam lam1 σ1 σ1τ σ2 σ2τ +
          diagonal ![(-1 : ℝ), -1, 1] * adpDarbouxT lam lam1 σ1 σ2 * adpLaxG lam u uy q
          = diagonal ![(-1 : ℝ), -1, 1] *
              (adpDarbouxTd lam lam1 σ1 σ1τ σ2 σ2τ +
                adpDarbouxT lam lam1 σ1 σ2 * adpLaxG lam u uy q) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_add]
      _ = diagonal ![(-1 : ℝ), -1, 1] *
            (adpLaxG lam (adpDtU1 u uy q lam1 σ1 σ2)
              (adpDtU1y u uy uyy q qy lam1 σ1 σ1y σ2 σ2y)
              (adpDtQ1 q lam1 σ1 σ2) * adpDarbouxT lam lam1 σ1 σ2) := by rw [htm]
      _ = (diagonal ![(-1 : ℝ), -1, 1] *
            adpLaxG lam (adpDtU1 u uy q lam1 σ1 σ2)
              (adpDtU1y u uy uyy q qy lam1 σ1 σ1y σ2 σ2y)
              (adpDtQ1 q lam1 σ1 σ2)) *
              adpDarbouxT lam lam1 σ1 σ2 := by rw [Matrix.mul_assoc]
      _ = adpLaxG lam (adpDtU2 u uy q lam1 σ1 σ2)
            (-adpDtU1y u uy uyy q qy lam1 σ1 σ1y σ2 σ2y)
            (adpDtQ2 q lam1 σ1 σ2) *
            (diagonal ![(-1 : ℝ), -1, 1] * adpDarbouxT lam lam1 σ1 σ2) := by
          rw [← hG, Matrix.mul_assoc]

/-- Spatial Bäcklund coordinate transformation `x_{[1]} = x - ln |(ϑ + 1)/(ϑ - 1)|` for the DP
equation (`\eqref{956}`). -/
def dpBtX (x ϑ : ℝ) : ℝ :=
  x - Real.log |(ϑ + 1) / (ϑ - 1)|

private lemma hasDerivAt_log_abs_cayley {ϑ : ℝ → ℝ} {s ϑs : ℝ}
    (hplus : ϑ s + 1 ≠ 0) (hminus : ϑ s - 1 ≠ 0) (hϑ : HasDerivAt ϑ ϑs s) :
    HasDerivAt (fun r ↦ Real.log |(ϑ r + 1) / (ϑ r - 1)|) (-2 * ϑs / (ϑ s ^ 2 - 1)) s := by
  have hϑ_sq : ϑ s ^ 2 - 1 ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp (show (ϑ s - 1) * (ϑ s + 1) = 0 by linear_combination h0) with h | h
    · exact hminus h
    · exact hplus h
  have hquot : HasDerivAt (fun r ↦ (ϑ r + 1) / (ϑ r - 1))
      ((ϑs * (ϑ s - 1) - (ϑ s + 1) * ϑs) / (ϑ s - 1) ^ 2) s :=
    (hϑ.add_const 1).div (hϑ.sub_const 1) hminus
  have hlog := (Real.hasDerivAt_log (div_ne_zero hplus hminus)).comp s hquot
  have hlog' : HasDerivAt (fun r ↦ Real.log |(ϑ r + 1) / (ϑ r - 1)|)
      (((ϑ s + 1) / (ϑ s - 1))⁻¹ *
        ((ϑs * (ϑ s - 1) - (ϑ s + 1) * ϑs) / (ϑ s - 1) ^ 2)) s := by
    simpa only [Function.comp_def, Real.log_abs] using hlog
  convert hlog' using 1
  field_simp [hplus, hminus, hϑ_sq]; ring

/-- Spatial derivative `∂_x (x - ln |(ϑ(x) + 1)/(ϑ(x) - 1)|) = 1 + 2 ϑ_x / (ϑ^2 - 1)`
(`\eqref{dptheta}`). -/
theorem dp_backlund_x_deriv {ϑ : ℝ → ℝ} {x ϑx : ℝ}
    (hplus : ϑ x + 1 ≠ 0) (hminus : ϑ x - 1 ≠ 0)
    (hϑ : HasDerivAt ϑ ϑx x) :
    HasDerivAt (fun s ↦ dpBtX s (ϑ s)) (1 + 2 * ϑx / (ϑ x ^ 2 - 1)) x := by
  have h := (hasDerivAt_id x).sub (hasDerivAt_log_abs_cayley hplus hminus hϑ)
  have hval : (1 : ℝ) - -2 * ϑx / (ϑ x ^ 2 - 1) = 1 + 2 * ϑx / (ϑ x ^ 2 - 1) := by ring
  rw [← hval]
  exact h

/-- Temporal derivative `∂_t (x - ln |(ϑ(t) + 1)/(ϑ(t) - 1)|) = 2 ϑ_t / (ϑ^2 - 1)`
(`\eqref{dptheta}`). -/
theorem dp_backlund_t_deriv {x : ℝ} {ϑ : ℝ → ℝ} {t ϑt : ℝ}
    (hplus : ϑ t + 1 ≠ 0) (hminus : ϑ t - 1 ≠ 0)
    (hϑ : HasDerivAt ϑ ϑt t) :
    HasDerivAt (fun s ↦ dpBtX x (ϑ s)) (2 * ϑt / (ϑ t ^ 2 - 1)) t := by
  dsimp only [dpBtX]
  convert (hasDerivAt_const t x).sub (hasDerivAt_log_abs_cayley hplus hminus hϑ) using 1
  ring

/-- Bäcklund-transformed field `u_{[1]}` for the DP equation (`\eqref{957}`). -/
def dpBtU (u ux lam1 ϑ ϑx : ℝ) : ℝ :=
  u - 2 * ϑ / lam1 ^ 2 + (2 * lam1 ^ 2 * (u - ux * ϑ) - 2 * ϑ * ϑx) / (lam1 ^ 2 * (ϑ ^ 2 - 1))

/-- Second-order Riccati PDE system governing `ϑ` in Corollary 1 (`\eqref{960}`–`\eqref{961}`). -/
def IsDPBacklundPDE (lam1 u ux m ϑ ϑx ϑxx ϑt : ℝ) : Prop :=
  ϑxx = lam1 ^ 2 * m - 3 * ϑ * ϑx + ϑ - ϑ ^ 3 ∧
    ϑt = u - (ux * ϑ + u * ϑx) + (ϑ - ϑ ^ 3 - ϑ * ϑx) / lam1 ^ 2

/-- **Corollary 1 (Bäcklund transformation of the DP equation, `\eqref{dptheta}`–`\eqref{962}`)**:
with `ϑ = λ₁ / σ₂`, the second Darboux transformation in Proposition 4 yields
1. `1 / q_{[1]} = 1 / q + 2 ϑ_y / (ϑ^2 - 1)` and `u_{[1]} = u + 2 ϑ_τ / (ϑ^2 - 1)`;
2. `u_{[1]} = dpBtU u ux lam1 ϑ ϑx` (`\eqref{957}`);
3. the Riccati PDE system `IsDPBacklundPDE` (`\eqref{960}`–`\eqref{961}`). -/
theorem cor1_dp_backlund
    {lam1 m q u ux uy σ1 σ1x σ1y σ1τ σ2 σ2y σ2τ ϑ ϑx ϑxx ϑy ϑτ ϑt : ℝ}
    (hlam1 : lam1 ≠ 0) (hq : q ≠ 0) (hσ2 : σ2 ≠ 0) (hϑ0 : ϑ ≠ 0)
    (hsig : lam1 ^ 2 - σ2 ^ 2 ≠ 0)
    (hϑ_sq : ϑ ^ 2 - 1 ≠ 0)
    (hric : IsADPDarbouxRiccati lam1 q u uy σ1 σ1y σ1τ σ2 σ2y σ2τ)
    (hm : m = q ^ 3) (hux : ux = q * uy)
    (hϑ : ϑ = lam1 / σ2)
    (hϑy : ϑy = -(lam1 * σ2y / σ2 ^ 2))
    (hϑτ : ϑτ = -(lam1 * σ2τ / σ2 ^ 2))
    (hϑx : ϑx = q * ϑy)
    (hσ1x : σ1x = q * σ1y)
    (hσ1_xt : σ1x = ϑx + (ϑxx * ϑ - ϑx ^ 2) / ϑ ^ 2)
    (hϑt : ϑt = ϑτ - u * ϑx) :
    1 / adpDtQ2 q lam1 σ1 σ2 = 1 / q + 2 * ϑy / (ϑ ^ 2 - 1) ∧
      adpDtU2 u uy q lam1 σ1 σ2 = u + 2 * ϑτ / (ϑ ^ 2 - 1) ∧
      adpDtU2 u uy q lam1 σ1 σ2 = dpBtU u ux lam1 ϑ ϑx ∧
      IsDPBacklundPDE lam1 u ux m ϑ ϑx ϑxx ϑt := by
  obtain ⟨hσ1y, hσ2y, _, hσ2τ⟩ := hric
  have hσ2_eq : σ2 = lam1 / ϑ := by
    field_simp [hσ2, hϑ0] at hϑ ⊢; linear_combination hϑ
  have hσ1_eq : σ1 = ϑ + ϑx / ϑ := by
    have hϑx' : ϑx = q * (-(lam1 * ((lam1 - σ1 * σ2) / q) / σ2 ^ 2)) := by
      rw [hϑx, hϑy, hσ2y]
    rw [hσ2_eq] at hϑx'
    field_simp [hlam1, hq, hϑ0] at hϑx' ⊢
    linear_combination -hϑx'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [adpDtQ2, adpDtQ1]
    rw [hϑy, hσ2y, hϑ]
    field_simp [hlam1, hq, hσ2, hsig, hϑ_sq]
    ring
  · dsimp only [adpDtU2, adpDtU1]
    rw [hϑτ, hσ2τ, hϑ]
    field_simp [hlam1, hσ2, hsig, hϑ_sq]
    ring
  · dsimp only [adpDtU2, adpDtU1, dpBtU]
    rw [hσ1_eq, hσ2_eq, hux]
    field_simp [hlam1, hϑ0, hϑ_sq]
    ring
  · have h1 : σ1x = ϑx + (ϑxx * ϑ - ϑx ^ 2) / ϑ ^ 2 := hσ1_xt
    rw [hσ1x, hσ1y, hσ1_eq, hσ2_eq] at h1
    rw [hm]
    field_simp [hlam1, hq, hϑ0] at h1 ⊢
    refine mul_left_cancel₀ hϑ0 ?_
    linear_combination -h1
  · rw [hϑt, hϑτ, hσ2τ, hux, hσ1_eq, hσ2_eq]
    field_simp [hlam1, hϑ0]
    ring

end DegasperisProcesiReduction
end Papers.arxiv_2301_02495
