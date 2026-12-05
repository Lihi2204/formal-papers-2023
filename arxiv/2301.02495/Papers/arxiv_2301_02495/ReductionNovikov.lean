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
# Novikov Reduction and Bäcklund Transformation

Formalization of Subsection 5.2 (`v = u`) of Wu and Li (`arXiv:2301.02495v1`):

- GX-to-Novikov jet reduction (`IsNovikovJet`, `gx_reduces_to_novikov`), Novikov Lax pair
  (`novikovLaxU`, `novikovLaxV`, `novikovZeroCurvature_iff`), reciprocal transformation
  (`IsANovikovJet`, `anovikovLaxF`, `anovikovLaxG`, `anovikovZeroCurvature_iff`,
  `novikov_to_anovikov_solution`), and scalar Sawada–Kotera reduction (`anovikovLax_sk_reduction`).
- **Proposition 5** (`novikovDarbouxT`, `prop5_anovikov_darboux_covariance`): covariance of the
  aNovikov Lax pair under the Darboux transformation (`\eqref{novdt}`).
- **Corollary 2** (`novikovBtXPos`, `novikovBtXNeg`, `novikovBtUPos`, `novikovBtUNeg`,
  `IsNovikovBacklundPDE`, `cor2_novikov_backlund`): both regimes `ϑ^2 - 1 > 0` and
  `ϑ^2 - 1 < 0` of the Novikov Bäcklund transformation and second-order PDE system for `η = σ₂`.

## Main declarations & source correspondence

* Eqs. `\eqref{novikov}`–`\eqref{novlax}`: `IsNovikovJet`, `gx_reduces_to_novikov`,
  `novikovLaxU`, `novikovLaxV`, `novikovZeroCurvature_iff`.
* Eqs. `\eqref{novre}`–`\eqref{1017}`: `IsANovikovJet`, `anovikovLaxF`, `anovikovLaxG`,
  `anovikovZeroCurvature_iff`, `novikov_to_anovikov_solution`, `anovikovLax_sk_reduction`.
* Proposition 5, Eq. `\eqref{novdt}`: `novikovDarbouxT`, `prop5_anovikov_darboux_covariance`.
* Corollary 2, Eqs. `\eqref{novx}`–`\eqref{1079}`: `novikovBtXPos`, `novikovBtXNeg`,
  `novikovBtUPos`, `novikovBtUNeg`, `IsNovikovBacklundPDE`, `cor2_novikov_backlund`.
-/

public section
open Matrix
namespace Papers.arxiv_2301_02495
/-! ### 3. Subsection 5.2: Novikov reduction (`v = u`) -/

noncomputable section NovikovReduction

/-- Pointwise algebraic relations of the Novikov equation (`\eqref{novikov}`):
`m = u - u_{xx}` and `m_t + u^2 m_x + 3 u u_x m = 0`. -/
def IsNovikovJet (u ux uxx m mx mt : ℝ) : Prop :=
  m = u - uxx ∧ mt + u ^ 2 * mx + 3 * u * ux * m = 0

/-- **GX-to-Novikov reduction (`v = u`)**: the Geng–Xue jet relations specialize at `v = u, n = m`
precisely to the Novikov jet relations. -/
theorem gx_reduces_to_novikov {u ux uxx m mx mt : ℝ} :
    IsGXJet u ux uxx u ux uxx m mx mt m mx mt ↔ IsNovikovJet u ux uxx m mx mt := by
  constructor
  · rintro ⟨hm, _, h1, _⟩
    refine ⟨hm, ?_⟩
    linear_combination h1
  · rintro ⟨hm, hnov⟩
    refine ⟨hm, hm, ?_, ?_⟩ <;> linear_combination hnov

/-- Spatial Lax matrix `U_2(λ)` of the Novikov equation (`\eqref{novlax}`). -/
def novikovLaxU (lam m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  gxLaxU lam m m

/-- Entrywise evaluation of `novikovLaxU`. -/
@[simp]
theorem novikovLaxU_apply (lam m : ℝ) (i j : Fin 3) :
    novikovLaxU lam m i j =
      match i.1, j.1 with
      | 0, 0 => 0 | 0, 1 => lam * m | 0, 2 => 1
      | 1, 0 => 0 | 1, 1 => 0       | 1, 2 => lam * m
      | 2, 0 => 1 | 2, 1 => 0       | 2, 2 => 0
      | _, _ => 0 := by
  dsimp only [novikovLaxU]
  fin_cases i <;> fin_cases j <;> simp [gxLaxU_apply]

/-- Temporal Lax matrix `V_2(λ)` of the Novikov equation (`\eqref{novlax}`). -/
def novikovLaxV (lam u ux m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  gxLaxV lam u ux u ux m m

/-- Entrywise evaluation of `novikovLaxV`. -/
@[simp]
theorem novikovLaxV_apply (lam u ux m : ℝ) (i j : Fin 3) :
    novikovLaxV lam u ux m i j =
      match i.1, j.1 with
      | 0, 0 => -(u * ux) | 0, 1 => ux / lam - lam * u ^ 2 * m | 0, 2 => ux ^ 2
      | 1, 0 => u / lam   | 1, 1 => -(1 / lam ^ 2)
      | 1, 2 => -(lam * u ^ 2 * m) - ux / lam
      | 2, 0 => -(u ^ 2)  | 2, 1 => u / lam                    | 2, 2 => u * ux
      | _, _ => 0 := by
  dsimp only [novikovLaxV]
  fin_cases i <;> fin_cases j <;> simp only [gxLaxV_apply] <;> ring

/-- Time derivative `U_{2,t}` of the spatial Novikov Lax matrix. -/
def novikovLaxUt (lam mt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  gxLaxUt lam mt mt

/-- Spatial derivative `V_{2,x}` of the temporal Novikov Lax matrix. -/
def novikovLaxVx (lam u ux uxx m mx : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  gxLaxVx lam u ux uxx u ux uxx m mx m mx

/-- **Zero-curvature characterization of the Novikov equation**: for `λ ≠ 0`,
`U_{2,t} - V_{2,x} + [U_2, V_2] = 0` holds if and only if `IsNovikovJet` holds
(`\eqref{novlax}`). -/
theorem novikovZeroCurvature_iff {lam u ux uxx m mx mt : ℝ} (hlam : lam ≠ 0) :
    novikovLaxUt lam mt - novikovLaxVx lam u ux uxx m mx +
        (novikovLaxU lam m * novikovLaxV lam u ux m -
          novikovLaxV lam u ux m * novikovLaxU lam m) = 0 ↔
      IsNovikovJet u ux uxx m mx mt := by
  constructor
  · intro hzc
    have h01 : (novikovLaxUt lam mt - novikovLaxVx lam u ux uxx m mx +
        (novikovLaxU lam m * novikovLaxV lam u ux m -
          novikovLaxV lam u ux m * novikovLaxU lam m)) 0 1 = 0 := by rw [hzc]; rfl
    have h12 : (novikovLaxUt lam mt - novikovLaxVx lam u ux uxx m mx +
        (novikovLaxU lam m * novikovLaxV lam u ux m -
          novikovLaxV lam u ux m * novikovLaxU lam m)) 1 2 = 0 := by rw [hzc]; rfl
    have hUt01 : novikovLaxUt lam mt 0 1 = lam * mt := rfl
    have hUt12 : novikovLaxUt lam mt 1 2 = lam * mt := rfl
    have hVx01 : novikovLaxVx lam u ux uxx m mx 0 1 =
        uxx / lam - lam * (ux * u * m + u * ux * m + u * u * mx) := rfl
    have hVx12 : novikovLaxVx lam u ux uxx m mx 1 2 =
        -(lam * (ux * u * m + u * ux * m + u * u * mx)) - uxx / lam := rfl
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
      hUt01, hUt12, hVx01, hVx12, novikovLaxU_apply, novikovLaxV_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two] at h01 h12
    have h01' : lam ^ 2 * (mt + u ^ 2 * mx + 3 * u * ux * m) - (m - u + uxx) = 0 := by
      field_simp [hlam] at h01 ⊢; linear_combination h01
    have h12' : lam ^ 2 * (mt + u ^ 2 * mx + 3 * u * ux * m) + (m - u + uxx) = 0 := by
      field_simp [hlam] at h12 ⊢; linear_combination h12
    have hm : m = u - uxx := by linear_combination (1 / 2 : ℝ) * (h12' - h01')
    have hlam2 : lam ^ 2 * (mt + u ^ 2 * mx + 3 * u * ux * m) = 0 := by
      linear_combination (1 / 2 : ℝ) * (h12' + h01')
    have hnov : mt + u ^ 2 * mx + 3 * u * ux * m = 0 :=
      (mul_eq_zero.mp hlam2).resolve_left (pow_ne_zero 2 hlam)
    exact ⟨hm, hnov⟩
  · intro hnov
    dsimp only [novikovLaxUt, novikovLaxVx, novikovLaxU, novikovLaxV]
    exact gxZeroCurvature_iff.mpr (gx_reduces_to_novikov.mpr hnov) lam hlam

/-- Pointwise algebraic relations of the associated Novikov (aNovikov) equation
(`\eqref{anovikov}`): `p_τ = -p^3 u u_y` and `u_{yy} p^4 + 2 p^3 p_y u_y + p^3 - u = 0`. -/
def IsANovikovJet (p py pτ u uy uyy : ℝ) : Prop :=
  pτ = -(p ^ 3 * u * uy) ∧ uyy * p ^ 4 + 2 * p ^ 3 * py * uy + p ^ 3 - u = 0

/-- Spatial Lax matrix `F_2(λ)` of the aNovikov equation (`\eqref{anovlax}`). -/
def anovikovLaxF (lam p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  agxLaxF lam p (p ^ 2)

/-- Entrywise evaluation of `anovikovLaxF` (`p ≠ 0` simplifies `(1, 2)` to `λ p`). -/
@[simp]
theorem anovikovLaxF_apply {lam p : ℝ} (hp : p ≠ 0) (i j : Fin 3) :
    anovikovLaxF lam p i j =
      match i.1, j.1 with
      | 0, 0 => 0         | 0, 1 => lam * p | 0, 2 => 1 / p ^ 2
      | 1, 0 => 0         | 1, 1 => 0       | 1, 2 => lam * p
      | 2, 0 => 1 / p ^ 2 | 2, 1 => 0       | 2, 2 => 0
      | _, _ => 0 := by
  dsimp only [anovikovLaxF]
  fin_cases i <;> fin_cases j <;> simp only [agxLaxF_apply]; field_simp [hp]

/-- Temporal Lax matrix `G_2(λ)` of the aNovikov equation (`\eqref{anovlax}`). -/
def anovikovLaxG (lam u uy p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  agxLaxG lam u uy u uy (p ^ 2)

/-- Entrywise evaluation of `anovikovLaxG`. -/
@[simp]
theorem anovikovLaxG_apply (lam u uy p : ℝ) (i j : Fin 3) :
    anovikovLaxG lam u uy p i j =
      match i.1, j.1 with
      | 0, 0 => -(uy * u * p ^ 2) | 0, 1 => uy * p ^ 2 / lam   | 0, 2 => u ^ 2 + uy ^ 2 * p ^ 4
      | 1, 0 => u / lam           | 1, 1 => -(1 / lam ^ 2)     | 1, 2 => -(uy * p ^ 2 / lam)
      | 2, 0 => 0                 | 2, 1 => u / lam            | 2, 2 => u * uy * p ^ 2
      | _, _ => 0 := by
  dsimp only [anovikovLaxG]
  fin_cases i <;> fin_cases j <;> simp only [agxLaxG_apply] <;> ring

/-- Derivative `F_{2,τ}` of the spatial aNovikov Lax matrix. -/
def anovikovLaxFτ (lam p pτ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  agxLaxFτ lam p pτ (p ^ 2) (2 * p * pτ)

/-- Derivative `G_{2,y}` of the temporal aNovikov Lax matrix. -/
def anovikovLaxGy (lam u uy uyy p py : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  agxLaxGy lam u uy uyy u uy uyy (p ^ 2) (2 * p * py)

/-- **Zero-curvature characterization of the aNovikov equation**: for `λ ≠ 0` and `p ≠ 0`,
`F_{2,τ} - G_{2,y} + [F_2, G_2] = 0` holds if and only if `IsANovikovJet` holds
(`\eqref{anovikov}`). -/
theorem anovikovZeroCurvature_iff {lam p py pτ u uy uyy : ℝ}
    (hlam : lam ≠ 0) (hp : p ≠ 0) :
    anovikovLaxFτ lam p pτ - anovikovLaxGy lam u uy uyy p py +
        (anovikovLaxF lam p * anovikovLaxG lam u uy p -
          anovikovLaxG lam u uy p * anovikovLaxF lam p) = 0 ↔
      IsANovikovJet p py pτ u uy uyy := by
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  constructor
  · intro hzc
    have h01 : (anovikovLaxFτ lam p pτ - anovikovLaxGy lam u uy uyy p py +
        (anovikovLaxF lam p * anovikovLaxG lam u uy p -
          anovikovLaxG lam u uy p * anovikovLaxF lam p)) 0 1 = 0 := by rw [hzc]; rfl
    have h12 : (anovikovLaxFτ lam p pτ - anovikovLaxGy lam u uy uyy p py +
        (anovikovLaxF lam p * anovikovLaxG lam u uy p -
          anovikovLaxG lam u uy p * anovikovLaxF lam p)) 1 2 = 0 := by rw [hzc]; rfl
    have hFτ01 : anovikovLaxFτ lam p pτ 0 1 = lam * pτ := rfl
    have hFτ12 : anovikovLaxFτ lam p pτ 1 2 =
        lam * (((2 * p * pτ) * p - p ^ 2 * pτ) / p ^ 2) := rfl
    have hGy01 : anovikovLaxGy lam u uy uyy p py 0 1 =
        (uyy * p ^ 2 + uy * (2 * p * py)) / lam := rfl
    have hGy12 : anovikovLaxGy lam u uy uyy p py 1 2 =
        -((uyy * p ^ 2 + uy * (2 * p * py)) / lam) := rfl
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
      hFτ01, hFτ12, hGy01, hGy12, anovikovLaxF_apply hp, anovikovLaxG_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two] at h01 h12
    have h01' : lam ^ 2 * p ^ 2 * (pτ + p ^ 3 * u * uy) -
        (uyy * p ^ 4 + 2 * p ^ 3 * py * uy + p ^ 3 - u) = 0 := by
      field_simp [hlam, hp] at h01 ⊢; linear_combination h01
    have h12' : lam ^ 2 * p ^ 2 * (pτ + p ^ 3 * u * uy) +
        (uyy * p ^ 4 + 2 * p ^ 3 * py * uy + p ^ 3 - u) = 0 := by
      field_simp [hlam, hp] at h12 ⊢; linear_combination h12
    have hu : uyy * p ^ 4 + 2 * p ^ 3 * py * uy + p ^ 3 - u = 0 := by
      linear_combination (1 / 2 : ℝ) * (h12' - h01')
    have hlp : (lam ^ 2 * p ^ 2) * (pτ + p ^ 3 * u * uy) = 0 := by
      linear_combination (1 / 2 : ℝ) * (h12' + h01')
    have hpτ : pτ = -(p ^ 3 * u * uy) := by
      have h0 := (mul_eq_zero.mp hlp).resolve_left (mul_ne_zero (pow_ne_zero 2 hlam) hp2)
      linear_combination h0
    exact ⟨hpτ, hu⟩
  · rintro ⟨hpτ, hu⟩
    have hu_agx : uyy * (p ^ 2) ^ 2 + uy * p ^ 2 * (2 * p * py) + p * p ^ 2 - u = 0 := by
      linear_combination hu
    have hv_agx : uyy * (p ^ 2) ^ 2 + p ^ 2 * (2 * p * py) * uy + p⁻¹ * (p ^ 2) ^ 2 - u = 0 := by
      have hpp : p⁻¹ * p = 1 := inv_mul_cancel₀ hp
      calc
        uyy * (p ^ 2) ^ 2 + p ^ 2 * (2 * p * py) * uy + p⁻¹ * (p ^ 2) ^ 2 - u
            = uyy * p ^ 4 + 2 * p ^ 3 * py * uy + (p⁻¹ * p) * p ^ 3 - u := by ring
        _ = 0 := by rw [hpp, one_mul]; exact hu
    dsimp only [anovikovLaxFτ, anovikovLaxGy, anovikovLaxF, anovikovLaxG]
    exact (agxZeroCurvature_iff hp hp2).mpr
      ⟨by linear_combination hpτ, by linear_combination 2 * p * hpτ, hu_agx, hv_agx⟩ lam hlam

/-- **Forward bridge from Novikov to aNovikov**: under the reciprocal transformation `\eqref{novre}`
with `m = p^3` (`p ≠ 0`), every Novikov solution yields an aNovikov solution. -/
theorem novikov_to_anovikov_solution {p px pt py pτ u ux uxx uy uyy m mx mt : ℝ}
    (hp : p ≠ 0) (hnov : IsNovikovJet u ux uxx m mx mt) (hm : m = p ^ 3)
    (hux : ux = p ^ 2 * uy) (huxx : uxx = p ^ 2 * (2 * p * py * uy + p ^ 2 * uyy))
    (hpx : px = p ^ 2 * py) (hmt : mt = 3 * p ^ 2 * pτ - u ^ 2 * mx)
    (hpt_cons : pt + (u * ux * p + u ^ 2 * px) = 0) (hpτ : pτ = pt + u ^ 2 * px) :
    IsANovikovJet p py pτ u uy uyy := by
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have hgx : IsGXJet u ux uxx u ux uxx m mx mt m mx mt := gx_reduces_to_novikov.mpr hnov
  have hm' : m = p * p ^ 2 := by rw [hm]; ring
  have hn' : m = p⁻¹ * (p ^ 2) ^ 2 := by rw [hm]; field_simp [hp]
  have hmt' : mt = pτ * p ^ 2 + p * (2 * p * pτ) - u * u * mx := by linear_combination hmt
  have hqt_cons : 2 * p * pt + (ux * u * p ^ 2 + u * ux * p ^ 2 + u * u * (2 * p * px)) = 0 := by
    linear_combination 2 * p * hpt_cons
  have hqτ' : 2 * p * pτ = 2 * p * pt + u * u * (2 * p * px) := by linear_combination 2 * p * hpτ
  obtain ⟨hpτ_agx, _, hu_agx, _⟩ := gx_to_agx_solution (p := p) (q := p ^ 2) (v := u) (vx := ux)
    (vxx := uxx) (vy := uy) (vyy := uyy) (n := m) (nx := mx) (nt := mt)
    hp2 hgx hm' hn' hux huxx hux huxx (by linear_combination 2 * p * hpx) hmt' hqt_cons hqτ'
  exact ⟨by linear_combination hpτ_agx, by linear_combination hu_agx⟩

/-- Third-order scalar Sawada–Kotera (SK) spectral operator
`(∂_y^3 - (p_{yy}/p + 1/p^4) ∂_y) ψ_2` (`\eqref{1017}`). -/
def skScalarOp (p pyy ψ2y ψ2yyy : ℝ) : ℝ :=
  ψ2yyy - (pyy / p + 1 / p ^ 4) * ψ2y

/-- **Scalar Sawada–Kotera spectral problem (`\eqref{1017}`)**: eliminating `ψ₁, ψ₃` from
`ψ_y = F_2(λ) ψ` yields `(∂_y^3 - (p_{yy}/p + 1/p^4) ∂_y) ψ_2 = λ^2 ψ_2`. -/
theorem anovikovLax_sk_reduction
    {lam p py pyy ψ1 ψ1y ψ2 ψ2y ψ2yyy ψ3 ψ3y ψ3yy : ℝ} (hp : p ≠ 0)
    (h1 : ψ1y = lam * p * ψ2 + (1 / p ^ 2) * ψ3) (h2 : ψ2y = lam * p * ψ3)
    (h3 : ψ3y = (1 / p ^ 2) * ψ1)
    (h2yy : ψ2yyy = lam * pyy * ψ3 + 2 * lam * py * ψ3y + lam * p * ψ3yy)
    (h3y : ψ3yy = -((2 * py) / p ^ 3) * ψ1 + (1 / p ^ 2) * ψ1y) :
    skScalarOp p pyy ψ2y ψ2yyy = lam ^ 2 * ψ2 := by
  have hp2ψ3y : p ^ 2 * ψ3y = ψ1 := by field_simp [hp] at h3 ⊢; linear_combination h3
  have hp2ψ3yy : p ^ 2 * ψ3yy + 2 * p * py * ψ3y = ψ1y := by
    rw [← hp2ψ3y] at h3y; field_simp [hp] at h3y ⊢; linear_combination h3y
  have hmain : p ^ 4 * ψ2yyy - (p ^ 3 * pyy + 1) * ψ2y = lam ^ 2 * p ^ 4 * ψ2 := by
    calc
      p ^ 4 * ψ2yyy - (p ^ 3 * pyy + 1) * ψ2y
          = p ^ 4 * (lam * pyy * ψ3 + 2 * lam * py * ψ3y + lam * p * ψ3yy) -
              (p ^ 3 * pyy + 1) * (lam * p * ψ3) := by rw [h2yy, h2]
      _ = lam * p ^ 3 * (p ^ 2 * ψ3yy + 2 * p * py * ψ3y) - lam * p * ψ3 := by ring
      _ = lam * p ^ 3 * (lam * p * ψ2 + (1 / p ^ 2) * ψ3) - lam * p * ψ3 := by
            rw [hp2ψ3yy, h1]
      _ = lam ^ 2 * p ^ 4 * ψ2 := by field_simp [hp]; ring
  dsimp only [skScalarOp]; field_simp [hp] at hmain ⊢; linear_combination hmain

/-! ### 4. Proposition 5 and Corollary 2: Darboux and Bäcklund transformations for Novikov -/

/-- Darboux gauge matrix `T(λ)` of Proposition 5 (`\eqref{novdt}`). -/
def novikovDarbouxT (lam lam1 p p1 p1y py σ1 σ2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let lp := p ^ 2 * (p1y / p1) - p * py
  let T11 := 2 * (lam1 ^ 2 / σ2 ^ 2) * (lp - σ1) + 4 * p ^ 3 * (lam1 ^ 3 / σ2 ^ 3)
  let T12 := 2 * (lam * lam1 / σ2) * (σ1 - lp) - 4 * lam * lam1 ^ 2 * p ^ 3 / σ2 ^ 2
  let T13 := (lam ^ 2 + lam1 ^ 2 - 2 * lam1 ^ 2 * σ1 / σ2 ^ 2) *
    (2 * lam1 * p ^ 3 / σ2 + lp) + 2 * lam1 ^ 2 * σ1 ^ 2 / σ2 ^ 2
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => (p1 / p) * (lam ^ 2 + lam1 ^ 2 - T11)
    | 0, 1 => (p1 / p) * (-T12) | 0, 2 => (p1 / p) * (-T13)
    | 1, 0 => -(2 * lam * lam1 / σ2) | 1, 1 => lam ^ 2 - lam1 ^ 2
    | 1, 2 => 2 * lam * lam1 * (σ1 / σ2)
    | 2, 0 => (p / p1) * (2 * (lam1 ^ 2 / σ2 ^ 2))
    | 2, 1 => (p / p1) * (-(2 * (lam * lam1 / σ2)))
    | 2, 2 => (p / p1) * (lam ^ 2 + lam1 ^ 2 - 2 * (lam1 ^ 2 * σ1 / σ2 ^ 2))
    | _, _ => 0

/-- Derivative of `novikovDarbouxT` along `(pd, pyd, p1d, p1yd, σ1d, σ2d)`. -/
def novikovDarbouxTd (lam lam1 p pd py pyd p1 p1d p1y p1yd σ1 σ1d σ2 σ2d : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let lp := p ^ 2 * (p1y / p1) - p * py
  let lpd := 2 * p * pd * (p1y / p1) + p ^ 2 * ((p1yd * p1 - p1y * p1d) / p1 ^ 2) -
    (pd * py + p * pyd)
  let T11 := 2 * (lam1 ^ 2 / σ2 ^ 2) * (lp - σ1) + 4 * p ^ 3 * (lam1 ^ 3 / σ2 ^ 3)
  let T11d := 2 * (-(2 * lam1 ^ 2 * σ2d / σ2 ^ 3)) * (lp - σ1) +
    2 * (lam1 ^ 2 / σ2 ^ 2) * (lpd - σ1d) +
    12 * p ^ 2 * pd * (lam1 ^ 3 / σ2 ^ 3) - 12 * p ^ 3 * lam1 ^ 3 * σ2d / σ2 ^ 4
  let T12 := 2 * (lam * lam1 / σ2) * (σ1 - lp) - 4 * lam * lam1 ^ 2 * p ^ 3 / σ2 ^ 2
  let T12d := 2 * (-(lam * lam1 * σ2d / σ2 ^ 2)) * (σ1 - lp) +
    2 * (lam * lam1 / σ2) * (σ1d - lpd) -
    12 * lam * lam1 ^ 2 * p ^ 2 * pd / σ2 ^ 2 + 8 * lam * lam1 ^ 2 * p ^ 3 * σ2d / σ2 ^ 3
  let A := lam ^ 2 + lam1 ^ 2 - 2 * lam1 ^ 2 * σ1 / σ2 ^ 2
  let Ad := -(2 * lam1 ^ 2 * (σ1d * σ2 - 2 * σ1 * σ2d) / σ2 ^ 3)
  let B := 2 * lam1 * p ^ 3 / σ2 + lp
  let Bd := 6 * lam1 * p ^ 2 * pd / σ2 - 2 * lam1 * p ^ 3 * σ2d / σ2 ^ 2 + lpd
  let T13 := A * B + 2 * lam1 ^ 2 * σ1 ^ 2 / σ2 ^ 2
  let T13d := Ad * B + A * Bd + 4 * lam1 ^ 2 * σ1 * (σ1d * σ2 - σ1 * σ2d) / σ2 ^ 3
  let d0 := (p1d * p - p1 * pd) / p ^ 2
  let d2 := (pd * p1 - p * p1d) / p1 ^ 2
  of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => d0 * (lam ^ 2 + lam1 ^ 2 - T11) + (p1 / p) * (-T11d)
    | 0, 1 => d0 * (-T12) + (p1 / p) * (-T12d)
    | 0, 2 => d0 * (-T13) + (p1 / p) * (-T13d)
    | 1, 0 => 2 * lam * lam1 * σ2d / σ2 ^ 2 | 1, 1 => 0
    | 1, 2 => 2 * lam * lam1 * ((σ1d * σ2 - σ1 * σ2d) / σ2 ^ 2)
    | 2, 0 => d2 * (2 * (lam1 ^ 2 / σ2 ^ 2)) + (p / p1) * (-(4 * lam1 ^ 2 * σ2d / σ2 ^ 3))
    | 2, 1 => d2 * (-(2 * (lam * lam1 / σ2))) + (p / p1) * (2 * lam * lam1 * σ2d / σ2 ^ 2)
    | 2, 2 => d2 * (lam ^ 2 + lam1 ^ 2 - 2 * (lam1 ^ 2 * σ1 / σ2 ^ 2)) +
        (p / p1) * (-(2 * lam1 ^ 2 * ((σ1d * σ2 - 2 * σ1 * σ2d) / σ2 ^ 3)))
    | _, _ => 0

/-- Darboux-transformed squared potential `p_{[1]}^2` in Proposition 5 (`\eqref{novdt}`). -/
def novikovDtPSq (p σ1 σ2 : ℝ) : ℝ :=
  p ^ 2 * |(1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4|

/-- Darboux-transformed potential `u_{[1]}` in Proposition 5 (`\eqref{novdt}`). -/
def novikovDtU (lam1 p p1 u uy σ1 σ2 : ℝ) : ℝ :=
  -(p / p1) * (u + (2 * p ^ 2 * uy - 2 * u * σ1) / σ2 ^ 2 + 2 / (lam1 * σ2))

/-- Spatial logarithmic derivative `p_{1,y} / p_1` determined by `p_1^2 = novikovDtPSq p σ1 σ2`. -/
def novikovLogP1y (lam1 p py σ1 σ2 : ℝ) : ℝ :=
  (σ2 * (p * py * ((2 * σ1 - σ2 ^ 2) ^ 2 - 4) +
      2 * (2 * σ1 - σ2 ^ 2) * (lam1 * p ^ 3 * σ2 - σ1 ^ 2 + 1)) -
    4 * (lam1 * p ^ 3 - σ1 * σ2) * (σ1 * (2 * σ1 - σ2 ^ 2) - 2)) /
    (p ^ 2 * σ2 * ((2 * σ1 - σ2 ^ 2) ^ 2 - 4))

/-- Directional derivative of `novikovLogP1y` along `(pd, pyd, σ1d, σ2d)`. -/
def novikovLogP1yDeriv (lam1 p pd py pyd σ1 σ1d σ2 σ2d : ℝ) : ℝ :=
  ((σ2 * ((p * pyd + pd * py) * ((2 * σ1 - σ2 ^ 2) ^ 2 - 4) +
      p * py * 2 * (2 * σ1 - σ2 ^ 2) * (2 * σ1d - 2 * σ2 * σ2d) +
      2 * (2 * σ1d - 2 * σ2 * σ2d) * (lam1 * p ^ 3 * σ2 - σ1 ^ 2 + 1) +
      2 * (2 * σ1 - σ2 ^ 2) * (3 * lam1 * p ^ 2 * pd * σ2 + lam1 * p ^ 3 * σ2d - 2 * σ1 * σ1d)) +
      σ2d * (p * py * ((2 * σ1 - σ2 ^ 2) ^ 2 - 4) +
        2 * (2 * σ1 - σ2 ^ 2) * (lam1 * p ^ 3 * σ2 - σ1 ^ 2 + 1)) -
      4 * (3 * lam1 * p ^ 2 * pd - σ1d * σ2 - σ1 * σ2d) * (σ1 * (2 * σ1 - σ2 ^ 2) - 2) -
      4 * (lam1 * p ^ 3 - σ1 * σ2) * (σ1d * (2 * σ1 - σ2 ^ 2) + σ1 * (2 * σ1d - 2 * σ2 * σ2d))) *
      (p ^ 2 * σ2 * ((2 * σ1 - σ2 ^ 2) ^ 2 - 4)) -
    (σ2 * (p * py * ((2 * σ1 - σ2 ^ 2) ^ 2 - 4) +
        2 * (2 * σ1 - σ2 ^ 2) * (lam1 * p ^ 3 * σ2 - σ1 ^ 2 + 1)) -
      4 * (lam1 * p ^ 3 - σ1 * σ2) * (σ1 * (2 * σ1 - σ2 ^ 2) - 2)) *
      (2 * p * pd * σ2 * ((2 * σ1 - σ2 ^ 2) ^ 2 - 4) + p ^ 2 * σ2d * ((2 * σ1 - σ2 ^ 2) ^ 2 - 4) +
        p ^ 2 * σ2 * 2 * (2 * σ1 - σ2 ^ 2) * (2 * σ1d - 2 * σ2 * σ2d))) /
      (p ^ 2 * σ2 * ((2 * σ1 - σ2 ^ 2) ^ 2 - 4)) ^ 2

/-- Riccati system satisfied by `σ₁ = g₁ / g₃`, `σ₂ = g₂ / g₃` when `(g₁, g₂, g₃)^T` solves
the aNovikov Lax pair at `λ = λ₁`. -/
def IsANovikovDarbouxRiccati (lam1 p u uy σ1 σ1y σ1τ σ2 σ2y σ2τ : ℝ) : Prop :=
  σ1y = lam1 * p * σ2 + (1 - σ1 ^ 2) / p ^ 2 ∧
    σ2y = lam1 * p - σ1 * σ2 / p ^ 2 ∧
    σ1τ = -(uy * u * p ^ 2 * σ1) + (uy * p ^ 2 / lam1) * σ2 + u ^ 2 + uy ^ 2 * p ^ 4 -
      σ1 * ((u / lam1) * σ2 + uy * u * p ^ 2) ∧
    σ2τ = (u / lam1) * σ1 - (1 / lam1 ^ 2) * σ2 - uy * p ^ 2 / lam1 -
      σ2 * ((u / lam1) * σ2 + uy * u * p ^ 2)

/-- Derivation of `IsANovikovDarbouxRiccati` from a special solution `(g₁, g₂, g₃)^T` of the
aNovikov Lax pair at `λ = λ₁` (`p ≠ 0`, `g₃ ≠ 0`). -/
theorem anovikov_lax_solution_to_riccati
    {lam1 p u uy g1 g1y g1τ g2 g2y g2τ g3 g3y g3τ : ℝ}
    (hp : p ≠ 0) (hg3 : g3 ≠ 0)
    (hgy : (fun i ↦ match i.1 with | 0 => g1y | 1 => g2y | _ => g3y) =
      anovikovLaxF lam1 p *ᵥ (fun i ↦ match i.1 with | 0 => g1 | 1 => g2 | _ => g3))
    (hgτ : (fun i ↦ match i.1 with | 0 => g1τ | 1 => g2τ | _ => g3τ) =
      anovikovLaxG lam1 u uy p *ᵥ (fun i ↦ match i.1 with | 0 => g1 | 1 => g2 | _ => g3)) :
    let σ1 := g1 / g3; let σ2 := g2 / g3
    let σ1y := (g1y * g3 - g1 * g3y) / g3 ^ 2; let σ2y := (g2y * g3 - g2 * g3y) / g3 ^ 2
    let σ1τ := (g1τ * g3 - g1 * g3τ) / g3 ^ 2; let σ2τ := (g2τ * g3 - g2 * g3τ) / g3 ^ 2
    IsANovikovDarbouxRiccati lam1 p u uy σ1 σ1y σ1τ σ2 σ2y σ2τ := by
  have hy0 := congrFun hgy 0; have hy1 := congrFun hgy 1; have hy2 := congrFun hgy 2
  have hτ0 := congrFun hgτ 0; have hτ1 := congrFun hgτ 1; have hτ2 := congrFun hgτ 2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, anovikovLaxF_apply hp, anovikovLaxG_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hy0 hy1 hy2 hτ0 hτ1 hτ2
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [hy0, hy1, hy2, hτ0, hτ1, hτ2] <;> field_simp [hp, hg3] <;> ring

/-- Spatial `y`-derivative `u_{[1],y}` of `novikovDtU`. -/
def novikovDtUy (lam1 p py p1 p1y u uy uyy σ1 σ1y σ2 σ2y : ℝ) : ℝ :=
  -((py * p1 - p * p1y) / p1 ^ 2) *
      (u + (2 * p ^ 2 * uy - 2 * u * σ1) / σ2 ^ 2 + 2 / (lam1 * σ2)) -
    (p / p1) * (uy +
      ((4 * p * py * uy + 2 * p ^ 2 * uyy - 2 * uy * σ1 - 2 * u * σ1y) * σ2 ^ 2 -
        (2 * p ^ 2 * uy - 2 * u * σ1) * (2 * σ2 * σ2y)) / σ2 ^ 4 -
      2 * σ2y / (lam1 * σ2 ^ 2))

private theorem prop5_spatial
    {lam lam1 p py pyy p1 p1y p1yy σ1 σ1y σ2 σ2y : ℝ}
    (hp : p ≠ 0) (hp1 : p1 ≠ 0) (hσ2 : σ2 ≠ 0) (hfac_ne : (2 * σ1 - σ2 ^ 2) ^ 2 - 4 ≠ 0)
    (hσ1y : σ1y = lam1 * p * σ2 + (1 - σ1 ^ 2) / p ^ 2) (hσ2y : σ2y = lam1 * p - σ1 * σ2 / p ^ 2)
    (hp1_rel : p1 ^ 2 = (if 0 < (1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4 then (1 : ℝ) else -1) *
      (p ^ 2 * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4)))
    (hp1y : p1y = p1 * novikovLogP1y lam1 p py σ1 σ2)
    (hp1yy : p1yy = p1 * (novikovLogP1y lam1 p py σ1 σ2 ^ 2 +
      novikovLogP1yDeriv lam1 p py py pyy σ1 σ1y σ2 σ2y)) :
    novikovDarbouxTd lam lam1 p py py pyy p1 p1y p1y p1yy σ1 σ1y σ2 σ2y +
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 * anovikovLaxF lam p =
      anovikovLaxF lam p1 * novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 := by
  have hp1_4 : p1 ^ 4 = (p1 ^ 2) ^ 2 := by ring
  dsimp only [novikovDarbouxTd, novikovDarbouxT]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, Fin.sum_univ_three,
      anovikovLaxF_apply hp, anovikovLaxF_apply hp1, Fin.val_zero, Fin.val_one, Fin.val_two]
  · rw [hp1yy, hp1y, hσ1y, hσ2y]; dsimp only [novikovLogP1y, novikovLogP1yDeriv]
    field_simp [hp, hp1, hσ2, hfac_ne]; rw [hp1_4, hp1_rel]
    split_ifs <;> (field_simp [hσ2]; ring)
  · rw [hp1yy, hp1y, hσ1y, hσ2y]; dsimp only [novikovLogP1y, novikovLogP1yDeriv]
    field_simp [hp, hp1, hσ2, hfac_ne]; rw [hp1_4, hp1_rel]
    split_ifs <;> (field_simp [hσ2]; ring)
  · rw [hp1yy, hp1y, hσ1y, hσ2y]; dsimp only [novikovLogP1y, novikovLogP1yDeriv]
    field_simp [hp, hp1, hσ2, hfac_ne]; rw [hp1_4, hp1_rel]
    split_ifs <;> (field_simp [hσ2]; ring)
  · simp only [hσ2y]; field_simp [hp, hp1, hσ2]; ring
  · field_simp [hp1]; ring
  · simp only [hσ1y, hσ2y]; field_simp [hp, hp1, hσ2]; ring
  · rw [hp1y]; simp only [hσ2y]; dsimp only [novikovLogP1y]
    field_simp [hp, hp1, hσ2, hfac_ne]; ring
  · simp only [hσ2y]; field_simp [hp, hp1, hσ2]; ring
  · rw [hp1y]; simp only [hσ1y, hσ2y]; dsimp only [novikovLogP1y]
    field_simp [hp, hp1, hσ2, hfac_ne]; ring

private theorem prop5_temporal_00
    {lam lam1 p py pyτ pτ p1 p1y p1yτ p1τ u uy uyy σ1 σ1y σ1τ σ2 σ2y σ2τ s : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hp : p ≠ 0) (hp1 : p1 ≠ 0) (hσ2 : σ2 ≠ 0)
    (hfac_ne : (2 * σ1 - σ2 ^ 2) ^ 2 - 4 ≠ 0)
    (hσ1y : σ1y = lam1 * p * σ2 + (1 - σ1 ^ 2) / p ^ 2) (hσ2y : σ2y = lam1 * p - σ1 * σ2 / p ^ 2)
    (hσ1τ : σ1τ = -(uy * u * p ^ 2 * σ1) + (uy * p ^ 2 / lam1) * σ2 + u ^ 2 + uy ^ 2 * p ^ 4 -
      σ1 * ((u / lam1) * σ2 + uy * u * p ^ 2))
    (hσ2τ : σ2τ = (u / lam1) * σ1 - (1 / lam1 ^ 2) * σ2 - uy * p ^ 2 / lam1 -
      σ2 * ((u / lam1) * σ2 + uy * u * p ^ 2))
    (hpτ : pτ = -(p ^ 3 * u * uy))
    (hpyτ : pyτ = -3 * p ^ 2 * py * u * uy - p ^ 3 * uy ^ 2 - p ^ 3 * u * uyy)
    (huyy_val : uyy = (u - p ^ 3 - 2 * p ^ 3 * py * uy) / p ^ 4) (hs_sq : s ^ 2 = 1)
    (hp1_s : p1 ^ 2 = s * (p ^ 2 * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4)))
    (hp1y : p1y = p1 * novikovLogP1y lam1 p py σ1 σ2)
    (hp1τ_s : p1τ = p1 * ((s * (2 * p * pτ * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4) +
      p ^ 2 * (2 * (1 - 2 * σ1 / σ2 ^ 2) * (-2 * σ1τ / σ2 ^ 2 + 4 * σ1 * σ2τ / σ2 ^ 3) +
        16 * σ2τ / σ2 ^ 5))) / (2 * p1 ^ 2)))
    (hp1yτ : p1yτ = p1 * (novikovLogP1y lam1 p py σ1 σ2 * (p1τ / p1) +
      novikovLogP1yDeriv lam1 p pτ py pyτ σ1 σ1τ σ2 σ2τ)) :
    (novikovDarbouxTd lam lam1 p pτ py pyτ p1 p1τ p1y p1yτ σ1 σ1τ σ2 σ2τ +
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 * anovikovLaxG lam u uy p) 0 0 =
      (anovikovLaxG lam (novikovDtU lam1 p p1 u uy σ1 σ2)
        (novikovDtUy lam1 p py p1 p1y u uy uyy σ1 σ1y σ2 σ2y) p1 *
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2) 0 0 := by
  dsimp only [novikovDarbouxTd, novikovDarbouxT, novikovDtU, novikovDtUy]
  simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, Fin.sum_univ_three,
    anovikovLaxG_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hp1yτ, hp1τ_s, hp1y, hpyτ, hpτ, huyy_val, hσ1y, hσ2y, hσ1τ, hσ2τ]
  dsimp only [novikovLogP1y, novikovLogP1yDeriv]
  field_simp [hlam, hlam1, hp, hp1, hσ2, hfac_ne]
  rw [show p1 ^ 4 = (p1 ^ 2) ^ 2 by ring, hp1_s]
  field_simp [hσ2]; rcases sq_eq_one_iff.mp hs_sq with rfl | rfl <;> ring

private theorem prop5_temporal_01
    {lam lam1 p py pyτ pτ p1 p1y p1yτ p1τ u uy uyy σ1 σ1y σ1τ σ2 σ2y σ2τ s : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hp : p ≠ 0) (hp1 : p1 ≠ 0) (hσ2 : σ2 ≠ 0)
    (hfac_ne : (2 * σ1 - σ2 ^ 2) ^ 2 - 4 ≠ 0)
    (hσ1y : σ1y = lam1 * p * σ2 + (1 - σ1 ^ 2) / p ^ 2) (hσ2y : σ2y = lam1 * p - σ1 * σ2 / p ^ 2)
    (hσ1τ : σ1τ = -(uy * u * p ^ 2 * σ1) + (uy * p ^ 2 / lam1) * σ2 + u ^ 2 + uy ^ 2 * p ^ 4 -
      σ1 * ((u / lam1) * σ2 + uy * u * p ^ 2))
    (hσ2τ : σ2τ = (u / lam1) * σ1 - (1 / lam1 ^ 2) * σ2 - uy * p ^ 2 / lam1 -
      σ2 * ((u / lam1) * σ2 + uy * u * p ^ 2))
    (hpτ : pτ = -(p ^ 3 * u * uy))
    (hpyτ : pyτ = -3 * p ^ 2 * py * u * uy - p ^ 3 * uy ^ 2 - p ^ 3 * u * uyy)
    (huyy_val : uyy = (u - p ^ 3 - 2 * p ^ 3 * py * uy) / p ^ 4) (hs_sq : s ^ 2 = 1)
    (hp1_s : p1 ^ 2 = s * (p ^ 2 * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4)))
    (hp1y : p1y = p1 * novikovLogP1y lam1 p py σ1 σ2)
    (hp1τ_s : p1τ = p1 * ((s * (2 * p * pτ * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4) +
      p ^ 2 * (2 * (1 - 2 * σ1 / σ2 ^ 2) * (-2 * σ1τ / σ2 ^ 2 + 4 * σ1 * σ2τ / σ2 ^ 3) +
        16 * σ2τ / σ2 ^ 5))) / (2 * p1 ^ 2)))
    (hp1yτ : p1yτ = p1 * (novikovLogP1y lam1 p py σ1 σ2 * (p1τ / p1) +
      novikovLogP1yDeriv lam1 p pτ py pyτ σ1 σ1τ σ2 σ2τ)) :
    (novikovDarbouxTd lam lam1 p pτ py pyτ p1 p1τ p1y p1yτ σ1 σ1τ σ2 σ2τ +
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 * anovikovLaxG lam u uy p) 0 1 =
      (anovikovLaxG lam (novikovDtU lam1 p p1 u uy σ1 σ2)
        (novikovDtUy lam1 p py p1 p1y u uy uyy σ1 σ1y σ2 σ2y) p1 *
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2) 0 1 := by
  dsimp only [novikovDarbouxTd, novikovDarbouxT, novikovDtU, novikovDtUy]
  simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, Fin.sum_univ_three,
    anovikovLaxG_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hp1yτ, hp1τ_s]
  rw [hp1y, hpyτ, hpτ, huyy_val, hσ1y, hσ2y, hσ1τ, hσ2τ]
  dsimp only [novikovLogP1y, novikovLogP1yDeriv]
  field_simp [hlam, hlam1, hp, hp1, hσ2, hfac_ne]
  rw [show p1 ^ 4 = (p1 ^ 2) ^ 2 by ring, hp1_s]
  field_simp [hσ2]
  rcases sq_eq_one_iff.mp hs_sq with rfl | rfl
  · ring
  · ring

private theorem prop5_temporal_02
    {lam lam1 p py pyτ pτ p1 p1y p1yτ p1τ u uy uyy σ1 σ1y σ1τ σ2 σ2y σ2τ s : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hp : p ≠ 0) (hp1 : p1 ≠ 0) (hσ2 : σ2 ≠ 0)
    (hfac_ne : (2 * σ1 - σ2 ^ 2) ^ 2 - 4 ≠ 0)
    (hσ1y : σ1y = lam1 * p * σ2 + (1 - σ1 ^ 2) / p ^ 2) (hσ2y : σ2y = lam1 * p - σ1 * σ2 / p ^ 2)
    (hσ1τ : σ1τ = -(uy * u * p ^ 2 * σ1) + (uy * p ^ 2 / lam1) * σ2 + u ^ 2 + uy ^ 2 * p ^ 4 -
      σ1 * ((u / lam1) * σ2 + uy * u * p ^ 2))
    (hσ2τ : σ2τ = (u / lam1) * σ1 - (1 / lam1 ^ 2) * σ2 - uy * p ^ 2 / lam1 -
      σ2 * ((u / lam1) * σ2 + uy * u * p ^ 2))
    (hpτ : pτ = -(p ^ 3 * u * uy))
    (hpyτ : pyτ = -3 * p ^ 2 * py * u * uy - p ^ 3 * uy ^ 2 - p ^ 3 * u * uyy)
    (huyy_val : uyy = (u - p ^ 3 - 2 * p ^ 3 * py * uy) / p ^ 4) (hs_sq : s ^ 2 = 1)
    (hp1_s : p1 ^ 2 = s * (p ^ 2 * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4)))
    (hp1y : p1y = p1 * novikovLogP1y lam1 p py σ1 σ2)
    (hp1τ_s : p1τ = p1 * ((s * (2 * p * pτ * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4) +
      p ^ 2 * (2 * (1 - 2 * σ1 / σ2 ^ 2) * (-2 * σ1τ / σ2 ^ 2 + 4 * σ1 * σ2τ / σ2 ^ 3) +
        16 * σ2τ / σ2 ^ 5))) / (2 * p1 ^ 2)))
    (hp1yτ : p1yτ = p1 * (novikovLogP1y lam1 p py σ1 σ2 * (p1τ / p1) +
      novikovLogP1yDeriv lam1 p pτ py pyτ σ1 σ1τ σ2 σ2τ)) :
    (novikovDarbouxTd lam lam1 p pτ py pyτ p1 p1τ p1y p1yτ σ1 σ1τ σ2 σ2τ +
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 * anovikovLaxG lam u uy p) 0 2 =
      (anovikovLaxG lam (novikovDtU lam1 p p1 u uy σ1 σ2)
        (novikovDtUy lam1 p py p1 p1y u uy uyy σ1 σ1y σ2 σ2y) p1 *
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2) 0 2 := by
  dsimp only [novikovDarbouxTd, novikovDarbouxT, novikovDtU, novikovDtUy]
  simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, Fin.sum_univ_three,
    anovikovLaxG_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hp1yτ, hp1τ_s, hp1y, hpyτ, hpτ, huyy_val, hσ1y, hσ2y, hσ1τ, hσ2τ]
  dsimp only [novikovLogP1y, novikovLogP1yDeriv]
  field_simp [hlam, hlam1, hp, hp1, hσ2, hfac_ne]
  rw [show p1 ^ 4 = (p1 ^ 2) ^ 2 by ring, hp1_s]
  field_simp [hσ2]; rcases sq_eq_one_iff.mp hs_sq with rfl | rfl <;> ring

private theorem prop5_temporal
    {lam lam1 p py pyτ pτ p1 p1y p1yτ p1τ u uy uyy σ1 σ1y σ1τ σ2 σ2y σ2τ : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hp : p ≠ 0) (hp1 : p1 ≠ 0) (hσ2 : σ2 ≠ 0)
    (hfac_ne : (2 * σ1 - σ2 ^ 2) ^ 2 - 4 ≠ 0)
    (hσ1y : σ1y = lam1 * p * σ2 + (1 - σ1 ^ 2) / p ^ 2) (hσ2y : σ2y = lam1 * p - σ1 * σ2 / p ^ 2)
    (hσ1τ : σ1τ = -(uy * u * p ^ 2 * σ1) + (uy * p ^ 2 / lam1) * σ2 + u ^ 2 + uy ^ 2 * p ^ 4 -
      σ1 * ((u / lam1) * σ2 + uy * u * p ^ 2))
    (hσ2τ : σ2τ = (u / lam1) * σ1 - (1 / lam1 ^ 2) * σ2 - uy * p ^ 2 / lam1 -
      σ2 * ((u / lam1) * σ2 + uy * u * p ^ 2))
    (hpτ : pτ = -(p ^ 3 * u * uy))
    (hpyτ : pyτ = -3 * p ^ 2 * py * u * uy - p ^ 3 * uy ^ 2 - p ^ 3 * u * uyy)
    (huyy_val : uyy = (u - p ^ 3 - 2 * p ^ 3 * py * uy) / p ^ 4)
    (hp1_rel : p1 ^ 2 = (if 0 < (1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4 then (1 : ℝ) else -1) *
      (p ^ 2 * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4)))
    (hp1y : p1y = p1 * novikovLogP1y lam1 p py σ1 σ2)
    (hp1τ_val : p1τ = p1 *
      (((if 0 < (1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4 then (1 : ℝ) else -1) *
        (2 * p * pτ * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4) +
          p ^ 2 * (2 * (1 - 2 * σ1 / σ2 ^ 2) * (-2 * σ1τ / σ2 ^ 2 + 4 * σ1 * σ2τ / σ2 ^ 3) +
            16 * σ2τ / σ2 ^ 5))) / (2 * p1 ^ 2)))
    (hp1yτ : p1yτ = p1 * (novikovLogP1y lam1 p py σ1 σ2 * (p1τ / p1) +
      novikovLogP1yDeriv lam1 p pτ py pyτ σ1 σ1τ σ2 σ2τ)) :
    novikovDarbouxTd lam lam1 p pτ py pyτ p1 p1τ p1y p1yτ σ1 σ1τ σ2 σ2τ +
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 * anovikovLaxG lam u uy p =
      anovikovLaxG lam (novikovDtU lam1 p p1 u uy σ1 σ2)
        (novikovDtUy lam1 p py p1 p1y u uy uyy σ1 σ1y σ2 σ2y) p1 *
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 := by
  suffices hbranch : ∀ s : ℝ, s ^ 2 = 1 →
      p1 ^ 2 = s * (p ^ 2 * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4)) →
      p1τ = p1 * ((s * (2 * p * pτ * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4) +
        p ^ 2 * (2 * (1 - 2 * σ1 / σ2 ^ 2) * (-2 * σ1τ / σ2 ^ 2 + 4 * σ1 * σ2τ / σ2 ^ 3) +
          16 * σ2τ / σ2 ^ 5))) / (2 * p1 ^ 2)) → _ by
    split_ifs at hp1_rel hp1τ_val
    · exact hbranch 1 (by ring) hp1_rel hp1τ_val
    · exact hbranch (-1) (by ring) hp1_rel hp1τ_val
  intro s hs_sq hp1_s hp1τ_s
  ext i j
  fin_cases i
  · fin_cases j
    · exact prop5_temporal_00 hlam hlam1 hp hp1 hσ2 hfac_ne hσ1y hσ2y hσ1τ hσ2τ
        hpτ hpyτ huyy_val hs_sq hp1_s hp1y hp1τ_s hp1yτ
    · exact prop5_temporal_01 hlam hlam1 hp hp1 hσ2 hfac_ne hσ1y hσ2y hσ1τ hσ2τ
        hpτ hpyτ huyy_val hs_sq hp1_s hp1y hp1τ_s hp1yτ
    · exact prop5_temporal_02 hlam hlam1 hp hp1 hσ2 hfac_ne hσ1y hσ2y hσ1τ hσ2τ
        hpτ hpyτ huyy_val hs_sq hp1_s hp1y hp1τ_s hp1yτ
  · dsimp only [novikovDarbouxTd, novikovDarbouxT, novikovDtU, novikovDtUy]
    fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, Fin.sum_univ_three,
      anovikovLaxG_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    · rw [huyy_val, hσ1y, hσ2y, hσ2τ]; field_simp [hlam, hlam1, hp, hp1, hσ2]; ring
    · rw [huyy_val, hσ1y, hσ2y]; field_simp [hlam, hlam1, hp, hp1, hσ2]; ring
    · rw [huyy_val, hσ1y, hσ2y, hσ1τ, hσ2τ]; field_simp [hlam, hlam1, hp, hp1, hσ2]; ring
  · dsimp only [novikovDarbouxTd, novikovDarbouxT, novikovDtU, novikovDtUy]
    fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, Fin.sum_univ_three,
      anovikovLaxG_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    · rw [hp1τ_s, hp1y, hpτ, huyy_val, hσ1y, hσ2y, hσ1τ, hσ2τ]; dsimp only [novikovLogP1y]
      field_simp [hlam, hlam1, hp, hp1, hσ2, hfac_ne]
      rw [hp1_s]; field_simp [hσ2]
      rcases sq_eq_one_iff.mp hs_sq with rfl | rfl
      · ring
      · ring
    · rw [hp1τ_s, hp1y, hpτ, huyy_val, hσ1y, hσ2y, hσ1τ, hσ2τ]; dsimp only [novikovLogP1y]
      field_simp [hlam, hlam1, hp, hp1, hσ2, hfac_ne]
      rw [hp1_s]; field_simp [hσ2]
      rcases sq_eq_one_iff.mp hs_sq with rfl | rfl
      · ring
      · ring
    · rw [hp1τ_s, hp1y, hpτ, huyy_val, hσ1y, hσ2y, hσ1τ, hσ2τ]; dsimp only [novikovLogP1y]
      field_simp [hlam, hlam1, hp, hp1, hσ2, hfac_ne]
      rw [hp1_s]; field_simp [hσ2]
      rcases sq_eq_one_iff.mp hs_sq with rfl | rfl
      · ring
      · ring

/-- **Proposition 5 (Darboux transformation for the aNovikov Lax pair, `\eqref{novdt}`)**:
for any `p₁` satisfying `p₁^2 = novikovDtPSq p σ1 σ2` (and its compatible first and mixed
derivatives), under `IsANovikovDarbouxRiccati` and `IsANovikovJet`, both spatial
`T_y + T F_2(λ) = F_{2,[1]}(λ) T` and temporal `T_τ + T G_2(λ) = G_{2,[1]}(λ) T` covariance
hold identically. -/
theorem prop5_anovikov_darboux_covariance
    {lam lam1 p py pyy pyτ pτ p1 p1y p1yy p1yτ p1τ u uy uyy σ1 σ1y σ1τ σ2 σ2y σ2τ : ℝ}
    (hlam : lam ≠ 0) (hlam1 : lam1 ≠ 0) (hp : p ≠ 0) (hp1 : p1 ≠ 0) (hσ2 : σ2 ≠ 0)
    (hnondeg : (1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4 ≠ 0)
    (hric : IsANovikovDarbouxRiccati lam1 p u uy σ1 σ1y σ1τ σ2 σ2y σ2τ)
    (hanov : IsANovikovJet p py pτ u uy uyy)
    (hpyτ : pyτ = -3 * p ^ 2 * py * u * uy - p ^ 3 * uy ^ 2 - p ^ 3 * u * uyy)
    (hp1_sq : p1 ^ 2 = novikovDtPSq p σ1 σ2) (hp1y : p1y = p1 * novikovLogP1y lam1 p py σ1 σ2)
    (hp1τ_sq : 2 * p1 * p1τ = (if 0 < (1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4 then (1 : ℝ) else -1) *
      (2 * p * pτ * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4) +
        p ^ 2 * (2 * (1 - 2 * σ1 / σ2 ^ 2) * (-2 * σ1τ / σ2 ^ 2 + 4 * σ1 * σ2τ / σ2 ^ 3) +
          16 * σ2τ / σ2 ^ 5)))
    (hp1yy : p1yy = p1 * (novikovLogP1y lam1 p py σ1 σ2 ^ 2 +
      novikovLogP1yDeriv lam1 p py py pyy σ1 σ1y σ2 σ2y))
    (hp1yτ : p1yτ = p1 * (novikovLogP1y lam1 p py σ1 σ2 * (p1τ / p1) +
      novikovLogP1yDeriv lam1 p pτ py pyτ σ1 σ1τ σ2 σ2τ)) :
    let u1 := novikovDtU lam1 p p1 u uy σ1 σ2
    let u1y := novikovDtUy lam1 p py p1 p1y u uy uyy σ1 σ1y σ2 σ2y
    novikovDarbouxTd lam lam1 p py py pyy p1 p1y p1y p1yy σ1 σ1y σ2 σ2y +
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 * anovikovLaxF lam p =
      anovikovLaxF lam p1 * novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 ∧
    novikovDarbouxTd lam lam1 p pτ py pyτ p1 p1τ p1y p1yτ σ1 σ1τ σ2 σ2τ +
        novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 * anovikovLaxG lam u uy p =
      anovikovLaxG lam u1 u1y p1 * novikovDarbouxT lam lam1 p p1 p1y py σ1 σ2 := by
  obtain ⟨hσ1y, hσ2y, hσ1τ, hσ2τ⟩ := hric
  obtain ⟨hpτ, hu_eq⟩ := hanov
  have hfac_ne : (2 * σ1 - σ2 ^ 2) ^ 2 - 4 ≠ 0 := by
    intro h0; apply hnondeg
    have h4 : (2 * σ1 - σ2 ^ 2) ^ 2 = 4 := sub_eq_zero.mp h0
    field_simp [hσ2]; linear_combination h4
  have hp1_rel : p1 ^ 2 = (if 0 < (1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4 then (1 : ℝ) else -1) *
      (p ^ 2 * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4)) := by
    dsimp only [novikovDtPSq] at hp1_sq; split_ifs with hpos
    · rw [hp1_sq, abs_of_pos hpos]; ring
    · rw [hp1_sq, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hnondeg)]; ring
  have hp1τ_val : p1τ = p1 *
      (((if 0 < (1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4 then (1 : ℝ) else -1) *
        (2 * p * pτ * ((1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4) +
          p ^ 2 * (2 * (1 - 2 * σ1 / σ2 ^ 2) * (-2 * σ1τ / σ2 ^ 2 + 4 * σ1 * σ2τ / σ2 ^ 3) +
            16 * σ2τ / σ2 ^ 5))) / (2 * p1 ^ 2)) := by
    field_simp [hp1] at hp1τ_sq ⊢; linear_combination hp1τ_sq
  have huyy_val : uyy = (u - p ^ 3 - 2 * p ^ 3 * py * uy) / p ^ 4 := by
    field_simp [hp] at hu_eq ⊢; linear_combination hu_eq
  exact ⟨prop5_spatial hp hp1 hσ2 hfac_ne hσ1y hσ2y hp1_rel hp1y hp1yy,
    prop5_temporal hlam hlam1 hp hp1 hσ2 hfac_ne hσ1y hσ2y hσ1τ hσ2τ hpτ hpyτ
      huyy_val hp1_rel hp1y hp1τ_val hp1yτ⟩

/-- Auxiliary variable `ϑ = (1/2) σ₂^2 - σ₁` in Corollary 2 (`\eqref{1048}`). -/
def novikovTheta (σ1 σ2 : ℝ) : ℝ := (1 / 2) * σ2 ^ 2 - σ1

/-- Representation of `ϑ` in terms of `η = σ₂` and `η_x` (`\eqref{1075}`). -/
def novikovThetaFromEta (lam1 m η ηx : ℝ) : ℝ :=
  (1 / 2) * η ^ 2 + ηx / η - lam1 * (m / η)

/-- Spatial Bäcklund coordinate `x_{[1]} = x + (1/2) ln |(ϑ + 1)/(ϑ - 1)|` in the regime
`ϑ^2 - 1 > 0` (`\eqref{novbt}`). -/
def novikovBtXPos (x ϑ : ℝ) : ℝ := x + (1 / 2) * Real.log |(ϑ + 1) / (ϑ - 1)|

/-- Spatial Bäcklund coordinate `x_{[1]} = -x - (1/2) ln |(ϑ + 1)/(ϑ - 1)|` in the regime
`ϑ^2 - 1 < 0` (`\eqref{novbt2}`). -/
def novikovBtXNeg (x ϑ : ℝ) : ℝ := -x - (1 / 2) * Real.log |(ϑ + 1) / (ϑ - 1)|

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

/-- Spatial derivative `∂_x (x + (1/2) ln |(ϑ(x) + 1)/(ϑ(x) - 1)|) = 1 - ϑ_x / (ϑ^2 - 1)`
(`\eqref{novx}`). -/
theorem novikov_backlund_x_pos_deriv {ϑ : ℝ → ℝ} {x ϑx : ℝ}
    (hplus : ϑ x + 1 ≠ 0) (hminus : ϑ x - 1 ≠ 0) (hϑ : HasDerivAt ϑ ϑx x) :
    HasDerivAt (fun s ↦ novikovBtXPos s (ϑ s)) (1 - ϑx / (ϑ x ^ 2 - 1)) x := by
  have h := (hasDerivAt_id x).add ((hasDerivAt_log_abs_cayley hplus hminus hϑ).const_mul (1 / 2))
  have hval : (1 : ℝ) + (1 / 2) * (-2 * ϑx / (ϑ x ^ 2 - 1)) = 1 - ϑx / (ϑ x ^ 2 - 1) := by ring
  rw [← hval]; exact h

/-- Spatial derivative `∂_x (-x - (1/2) ln |(ϑ(x) + 1)/(ϑ(x) - 1)|) = -1 + ϑ_x / (ϑ^2 - 1)`
(`\eqref{1060}`). -/
theorem novikov_backlund_x_neg_deriv {ϑ : ℝ → ℝ} {x ϑx : ℝ}
    (hplus : ϑ x + 1 ≠ 0) (hminus : ϑ x - 1 ≠ 0) (hϑ : HasDerivAt ϑ ϑx x) :
    HasDerivAt (fun s ↦ novikovBtXNeg s (ϑ s)) (-1 + ϑx / (ϑ x ^ 2 - 1)) x := by
  have h := (novikov_backlund_x_pos_deriv hplus hminus hϑ).neg
  have hval : -(1 - ϑx / (ϑ x ^ 2 - 1)) = -1 + ϑx / (ϑ x ^ 2 - 1) := by ring
  have hfn : (-fun s ↦ novikovBtXPos s (ϑ s)) = fun s ↦ novikovBtXNeg s (ϑ s) := by
    ext s; dsimp only [Pi.neg_apply, novikovBtXNeg, novikovBtXPos]; ring
  rw [← hfn, ← hval]; exact h

/-- Bäcklund-transformed field `u_{[1]}` in the regime `ϑ^2 - 1 > 0` (`\eqref{novbt}`). -/
def novikovBtUPos (sgn lam1 u ux ϑ η : ℝ) : ℝ :=
  sgn * (1 / Real.sqrt (ϑ ^ 2 - 1)) * (u * ϑ + ux + η / lam1)
/-- Bäcklund-transformed field `u_{[1]}` in the regime `ϑ^2 - 1 < 0` (`\eqref{novbt2}`). -/
def novikovBtUNeg (sgn lam1 u ux ϑ η : ℝ) : ℝ :=
  sgn * (1 / Real.sqrt (1 - ϑ ^ 2)) * (u * ϑ + ux + η / lam1)
/-- Second-order PDE system governing `η = σ₂` in Corollary 2 (`\eqref{1077}`–`\eqref{1078}`). -/
def IsNovikovBacklundPDE (lam1 u ux m mx η ηx ηxx ηt : ℝ) : Prop :=
  ηxx = lam1 * mx - η - lam1 * m * η ^ 2 +
      (2 * ηx ^ 2 - 3 * lam1 * m * ηx + lam1 ^ 2 * m ^ 2) / η ∧
    ηt = -(u ^ 2 + u / (lam1 * η)) * ηx - η * (u * ux + 1 / lam1 ^ 2) -
      ux / lam1 + u * m / η - u * η ^ 2 / lam1

/-- **Corollary 2 (Bäcklund transformation of the Novikov equation,
`\eqref{1048}`–`\eqref{1079}`)**: with `η = σ₂` and `ϑ = (1/2) σ₂^2 - σ₁`, Proposition 5 yields:
1. `p_{[1]}^2 = (4 p^2 / σ₂^4) |ϑ^2 - 1|` (`\eqref{1048}`);
2. in the regime `ϑ^2 - 1 > 0`, `1 / p_{[1]}^2 = 1 / p^2 - ϑ_y / (ϑ^2 - 1)`,
   `u_{[1]}^2 = u^2 - ϑ_τ / (ϑ^2 - 1)` (`\eqref{novx}`), and `u_{[1]} = novikovBtUPos sgn ...`
   (`\eqref{novbt}`);
3. in the regime `ϑ^2 - 1 < 0`, `1 / p_{[1]}^2 = -(1 / p^2) + ϑ_y / (ϑ^2 - 1)`,
   `u_{[1]}^2 = -u^2 + ϑ_τ / (ϑ^2 - 1)`, and `u_{[1]} = novikovBtUNeg sgn ...` (`\eqref{novbt2}`);
4. `ϑ = novikovThetaFromEta lam1 m η ηx` (`\eqref{1075}`) and `IsNovikovBacklundPDE`
   (`\eqref{1077}`–`\eqref{1078}`). -/
theorem cor2_novikov_backlund
    {lam1 m mx p u ux uy σ1 σ1x σ1y σ1τ σ2 σ2y σ2τ η ηx ηxx ηt ϑ ϑy ϑτ : ℝ}
    (hlam1 : lam1 ≠ 0) (hp : p ≠ 0) (hη : η ≠ 0) (hϑ_sq : ϑ ^ 2 - 1 ≠ 0)
    (hric : IsANovikovDarbouxRiccati lam1 p u uy σ1 σ1y σ1τ σ2 σ2y σ2τ)
    (hm : m = p ^ 3) (hux : ux = p ^ 2 * uy) (hη_eq : η = σ2) (hϑ : ϑ = novikovTheta σ1 σ2)
    (hϑy : ϑy = σ2 * σ2y - σ1y) (hϑτ : ϑτ = σ2 * σ2τ - σ1τ)
    (hηx : ηx = p ^ 2 * σ2y) (hσ1x : σ1x = p ^ 2 * σ1y)
    (hσ1_xt : σ1x = ((lam1 * mx - ηxx) * η - (lam1 * m - ηx) * ηx) / η ^ 2)
    (hηt : ηt = σ2τ - u ^ 2 * ηx) :
    novikovDtPSq p σ1 σ2 = (4 * p ^ 2 / σ2 ^ 4) * |ϑ ^ 2 - 1| ∧
      (0 < ϑ ^ 2 - 1 →
        1 / novikovDtPSq p σ1 σ2 = 1 / p ^ 2 - ϑy / (ϑ ^ 2 - 1) ∧
          (∀ {p1 : ℝ}, p1 ≠ 0 → p1 ^ 2 = novikovDtPSq p σ1 σ2 →
            novikovDtU lam1 p p1 u uy σ1 σ2 ^ 2 = u ^ 2 - ϑτ / (ϑ ^ 2 - 1)) ∧
          (∀ {sgn : ℝ}, sgn ^ 2 = 1 →
            novikovDtU lam1 p (-sgn * (2 * p / η ^ 2) * Real.sqrt (ϑ ^ 2 - 1)) u uy σ1 σ2 =
              novikovBtUPos sgn lam1 u ux ϑ η)) ∧
      (ϑ ^ 2 - 1 < 0 →
        1 / novikovDtPSq p σ1 σ2 = -(1 / p ^ 2) + ϑy / (ϑ ^ 2 - 1) ∧
          (∀ {p1 : ℝ}, p1 ≠ 0 → p1 ^ 2 = novikovDtPSq p σ1 σ2 →
            novikovDtU lam1 p p1 u uy σ1 σ2 ^ 2 = -(u ^ 2) + ϑτ / (ϑ ^ 2 - 1)) ∧
          (∀ {sgn : ℝ}, sgn ^ 2 = 1 →
            novikovDtU lam1 p (-sgn * (2 * p / η ^ 2) * Real.sqrt (1 - ϑ ^ 2)) u uy σ1 σ2 =
              novikovBtUNeg sgn lam1 u ux ϑ η)) ∧
      ϑ = novikovThetaFromEta lam1 m η ηx ∧
      IsNovikovBacklundPDE lam1 u ux m mx η ηx ηxx ηt := by
  obtain ⟨hσ1y, hσ2y, hσ1τ, hσ2τ⟩ := hric
  have hσ2 : σ2 ≠ 0 := by rw [← hη_eq]; exact hη
  have hth_ne : ((1 / 2) * σ2 ^ 2 - σ1) ^ 2 - 1 ≠ 0 := by
    rw [hϑ] at hϑ_sq; dsimp only [novikovTheta] at hϑ_sq; exact hϑ_sq
  have hden : -4 - σ2 ^ 2 * σ1 * 4 + σ2 ^ 4 + σ1 ^ 2 * 4 ≠ 0 := by
    intro h0; apply hth_ne; linear_combination (1 / 4 : ℝ) * h0
  have hinv : (-4 - σ2 ^ 2 * σ1 * 4 + σ2 ^ 4 + σ1 ^ 2 * 4)⁻¹ *
      (-4 - σ2 ^ 2 * σ1 * 4 + σ2 ^ 4 + σ1 ^ 2 * 4) = 1 := inv_mul_cancel₀ hden
  have hσ1_eq : σ1 = (lam1 * m - ηx) / η := by
    have hηx' : ηx = p ^ 2 * (lam1 * p - σ1 * σ2 / p ^ 2) := by rw [hηx, hσ2y]
    rw [← hη_eq] at hηx'; rw [hm]; field_simp [hp, hη] at hηx' ⊢; linear_combination hηx'
  have hp1_id : novikovDtPSq p σ1 σ2 = (4 * p ^ 2 / σ2 ^ 4) * |ϑ ^ 2 - 1| := by
    dsimp only [novikovDtPSq]
    have hident : (1 - 2 * σ1 / σ2 ^ 2) ^ 2 - 4 / σ2 ^ 4 = (4 / σ2 ^ 4) * (ϑ ^ 2 - 1) := by
      rw [hϑ]; dsimp only [novikovTheta]; field_simp [hσ2]; ring
    have hσ2_4 : 0 < σ2 ^ 4 := by
      have h4 : σ2 ^ 4 = (σ2 ^ 2) ^ 2 := by ring
      rw [h4]; exact sq_pos_of_ne_zero (pow_ne_zero 2 hσ2)
    rw [hident, abs_mul, abs_of_pos (div_pos (by norm_num) hσ2_4)]; ring
  have hrec_p : 1 / ((4 * p ^ 2 / σ2 ^ 4) * (ϑ ^ 2 - 1)) = 1 / p ^ 2 - ϑy / (ϑ ^ 2 - 1) := by
    rw [hϑy, hσ1y, hσ2y, hϑ]; dsimp only [novikovTheta]; field_simp [hp, hσ2]
    refine mul_right_cancel₀ hden ?_
    linear_combination (4 * σ2 ^ 4 - 16 * σ2 ^ 2 * σ1 + 16 * σ1 ^ 2 - 16) * hinv
  have hrec_u : (p ^ 2 / ((4 * p ^ 2 / σ2 ^ 4) * (ϑ ^ 2 - 1))) *
      (u + (2 * p ^ 2 * uy - 2 * u * σ1) / σ2 ^ 2 + 2 / (lam1 * σ2)) ^ 2 =
      u ^ 2 - ϑτ / (ϑ ^ 2 - 1) := by
    rw [hϑτ, hσ1τ, hσ2τ, hϑ]; dsimp only [novikovTheta]; field_simp [hlam1, hp, hσ2]
    refine mul_right_cancel₀ hden ?_
    linear_combination
      (4 * u ^ 2 * lam1 ^ 2 * (-4 - σ2 ^ 2 * σ1 * 4 + σ2 ^ 4 + σ1 ^ 2 * 4)) * hinv
  refine ⟨hp1_id, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpos
    have hp1_pos : novikovDtPSq p σ1 σ2 = (4 * p ^ 2 / σ2 ^ 4) * (ϑ ^ 2 - 1) := by
      rw [hp1_id, abs_of_pos hpos]
    refine ⟨?_, ?_, ?_⟩
    · rw [hp1_pos]; exact hrec_p
    · intro p1 hp1 hp1_sq; rw [hp1_pos] at hp1_sq; dsimp only [novikovDtU]
      have hsq : (-(p / p1) * (u + (2 * p ^ 2 * uy - 2 * u * σ1) / σ2 ^ 2 +
            2 / (lam1 * σ2))) ^ 2 =
          (p ^ 2 / p1 ^ 2) * (u + (2 * p ^ 2 * uy - 2 * u * σ1) / σ2 ^ 2 +
            2 / (lam1 * σ2)) ^ 2 := by ring
      rw [hsq, hp1_sq]; exact hrec_u
    · intro sgn hsgn
      have hsq : Real.sqrt (ϑ ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;>
        (dsimp only [novikovDtU, novikovBtUPos]; rw [hϑ]; dsimp only [novikovTheta]
         rw [hσ1_eq, hux, ← hη_eq]; field_simp [hlam1, hp, hη, hsq]; ring)
  · intro hneg
    have hp1_neg : novikovDtPSq p σ1 σ2 = -((4 * p ^ 2 / σ2 ^ 4) * (ϑ ^ 2 - 1)) := by
      rw [hp1_id, abs_of_neg hneg]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hp1_neg, div_neg, hrec_p]; ring
    · intro p1 hp1 hp1_sq; rw [hp1_neg] at hp1_sq; dsimp only [novikovDtU]
      have hsq : (-(p / p1) * (u + (2 * p ^ 2 * uy - 2 * u * σ1) / σ2 ^ 2 +
            2 / (lam1 * σ2))) ^ 2 =
          (p ^ 2 / p1 ^ 2) * (u + (2 * p ^ 2 * uy - 2 * u * σ1) / σ2 ^ 2 +
            2 / (lam1 * σ2)) ^ 2 := by ring
      rw [hsq, hp1_sq, div_neg, neg_mul, hrec_u]; ring
    · intro sgn hsgn
      have h1m : 0 < 1 - ϑ ^ 2 := sub_pos.mpr (by linear_combination hneg)
      have hsq : Real.sqrt (1 - ϑ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1m)
      rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;>
        (dsimp only [novikovDtU, novikovBtUNeg]; rw [hϑ]; dsimp only [novikovTheta]
         rw [hσ1_eq, hux, ← hη_eq]; field_simp [hlam1, hp, hη, hsq]; ring)
  · rw [hϑ]; dsimp only [novikovTheta, novikovThetaFromEta]
    rw [← hη_eq, hσ1_eq]; field_simp [hη]; ring
  · have h1 : σ1x = ((lam1 * mx - ηxx) * η - (lam1 * m - ηx) * ηx) / η ^ 2 := hσ1_xt
    rw [hσ1x, hσ1y, hσ1_eq, ← hη_eq] at h1; rw [hm] at h1 ⊢
    field_simp [hp, hη] at h1 ⊢; linear_combination h1
  · rw [hηt, hσ2τ, hux, hσ1_eq, ← hη_eq]; field_simp [hlam1, hη]; ring
end NovikovReduction
end Papers.arxiv_2301_02495
