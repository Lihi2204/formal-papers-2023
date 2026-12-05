module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Kozlov, "Conservation laws of mean
   field games equations", arXiv:2305.06871 (v1), https://arxiv.org/abs/2305.06871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06871.Defs
public import Papers.arxiv_2305_06871.Generators
public import Papers.arxiv_2305_06871.Noether
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Conservation Laws and Variational/Divergence Symmetry Classification

Establishes the complete variational and divergence symmetry classification for all Lie point
symmetries of the 1D state-independent Mean Field Games (MFG) system, derives every explicit
displayed conservation law via Noether's theorem and Bessel–Hagen's divergence extension, and
summarizes the classification in Theorem 5.1 (including the repaired logarithmic Hamiltonian
branches).

## Main declarations

- **Variational/divergence symmetry classification**: `isVariationalSymmetry_genX1`,
  `isVariationalSymmetry_genX2`, `isVariationalSymmetry_genX3`,
  `divSymResidual_genXf_eq_neg_lagrangian`, `not_isDivergenceSymmetry_genXf`,
  `divSymResidual_genXa4_eq_scale`, `isVariationalSymmetry_genYa4`,
  `isDivergenceSymmetry_genXa4_iff`, `not_isDivergenceSymmetry_genXa4_three_halves`,
  `isDivergenceSymmetry_genYb4`, `isDivergenceSymmetry_genXb4_iff`,
  `isDivergenceSymmetry_genXc`, `isVariationalSymmetry_genXc4`, `isDivergenceSymmetry_genXc5`,
  `isVariationalSymmetry_genYLog`, `isDivergenceSymmetry_log_combo_iff`,
  `isDivergenceSymmetry_genYZLog`, `isDivergenceSymmetry_genXZLog_iff`.
- **Explicit conservation laws**: `clG1Tt`/`clG1Tx` (`conservationLaw_CLG1`),
  `clG2Tt`/`clG2Tx` (`conservationLaw_CLG2`), `clG3Tt`/`clG3Tx` (`conservationLaw_CLG3`,
  `clG3_eq_neg_mfgF2`), `cl4aTt`/`cl4aTx` (`conservationLaw_CL4a`),
  `cl4bTt`/`cl4bTx` (`conservationLaw_CL4b`), `clCTt`/`clCTx` (`conservationLaw_CL_c`),
  `cl4aModTt`/`cl4aModTx` (`conservationLaw_CL4a_mod`, `cl4a_two_eq_cl4aMod`),
  `cl5aTt`/`cl5aTx` (`conservationLaw_CL5a`), `clLogTt`/`clLogTx` (`conservationLaw_log`),
  `clZLogTt`/`clZLogTx` (`conservationLaw_zlogz`).
- **Master classification**: `theorem_conservation_laws`.

## Source correspondence

Corresponds to Section 5, Theorem 5.1, equations `\label{CLG1}`–`\label{CL5a}`, and Table 2 of Roman
Kozlov, *Conservation laws of mean field games equations* (`arXiv:2305.06871v1`,
`main.tex`), together with the repaired singular exponent `p = 3/2`
and logarithmic Hamiltonian branches documented in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2305_06871

public section

/-! ### Private Calculus and Algebraic Helpers -/

private lemma hasDerivAt_const_mul_rpow {α r m : ℝ} (hm : 0 < m) (hr : r ≠ 0) :
    HasDerivAt (fun x ↦ (α / r) * x ^ r) (α * m ^ (r - 1)) m := by
  have h1 := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hm.ne')).const_mul (α / r)
  convert h1 using 1; field_simp [hr]

private lemma deriv_powerH {p z : ℝ} (hz : 0 < z) (hp : p ≠ 0) :
    deriv (fun x ↦ x ^ p / p) z = z ^ (p - 1) := by
  have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hz.ne')).div_const p
  have h2 : HasDerivAt (fun x ↦ x ^ p / p) (z ^ (p - 1)) z := by
    convert h1 using 1; field_simp [hp]
  exact h2.deriv

private lemma deriv_expH {k z : ℝ} (hk : k ≠ 0) :
    deriv (fun x ↦ Real.exp (k * x) / k) z = Real.exp (k * z) := by
  have h1 : HasDerivAt (fun x ↦ k * x) k z := by
    have h := (hasDerivAt_id z).const_mul k; simpa using h
  have h2 : HasDerivAt (fun x ↦ Real.exp (k * x) / k) (Real.exp (k * z)) z := by
    convert h1.exp.div_const k using 1; field_simp [hk]
  exact h2.deriv

private lemma deriv_quadH (z : ℝ) : deriv (fun x : ℝ ↦ x ^ 2 / 2) z = z := by
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) z z := by
    convert (hasDerivAt_pow 2 z).div_const (2 : ℝ) using 1; ring
  exact h2.deriv

private lemma hasDerivAt_logF {α m : ℝ} (hm : 0 < m) :
    HasDerivAt (fun x ↦ α * (x * Real.log x - x)) (α * Real.log m) m := by
  have h1 : HasDerivAt (fun x ↦ x * Real.log x) (1 * Real.log m + m * m⁻¹) m :=
    (hasDerivAt_id m).mul (Real.hasDerivAt_log hm.ne')
  have h2 : HasDerivAt (fun x ↦ x * Real.log x - x) (1 * Real.log m + m * m⁻¹ - 1) m :=
    h1.sub (hasDerivAt_id m)
  convert h2.const_mul α using 1; field_simp [hm.ne']; ring

private lemma hasDerivAt_alpha_log {α m : ℝ} (hm : 0 < m) :
    HasDerivAt (fun x ↦ α * Real.log x) (α / m) m := by
  convert (Real.hasDerivAt_log hm.ne').const_mul α using 1; rw [div_eq_mul_inv]

private lemma deriv_zlogzH {z : ℝ} (hz : 0 < z) :
    deriv (fun x ↦ x * Real.log x) z = Real.log z + 1 := by
  have h1 : HasDerivAt (fun x ↦ x * Real.log x) (1 * Real.log z + z * z⁻¹) z :=
    (hasDerivAt_id z).mul (Real.hasDerivAt_log hz.ne')
  have h2 : HasDerivAt (fun x ↦ x * Real.log x) (Real.log z + 1) z := by
    convert h1 using 1; field_simp [hz.ne']
  exact h2.deriv

private lemma hasDerivAt_cubeF (α m : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (α / 3) * x ^ 3) (α * m ^ 2) m := by
  convert (hasDerivAt_pow 3 m).const_mul (α / 3) using 1; ring

private lemma contDiffOn_powerH {p : ℝ} {I_H : Set ℝ} (hpos : ∀ z ∈ I_H, 0 < z) :
    ContDiffOn ℝ 2 (fun x ↦ x ^ p / p) I_H := by
  have hr : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ p) I_H := fun z hz ↦
    (Real.contDiffAt_rpow_const (p := p) (Or.inl (hpos z hz).ne')).contDiffWithinAt
  exact hr.div_const p

private lemma contDiffOn_expH (k : ℝ) (I_H : Set ℝ) :
    ContDiffOn ℝ 2 (fun x ↦ Real.exp (k * x) / k) I_H :=
  ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div_const k).contDiffOn

private lemma contDiffOn_quadH (I_H : Set ℝ) :
    ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ 2 / 2) I_H :=
  ((contDiff_id.pow 2).div_const 2).contDiffOn

private lemma contDiffOn_logH {I_H : Set ℝ} (hpos : ∀ z ∈ I_H, 0 < z) :
    ContDiffOn ℝ 2 Real.log I_H := fun z hz ↦
  (Real.contDiffAt_log.mpr (hpos z hz).ne').contDiffWithinAt

private lemma contDiffOn_zlogzH {I_H : Set ℝ} (hpos : ∀ z ∈ I_H, 0 < z) :
    ContDiffOn ℝ 2 (fun x ↦ x * Real.log x) I_H :=
  contDiffOn_id.mul (contDiffOn_logH hpos)

private lemma contDiff_coordT : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) := contDiff_fst
private lemma contDiff_coordX : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) :=
  contDiff_fst.comp contDiff_snd
private lemma contDiff_coordM : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) :=
  contDiff_snd.comp (contDiff_snd.comp contDiff_snd)

private lemma pT_zero_of_indep {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (h : ∀ t', g (t', p.2.1, p.2.2.1, p.2.2.2) = g p) : pT g p = 0 := by
  rw [pT_def]; simp_rw [h]; exact deriv_const p.1 (g p)

private lemma pX_zero_of_indep {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (h : ∀ x', g (p.1, x', p.2.2.1, p.2.2.2) = g p) : pX g p = 0 := by
  rw [pX_def]; simp_rw [h]; exact deriv_const p.2.1 (g p)

private lemma pU_zero_of_indep {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (h : ∀ u', g (p.1, p.2.1, u', p.2.2.2) = g p) : pU g p = 0 := by
  rw [pU_def]; simp_rw [h]; exact deriv_const p.2.2.1 (g p)

private lemma pM_zero_of_indep {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (h : ∀ m', g (p.1, p.2.1, p.2.2.1, m') = g p) : pM g p = 0 := by
  rw [pM_def]; simp_rw [h]; exact deriv_const p.2.2.2 (g p)

private lemma pT_eq_of_hasDerivAt {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun t' ↦ g (t', p.2.1, p.2.2.1, p.2.2.2)) d p.1) : pT g p = d := by
  rw [pT_def]; exact h.deriv

private lemma pX_eq_of_hasDerivAt {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun x' ↦ g (p.1, x', p.2.2.1, p.2.2.2)) d p.2.1) : pX g p = d := by
  rw [pX_def]; exact h.deriv

private lemma pU_eq_of_hasDerivAt {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun u' ↦ g (p.1, p.2.1, u', p.2.2.2)) d p.2.2.1) : pU g p = d := by
  rw [pU_def]; exact h.deriv

private lemma pM_eq_of_hasDerivAt {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun m' ↦ g (p.1, p.2.1, p.2.2.1, m')) d p.2.2.2) : pM g p = d := by
  rw [pM_def]; exact h.deriv

private lemma pT_linT (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : pT (fun q ↦ c * q.1) p = c := by
  have h : HasDerivAt (fun t' ↦ c * t') (c * 1) p.1 := (hasDerivAt_id p.1).const_mul c
  rw [pT_eq_of_hasDerivAt (g := fun q ↦ c * q.1) h, mul_one]

private lemma pX_linX (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : pX (fun q ↦ c * q.2.1) p = c := by
  have h : HasDerivAt (fun x' ↦ c * x') (c * 1) p.2.1 := (hasDerivAt_id p.2.1).const_mul c
  rw [pX_eq_of_hasDerivAt (g := fun q ↦ c * q.2.1) h, mul_one]

private lemma pU_linU (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : pU (fun q ↦ c * q.2.2.1) p = c := by
  have h : HasDerivAt (fun u' ↦ c * u') (c * 1) p.2.2.1 := (hasDerivAt_id p.2.2.1).const_mul c
  rw [pU_eq_of_hasDerivAt (g := fun q ↦ c * q.2.2.1) h, mul_one]

private lemma pM_linM (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : pM (fun q ↦ c * q.2.2.2) p = c := by
  have h : HasDerivAt (fun m' ↦ c * m') (c * 1) p.2.2.2 := (hasDerivAt_id p.2.2.2).const_mul c
  rw [pM_eq_of_hasDerivAt (g := fun q ↦ c * q.2.2.2) h, mul_one]

private lemma jetDt_const (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ut mt : ℝ) :
    jetDt (fun _ ↦ c) p ut mt = 0 := by
  rw [jetDt_apply, pT_zero_of_indep (fun _ ↦ rfl), pU_zero_of_indep (fun _ ↦ rfl),
    pM_zero_of_indep (fun _ ↦ rfl)]; ring
private lemma jetDx_const (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ux mx : ℝ) :
    jetDx (fun _ ↦ c) p ux mx = 0 := by
  rw [jetDx_apply, pX_zero_of_indep (fun _ ↦ rfl), pU_zero_of_indep (fun _ ↦ rfl),
    pM_zero_of_indep (fun _ ↦ rfl)]; ring
private lemma jetDt_zero (p : ℝ × ℝ × ℝ × ℝ) (ut mt : ℝ) : jetDt 0 p ut mt = 0 :=
  jetDt_const 0 p ut mt
private lemma jetDx_zero (p : ℝ × ℝ × ℝ × ℝ) (ux mx : ℝ) : jetDx 0 p ux mx = 0 :=
  jetDx_const 0 p ux mx
private lemma jetDt_linT (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ut mt : ℝ) :
    jetDt (fun r ↦ c * r.1) p ut mt = c := by
  rw [jetDt_apply, pT_linT, pU_zero_of_indep (fun _ ↦ rfl), pM_zero_of_indep (fun _ ↦ rfl)]; ring
private lemma jetDx_linT (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ux mx : ℝ) :
    jetDx (fun r ↦ c * r.1) p ux mx = 0 := by
  rw [jetDx_apply, pX_zero_of_indep (fun _ ↦ rfl), pU_zero_of_indep (fun _ ↦ rfl),
    pM_zero_of_indep (fun _ ↦ rfl)]; ring
private lemma jetDt_linX (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ut mt : ℝ) :
    jetDt (fun r ↦ c * r.2.1) p ut mt = 0 := by
  rw [jetDt_apply, pT_zero_of_indep (fun _ ↦ rfl), pU_zero_of_indep (fun _ ↦ rfl),
    pM_zero_of_indep (fun _ ↦ rfl)]; ring
private lemma jetDx_linX (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ux mx : ℝ) :
    jetDx (fun r ↦ c * r.2.1) p ux mx = c := by
  rw [jetDx_apply, pX_linX, pU_zero_of_indep (fun _ ↦ rfl), pM_zero_of_indep (fun _ ↦ rfl)]; ring
private lemma jetDt_linU (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ut mt : ℝ) :
    jetDt (fun r ↦ c * r.2.2.1) p ut mt = c * ut := by
  rw [jetDt_apply, pT_zero_of_indep (fun _ ↦ rfl), pU_linU, pM_zero_of_indep (fun _ ↦ rfl)]; ring
private lemma jetDx_linU (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ux mx : ℝ) :
    jetDx (fun r ↦ c * r.2.2.1) p ux mx = c * ux := by
  rw [jetDx_apply, pX_zero_of_indep (fun _ ↦ rfl), pU_linU, pM_zero_of_indep (fun _ ↦ rfl)]; ring
private lemma jetDx_linM (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ux mx : ℝ) :
    jetDx (fun r ↦ c * r.2.2.2) p ux mx = c * mx := by
  rw [jetDx_apply, pX_zero_of_indep (fun _ ↦ rfl), pU_zero_of_indep (fun _ ↦ rfl), pM_linM]; ring

private lemma isConservationLaw_congr {Tt₁ Tt₂ Tx₁ Tx₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (ht : ∀ q ∈ U, Tt₁ q = Tt₂ q) (hx : ∀ q ∈ U, Tx₁ q = Tx₂ q)
    (hcl : IsConservationLaw Tt₁ Tx₁ U) : IsConservationLaw Tt₂ Tx₂ U := by
  rw [isConservationLaw_iff] at hcl ⊢
  intro q hq
  have h1 : pt Tt₂ q = pt Tt₁ q := by
    rw [pt_def, pt_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    have hcont : Continuous (fun t' : ℝ ↦ (t', q.2)) := continuous_id.prodMk continuous_const
    exact Filter.eventually_of_mem (hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hq))
      fun t' ht' ↦ (ht (t', q.2) ht').symm
  have h2 : px Tx₂ q = px Tx₁ q := by
    rw [px_def, px_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    have hcont : Continuous (fun x' : ℝ ↦ (q.1, x')) := continuous_const.prodMk continuous_id
    exact Filter.eventually_of_mem (hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hq))
      fun x' hx' ↦ (hx (q.1, x') hx').symm
  rw [h1, h2]
  exact hcl q hq

private lemma rpow_sub_one_mul_self {x p : ℝ} (hx : 0 < x) :
    x * x ^ (p - 1) = x ^ p := by
  have h : x ^ (1 : ℝ) * x ^ (p - 1) = x ^ (1 + (p - 1)) := (Real.rpow_add hx 1 (p - 1)).symm
  rw [Real.rpow_one, add_sub_cancel] at h
  exact h

private lemma rpow_add_one_eq_mul {x γ : ℝ} (hx : 0 < x) :
    x ^ (γ + 1) = x * x ^ γ := by
  rw [Real.rpow_add hx, Real.rpow_one, mul_comm]

private lemma diffAt_of_isSmoothGenerator {X : PointGenerator} {p : ℝ × ℝ × ℝ × ℝ}
    (hX : IsSmoothGenerator 3 Set.univ X) :
    DifferentiableAt ℝ X.ξt p ∧ DifferentiableAt ℝ X.ξx p ∧
      DifferentiableAt ℝ X.ηu p ∧ DifferentiableAt ℝ X.ηm p := by
  rw [isSmoothGenerator_iff] at hX
  exact ⟨(hX.1.contDiffAt Filter.univ_mem).differentiableAt (by simp),
    (hX.2.1.contDiffAt Filter.univ_mem).differentiableAt (by simp),
    (hX.2.2.1.contDiffAt Filter.univ_mem).differentiableAt (by simp),
    (hX.2.2.2.contDiffAt Filter.univ_mem).differentiableAt (by simp)⟩

private lemma divSymResidual_smul_add {ε : ℝ} {H F : ℝ → ℝ} {X Y : PointGenerator}
    {c₁ c₂ : ℝ} {p : ℝ × ℝ × ℝ × ℝ} {ut mt ux mx : ℝ}
    (hX : DifferentiableAt ℝ X.ξt p ∧ DifferentiableAt ℝ X.ξx p ∧
      DifferentiableAt ℝ X.ηu p ∧ DifferentiableAt ℝ X.ηm p)
    (hY : DifferentiableAt ℝ Y.ξt p ∧ DifferentiableAt ℝ Y.ξx p ∧
      DifferentiableAt ℝ Y.ηu p ∧ DifferentiableAt ℝ Y.ηm p) :
    divSymResidual ε H F (c₁ • X + c₂ • Y) 0 0 p ut mt ux mx =
      c₁ * divSymResidual ε H F X 0 0 p ut mt ux mx +
      c₂ * divSymResidual ε H F Y 0 0 p ut mt ux mx := by
  have hpT : ∀ {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ}, DifferentiableAt ℝ g₁ p → DifferentiableAt ℝ g₂ p →
      pT (c₁ • g₁ + c₂ • g₂) p = c₁ * pT g₁ p + c₂ * pT g₂ p := fun {g₁ g₂} h1 h2 ↦ by
    rw [pT_eq_fderiv ((h1.const_smul c₁).add (h2.const_smul c₂)), pT_eq_fderiv h1, pT_eq_fderiv h2,
      fderiv_add (h1.const_smul c₁) (h2.const_smul c₂), fderiv_const_smul h1, fderiv_const_smul h2]
    simp
  have hpX : ∀ {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ}, DifferentiableAt ℝ g₁ p → DifferentiableAt ℝ g₂ p →
      pX (c₁ • g₁ + c₂ • g₂) p = c₁ * pX g₁ p + c₂ * pX g₂ p := fun {g₁ g₂} h1 h2 ↦ by
    rw [pX_eq_fderiv ((h1.const_smul c₁).add (h2.const_smul c₂)), pX_eq_fderiv h1, pX_eq_fderiv h2,
      fderiv_add (h1.const_smul c₁) (h2.const_smul c₂), fderiv_const_smul h1, fderiv_const_smul h2]
    simp
  have hpU : ∀ {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ}, DifferentiableAt ℝ g₁ p → DifferentiableAt ℝ g₂ p →
      pU (c₁ • g₁ + c₂ • g₂) p = c₁ * pU g₁ p + c₂ * pU g₂ p := fun {g₁ g₂} h1 h2 ↦ by
    rw [pU_eq_fderiv ((h1.const_smul c₁).add (h2.const_smul c₂)), pU_eq_fderiv h1, pU_eq_fderiv h2,
      fderiv_add (h1.const_smul c₁) (h2.const_smul c₂), fderiv_const_smul h1, fderiv_const_smul h2]
    simp
  have hpM : ∀ {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ}, DifferentiableAt ℝ g₁ p → DifferentiableAt ℝ g₂ p →
      pM (c₁ • g₁ + c₂ • g₂) p = c₁ * pM g₁ p + c₂ * pM g₂ p := fun {g₁ g₂} h1 h2 ↦ by
    rw [pM_eq_fderiv ((h1.const_smul c₁).add (h2.const_smul c₂)), pM_eq_fderiv h1, pM_eq_fderiv h2,
      fderiv_add (h1.const_smul c₁) (h2.const_smul c₂), fderiv_const_smul h1, fderiv_const_smul h2]
    simp
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    jetDt_zero, jetDx_zero]
  simp only [jetDt_apply, jetDx_apply,
    add_ξt, add_ξx, add_ηu, add_ηm, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hpT hX.1 hY.1, hpT hX.2.1 hY.2.1, hpT hX.2.2.1 hY.2.2.1,
    hpX hX.1 hY.1, hpX hX.2.1 hY.2.1, hpX hX.2.2.1 hY.2.2.1, hpX hX.2.2.2 hY.2.2.2,
    hpU hX.1 hY.1, hpU hX.2.1 hY.2.1, hpU hX.2.2.1 hY.2.2.1, hpU hX.2.2.2 hY.2.2.2,
    hpM hX.1 hY.1, hpM hX.2.1 hY.2.1, hpM hX.2.2.1 hY.2.2.1, hpM hX.2.2.2 hY.2.2.2]
  ring

/-! ### Part 1: Variational and Divergence Symmetry Classification -/

/-! #### 1.1 Basic Translation and Shift Generators (Section 5.1.1) -/

/-- Time translation `X_1 = ∂_t` is a variational symmetry for arbitrary `H` and `F`. -/
theorem isVariationalSymmetry_genX1 (ε : ℝ) (H F : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ) :
    IsVariationalSymmetry ε H F Ω I_H genX1 := by
  rw [isVariationalSymmetry_iff, isDivergenceSymmetry_iff]
  refine ⟨isSmoothGenerator_genX1 Ω, contDiffOn_const, contDiffOn_const, ?_⟩
  intro p _ ux _ ut mt mx
  have hξt : genX1.ξt = fun _ ↦ (1 : ℝ) := funext genX1_ξt
  have hξx : genX1.ξx = fun _ ↦ (0 : ℝ) := funext genX1_ξx
  have hηu : genX1.ηu = fun _ ↦ (0 : ℝ) := funext genX1_ηu
  have hηm : genX1.ηm = fun _ ↦ (0 : ℝ) := funext genX1_ηm
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    jetDt_zero, jetDx_zero, hξt, hξx, hηu, hηm, jetDt_const, jetDx_const]
  ring

/-- Space translation `X_2 = ∂_x` is a variational symmetry for arbitrary `H` and `F`. -/
theorem isVariationalSymmetry_genX2 (ε : ℝ) (H F : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ) :
    IsVariationalSymmetry ε H F Ω I_H genX2 := by
  rw [isVariationalSymmetry_iff, isDivergenceSymmetry_iff]
  refine ⟨isSmoothGenerator_genX2 Ω, contDiffOn_const, contDiffOn_const, ?_⟩
  intro p _ ux _ ut mt mx
  have hξt : genX2.ξt = fun _ ↦ (0 : ℝ) := funext genX2_ξt
  have hξx : genX2.ξx = fun _ ↦ (1 : ℝ) := funext genX2_ξx
  have hηu : genX2.ηu = fun _ ↦ (0 : ℝ) := funext genX2_ηu
  have hηm : genX2.ηm = fun _ ↦ (0 : ℝ) := funext genX2_ηm
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    jetDt_zero, jetDx_zero, hξt, hξx, hηu, hηm, jetDt_const, jetDx_const]
  ring

/-- Value-function shift `X_3 = ∂_u` is a variational symmetry for arbitrary `H` and `F`. -/
theorem isVariationalSymmetry_genX3 (ε : ℝ) (H F : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ) :
    IsVariationalSymmetry ε H F Ω I_H genX3 := by
  rw [isVariationalSymmetry_iff, isDivergenceSymmetry_iff]
  refine ⟨isSmoothGenerator_genX3 Ω, contDiffOn_const, contDiffOn_const, ?_⟩
  intro p _ ux _ ut mt mx
  have hξt : genX3.ξt = fun _ ↦ (0 : ℝ) := funext genX3_ξt
  have hξx : genX3.ξx = fun _ ↦ (0 : ℝ) := funext genX3_ξx
  have hηu : genX3.ηu = fun _ ↦ (1 : ℝ) := funext genX3_ηu
  have hηm : genX3.ηm = fun _ ↦ (0 : ℝ) := funext genX3_ηm
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    jetDt_zero, jetDx_zero, hξt, hξx, hηu, hηm, jetDt_const, jetDx_const]
  ring

/-! #### 1.2 Logarithmic Coupling `f(m) = α ln m` (Section 5.1.2) -/

/-- For `F(m) = α (m ln m - m)` and `m > 0`, the generator `X_f = α t ∂_u - m ∂_m` scales the MFG
Lagrangian by `-1`: `divSymResidual ... (genXf α) 0 0 = -L`. -/
theorem divSymResidual_genXf_eq_neg_lagrangian (ε α : ℝ) (H : ℝ → ℝ)
    {p : ℝ × ℝ × ℝ × ℝ} (hm : 0 < p.2.2.2) (ut mt ux mx : ℝ) :
    divSymResidual ε H (fun m ↦ α * (m * Real.log m - m)) (genXf α) 0 0 p ut mt ux mx =
      -mfgLagrangian ε H (fun m ↦ α * (m * Real.log m - m))
        p.1 p.2.1 p.2.2.1 p.2.2.2 ut mt ux mx := by
  have hξt : (genXf α).ξt = fun _ ↦ (0 : ℝ) := funext (genXf_ξt α)
  have hξx : (genXf α).ξx = fun _ ↦ (0 : ℝ) := funext (genXf_ξx α)
  have hηu : (genXf α).ηu = fun q ↦ α * q.1 := funext (genXf_ηu α)
  have hηm : (genXf α).ηm = fun q ↦ (-1 : ℝ) * q.2.2.2 :=
    funext fun q ↦ by rw [genXf_ηm]; ring
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, jetDt_zero, jetDx_zero, hξt, hξx, hηu, hηm,
    jetDt_const, jetDx_const, jetDt_linT, jetDx_linT, jetDx_linM, (hasDerivAt_logF hm).deriv]
  ring

/-- For `ε ≠ 0`, `m > 0` at `p₀ ∈ Ω`, and distinct `ux₁ ≠ ux₂ ∈ I_H`, `X_f` is neither a
variational nor a divergence symmetry of the logarithmic-coupling MFG Lagrangian. -/
theorem not_isDivergenceSymmetry_genXf {ε α : ℝ} {H : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} {p₀ : ℝ × ℝ × ℝ × ℝ} {ux₁ ux₂ : ℝ}
    (hε : ε ≠ 0) (hp₀ : p₀ ∈ Ω) (hm₀ : 0 < p₀.2.2.2)
    (hux₁ : ux₁ ∈ I_H) (hux₂ : ux₂ ∈ I_H) (hne : ux₁ ≠ ux₂) :
    ¬ ∃ Vt Vx, IsDivergenceSymmetry ε H (fun m ↦ α * (m * Real.log m - m)) Ω I_H
      (genXf α) Vt Vx :=
  not_isDivergenceSymmetry_of_scale_lagrangian (c := -1) (Wt := 0) (Wx := 0)
    hε (by norm_num) hp₀ hux₁ hux₂ hne
    (fun ux _ ut mt mx ↦ by
      rw [divSymResidual_genXf_eq_neg_lagrangian ε α H hm₀ ut mt ux mx]; ring)

/-! #### 1.3 Power Hamiltonian `H(z) = z^p / p` and Power Coupling `f(m) = α m^γ` -/

/-- Exact divergence-symmetry residual of `X_4^a` for `H(z) = z^p / p` and
`F(m) = (α / (γ + 1)) m^{γ + 1}` (`γ ≠ 0, -1`, `p ≠ 0`): the generator scales the MFG Lagrangian
by `2p - 3 - p / γ`. -/
theorem divSymResidual_genXa4_eq_scale {ε p γ α : ℝ} {q : ℝ × ℝ × ℝ × ℝ} {ut mt ux mx : ℝ}
    (hp : p ≠ 0) (hγ0 : γ ≠ 0) (hγ1 : γ + 1 ≠ 0) (hm : 0 < q.2.2.2) (hux : 0 < ux) :
    divSymResidual ε (fun z ↦ z ^ p / p) (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1))
        (genXa4 p γ) 0 0 q ut mt ux mx =
      (2 * p - 3 - p / γ) *
        mfgLagrangian ε (fun z ↦ z ^ p / p) (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1))
          q.1 q.2.1 q.2.2.1 q.2.2.2 ut mt ux mx := by
  have hξt : (genXa4 p γ).ξt = fun r ↦ 2 * (p - 1) * r.1 := funext (genXa4_ξt p γ)
  have hξx : (genXa4 p γ).ξx = fun r ↦ (p - 1) * r.2.1 := funext (genXa4_ξx p γ)
  have hηu : (genXa4 p γ).ηu = fun r ↦ (p - 2) * r.2.2.1 := funext (genXa4_ηu p γ)
  have hηm : (genXa4 p γ).ηm = fun r ↦ -(p / γ) * r.2.2.2 := funext (genXa4_ηm p γ)
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, jetDt_zero, jetDx_zero, hξt, hξx, hηu, hηm,
    jetDt_linT, jetDx_linT, jetDt_linX, jetDx_linX, jetDt_linU, jetDx_linU, jetDx_linM,
    deriv_powerH hux hp, (hasDerivAt_const_mul_rpow hm hγ1).deriv]
  have hγsub : γ + 1 - 1 = γ := by ring
  rw [hγsub, rpow_add_one_eq_mul hm]
  have hstep : ((p - 2) * ux - ut * 0 - ux * (p - 1)) * (ε * mx + q.2.2.2 * ux ^ (p - 1)) =
      -ux * (ε * mx) - q.2.2.2 * (ux * ux ^ (p - 1)) := by ring
  rw [hstep, rpow_sub_one_mul_self hux]
  field_simp [hp, hγ0, hγ1]
  ring

/-- At `γ = -1` (where `F(m) = α ln m`), `X_4^a` satisfies
`divSymResidual ... (genXa4 p (-1)) (fun r ↦ -α * p * r.1) 0 = 3(p - 1) L`. -/
theorem divSymResidual_genXa4_neg_one_eq_scale {ε p α : ℝ} {q : ℝ × ℝ × ℝ × ℝ}
    {ut mt ux mx : ℝ} (hp : p ≠ 0) (hm : 0 < q.2.2.2) (hux : 0 < ux) :
    divSymResidual ε (fun z ↦ z ^ p / p) (fun m ↦ α * Real.log m)
        (genXa4 p (-1)) (fun r ↦ -α * p * r.1) 0 q ut mt ux mx =
      (3 * (p - 1)) *
        mfgLagrangian ε (fun z ↦ z ^ p / p) (fun m ↦ α * Real.log m)
          q.1 q.2.1 q.2.2.1 q.2.2.2 ut mt ux mx := by
  have hξt : (genXa4 p (-1)).ξt = fun r ↦ 2 * (p - 1) * r.1 := funext (genXa4_ξt p (-1))
  have hξx : (genXa4 p (-1)).ξx = fun r ↦ (p - 1) * r.2.1 := funext (genXa4_ξx p (-1))
  have hηu : (genXa4 p (-1)).ηu = fun r ↦ (p - 2) * r.2.2.1 := funext (genXa4_ηu p (-1))
  have hηm : (genXa4 p (-1)).ηm = fun r ↦ -(p / -1) * r.2.2.2 := funext (genXa4_ηm p (-1))
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, jetDx_zero, hξt, hξx, hηu, hηm,
    jetDt_linT, jetDx_linT, jetDt_linX, jetDx_linX, jetDt_linU, jetDx_linU, jetDx_linM,
    deriv_powerH hux hp, (hasDerivAt_alpha_log hm).deriv]
  have hstep : ((p - 2) * ux - ut * 0 - ux * (p - 1)) * (ε * mx + q.2.2.2 * ux ^ (p - 1)) =
      -ux * (ε * mx) - q.2.2.2 * (ux * ux ^ (p - 1)) := by ring
  rw [hstep, rpow_sub_one_mul_self hux]
  field_simp [hp, hm.ne']
  ring

/-- For `p ≠ 0, 1, 3/2` and `γ_* = p / (2p - 3)`, the specialized generator `Y_4^a` is a
variational symmetry of the power-Hamiltonian / power-coupling MFG Lagrangian. -/
theorem isVariationalSymmetry_genYa4 {ε p α : ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp32 : 2 * p - 3 ≠ 0)
    (hΩm : ∀ q ∈ Ω, 0 < q.2.2.2) (hIH : ∀ z ∈ I_H, 0 < z) :
    let γstar := p / (2 * p - 3)
    IsVariationalSymmetry ε (fun z ↦ z ^ p / p)
      (fun m ↦ (α / (γstar + 1)) * m ^ (γstar + 1)) Ω I_H (genYa4 p) := by
  intro γstar
  have hγ0 : γstar ≠ 0 := div_ne_zero hp0 hp32
  have hγ1 : γstar + 1 ≠ 0 := by
    have hcalc : γstar + 1 = 3 * (p - 1) / (2 * p - 3) := by
      dsimp only [γstar]
      rw [div_add_one hp32]
      congr 1; ring
    rw [hcalc]
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp1)) hp32
  rw [isVariationalSymmetry_iff, isDivergenceSymmetry_iff]
  refine ⟨isSmoothGenerator_genYa4 p Ω, contDiffOn_const, contDiffOn_const, ?_⟩
  intro q hq ux hux ut mt mx
  rw [← genXa4_eq_genYa4 hp0, divSymResidual_genXa4_eq_scale hp0 hγ0 hγ1 (hΩm q hq) (hIH ux hux)]
  have hzero : 2 * p - 3 - p / γstar = 0 := by
    dsimp only [γstar]; field_simp [hp0, hp32]; ring
  rw [hzero, zero_mul]

/-- Complete divergence-symmetry characterization for `X_4^a` (`ε ≠ 0`, `p ≠ 0, 1`, `γ ≠ 0, -1`):
`X_4^a` admits gauge potentials making it a divergence symmetry if and only if
`2p - 3 ≠ 0` and `γ = p / (2p - 3)`. -/
theorem isDivergenceSymmetry_genXa4_iff {ε p γ α : ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} {ux₁ ux₂ : ℝ}
    (hε : ε ≠ 0) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hγ0 : γ ≠ 0) (hγ1 : γ + 1 ≠ 0)
    (hΩm : ∀ q ∈ Ω, 0 < q.2.2.2) (hIH : ∀ z ∈ I_H, 0 < z)
    (hq₀ : q₀ ∈ Ω) (hux₁ : ux₁ ∈ I_H) (hux₂ : ux₂ ∈ I_H) (hne : ux₁ ≠ ux₂) :
    (∃ Vt Vx, IsDivergenceSymmetry ε (fun z ↦ z ^ p / p)
        (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1)) Ω I_H (genXa4 p γ) Vt Vx) ↔
      (2 * p - 3 ≠ 0 ∧ γ = p / (2 * p - 3)) := by
  constructor
  · intro hex
    by_cases hcoeff : 2 * p - 3 - p / γ = 0
    · have hp32 : 2 * p - 3 ≠ 0 := by
        intro h0
        have : p / γ = 0 := by linarith
        exact div_ne_zero hp0 hγ0 this
      refine ⟨hp32, ?_⟩
      field_simp [hγ0, hp32] at hcoeff ⊢
      linarith
    · exfalso
      exact not_isDivergenceSymmetry_of_scale_lagrangian (Wt := 0) (Wx := 0)
        hε hcoeff hq₀ hux₁ hux₂ hne
        (fun ux hux ut mt mx ↦
          divSymResidual_genXa4_eq_scale hp0 hγ0 hγ1 (hΩm q₀ hq₀) (hIH ux hux)) hex
  · rintro ⟨hp32, rfl⟩
    refine ⟨0, 0, ?_⟩
    rw [genXa4_eq_genYa4 hp0]
    exact isVariationalSymmetry_iff.mp
      (isVariationalSymmetry_genYa4 (ε := ε) (α := α) hp0 hp1 hp32 hΩm hIH)

/-- Singular exponent `p = 3/2` obstruction: for `H(z) = (2/3) z^{3/2}` and any nonzero power
exponent `γ ≠ 0` (`γ ≠ -1`), no nonzero scalar multiple `c • X_4^a(3/2, γ)` is a divergence
symmetry. -/
theorem not_isDivergenceSymmetry_genXa4_three_halves {ε γ α c : ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} {ux₁ ux₂ : ℝ}
    (hε : ε ≠ 0) (hγ0 : γ ≠ 0) (hγ1 : γ + 1 ≠ 0) (hc : c ≠ 0)
    (hΩm : ∀ q ∈ Ω, 0 < q.2.2.2) (hIH : ∀ z ∈ I_H, 0 < z)
    (hq₀ : q₀ ∈ Ω) (hux₁ : ux₁ ∈ I_H) (hux₂ : ux₂ ∈ I_H) (hne : ux₁ ≠ ux₂) :
    ¬ ∃ Vt Vx, IsDivergenceSymmetry ε (fun z ↦ z ^ ((3 : ℝ) / 2) / ((3 : ℝ) / 2))
      (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1)) Ω I_H (c • genXa4 (3 / 2) γ) Vt Vx := by
  have hp0 : (3 : ℝ) / 2 ≠ 0 := by norm_num
  have hscale_c : c * (2 * ((3 : ℝ) / 2) - 3 - ((3 : ℝ) / 2) / γ) ≠ 0 := by
    have hinner : 2 * ((3 : ℝ) / 2) - 3 - ((3 : ℝ) / 2) / γ = -(((3 : ℝ) / 2) / γ) := by ring
    rw [hinner]
    exact mul_ne_zero hc (neg_ne_zero.mpr (div_ne_zero hp0 hγ0))
  refine not_isDivergenceSymmetry_of_scale_lagrangian (Wt := 0) (Wx := 0)
    hε hscale_c hq₀ hux₁ hux₂ hne ?_
  intro ux hux ut mt mx
  have hsmul : c • genXa4 (3 / 2) γ = c • genXa4 (3 / 2) γ + (0 : ℝ) • genX1 := by simp
  rw [hsmul, divSymResidual_smul_add
    (diffAt_of_isSmoothGenerator (isSmoothGenerator_genXa4 (3 / 2) γ Set.univ))
    (diffAt_of_isSmoothGenerator (isSmoothGenerator_genX1 Set.univ)),
    zero_mul, add_zero, divSymResidual_genXa4_eq_scale hp0 hγ0 hγ1 (hΩm q₀ hq₀) (hIH ux hux)]
  ring

/-! #### 1.4 Exponential Hamiltonian `H(z) = exp(k z) / k` and Power Coupling -/

/-- Exact residual of `X_4^b` modulo gauge `V^t = 0, V^x = -(ε/k) m`:
it scales the MFG Lagrangian by `2 - 1 / γ`. -/
theorem divSymResidual_genXb4_eq_scale {ε k γ α : ℝ} {q : ℝ × ℝ × ℝ × ℝ} {ut mt ux mx : ℝ}
    (hk : k ≠ 0) (hγ0 : γ ≠ 0) (hγ1 : γ + 1 ≠ 0) (hm : 0 < q.2.2.2) :
    divSymResidual ε (fun z ↦ Real.exp (k * z) / k) (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1))
        (genXb4 k γ) 0 (fun r ↦ -(ε / k) * r.2.2.2) q ut mt ux mx =
      (2 - 1 / γ) *
        mfgLagrangian ε (fun z ↦ Real.exp (k * z) / k) (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1))
          q.1 q.2.1 q.2.2.1 q.2.2.2 ut mt ux mx := by
  have hξt : (genXb4 k γ).ξt = fun r ↦ 2 * r.1 := funext (genXb4_ξt k γ)
  have hξx : (genXb4 k γ).ξx = fun r ↦ (1 : ℝ) * r.2.1 :=
    funext fun r ↦ by rw [genXb4_ξx, one_mul]
  have hηu : (genXb4 k γ).ηu = fun r ↦ r.2.2.1 - r.2.1 / k := funext (genXb4_ηu k γ)
  have hηm : (genXb4 k γ).ηm = fun r ↦ -(1 / γ) * r.2.2.2 := funext (genXb4_ηm k γ)
  have hpu : pU (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.2.2.1 - r.2.1 / k) q = 1 := by
    have h : HasDerivAt (fun x ↦ x - q.2.1 / k) (1 - 0) q.2.2.1 :=
      (hasDerivAt_id q.2.2.1).sub (hasDerivAt_const _ _)
    rw [pU_eq_of_hasDerivAt (g := fun r ↦ r.2.2.1 - r.2.1 / k) h, sub_zero]
  have hpx : pX (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.2.2.1 - r.2.1 / k) q = -(1 / k) := by
    have h : HasDerivAt (fun x ↦ q.2.2.1 - x / k) (0 - 1 / k) q.2.1 :=
      (hasDerivAt_const q.2.1 q.2.2.1).sub ((hasDerivAt_id q.2.1).div_const k)
    rw [pX_eq_of_hasDerivAt (g := fun r ↦ r.2.2.1 - r.2.1 / k) h, zero_sub]
  have hdt_ηu : jetDt (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.2.2.1 - r.2.1 / k) q ut mt = ut := by
    rw [jetDt_apply, pT_zero_of_indep (fun _ ↦ rfl), hpu, pM_zero_of_indep (fun _ ↦ rfl)]; ring
  have hdx_ηu : jetDx (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.2.2.1 - r.2.1 / k) q ux mx = -1 / k + ux := by
    rw [jetDx_apply, hpx, hpu, pM_zero_of_indep (fun _ ↦ rfl)]; ring
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, jetDt_zero, hξt, hξx, hηu, hηm,
    jetDt_linT, jetDx_linT, jetDt_linX, jetDx_linX, jetDx_linM, hdt_ηu, hdx_ηu,
    deriv_expH hk, (hasDerivAt_const_mul_rpow hm hγ1).deriv]
  have hγsub : γ + 1 - 1 = γ := by ring
  rw [hγsub, rpow_add_one_eq_mul hm]
  field_simp [hk, hγ0, hγ1]
  ring

/-- For `k ≠ 0`, `Y_4^b` is a divergence symmetry of the exponential-Hamiltonian MFG Lagrangian
with `F(m) = (2α / 3) m^{3/2}` and gauge potentials `V^t = 0`, `V^x = -(ε / k) m`. -/
theorem isDivergenceSymmetry_genYb4 {ε k α : ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    (hk : k ≠ 0) (hΩm : ∀ q ∈ Ω, 0 < q.2.2.2) :
    IsDivergenceSymmetry ε (fun z ↦ Real.exp (k * z) / k)
      (fun m ↦ (2 * α / 3) * m ^ ((3 : ℝ) / 2)) Ω I_H (genYb4 k)
      0 (fun r ↦ -(ε / k) * r.2.2.2) := by
  rw [isDivergenceSymmetry_iff]
  refine ⟨isSmoothGenerator_genYb4 k Ω, contDiffOn_const,
    ((contDiff_const.mul contDiff_coordM).of_le (by simp)).contDiffOn, ?_⟩
  intro q hq ux _ ut mt mx
  have hF : (fun m : ℝ ↦ (2 * α / 3) * m ^ ((3 : ℝ) / 2)) =
      fun m ↦ (α / ((1 : ℝ) / 2 + 1)) * m ^ ((1 : ℝ) / 2 + 1) := by
    ext m
    have hc : 2 * α / 3 = α / ((1 : ℝ) / 2 + 1) := by ring
    have he : (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 := by norm_num
    rw [hc, he]
  rw [hF, ← genXb4_eq_genYb4 k,
    divSymResidual_genXb4_eq_scale hk (by norm_num) (by norm_num) (hΩm q hq)]
  ring

/-- Complete divergence-symmetry characterization for `X_4^b` (`ε ≠ 0`, `k ≠ 0`, `γ ≠ 0, -1`):
`X_4^b` is a divergence symmetry if and only if `γ = 1/2`. -/
theorem isDivergenceSymmetry_genXb4_iff {ε k γ α : ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} {ux₁ ux₂ : ℝ}
    (hε : ε ≠ 0) (hk : k ≠ 0) (hγ0 : γ ≠ 0) (hγ1 : γ + 1 ≠ 0)
    (hΩm : ∀ q ∈ Ω, 0 < q.2.2.2)
    (hq₀ : q₀ ∈ Ω) (hux₁ : ux₁ ∈ I_H) (hux₂ : ux₂ ∈ I_H) (hne : ux₁ ≠ ux₂) :
    (∃ Vt Vx, IsDivergenceSymmetry ε (fun z ↦ Real.exp (k * z) / k)
        (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1)) Ω I_H (genXb4 k γ) Vt Vx) ↔
      γ = 1 / 2 := by
  constructor
  · intro hex
    by_cases hcoeff : 2 - 1 / γ = 0
    · field_simp [hγ0] at hcoeff
      linarith
    · exfalso
      exact not_isDivergenceSymmetry_of_scale_lagrangian
        (Wt := 0) (Wx := fun r ↦ -(ε / k) * r.2.2.2)
        hε hcoeff hq₀ hux₁ hux₂ hne
        (fun ux _ ut mt mx ↦
          divSymResidual_genXb4_eq_scale hk hγ0 hγ1 (hΩm q₀ hq₀)) hex
  · rintro rfl
    refine ⟨0, fun r ↦ -(ε / k) * r.2.2.2, ?_⟩
    have hF : (fun m : ℝ ↦ (α / ((1 : ℝ) / 2 + 1)) * m ^ ((1 : ℝ) / 2 + 1)) =
        fun m ↦ (2 * α / 3) * m ^ ((3 : ℝ) / 2) := by
      ext m
      have hc : α / ((1 : ℝ) / 2 + 1) = 2 * α / 3 := by ring
      have he : (1 : ℝ) / 2 + 1 = (3 : ℝ) / 2 := by norm_num
      rw [hc, he]
    rw [hF, genXb4_eq_genYb4 k]
    exact isDivergenceSymmetry_genYb4 hk hΩm

/-! #### 1.5 Quadratic Hamiltonian `H(z) = z^2 / 2` (Section 5.2(c)) -/

/-- Galilean boost `X^c = t ∂_x - x ∂_u` is a divergence symmetry for `H(z) = z^2 / 2` and
arbitrary `F`, with gauge potentials `V^t = 0` and `V^x = -ε m`. -/
theorem isDivergenceSymmetry_genXc (ε : ℝ) (F : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ) :
    IsDivergenceSymmetry ε (fun z ↦ z ^ 2 / 2) F Ω I_H genXc
      0 (fun r ↦ -ε * r.2.2.2) := by
  rw [isDivergenceSymmetry_iff]
  refine ⟨isSmoothGenerator_genXc Ω, contDiffOn_const,
    ((contDiff_const.mul contDiff_coordM).of_le (by simp)).contDiffOn, ?_⟩
  intro q _ ux _ ut mt mx
  have hξt : genXc.ξt = fun _ ↦ (0 : ℝ) := funext genXc_ξt
  have hξx : genXc.ξx = fun r ↦ (1 : ℝ) * r.1 := funext fun r ↦ by rw [genXc_ξx, one_mul]
  have hηu : genXc.ηu = fun r ↦ (-1 : ℝ) * r.2.1 := funext fun r ↦ by rw [genXc_ηu]; ring
  have hηm : genXc.ηm = fun _ ↦ (0 : ℝ) := funext genXc_ηm
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, jetDt_zero, hξt, hξx, hηu, hηm,
    jetDt_const, jetDx_const, jetDt_linT, jetDx_linT, jetDt_linX, jetDx_linX, jetDx_linM,
    deriv_quadH]
  ring

/-- Scaling generator `X_4^c = 2t ∂_t + x ∂_x - m ∂_m` is a variational symmetry for
`H(z) = z^2 / 2` and `F(m) = (α / 3) m^3`. -/
theorem isVariationalSymmetry_genXc4 (ε α : ℝ)
    (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ) :
    IsVariationalSymmetry ε (fun z ↦ z ^ 2 / 2) (fun m ↦ (α / 3) * m ^ 3) Ω I_H genXc4 := by
  rw [isVariationalSymmetry_iff, isDivergenceSymmetry_iff]
  refine ⟨isSmoothGenerator_genXc4 Ω, contDiffOn_const, contDiffOn_const, ?_⟩
  intro q _ ux _ ut mt mx
  have hξt : genXc4.ξt = fun r ↦ 2 * r.1 := funext genXc4_ξt
  have hξx : genXc4.ξx = fun r ↦ (1 : ℝ) * r.2.1 := funext fun r ↦ by rw [genXc4_ξx, one_mul]
  have hηu : genXc4.ηu = fun _ ↦ (0 : ℝ) := funext genXc4_ηu
  have hηm : genXc4.ηm = fun r ↦ (-1 : ℝ) * r.2.2.2 := funext fun r ↦ by rw [genXc4_ηm]; ring
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, jetDt_zero, jetDx_zero, hξt, hξx, hηu, hηm,
    jetDt_const, jetDx_const, jetDt_linT, jetDx_linT, jetDt_linX, jetDx_linX, jetDx_linM,
    deriv_quadH, (hasDerivAt_cubeF α q.2.2.2).deriv]
  ring

/-- Projective generator `X_5^c = t^2 ∂_t + t x ∂_x + (-x^2/2 + ε t) ∂_u - t m ∂_m` is a
divergence symmetry for `H(z) = z^2 / 2` and `F(m) = (α / 3) m^3`, with gauge potentials
`V^t = 0` and `V^x = -ε x m`. -/
theorem isDivergenceSymmetry_genXc5 (ε α : ℝ)
    (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ) :
    IsDivergenceSymmetry ε (fun z ↦ z ^ 2 / 2) (fun m ↦ (α / 3) * m ^ 3) Ω I_H (genXc5 ε)
      0 (fun r ↦ -ε * r.2.1 * r.2.2.2) := by
  rw [isDivergenceSymmetry_iff]
  refine ⟨isSmoothGenerator_genXc5 ε Ω, contDiffOn_const,
    (((contDiff_const.mul contDiff_coordX).mul contDiff_coordM).of_le (by simp)).contDiffOn, ?_⟩
  intro q _ ux _ ut mt mx
  have hξt : (genXc5 ε).ξt = fun r ↦ r.1 ^ 2 := funext (genXc5_ξt ε)
  have hξx : (genXc5 ε).ξx = fun r ↦ r.1 * r.2.1 := funext (genXc5_ξx ε)
  have hηu : (genXc5 ε).ηu = fun r ↦ -(r.2.1 ^ 2 / 2) + ε * r.1 := funext (genXc5_ηu ε)
  have hηm : (genXc5 ε).ηm = fun r ↦ -r.1 * r.2.2.2 := funext (genXc5_ηm ε)
  have hdt_ξt : jetDt (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.1 ^ 2) q ut mt = 2 * q.1 := by
    have hpt : pT (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.1 ^ 2) q = 2 * q.1 := by
      have h : HasDerivAt (fun t' ↦ t' ^ 2) (2 * q.1) q.1 := by
        convert hasDerivAt_pow 2 q.1 using 1; ring
      exact pT_eq_of_hasDerivAt (g := fun r ↦ r.1 ^ 2) h
    rw [jetDt_apply, hpt, pU_zero_of_indep (fun _ ↦ rfl), pM_zero_of_indep (fun _ ↦ rfl)]; ring
  have hdx_ξt : jetDx (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.1 ^ 2) q ux mx = 0 := by
    rw [jetDx_apply, pX_zero_of_indep (fun _ ↦ rfl), pU_zero_of_indep (fun _ ↦ rfl),
      pM_zero_of_indep (fun _ ↦ rfl)]; ring
  have hdt_ξx : jetDt (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.1 * r.2.1) q ut mt = q.2.1 := by
    have hpt : pT (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.1 * r.2.1) q = q.2.1 := by
      have h : HasDerivAt (fun t' ↦ t' * q.2.1) (1 * q.2.1) q.1 :=
        (hasDerivAt_id q.1).mul_const q.2.1
      rw [pT_eq_of_hasDerivAt (g := fun r ↦ r.1 * r.2.1) h, one_mul]
    rw [jetDt_apply, hpt, pU_zero_of_indep (fun _ ↦ rfl), pM_zero_of_indep (fun _ ↦ rfl)]; ring
  have hdx_ξx : jetDx (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.1 * r.2.1) q ux mx = q.1 := by
    have hpx : pX (fun r : ℝ × ℝ × ℝ × ℝ ↦ r.1 * r.2.1) q = q.1 := by
      have h : HasDerivAt (fun x' ↦ q.1 * x') (q.1 * 1) q.2.1 :=
        (hasDerivAt_id q.2.1).const_mul q.1
      rw [pX_eq_of_hasDerivAt (g := fun r ↦ r.1 * r.2.1) h, mul_one]
    rw [jetDx_apply, hpx, pU_zero_of_indep (fun _ ↦ rfl), pM_zero_of_indep (fun _ ↦ rfl)]; ring
  have hdt_ηu : jetDt (fun r : ℝ × ℝ × ℝ × ℝ ↦ -(r.2.1 ^ 2 / 2) + ε * r.1) q ut mt = ε := by
    have hpt : pT (fun r : ℝ × ℝ × ℝ × ℝ ↦ -(r.2.1 ^ 2 / 2) + ε * r.1) q = ε := by
      have h : HasDerivAt (fun t' ↦ -(q.2.1 ^ 2 / 2) + ε * t') (0 + ε * 1) q.1 :=
        (hasDerivAt_const q.1 _).add ((hasDerivAt_id q.1).const_mul ε)
      rw [pT_eq_of_hasDerivAt (g := fun r ↦ -(r.2.1 ^ 2 / 2) + ε * r.1) h]; ring
    rw [jetDt_apply, hpt, pU_zero_of_indep (fun _ ↦ rfl), pM_zero_of_indep (fun _ ↦ rfl)]; ring
  have hdx_ηu : jetDx (fun r : ℝ × ℝ × ℝ × ℝ ↦ -(r.2.1 ^ 2 / 2) + ε * r.1) q ux mx = -q.2.1 := by
    have hpx : pX (fun r : ℝ × ℝ × ℝ × ℝ ↦ -(r.2.1 ^ 2 / 2) + ε * r.1) q = -q.2.1 := by
      have h : HasDerivAt (fun x' ↦ -(x' ^ 2 / 2) + ε * q.1) (-q.2.1) q.2.1 := by
        convert (((hasDerivAt_pow 2 q.2.1).div_const (2 : ℝ)).neg).add
          (hasDerivAt_const q.2.1 (ε * q.1)) using 1; ring
      exact pX_eq_of_hasDerivAt (g := fun r ↦ -(r.2.1 ^ 2 / 2) + ε * r.1) h
    rw [jetDx_apply, hpx, pU_zero_of_indep (fun _ ↦ rfl), pM_zero_of_indep (fun _ ↦ rfl)]; ring
  have hdx_ηm : jetDx (fun r : ℝ × ℝ × ℝ × ℝ ↦ -r.1 * r.2.2.2) q ux mx = -q.1 * mx := by
    have hpm : pM (fun r : ℝ × ℝ × ℝ × ℝ ↦ -r.1 * r.2.2.2) q = -q.1 := by
      have h : HasDerivAt (fun m' ↦ -q.1 * m') (-q.1 * 1) q.2.2.2 :=
        (hasDerivAt_id q.2.2.2).const_mul (-q.1)
      rw [pM_eq_of_hasDerivAt (g := fun r ↦ -r.1 * r.2.2.2) h, mul_one]
    rw [jetDx_apply, pX_zero_of_indep (fun _ ↦ rfl), pU_zero_of_indep (fun _ ↦ rfl), hpm]; ring
  have hdx_Vx : jetDx (fun r ↦ -ε * r.2.1 * r.2.2.2) q ux mx =
      -ε * q.2.2.2 - ε * q.2.1 * mx := by
    have hpx : pX (fun r : ℝ × ℝ × ℝ × ℝ ↦ -ε * r.2.1 * r.2.2.2) q = -ε * q.2.2.2 := by
      have h : HasDerivAt (fun x' ↦ -ε * x' * q.2.2.2) ((-ε * 1) * q.2.2.2) q.2.1 :=
        ((hasDerivAt_id q.2.1).const_mul (-ε)).mul_const q.2.2.2
      rw [pX_eq_of_hasDerivAt (g := fun r ↦ -ε * r.2.1 * r.2.2.2) h]; ring
    have hpm : pM (fun r : ℝ × ℝ × ℝ × ℝ ↦ -ε * r.2.1 * r.2.2.2) q = -ε * q.2.1 := by
      have h : HasDerivAt (fun m' ↦ (-ε * q.2.1) * m') ((-ε * q.2.1) * 1) q.2.2.2 :=
        (hasDerivAt_id q.2.2.2).const_mul (-ε * q.2.1)
      rw [pM_eq_of_hasDerivAt (g := fun r ↦ -ε * r.2.1 * r.2.2.2) h, mul_one]
    rw [jetDx_apply, hpx, pU_zero_of_indep (fun _ ↦ rfl), hpm]; ring
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, jetDt_zero, hξt, hξx, hηu, hηm,
    hdt_ξt, hdx_ξt, hdt_ξx, hdx_ξx, hdt_ηu, hdx_ηu, hdx_ηm, hdx_Vx,
    deriv_quadH, (hasDerivAt_cubeF α q.2.2.2).deriv]
  ring

/-! #### 1.6 Repaired Logarithmic Hamiltonian Branches (`H = ln z` and `H = z ln z`) -/

/-- Exact residual of `X_{ln} = 2t ∂_t + x ∂_x + (2u + t) ∂_u` for `H(z) = ln z` and
`F(m) = α (m ln m - m)`: `divSymResidual ... genXLog 0 0 = 3 L`. -/
theorem divSymResidual_genXLog_eq_three_lagrangian {ε α : ℝ} {q : ℝ × ℝ × ℝ × ℝ}
    {ut mt ux mx : ℝ} (hux : 0 < ux) :
    divSymResidual ε Real.log (fun m ↦ α * (m * Real.log m - m)) genXLog 0 0 q ut mt ux mx =
      3 * mfgLagrangian ε Real.log (fun m ↦ α * (m * Real.log m - m))
        q.1 q.2.1 q.2.2.1 q.2.2.2 ut mt ux mx := by
  have hξt : genXLog.ξt = fun r ↦ 2 * r.1 := funext genXLog_ξt
  have hξx : genXLog.ξx = fun r ↦ (1 : ℝ) * r.2.1 := funext fun r ↦ by rw [genXLog_ξx, one_mul]
  have hηu : genXLog.ηu = fun r ↦ 2 * r.2.2.1 + r.1 := funext genXLog_ηu
  have hηm : genXLog.ηm = fun _ ↦ (0 : ℝ) := funext genXLog_ηm
  have hpu : pU (fun r : ℝ × ℝ × ℝ × ℝ ↦ 2 * r.2.2.1 + r.1) q = 2 := by
    have h : HasDerivAt (fun u' ↦ 2 * u' + q.1) (2 * 1 + 0) q.2.2.1 :=
      ((hasDerivAt_id q.2.2.1).const_mul (2 : ℝ)).add (hasDerivAt_const _ _)
    rw [pU_eq_of_hasDerivAt (g := fun r ↦ 2 * r.2.2.1 + r.1) h]; ring
  have hdt_ηu : jetDt (fun r : ℝ × ℝ × ℝ × ℝ ↦ 2 * r.2.2.1 + r.1) q ut mt = 1 + 2 * ut := by
    have hpt : pT (fun r : ℝ × ℝ × ℝ × ℝ ↦ 2 * r.2.2.1 + r.1) q = 1 := by
      have h : HasDerivAt (fun t' ↦ 2 * q.2.2.1 + t') (0 + 1) q.1 :=
        (hasDerivAt_const _ _).add (hasDerivAt_id q.1)
      rw [pT_eq_of_hasDerivAt (g := fun r ↦ 2 * r.2.2.1 + r.1) h, zero_add]
    rw [jetDt_apply, hpt, hpu, pM_zero_of_indep (fun _ ↦ rfl)]; ring
  have hdx_ηu : jetDx (fun r : ℝ × ℝ × ℝ × ℝ ↦ 2 * r.2.2.1 + r.1) q ux mx = 2 * ux := by
    rw [jetDx_apply, pX_zero_of_indep (fun _ ↦ rfl), hpu, pM_zero_of_indep (fun _ ↦ rfl)]; ring
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, jetDt_zero, jetDx_zero, hξt, hξx, hηu, hηm,
    jetDx_const, jetDt_linT, jetDx_linT, jetDt_linX, jetDx_linX,
    hdt_ηu, hdx_ηu, (Real.hasDerivAt_log hux.ne').deriv]
  field_simp [hux.ne']
  ring

/-- For `H(z) = ln z` and `F(m) = α (m ln m - m)`, the combined generator
`Y_{ln} = X_{ln} + 3 X_f` is a variational symmetry. -/
theorem isVariationalSymmetry_genYLog {ε α : ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    (hΩm : ∀ q ∈ Ω, 0 < q.2.2.2) (hIH : ∀ z ∈ I_H, 0 < z) :
    IsVariationalSymmetry ε Real.log (fun m ↦ α * (m * Real.log m - m)) Ω I_H (genYLog α) := by
  rw [isVariationalSymmetry_iff, isDivergenceSymmetry_iff]
  refine ⟨isSmoothGenerator_genYLog α Ω, contDiffOn_const, contDiffOn_const, ?_⟩
  intro q hq ux hux ut mt mx
  have hcomb : genYLog α = (1 : ℝ) • genXLog + (3 : ℝ) • genXf α := by
    rw [one_smul]; exact genYLog_eq_add_smul α
  rw [hcomb, divSymResidual_smul_add
    (diffAt_of_isSmoothGenerator (isSmoothGenerator_genXLog Set.univ))
    (diffAt_of_isSmoothGenerator (isSmoothGenerator_genXf α Set.univ)),
    divSymResidual_genXLog_eq_three_lagrangian (hIH ux hux),
    divSymResidual_genXf_eq_neg_lagrangian ε α Real.log (hΩm q hq)]
  ring

/-- Complete divergence-symmetry characterization of linear combinations
`c₁ • X_{ln} + c₂ • X_f` for `H(z) = ln z` and `F(m) = α (m ln m - m)`:
such a combination is a divergence symmetry if and only if `c₂ = 3 c₁`. -/
theorem isDivergenceSymmetry_log_combo_iff {ε α c₁ c₂ : ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} {ux₁ ux₂ : ℝ}
    (hε : ε ≠ 0) (hΩm : ∀ q ∈ Ω, 0 < q.2.2.2) (hIH : ∀ z ∈ I_H, 0 < z)
    (hq₀ : q₀ ∈ Ω) (hux₁ : ux₁ ∈ I_H) (hux₂ : ux₂ ∈ I_H) (hne : ux₁ ≠ ux₂) :
    (∃ Vt Vx, IsDivergenceSymmetry ε Real.log (fun m ↦ α * (m * Real.log m - m))
        Ω I_H (c₁ • genXLog + c₂ • genXf α) Vt Vx) ↔
      c₂ = 3 * c₁ := by
  have hres_lin : ∀ q ∈ Ω, ∀ ux ∈ I_H, ∀ ut mt mx : ℝ,
      divSymResidual ε Real.log (fun m ↦ α * (m * Real.log m - m))
        (c₁ • genXLog + c₂ • genXf α) 0 0 q ut mt ux mx =
      (3 * c₁ - c₂) * mfgLagrangian ε Real.log (fun m ↦ α * (m * Real.log m - m))
        q.1 q.2.1 q.2.2.1 q.2.2.2 ut mt ux mx := by
    intro q hq ux hux ut mt mx
    rw [divSymResidual_smul_add
      (diffAt_of_isSmoothGenerator (isSmoothGenerator_genXLog Set.univ))
      (diffAt_of_isSmoothGenerator (isSmoothGenerator_genXf α Set.univ)),
      divSymResidual_genXLog_eq_three_lagrangian (hIH ux hux),
      divSymResidual_genXf_eq_neg_lagrangian ε α Real.log (hΩm q hq)]
    ring
  constructor
  · intro hex
    by_cases h0 : 3 * c₁ - c₂ = 0
    · linarith
    · exfalso
      exact not_isDivergenceSymmetry_of_scale_lagrangian (Wt := 0) (Wx := 0)
        hε h0 hq₀ hux₁ hux₂ hne (fun ux hux ut mt mx ↦ hres_lin q₀ hq₀ ux hux ut mt mx) hex
  · rintro rfl
    refine ⟨0, 0, ?_⟩
    rw [isDivergenceSymmetry_iff]
    have hsm : IsSmoothGenerator 3 Ω (c₁ • genXLog + (3 * c₁) • genXf α) := by
      have heq : c₁ • genXLog + (3 * c₁) • genXf α = c₁ • genYLog α := by
        rw [genYLog_eq_add_smul α, smul_add, smul_smul]; ring_nf
      rw [heq, isSmoothGenerator_iff]
      have hy := isSmoothGenerator_genYLog α Ω
      rw [isSmoothGenerator_iff] at hy
      exact ⟨contDiffOn_const.mul hy.1, contDiffOn_const.mul hy.2.1,
        contDiffOn_const.mul hy.2.2.1, contDiffOn_const.mul hy.2.2.2⟩
    refine ⟨hsm, contDiffOn_const, contDiffOn_const, ?_⟩
    intro q hq ux hux ut mt mx
    rw [hres_lin q hq ux hux ut mt mx]
    ring

/-- For `H(z) = z ln z` and `F(m) = α ln m`, the generator
`Y_{z ln z} = -t ∂_x + u ∂_u - m ∂_m` is a divergence symmetry with `V^t = α t, V^x = 0`. -/
theorem isDivergenceSymmetry_genYZLog {ε α : ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    (hΩm : ∀ q ∈ Ω, 0 < q.2.2.2) (hIH : ∀ z ∈ I_H, 0 < z) :
    IsDivergenceSymmetry ε (fun z ↦ z * Real.log z) (fun m ↦ α * Real.log m) Ω I_H
      genYZLog (fun r ↦ α * r.1) 0 := by
  rw [isDivergenceSymmetry_iff]
  refine ⟨isSmoothGenerator_genYZLog Ω,
    ((contDiff_const.mul contDiff_coordT).of_le (by simp)).contDiffOn, contDiffOn_const, ?_⟩
  intro q hq ux hux ut mt mx
  have hξt : genYZLog.ξt = fun _ ↦ (0 : ℝ) := funext genYZLog_ξt
  have hξx : genYZLog.ξx = fun r ↦ (-1 : ℝ) * r.1 := funext fun r ↦ by rw [genYZLog_ξx]; ring
  have hηu : genYZLog.ηu = fun r ↦ (1 : ℝ) * r.2.2.1 :=
    funext fun r ↦ by rw [genYZLog_ηu, one_mul]
  have hηm : genYZLog.ηm = fun r ↦ (-1 : ℝ) * r.2.2.2 :=
    funext fun r ↦ by rw [genYZLog_ηm]; ring
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, jetDx_zero, hξt, hξx, hηu, hηm,
    jetDt_const, jetDx_const, jetDt_linT, jetDx_linT, jetDt_linU, jetDx_linU, jetDx_linM,
    deriv_zlogzH (hIH ux hux), (hasDerivAt_alpha_log (hΩm q hq)).deriv]
  field_simp [(hΩm q hq).ne']
  ring

/-- Exact scaling residual of `X_{z ln z}(γ)` for `H(z) = z ln z` and
`F(m) = (α / (γ + 1)) m^{γ + 1}` (`γ ≠ 0, -1`): it scales the Lagrangian by `1 + 1 / γ`. -/
theorem divSymResidual_genXZLog_eq_scale {ε γ α : ℝ} {q : ℝ × ℝ × ℝ × ℝ} {ut mt ux mx : ℝ}
    (hγ0 : γ ≠ 0) (hγ1 : γ + 1 ≠ 0) (hm : 0 < q.2.2.2) (hux : 0 < ux) :
    divSymResidual ε (fun z ↦ z * Real.log z) (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1))
        (genXZLog γ) 0 0 q ut mt ux mx =
      (1 + 1 / γ) *
        mfgLagrangian ε (fun z ↦ z * Real.log z) (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1))
          q.1 q.2.1 q.2.2.1 q.2.2.2 ut mt ux mx := by
  have hξt : (genXZLog γ).ξt = fun _ ↦ (0 : ℝ) := funext (genXZLog_ξt γ)
  have hξx : (genXZLog γ).ξx = fun r ↦ (-1 : ℝ) * r.1 :=
    funext fun r ↦ by rw [genXZLog_ξx]; ring
  have hηu : (genXZLog γ).ηu = fun r ↦ (1 : ℝ) * r.2.2.1 :=
    funext fun r ↦ by rw [genXZLog_ηu, one_mul]
  have hηm : (genXZLog γ).ηm = fun r ↦ (1 / γ) * r.2.2.2 := funext (genXZLog_ηm γ)
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, jetDt_zero, jetDx_zero, hξt, hξx, hηu, hηm,
    jetDt_const, jetDx_const, jetDt_linT, jetDx_linT, jetDt_linU, jetDx_linU, jetDx_linM,
    deriv_zlogzH hux, (hasDerivAt_const_mul_rpow hm hγ1).deriv]
  have hγsub : γ + 1 - 1 = γ := by ring
  rw [hγsub, rpow_add_one_eq_mul hm]
  field_simp [hγ0, hγ1]
  ring

/-- For `H(z) = z ln z` and `F(m) = (α / (γ + 1)) m^{γ + 1}` with `γ ≠ 0, -1`, `X_{z ln z}(γ)` is
never a divergence symmetry. -/
theorem isDivergenceSymmetry_genXZLog_iff {ε γ α : ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} {ux₁ ux₂ : ℝ}
    (hε : ε ≠ 0) (hγ0 : γ ≠ 0) (hγ1 : γ + 1 ≠ 0)
    (hΩm : ∀ q ∈ Ω, 0 < q.2.2.2) (hIH : ∀ z ∈ I_H, 0 < z)
    (hq₀ : q₀ ∈ Ω) (hux₁ : ux₁ ∈ I_H) (hux₂ : ux₂ ∈ I_H) (hne : ux₁ ≠ ux₂) :
    (∃ Vt Vx, IsDivergenceSymmetry ε (fun z ↦ z * Real.log z)
        (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1)) Ω I_H (genXZLog γ) Vt Vx) ↔
      False := by
  simp only [iff_false]
  have hcoeff : 1 + 1 / γ ≠ 0 := by
    intro h0
    apply hγ1
    field_simp [hγ0] at h0
    linarith
  exact not_isDivergenceSymmetry_of_scale_lagrangian (Wt := 0) (Wx := 0)
    hε hcoeff hq₀ hux₁ hux₂ hne
    (fun ux hux ut mt mx ↦
      divSymResidual_genXZLog_eq_scale hγ0 hγ1 (hΩm q₀ hq₀) (hIH ux hux))

/-! ### Part 2: Explicit Displayed Conservation Laws -/

/-! #### 2.1 General Conservation Laws (`CLG1`, `CLG2`, `CLG3`) -/

/-- Time component of `CLG1` (Section 5.1.1):
`T^t = ε m_x u_x + m H(u_x) - F(m)`. -/
noncomputable def clG1Tt (ε : ℝ) (H F : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ε * px m q * px u q + m q * H (px u q) - F (m q)

/-- Spatial component of `CLG1` (Section 5.1.1):
`T^x = -(ε (u_t m_x + m_t u_x) + m u_t H'(u_x))`. -/
noncomputable def clG1Tx (ε : ℝ) (H : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(ε * (pt u q * px m q + pt m q * px u q) + m q * pt u q * deriv H (px u q))

/-- `CLG1` agrees identically with the Noether flux of `X_1`. -/
theorem clG1_eq_noether (ε : ℝ) (H F : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    clG1Tt ε H F u m q = noetherTt ε H F genX1 u m q ∧
      clG1Tx ε H u m q = noetherTx ε H F genX1 u m q := by
  constructor
  · simp only [clG1Tt, noetherTt_apply, mfgLagrangian_apply, genX1_ξt, genX1_ξx, genX1_ηu]; ring
  · simp only [clG1Tx, noetherTx_apply, mfgLagrangian_apply, genX1_ξt, genX1_ξx, genX1_ηu,
      genX1_ηm]; ring

/-- Conservation law `CLG1` for arbitrary `H` and `f = F'`. -/
theorem conservationLaw_CLG1 {ε : ℝ} {H F f : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ} {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hIH : IsOpen I_H) (hH : ContDiffOn ℝ 2 H I_H)
    (hF : ∀ m' ∈ I_f, HasDerivAt F (f m') m')
    (hsol : IsMfgSolution ε H f U I_H I_f u m) :
    IsConservationLaw (clG1Tt ε H F u m) (clG1Tx ε H u m) U := by
  have hcl := noether_conservation_law hU isOpen_univ hIH hH hF
    (isVariationalSymmetry_genX1 ε H F Set.univ I_H) hsol (fun _ _ ↦ trivial)
  exact isConservationLaw_congr hU
    (fun q _ ↦ (clG1_eq_noether ε H F u m q).1.symm)
    (fun q _ ↦ (clG1_eq_noether ε H F u m q).2.symm) hcl

/-- Time component of `CLG2` (Section 5.1.1): `T^t = m u_x`. -/
noncomputable def clG2Tt (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  m q * px u q

/-- Spatial component of `CLG2` (Section 5.1.1):
`T^x = -(m u_t + ε m_x u_x + m (u_x H'(u_x) - H(u_x)) + F(m))`. -/
noncomputable def clG2Tx (ε : ℝ) (H F : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(m q * pt u q + ε * px m q * px u q +
    m q * (px u q * deriv H (px u q) - H (px u q)) + F (m q))

/-- `CLG2` agrees identically with the Noether flux of `X_2`. -/
theorem clG2_eq_noether (ε : ℝ) (H F : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    clG2Tt u m q = noetherTt ε H F genX2 u m q ∧
      clG2Tx ε H F u m q = noetherTx ε H F genX2 u m q := by
  constructor
  · simp only [clG2Tt, noetherTt_apply, mfgLagrangian_apply, genX2_ξt, genX2_ξx, genX2_ηu]; ring
  · simp only [clG2Tx, noetherTx_apply, mfgLagrangian_apply, genX2_ξt, genX2_ξx, genX2_ηu,
      genX2_ηm]; ring

/-- Conservation law `CLG2` for arbitrary `H` and `f = F'`. -/
theorem conservationLaw_CLG2 {ε : ℝ} {H F f : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ} {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hIH : IsOpen I_H) (hH : ContDiffOn ℝ 2 H I_H)
    (hF : ∀ m' ∈ I_f, HasDerivAt F (f m') m')
    (hsol : IsMfgSolution ε H f U I_H I_f u m) :
    IsConservationLaw (clG2Tt u m) (clG2Tx ε H F u m) U := by
  have hcl := noether_conservation_law hU isOpen_univ hIH hH hF
    (isVariationalSymmetry_genX2 ε H F Set.univ I_H) hsol (fun _ _ ↦ trivial)
  exact isConservationLaw_congr hU
    (fun q _ ↦ (clG2_eq_noether ε H F u m q).1.symm)
    (fun q _ ↦ (clG2_eq_noether ε H F u m q).2.symm) hcl

/-- Time component of `CLG3` (Section 5.1.1): `T^t = -m`. -/
def clG3Tt (m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -m q

/-- Spatial component of `CLG3` (Section 5.1.1):
`T^x = ε m_x + m H'(u_x)`. -/
noncomputable def clG3Tx (ε : ℝ) (H : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ε * px m q + m q * deriv H (px u q)

/-- `CLG3` agrees identically with the Noether flux of `X_3`. -/
theorem clG3_eq_noether (ε : ℝ) (H F : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    clG3Tt m q = noetherTt ε H F genX3 u m q ∧
      clG3Tx ε H u m q = noetherTx ε H F genX3 u m q := by
  constructor
  · simp only [clG3Tt, noetherTt_apply, mfgLagrangian_apply, genX3_ξt, genX3_ξx, genX3_ηu]; ring
  · simp only [clG3Tx, noetherTx_apply, mfgLagrangian_apply, genX3_ξt, genX3_ξx, genX3_ηu,
      genX3_ηm]; ring

/-- Conservation law `CLG3` for arbitrary `H` and `f = F'`. -/
theorem conservationLaw_CLG3 {ε : ℝ} {H F f : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ} {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hIH : IsOpen I_H) (hH : ContDiffOn ℝ 2 H I_H)
    (hF : ∀ m' ∈ I_f, HasDerivAt F (f m') m')
    (hsol : IsMfgSolution ε H f U I_H I_f u m) :
    IsConservationLaw (clG3Tt m) (clG3Tx ε H u m) U := by
  have hcl := noether_conservation_law hU isOpen_univ hIH hH hF
    (isVariationalSymmetry_genX3 ε H F Set.univ I_H) hsol (fun _ _ ↦ trivial)
  exact isConservationLaw_congr hU
    (fun q _ ↦ (clG3_eq_noether ε H F u m q).1.symm)
    (fun q _ ↦ (clG3_eq_noether ε H F u m q).2.symm) hcl

/-- `CLG3` is identically `-F_2`, i.e. the Kolmogorov equation itself (Section 5.1.1, L1452). -/
theorem clG3_eq_neg_mfgF2 {ε : ℝ} {H : ℝ → ℝ} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u q) (hm : ContDiffAt ℝ 2 m q) (hH : ContDiffAt ℝ 2 H (px u q)) :
    pt (clG3Tt m) q + px (clG3Tx ε H u m) q = -mfgF2 ε H u m q := by
  have h1 : pt (clG3Tt m) q = -pt m q := by rw [pt_def, pt_def]; exact deriv.neg
  have hm_d := hm.differentiableAt (by simp)
  have hpxm_d := (contDiffAt_px (m := 1) hm).differentiableAt (by simp)
  have hpxu_d := (contDiffAt_px (m := 1) hu).differentiableAt (by simp)
  have hH'_at : ContDiffAt ℝ 1 (deriv H) (px u q) := by
    have hev : deriv H =ᶠ[nhds (px u q)] fun y ↦ fderiv ℝ H y 1 := by
      have hd : ∀ᶠ y in nhds (px u q), DifferentiableAt ℝ H y :=
        (hH.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
      exact hd.mono fun y hy ↦ (hy.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
    exact ((hH.fderiv_right (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq hev
  have hH'_d : HasDerivAt (deriv H) (deriv (deriv H) (px u q)) (px u q) :=
    (hH'_at.differentiableAt (by simp)).hasDerivAt
  have hslice : HasDerivAt (fun x' : ℝ ↦ (q.1, x')) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have h_mx : HasDerivAt (fun x' ↦ m (q.1, x')) (px m q) q.2 := by
    have h := hm_d.hasFDerivAt.comp_hasDerivAt q.2 hslice
    rwa [px_eq_fderiv hm_d]
  have h_pxmx : HasDerivAt (fun x' ↦ px m (q.1, x')) (pxx m q) q.2 := by
    have h := hpxm_d.hasFDerivAt.comp_hasDerivAt q.2 hslice
    have hval : fderiv ℝ (px m) q (0, 1) = pxx m q := by
      rw [pxx_def]; exact (px_eq_fderiv hpxm_d).symm
    rwa [hval] at h
  have h_pxux : HasDerivAt (fun x' ↦ px u (q.1, x')) (pxx u q) q.2 := by
    have h := hpxu_d.hasFDerivAt.comp_hasDerivAt q.2 hslice
    have hval : fderiv ℝ (px u) q (0, 1) = pxx u q := by
      rw [pxx_def]; exact (px_eq_fderiv hpxu_d).symm
    rwa [hval] at h
  have h_comp : HasDerivAt (fun x' ↦ deriv H (px u (q.1, x')))
      (deriv (deriv H) (px u q) * pxx u q) q.2 := by
    have h := HasDerivAt.comp q.2 hH'_d h_pxux
    exact h
  have h2_deriv : HasDerivAt (fun x' ↦ clG3Tx ε H u m (q.1, x'))
      (ε * pxx m q + (px m q * deriv H (px u q) +
        m q * (deriv (deriv H) (px u q) * pxx u q))) q.2 := by
    have hd := (h_pxmx.const_mul ε).add (h_mx.mul h_comp)
    have hfun : (fun x' ↦ clG3Tx ε H u m (q.1, x')) =
        (fun x' ↦ ε * px m (q.1, x')) + (fun x' ↦ m (q.1, x')) *
          (fun x' ↦ deriv H (px u (q.1, x'))) := by
      funext x'; rfl
    rw [hfun]
    exact hd
  have h2 : px (clG3Tx ε H u m) q =
      ε * pxx m q + (px m q * deriv H (px u q) + m q * (deriv (deriv H) (px u q) * pxx u q)) := by
    rw [px_def]; exact h2_deriv.deriv
  rw [h1, h2, mfgF2_apply]
  ring

/-! #### 2.2 Power Hamiltonian Conservation Law (`CL4a`, Section 5.2(a)) -/

/-- Time component of `CL4a` with `γ_* = p / (2p - 3)`. -/
noncomputable def cl4aTt (ε p α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  let γstar := p / (2 * p - 3);
  2 * (p - 1) * q.1 * (ε * px m q * px u q + (1 / p) * m q * px u q ^ p -
      (α / (γstar + 1)) * m q ^ (γstar + 1)) +
    (p - 1) * q.2 * m q * px u q - (p - 2) * m q * u q

/-- Spatial component of `CL4a` with `γ_* = p / (2p - 3)`. -/
noncomputable def cl4aTx (ε p α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  let γstar := p / (2 * p - 3);
  -(2 * (p - 1) * q.1 * (ε * (pt u q * px m q + pt m q * px u q) +
        m q * pt u q * px u q ^ (p - 1)) +
      (p - 1) * q.2 * (m q * pt u q + ε * px m q * px u q +
        ((p - 1) / p) * m q * px u q ^ p + (α / (γstar + 1)) * m q ^ (γstar + 1)) -
      (p - 2) * u q * (ε * px m q + m q * px u q ^ (p - 1)) +
      (2 * p - 3) * ε * m q * px u q)

/-- `CL4a` agrees identically with the Noether flux of `Y_4^a` when `u_x > 0` and `p ≠ 0`. -/
theorem cl4a_eq_noether {ε p α : ℝ} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hp : p ≠ 0) (hux : 0 < px u q) :
    let γstar := p / (2 * p - 3)
    cl4aTt ε p α u m q =
      noetherTt ε (fun z ↦ z ^ p / p) (fun x ↦ (α / (γstar + 1)) * x ^ (γstar + 1))
        (genYa4 p) u m q ∧
    cl4aTx ε p α u m q =
      noetherTx ε (fun z ↦ z ^ p / p) (fun x ↦ (α / (γstar + 1)) * x ^ (γstar + 1))
        (genYa4 p) u m q := by
  intro γstar
  constructor
  · simp only [cl4aTt, noetherTt_apply, mfgLagrangian_apply, genYa4_ξt, genYa4_ξx, genYa4_ηu]
    ring
  · simp only [cl4aTx, noetherTx_apply, mfgLagrangian_apply, genYa4_ξt, genYa4_ξx, genYa4_ηu,
      genYa4_ηm, deriv_powerH hux hp]
    have huxp : px u q * px u q ^ (p - 1) = px u q ^ p := rpow_sub_one_mul_self hux
    have hkey : ((p - 2) * u q - 2 * (p - 1) * q.1 * pt u q - (p - 1) * q.2 * px u q) *
        (ε * px m q + m q * px u q ^ (p - 1)) =
        ((p - 2) * u q - 2 * (p - 1) * q.1 * pt u q - (p - 1) * q.2 * px u q) * (ε * px m q) +
        ((p - 2) * u q - 2 * (p - 1) * q.1 * pt u q) * (m q * px u q ^ (p - 1)) -
        (p - 1) * q.2 * m q * (px u q * px u q ^ (p - 1)) := by ring
    rw [hkey, huxp]
    field_simp [hp]
    ring

/-- Conservation law `CL4a` for `H(z) = z^p / p`, `f(m) = α m^{γ_*}` with
`γ_* = p / (2p - 3)` (`p ≠ 0, 1, 3/2`). -/
theorem conservationLaw_CL4a {ε p α : ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hIH : IsOpen I_H) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp32 : 2 * p - 3 ≠ 0)
    (hIHpos : ∀ z ∈ I_H, 0 < z) (hIfpos : ∀ m' ∈ I_f, 0 < m')
    (hsol : IsMfgSolution ε (fun z ↦ z ^ p / p) (fun x ↦ α * x ^ (p / (2 * p - 3)))
      U I_H I_f u m) :
    IsConservationLaw (cl4aTt ε p α u m) (cl4aTx ε p α u m) U := by
  let γstar := p / (2 * p - 3)
  let Ω : Set (ℝ × ℝ × ℝ × ℝ) := {r | 0 < r.2.2.2}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hγ1 : γstar + 1 ≠ 0 := by
    have hcalc : γstar + 1 = 3 * (p - 1) / (2 * p - 3) := by
      dsimp only [γstar]
      rw [div_add_one hp32]
      congr 1; ring
    rw [hcalc]
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp1)) hp32
  have hF : ∀ m' ∈ I_f, HasDerivAt (fun x ↦ (α / (γstar + 1)) * x ^ (γstar + 1))
      (α * m' ^ γstar) m' := fun m' hm' ↦ by
    simpa only [add_sub_cancel_right] using hasDerivAt_const_mul_rpow (hIfpos m' hm') hγ1
  have hmap : ∀ q ∈ U, (q.1, q.2, u q, m q) ∈ Ω := fun q hq ↦ by
    rw [isMfgSolution_iff] at hsol
    exact hIfpos (m q) (hsol.2.2 q hq).2.1
  have hcl := noether_conservation_law hU hΩ hIH (contDiffOn_powerH hIHpos) hF
    (isVariationalSymmetry_genYa4 hp0 hp1 hp32 (fun _ h ↦ h) hIHpos) hsol hmap
  refine isConservationLaw_congr hU ?_ ?_ hcl
  · intro q hq
    rw [isMfgSolution_iff] at hsol
    exact (cl4a_eq_noether hp0 (hIHpos (px u q) (hsol.2.2 q hq).1)).1.symm
  · intro q hq
    rw [isMfgSolution_iff] at hsol
    exact (cl4a_eq_noether hp0 (hIHpos (px u q) (hsol.2.2 q hq).1)).2.symm

/-! #### 2.3 Exponential Hamiltonian Conservation Law (`CL4b`, Section 5.2(b)) -/

/-- Time component of `CL4b`. -/
noncomputable def cl4bTt (ε k α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  2 * q.1 * (ε * px m q * px u q + (1 / k) * m q * Real.exp (k * px u q) -
      (2 * α / 3) * m q ^ ((3 : ℝ) / 2)) +
    q.2 * m q * (px u q + 1 / k) - m q * u q

/-- Spatial component of `CL4b`. -/
noncomputable def cl4bTx (ε k α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(2 * q.1 * (ε * (pt u q * px m q + pt m q * px u q) +
        m q * pt u q * Real.exp (k * px u q)) +
    q.2 * (m q * pt u q + ε * px m q * px u q + m q * px u q * Real.exp (k * px u q) +
        (ε / k) * px m q + (2 * α / 3) * m q ^ ((3 : ℝ) / 2)) -
    u q * (ε * px m q + m q * Real.exp (k * px u q)) +
    2 * ε * m q * px u q - (ε / k) * m q)

/-- `CL4b` agrees identically with the Bessel–Hagen flux of `Y_4^b` with
`V^t = 0`, `V^x = -(ε / k) m`. -/
theorem cl4b_eq_noether {ε k α : ℝ} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hk : k ≠ 0) :
    cl4bTt ε k α u m q =
      noetherTt ε (fun z ↦ Real.exp (k * z) / k)
        (fun x ↦ (2 * α / 3) * x ^ ((3 : ℝ) / 2)) (genYb4 k) u m q - 0 ∧
    cl4bTx ε k α u m q =
      noetherTx ε (fun z ↦ Real.exp (k * z) / k)
        (fun x ↦ (2 * α / 3) * x ^ ((3 : ℝ) / 2)) (genYb4 k) u m q -
        (-(ε / k) * m q) := by
  constructor
  · simp only [cl4bTt, noetherTt_apply, mfgLagrangian_apply, genYb4_ξt, genYb4_ξx, genYb4_ηu]
    ring
  · simp only [cl4bTx, noetherTx_apply, mfgLagrangian_apply, genYb4_ξt, genYb4_ξx, genYb4_ηu,
      genYb4_ηm, deriv_expH hk]
    field_simp [hk]
    ring

/-- Conservation law `CL4b` for `H(z) = exp(k z) / k` (`k ≠ 0`) and
`f(m) = α m^{1/2}`. -/
theorem conservationLaw_CL4b {ε k α : ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hIH : IsOpen I_H) (hk : k ≠ 0) (hIfpos : ∀ m' ∈ I_f, 0 < m')
    (hsol : IsMfgSolution ε (fun z ↦ Real.exp (k * z) / k)
      (fun x ↦ α * x ^ ((1 : ℝ) / 2)) U I_H I_f u m) :
    IsConservationLaw (cl4bTt ε k α u m) (cl4bTx ε k α u m) U := by
  let Ω : Set (ℝ × ℝ × ℝ × ℝ) := {r | 0 < r.2.2.2}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hF : ∀ m' ∈ I_f, HasDerivAt (fun x ↦ (2 * α / 3) * x ^ ((3 : ℝ) / 2))
      (α * m' ^ ((1 : ℝ) / 2)) m' := fun m' hm' ↦ by
    have h1 := hasDerivAt_const_mul_rpow (α := α) (r := (3 : ℝ) / 2) (hIfpos m' hm') (by norm_num)
    have hpow : ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 := by norm_num
    have hfun : (fun x : ℝ ↦ (α / ((3 : ℝ) / 2)) * x ^ ((3 : ℝ) / 2)) =
        fun x ↦ (2 * α / 3) * x ^ ((3 : ℝ) / 2) := by ext x; ring
    rw [hfun, hpow] at h1
    exact h1
  have hmap : ∀ q ∈ U, (q.1, q.2, u q, m q) ∈ Ω := fun q hq ↦ by
    rw [isMfgSolution_iff] at hsol
    exact hIfpos (m q) (hsol.2.2 q hq).2.1
  have hcl := bessel_hagen_conservation_law hU hΩ hIH (contDiffOn_expH k I_H) hF
    (isDivergenceSymmetry_genYb4 hk (fun _ h ↦ h)) hsol hmap
  exact isConservationLaw_congr hU
    (fun q _ ↦ (cl4b_eq_noether hk).1.symm)
    (fun q _ ↦ (cl4b_eq_noether hk).2.symm) hcl

/-! #### 2.4 Quadratic Hamiltonian Conservation Laws (`CL_c`, `CL4a_mod`, `CL5a`, Section 5.2(c)) -/

/-- Time component of `CL_c`: `T^t = m (t u_x + x)`. -/
noncomputable def clCTt (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  m q * (q.1 * px u q + q.2)

/-- Spatial component of `CL_c`. -/
noncomputable def clCTx (ε : ℝ) (F : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(q.1 * (m q * pt u q + ε * px m q * px u q + (1 / 2) * m q * px u q ^ 2 + F (m q)) +
    q.2 * (ε * px m q + m q * px u q) - ε * m q)

/-- `CL_c` agrees identically with the Bessel–Hagen flux of `X^c` with `V^t = 0, V^x = -ε m`. -/
theorem clC_eq_noether (ε : ℝ) (F : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    clCTt u m q = noetherTt ε (fun z ↦ z ^ 2 / 2) F genXc u m q - 0 ∧
      clCTx ε F u m q = noetherTx ε (fun z ↦ z ^ 2 / 2) F genXc u m q - (-ε * m q) := by
  constructor
  · simp only [clCTt, noetherTt_apply, mfgLagrangian_apply, genXc_ξt, genXc_ξx, genXc_ηu]; ring
  · simp only [clCTx, noetherTx_apply, mfgLagrangian_apply, genXc_ξt, genXc_ξx, genXc_ηu,
      genXc_ηm, deriv_quadH]; ring

/-- Conservation law `CL_c` for `H(z) = z^2 / 2` and arbitrary `f = F'`. -/
theorem conservationLaw_CL_c {ε : ℝ} {F f : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ} {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hIH : IsOpen I_H) (hF : ∀ m' ∈ I_f, HasDerivAt F (f m') m')
    (hsol : IsMfgSolution ε (fun z ↦ z ^ 2 / 2) f U I_H I_f u m) :
    IsConservationLaw (clCTt u m) (clCTx ε F u m) U := by
  have hcl := bessel_hagen_conservation_law hU isOpen_univ hIH (contDiffOn_quadH I_H) hF
    (isDivergenceSymmetry_genXc ε F Set.univ I_H) hsol (fun _ _ ↦ trivial)
  exact isConservationLaw_congr hU
    (fun q _ ↦ (clC_eq_noether ε F u m q).1.symm)
    (fun q _ ↦ (clC_eq_noether ε F u m q).2.symm) hcl

/-- Time component of `CL4a_mod`. -/
noncomputable def cl4aModTt (ε α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  2 * q.1 * (ε * px m q * px u q + (1 / 2) * m q * px u q ^ 2 - (α / 3) * m q ^ 3) +
    q.2 * m q * px u q

/-- Spatial component of `CL4a_mod`. -/
noncomputable def cl4aModTx (ε α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(2 * q.1 * (ε * (pt u q * px m q + pt m q * px u q) + m q * pt u q * px u q) +
    q.2 * (m q * pt u q + ε * px m q * px u q + (1 / 2) * m q * px u q ^ 2 +
        (α / 3) * m q ^ 3) +
    ε * m q * px u q)

/-- `CL4a_mod` agrees identically with the Noether flux of `X_4^c`. -/
theorem cl4aMod_eq_noether (ε α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    cl4aModTt ε α u m q =
      noetherTt ε (fun z ↦ z ^ 2 / 2) (fun x ↦ (α / 3) * x ^ 3) genXc4 u m q ∧
    cl4aModTx ε α u m q =
      noetherTx ε (fun z ↦ z ^ 2 / 2) (fun x ↦ (α / 3) * x ^ 3) genXc4 u m q := by
  constructor
  · simp only [cl4aModTt, noetherTt_apply, mfgLagrangian_apply, genXc4_ξt, genXc4_ξx, genXc4_ηu]
    ring
  · simp only [cl4aModTx, noetherTx_apply, mfgLagrangian_apply, genXc4_ξt, genXc4_ξx, genXc4_ηu,
      genXc4_ηm, deriv_quadH]
    ring

/-- Conservation law `CL4a_mod` for `H(z) = z^2 / 2` and `f(m) = α m^2`. -/
theorem conservationLaw_CL4a_mod {ε α : ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hIH : IsOpen I_H)
    (hsol : IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun x ↦ α * x ^ 2) U I_H I_f u m) :
    IsConservationLaw (cl4aModTt ε α u m) (cl4aModTx ε α u m) U := by
  have hcl := noether_conservation_law hU isOpen_univ hIH (contDiffOn_quadH I_H)
    (fun m' _ ↦ hasDerivAt_cubeF α m')
    (isVariationalSymmetry_genXc4 ε α Set.univ I_H) hsol (fun _ _ ↦ trivial)
  exact isConservationLaw_congr hU
    (fun q _ ↦ (cl4aMod_eq_noether ε α u m q).1.symm)
    (fun q _ ↦ (cl4aMod_eq_noether ε α u m q).2.symm) hcl

/-- `CL4a` specialized at `p = 2` coincides identically with `CL4a_mod`. -/
theorem cl4a_two_eq_cl4aMod (ε α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    cl4aTt ε 2 α u m q = cl4aModTt ε α u m q ∧
      cl4aTx ε 2 α u m q = cl4aModTx ε α u m q := by
  have h1 : (2 : ℝ) / (2 * 2 - 3) + 1 = (3 : ℝ) := by norm_num
  have h2 : ((2 : ℝ) - 1) = (1 : ℝ) := by norm_num
  have hux2 : px u q ^ (2 : ℝ) = px u q ^ 2 := Real.rpow_two (px u q)
  have hm3 : m q ^ (3 : ℝ) = m q ^ 3 := by
    have : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  have hux1 : px u q ^ ((2 : ℝ) - 1) = px u q := by rw [h2, Real.rpow_one]
  constructor
  · simp only [cl4aTt, cl4aModTt, h1, hux2, hm3]; ring
  · simp only [cl4aTx, cl4aModTx, h1, hux2, hm3, hux1]; ring

/-- Time component of `CL5a`. -/
noncomputable def cl5aTt (ε α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 ^ 2 * (ε * px m q * px u q + (1 / 2) * m q * px u q ^ 2 - (α / 3) * m q ^ 3) +
    q.1 * q.2 * m q * px u q + (q.2 ^ 2 / 2) * m q - ε * q.1 * m q

/-- Spatial component of `CL5a`. -/
noncomputable def cl5aTx (ε α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(q.1 ^ 2 * (ε * (pt u q * px m q + pt m q * px u q) + m q * pt u q * px u q) +
    q.1 * q.2 * (m q * pt u q + ε * px m q * px u q + (1 / 2) * m q * px u q ^ 2 +
        (α / 3) * m q ^ 3) +
    (q.2 ^ 2 / 2) * (ε * px m q + m q * px u q) -
    ε ^ 2 * q.1 * px m q - ε * q.2 * m q)

/-- `CL5a` agrees identically with the Bessel–Hagen flux of `X_5^c` with
`V^t = 0`, `V^x = -ε x m`. -/
theorem cl5a_eq_noether (ε α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    cl5aTt ε α u m q =
      noetherTt ε (fun z ↦ z ^ 2 / 2) (fun x ↦ (α / 3) * x ^ 3) (genXc5 ε) u m q - 0 ∧
    cl5aTx ε α u m q =
      noetherTx ε (fun z ↦ z ^ 2 / 2) (fun x ↦ (α / 3) * x ^ 3) (genXc5 ε) u m q -
        (-ε * q.2 * m q) := by
  constructor
  · simp only [cl5aTt, noetherTt_apply, mfgLagrangian_apply, genXc5_ξt, genXc5_ξx, genXc5_ηu]
    ring
  · simp only [cl5aTx, noetherTx_apply, mfgLagrangian_apply, genXc5_ξt, genXc5_ξx, genXc5_ηu,
      genXc5_ηm, deriv_quadH]
    ring

/-- Conservation law `CL5a` for `H(z) = z^2 / 2` and `f(m) = α m^2`. -/
theorem conservationLaw_CL5a {ε α : ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hIH : IsOpen I_H)
    (hsol : IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun x ↦ α * x ^ 2) U I_H I_f u m) :
    IsConservationLaw (cl5aTt ε α u m) (cl5aTx ε α u m) U := by
  have hcl := bessel_hagen_conservation_law hU isOpen_univ hIH (contDiffOn_quadH I_H)
    (fun m' _ ↦ hasDerivAt_cubeF α m')
    (isDivergenceSymmetry_genXc5 ε α Set.univ I_H) hsol (fun _ _ ↦ trivial)
  exact isConservationLaw_congr hU
    (fun q _ ↦ (cl5a_eq_noether ε α u m q).1.symm)
    (fun q _ ↦ (cl5a_eq_noether ε α u m q).2.symm) hcl

/-! #### 2.5 Repaired Logarithmic Conservation Laws (`H = ln z` and `H = z ln z`) -/

/-- Time component of the additional conservation law for `H(z) = ln z` and `f(m) = α ln m`
generated by the variational symmetry `Y_{ln} = X_{ln} + 3 X_f`. -/
noncomputable def clLogTt (ε α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  2 * q.1 * (ε * px m q * px u q + m q * Real.log (px u q) -
      α * (m q * Real.log (m q) - m q)) +
    q.2 * m q * px u q - (2 * u q + (1 + 3 * α) * q.1) * m q

/-- Spatial component of the additional conservation law for `H(z) = ln z` and `f(m) = α ln m`
generated by `Y_{ln} = X_{ln} + 3 X_f`. -/
noncomputable def clLogTx (ε α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(2 * q.1 * (ε * (pt u q * px m q + pt m q * px u q) + m q * pt u q / px u q) +
    q.2 * (m q * pt u q + ε * px m q * px u q + m q * (1 - Real.log (px u q)) +
        α * (m q * Real.log (m q) - m q)) -
    (2 * u q + (1 + 3 * α) * q.1) * (ε * px m q + m q / px u q) +
    3 * ε * m q * px u q)

/-- `clLog` agrees identically with the Noether flux of `Y_{ln}` when `u_x > 0`. -/
theorem clLog_eq_noether {ε α : ℝ} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hux : 0 < px u q) :
    clLogTt ε α u m q =
      noetherTt ε Real.log (fun x ↦ α * (x * Real.log x - x)) (genYLog α) u m q ∧
    clLogTx ε α u m q =
      noetherTx ε Real.log (fun x ↦ α * (x * Real.log x - x)) (genYLog α) u m q := by
  constructor
  · simp only [clLogTt, noetherTt_apply, mfgLagrangian_apply, genYLog_ξt, genYLog_ξx, genYLog_ηu]
    ring
  · simp only [clLogTx, noetherTx_apply, mfgLagrangian_apply, genYLog_ξt, genYLog_ξx, genYLog_ηu,
      genYLog_ηm, (Real.hasDerivAt_log hux.ne').deriv]
    field_simp [hux.ne']
    ring

/-- Additional conservation law for the repaired logarithmic Hamiltonian branch `H(z) = ln z`,
`f(m) = α ln m`. -/
theorem conservationLaw_log {ε α : ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hIH : IsOpen I_H) (hIHpos : ∀ z ∈ I_H, 0 < z) (hIfpos : ∀ m' ∈ I_f, 0 < m')
    (hsol : IsMfgSolution ε Real.log (fun x ↦ α * Real.log x) U I_H I_f u m) :
    IsConservationLaw (clLogTt ε α u m) (clLogTx ε α u m) U := by
  let Ω : Set (ℝ × ℝ × ℝ × ℝ) := {r | 0 < r.2.2.2}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hmap : ∀ q ∈ U, (q.1, q.2, u q, m q) ∈ Ω := fun q hq ↦ by
    rw [isMfgSolution_iff] at hsol
    exact hIfpos (m q) (hsol.2.2 q hq).2.1
  have hcl := noether_conservation_law hU hΩ hIH (contDiffOn_logH hIHpos)
    (fun m' hm' ↦ hasDerivAt_logF (hIfpos m' hm'))
    (isVariationalSymmetry_genYLog (fun _ h ↦ h) hIHpos) hsol hmap
  refine isConservationLaw_congr hU ?_ ?_ hcl
  · intro q hq
    rw [isMfgSolution_iff] at hsol
    exact (clLog_eq_noether (hIHpos (px u q) (hsol.2.2 q hq).1)).1.symm
  · intro q hq
    rw [isMfgSolution_iff] at hsol
    exact (clLog_eq_noether (hIHpos (px u q) (hsol.2.2 q hq).1)).2.symm

/-- Time component of the additional conservation law for `H(z) = z ln z` and `f(m) = α / m`
generated by the divergence symmetry `Y_{z ln z}` with `V^t = α t, V^x = 0`. -/
noncomputable def clZLogTt (α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(m q * (u q + q.1 * px u q) + α * q.1)

/-- Spatial component of the additional conservation law for `H(z) = z ln z` and `f(m) = α / m`
generated by `Y_{z ln z}` with `V^t = α t, V^x = 0`. -/
noncomputable def clZLogTx (ε α : ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 * (m q * pt u q + ε * px m q * px u q + m q * px u q + α * Real.log (m q)) +
    u q * (ε * px m q + m q * (Real.log (px u q) + 1)) - ε * m q * px u q

/-- `clZLog` agrees identically with the Bessel–Hagen flux of `Y_{z ln z}` with
`V^t = α t`, `V^x = 0` when `u_x > 0`. -/
theorem clZLog_eq_noether {ε α : ℝ} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hux : 0 < px u q) :
    clZLogTt α u m q =
      noetherTt ε (fun z ↦ z * Real.log z) (fun x ↦ α * Real.log x) genYZLog u m q -
        α * q.1 ∧
    clZLogTx ε α u m q =
      noetherTx ε (fun z ↦ z * Real.log z) (fun x ↦ α * Real.log x) genYZLog u m q - 0 := by
  constructor
  · simp only [clZLogTt, noetherTt_apply, mfgLagrangian_apply, genYZLog_ξt, genYZLog_ξx,
      genYZLog_ηu]; ring
  · simp only [clZLogTx, noetherTx_apply, mfgLagrangian_apply, genYZLog_ξt, genYZLog_ξx,
      genYZLog_ηu, genYZLog_ηm, deriv_zlogzH hux]; ring

/-- Additional conservation law for the repaired entropic Hamiltonian branch `H(z) = z ln z`,
`f(m) = α / m`. -/
theorem conservationLaw_zlogz {ε α : ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hIH : IsOpen I_H) (hIHpos : ∀ z ∈ I_H, 0 < z) (hIfpos : ∀ m' ∈ I_f, 0 < m')
    (hsol : IsMfgSolution ε (fun z ↦ z * Real.log z) (fun x ↦ α / x) U I_H I_f u m) :
    IsConservationLaw (clZLogTt α u m) (clZLogTx ε α u m) U := by
  let Ω : Set (ℝ × ℝ × ℝ × ℝ) := {r | 0 < r.2.2.2}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hmap : ∀ q ∈ U, (q.1, q.2, u q, m q) ∈ Ω := fun q hq ↦ by
    rw [isMfgSolution_iff] at hsol
    exact hIfpos (m q) (hsol.2.2 q hq).2.1
  have hcl := bessel_hagen_conservation_law hU hΩ hIH (contDiffOn_zlogzH hIHpos)
    (fun m' hm' ↦ hasDerivAt_alpha_log (hIfpos m' hm'))
    (isDivergenceSymmetry_genYZLog (fun _ h ↦ h) hIHpos) hsol hmap
  refine isConservationLaw_congr hU ?_ ?_ hcl
  · intro q hq
    rw [isMfgSolution_iff] at hsol
    exact (clZLog_eq_noether (hIHpos (px u q) (hsol.2.2 q hq).1)).1.symm
  · intro q hq
    rw [isMfgSolution_iff] at hsol
    exact (clZLog_eq_noether (hIHpos (px u q) (hsol.2.2 q hq).1)).2.symm

/-! ### Part 3: Master Theorem 5.1 -/

/-- Master conservation-law summary corresponding to Theorem 5.1
and Table 2 of `arXiv:2305.06871v1`, together with the two repaired logarithmic Hamiltonian
conservation laws. -/
theorem theorem_conservation_laws (ε : ℝ) :
    (∀ (H F f : ℝ → ℝ) (U : Set (ℝ × ℝ)) (I_H I_f : Set ℝ) (u m : ℝ × ℝ → ℝ),
      IsOpen U → IsOpen I_H → ContDiffOn ℝ 2 H I_H →
      (∀ m' ∈ I_f, HasDerivAt F (f m') m') →
      IsMfgSolution ε H f U I_H I_f u m →
      IsConservationLaw (clG1Tt ε H F u m) (clG1Tx ε H u m) U ∧
        IsConservationLaw (clG2Tt u m) (clG2Tx ε H F u m) U ∧
        IsConservationLaw (clG3Tt m) (clG3Tx ε H u m) U) ∧
    (∀ (p α : ℝ) (U : Set (ℝ × ℝ)) (I_H I_f : Set ℝ) (u m : ℝ × ℝ → ℝ),
      IsOpen U → IsOpen I_H → p ≠ 0 → p ≠ 1 → 2 * p - 3 ≠ 0 →
      (∀ z ∈ I_H, 0 < z) → (∀ m' ∈ I_f, 0 < m') →
      IsMfgSolution ε (fun z ↦ z ^ p / p) (fun x ↦ α * x ^ (p / (2 * p - 3))) U I_H I_f u m →
      IsConservationLaw (cl4aTt ε p α u m) (cl4aTx ε p α u m) U) ∧
    (∀ (k α : ℝ) (U : Set (ℝ × ℝ)) (I_H I_f : Set ℝ) (u m : ℝ × ℝ → ℝ),
      IsOpen U → IsOpen I_H → k ≠ 0 → (∀ m' ∈ I_f, 0 < m') →
      IsMfgSolution ε (fun z ↦ Real.exp (k * z) / k) (fun x ↦ α * x ^ ((1 : ℝ) / 2))
        U I_H I_f u m →
      IsConservationLaw (cl4bTt ε k α u m) (cl4bTx ε k α u m) U) ∧
    (∀ (F f : ℝ → ℝ) (U : Set (ℝ × ℝ)) (I_H I_f : Set ℝ) (u m : ℝ × ℝ → ℝ),
      IsOpen U → IsOpen I_H → (∀ m' ∈ I_f, HasDerivAt F (f m') m') →
      IsMfgSolution ε (fun z ↦ z ^ 2 / 2) f U I_H I_f u m →
      IsConservationLaw (clCTt u m) (clCTx ε F u m) U) ∧
    (∀ (α : ℝ) (U : Set (ℝ × ℝ)) (I_H I_f : Set ℝ) (u m : ℝ × ℝ → ℝ),
      IsOpen U → IsOpen I_H →
      IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun x ↦ α * x ^ 2) U I_H I_f u m →
      IsConservationLaw (cl4aModTt ε α u m) (cl4aModTx ε α u m) U ∧
        IsConservationLaw (cl5aTt ε α u m) (cl5aTx ε α u m) U) ∧
    (∀ (α : ℝ) (U : Set (ℝ × ℝ)) (I_H I_f : Set ℝ) (u m : ℝ × ℝ → ℝ),
      IsOpen U → IsOpen I_H → (∀ z ∈ I_H, 0 < z) → (∀ m' ∈ I_f, 0 < m') →
      IsMfgSolution ε Real.log (fun x ↦ α * Real.log x) U I_H I_f u m →
      IsConservationLaw (clLogTt ε α u m) (clLogTx ε α u m) U) ∧
    (∀ (α : ℝ) (U : Set (ℝ × ℝ)) (I_H I_f : Set ℝ) (u m : ℝ × ℝ → ℝ),
      IsOpen U → IsOpen I_H → (∀ z ∈ I_H, 0 < z) → (∀ m' ∈ I_f, 0 < m') →
      IsMfgSolution ε (fun z ↦ z * Real.log z) (fun x ↦ α / x) U I_H I_f u m →
      IsConservationLaw (clZLogTt α u m) (clZLogTx ε α u m) U) :=
  ⟨fun _ _ _ _ _ _ _ _ hU hIH hH hF hsol ↦
      ⟨conservationLaw_CLG1 hU hIH hH hF hsol,
       conservationLaw_CLG2 hU hIH hH hF hsol,
       conservationLaw_CLG3 hU hIH hH hF hsol⟩,
   fun _ _ _ _ _ _ _ hU hIH hp0 hp1 hp32 hIHp hIfp hsol ↦
      conservationLaw_CL4a hU hIH hp0 hp1 hp32 hIHp hIfp hsol,
   fun _ _ _ _ _ _ _ hU hIH hk hIfp hsol ↦
      conservationLaw_CL4b hU hIH hk hIfp hsol,
   fun _ _ _ _ _ _ _ hU hIH hF hsol ↦
      conservationLaw_CL_c hU hIH hF hsol,
   fun _ _ _ _ _ _ hU hIH hsol ↦
      ⟨conservationLaw_CL4a_mod hU hIH hsol, conservationLaw_CL5a hU hIH hsol⟩,
   fun _ _ _ _ _ _ hU hIH hIHp hIfp hsol ↦
      conservationLaw_log hU hIH hIHp hIfp hsol,
   fun _ _ _ _ _ _ hU hIH hIHp hIfp hsol ↦
      conservationLaw_zlogz hU hIH hIHp hIfp hsol⟩

end

end Papers.arxiv_2305_06871
