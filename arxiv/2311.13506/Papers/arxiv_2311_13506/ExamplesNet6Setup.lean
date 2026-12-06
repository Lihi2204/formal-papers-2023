module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Aguiar, Pedro Soares, "The
   Bifurcation Coalescence Problem for Feedforward Coalescence Networks", arXiv:2311.13506,
   https://arxiv.org/abs/2311.13506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2311_13506.Defs
public import Papers.arxiv_2311_13506.ExamplesFold
public import Papers.arxiv_2311_13506.ExamplesShared
public import Papers.arxiv_2311_13506.ExamplesSpectrum
public import Papers.arxiv_2311_13506.LyapunovSchmidtTail
public import Papers.arxiv_2311_13506.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Section 3.2 Network 6 Setup: Tail Spectrum, Quadratic Hessian, and `ψ` Jets

Formalization of the Network 6 tail Lyapunov–Schmidt setup for Example `\label{ex:Fig_6}`
(`main.tex:1979–1999`) in Section 3.2 of Aguiar and Soares (`arXiv:2311.13506v1`), proved under
standard Lean axioms.

## Main declarations

- `net6V`, `charpoly_net6W2_tail`, `rootMultiplicity_net6W2_three`, `hessianQuadH_net6W2`: unit
  eigenvector `(1 / √2) • ![1, -1]`, simple eigenvalue `3` on `net6W2`, and exact quadratic
  Hessian `H = ((g_{xx} - 4 h_{12} + h_{11}) / 2) • ![1, 1] ∈ Im(\underline{\overline{J}}_F^{N₂})`.
- `net6_psi_jets_and_triv`: for any `C³` branch `(b₁, b_c)` with `b_c(0) = 0`, shows
  `ψ(λ, 0) = 0` near `0`, `ψ_{yλ}(0, 0) = (g_{xλ} + 3 h_{1λ}) - (1/2) b_c'(0) (g_{xx} + 3 h_{11})`,
  and the repaired third derivative formula for `ψ_{yyy}(0, 0)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.2):
- Example `\label{ex:Fig_6}` (L1979–1999): `net6V`, `charpoly_net6W2_tail`,
  `rootMultiplicity_net6W2_three`, `hessianQuadH_net6W2`, `net6_psi_jets_and_triv`.

## Formalization Notes

- `main.tex:1999` reverses the sign of all six quadratic terms in `ψ_{yyy}(0, 0)` (coming from the
  sign of `W_{yy} = -(\underline{\overline{J}}_F^{N₂})⁻¹ H`); the true formula is proved in
  `net6_psi_jets_and_triv`.
-/

public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Filter Set Polynomial
open scoped Topology ContDiff

/-! ### Network 6 Tail Spectrum, Quadratic Hessian, and Exact `ψ` Jets -/

section Net6Setup

/-- Unit `3`-eigenvector `(1 / √2) • ![1, -1]` of `dropFirstSubmatrix net6W2.outLaplacian`. -/
@[expose] noncomputable def net6V : Fin 2 → ℝ := (1 / Real.sqrt 2) • ![1, -1]

lemma net6V_def : net6V = (1 / Real.sqrt 2) • (![1, -1] : Fin 2 → ℝ) := rfl

lemma net6V_ne_zero : net6V ≠ 0 := fun h0 ↦ by
  have h := congrFun h0 0
  simp [net6V] at h

lemma net6V_dot_self : net6V ⬝ᵥ net6V = 1 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [net6V, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (1 / Real.sqrt 2 * 1) * (1 / Real.sqrt 2 * 1) +
        (1 / Real.sqrt 2 * -1) * (1 / Real.sqrt 2 * -1) =
      2 / Real.sqrt 2 ^ 2 := by ring
    _ = 1 := by rw [hsq2]; norm_num

lemma net6V_mulVec :
    dropFirstSubmatrix net6W2.outLaplacian *ᵥ net6V = (3 : ℝ) • net6V := by
  rw [dropFirstSubmatrix_net6W2_outLaplacian, net6V_def]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma net6V_transpose_mulVec :
    (dropFirstSubmatrix net6W2.outLaplacian)ᵀ *ᵥ net6V = (3 : ℝ) • net6V := by
  rw [dropFirstSubmatrix_net6W2_outLaplacian, net6V_def]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem charpoly_net6W2_tail :
    (dropFirstSubmatrix net6W2.outLaplacian).charpoly = (X - C 1) * (X - C 3) := by
  rw [dropFirstSubmatrix_net6W2_outLaplacian, Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one, map_ofNat]
  ring

theorem rootMultiplicity_net6W2_three :
    (dropFirstSubmatrix net6W2.outLaplacian).charpoly.rootMultiplicity 3 = 1 := by
  rw [charpoly_net6W2_tail, Polynomial.rootMultiplicity_mul (mul_ne_zero
    (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero 3)),
    Polynomial.rootMultiplicity_eq_zero (by norm_num [Polynomial.IsRoot]), zero_add,
    Polynomial.rootMultiplicity_X_sub_C]
  simp

/-- Exact quadratic Hessian `hessianQuadH net6W2 g h z`, its evaluation on `net6V`
(`main.tex:1995`: `((g_{xx} - 4 h_{12} + h_{11}) / 2) • ![1, 1]`), and its inner product with
`![1, -1]`. -/
theorem hessianQuadH_net6W2 {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0)) :
    let gxx := iteratedDeriv 2 (fun x ↦ g (x, 0)) 0
    let h11 := iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0
    let h12 := fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0)
    (hessianQuadH net6W2 g h net6V = ((gxx - 4 * h12 + h11) / 2) • ![1, 1]) ∧
    (∀ z : Fin 2 → ℝ,
      ![1, -1] ⬝ᵥ hessianQuadH net6W2 g h z =
        (gxx + 3 * h11 + 2 * h12) * (z 0 ^ 2 - z 1 ^ 2)) := by
  intro gxx h11 h12
  have hh_s := isDiffusive_sndDeriv_sum_eq_zero hdiff hh
  have hg_f := (iteratedDeriv_two_g_eq_fderiv hg).symm
  have hh11_f := (iteratedDeriv_two_h_eq_fderiv hh).symm
  have hh22 : fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0) = -h11 - 2 * h12 := by
    linarith [hh_s, hh11_f]
  have hgen (z : Fin 2 → ℝ) :
      hessianQuadH net6W2 g h z =
        ![gxx * z 0 ^ 2 + h11 * z 0 ^ 2 + h11 * z 0 ^ 2 + 2 * h12 * z 0 * z 1 -
            (h11 + 2 * h12) * z 1 ^ 2,
          gxx * z 1 ^ 2 + h11 * z 1 ^ 2 + h11 * z 1 ^ 2 + 2 * h12 * z 1 * z 0 -
            (h11 + 2 * h12) * z 0 ^ 2] := by
    ext j; rw [hessianQuadH_apply_eq net6W2 hdiff hg hh z j, hg_f, hh11_f, hh22,
      dropFirstSubmatrix_net6W2_outLaplacian]
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two] <;>
      ring
  refine ⟨?_, fun z ↦ ?_⟩
  · have h1m : hessianQuadH net6W2 g h ![1, -1] = (gxx - 4 * h12 + h11) • ![1, 1] := by
      rw [hgen]; ext j; fin_cases j <;> simp <;> ring
    rw [net6V_def, hessianQuadH_smul net6W2 hg hh, h1m, smul_smul]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    congr 1; rw [div_pow, one_pow, hsq2]; ring
  · rw [hgen]; simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring

private lemma deriv3_comp_dir2 {φ : ℝ × ℝ → ℝ} (hφ : ContDiffAt ℝ 3 φ (0, 0)) (e : ℝ × ℝ) :
    iteratedDeriv 3 (fun x : ℝ ↦ φ (x • e)) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (0, 0) e e e := by
  let γ : ℝ → ℝ × ℝ := fun x ↦ x • e
  let f₁ : ℝ → ℝ := fun x ↦ fderiv ℝ φ (γ x) e
  let f₂ : ℝ → ℝ := fun x ↦ fderiv ℝ (fderiv ℝ φ) (γ x) e e
  have hγ0 : γ 0 = (0, 0) := by ext <;> simp [γ]
  have hγ_c : ContinuousAt γ 0 := (continuous_id.smul continuous_const).continuousAt
  have hev₁ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 φ (γ x) :=
    (hγ0 ▸ hγ_c.tendsto).eventually ((hφ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp))
  have hev_d1 : deriv (fun x ↦ φ (x • e)) =ᶠ[𝓝 0] f₁ := by
    filter_upwards [hev₁] with x hx
    exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x
      (by simpa [γ] using (hasDerivAt_id x).smul_const e : HasDerivAt γ e x)).deriv
  have hev_d2 : deriv f₁ =ᶠ[𝓝 0] f₂ := by
    have hev2 : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (fderiv ℝ φ) (γ x) :=
      (hγ0 ▸ hγ_c.tendsto).eventually
        ((hφ.fderiv_right (m := 2) (by norm_num)).eventually (by simp))
    filter_upwards [hev2] with x hx
    have hd := ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x
      (by simpa [γ] using (hasDerivAt_id x).smul_const e : HasDerivAt γ e x)).clm_apply
        (hasDerivAt_const x e)
    simpa [f₁, f₂] using hd.deriv
  have hd3 : HasDerivAt f₂ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (0, 0) e e e) 0 := by
    have h2 : ContDiffAt ℝ 2 (fderiv ℝ φ) (0, 0) := hφ.fderiv_right (m := 2) (by norm_num)
    have h2' : HasFDerivAt (fderiv ℝ (fderiv ℝ φ))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (0, 0)) (γ 0) := by
      rw [hγ0]; exact h2.hasFDerivAt_fderiv (by norm_num)
    have hd := ((h2'.comp 0 (f := γ)
      (by simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const e :
        HasDerivAt γ e 0).hasFDerivAt).clm_apply
        (hasFDerivAt_const e (0 : ℝ))).clm_apply (hasFDerivAt_const e (0 : ℝ))
    simpa [f₂, γ] using hd.hasDerivAt
  rw [show (3 : ℕ) = 1 + 2 from rfl, iteratedDeriv_succ', iteratedDeriv_succ',
    iteratedDeriv_one, ((hev_d1.deriv.trans hev_d2).deriv_eq).trans hd3.deriv]

private lemma deriv3_comp_dir3 {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiffAt ℝ 3 φ (0, 0, 0))
    (e : ℝ × ℝ × ℝ) :
    iteratedDeriv 3 (fun x : ℝ ↦ φ (x • e)) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (0, 0, 0) e e e := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun x ↦ x • e
  let f₁ : ℝ → ℝ := fun x ↦ fderiv ℝ φ (γ x) e
  let f₂ : ℝ → ℝ := fun x ↦ fderiv ℝ (fderiv ℝ φ) (γ x) e e
  have hγ0 : γ 0 = (0, 0, 0) := by ext <;> simp [γ]
  have hγ_c : ContinuousAt γ 0 := (continuous_id.smul continuous_const).continuousAt
  have hev₁ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 φ (γ x) :=
    (hγ0 ▸ hγ_c.tendsto).eventually ((hφ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp))
  have hev_d1 : deriv (fun x ↦ φ (x • e)) =ᶠ[𝓝 0] f₁ := by
    filter_upwards [hev₁] with x hx
    exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x
      (by simpa [γ] using (hasDerivAt_id x).smul_const e : HasDerivAt γ e x)).deriv
  have hev_d2 : deriv f₁ =ᶠ[𝓝 0] f₂ := by
    have hev2 : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (fderiv ℝ φ) (γ x) :=
      (hγ0 ▸ hγ_c.tendsto).eventually
        ((hφ.fderiv_right (m := 2) (by norm_num)).eventually (by simp))
    filter_upwards [hev2] with x hx
    have hd := ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x
      (by simpa [γ] using (hasDerivAt_id x).smul_const e : HasDerivAt γ e x)).clm_apply
        (hasDerivAt_const x e)
    simpa [f₁, f₂] using hd.deriv
  have hd3 : HasDerivAt f₂ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (0, 0, 0) e e e) 0 := by
    have h2 : ContDiffAt ℝ 2 (fderiv ℝ φ) (0, 0, 0) := hφ.fderiv_right (m := 2) (by norm_num)
    have h2' : HasFDerivAt (fderiv ℝ (fderiv ℝ φ))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (0, 0, 0)) (γ 0) := by
      rw [hγ0]; exact h2.hasFDerivAt_fderiv (by norm_num)
    have hd := ((h2'.comp 0 (f := γ)
      (by simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const e :
        HasDerivAt γ e 0).hasFDerivAt).clm_apply
        (hasFDerivAt_const e (0 : ℝ))).clm_apply (hasFDerivAt_const e (0 : ℝ))
    simpa [f₂, γ] using hd.hasDerivAt
  rw [show (3 : ℕ) = 1 + 2 from rfl, iteratedDeriv_succ', iteratedDeriv_succ',
    iteratedDeriv_one, ((hev_d1.deriv.trans hev_d2).deriv_eq).trans hd3.deriv]

private lemma deriv3_comp_scalar (φ : ℝ → ℝ) (hφ : ContDiffAt ℝ 3 φ 0) (u : ℝ → ℝ)
    (hu : ContDiffAt ℝ 3 u 0) (hu0 : u 0 = 0) {c₁ u₂ u₃ : ℝ}
    (hu1 : deriv u 0 = c₁) (hu2 : iteratedDeriv 2 u 0 = u₂) (hu3 : iteratedDeriv 3 u 0 = u₃) :
    iteratedDeriv 3 (fun y ↦ φ (u y)) 0 =
      c₁ ^ 3 * iteratedDeriv 3 φ 0 + 3 * c₁ * u₂ * iteratedDeriv 2 φ 0 + deriv φ 0 * u₃ := by
  let φ₂ : ℝ × ℝ → ℝ := fun q ↦ φ q.1
  have hφ₂ : ContDiffAt ℝ 3 φ₂ (0, 0) := hφ.comp (0, 0) contDiffAt_fst
  have h2_sc := iteratedDeriv_three_comp_prod hφ₂ hu (contDiffAt_const (c := (0 : ℝ))) hu0
    rfl hu1 (deriv_const (0 : ℝ) (0 : ℝ)) hu2 (b₂ := 0) (by simp) hu3 (b₃ := 0) (by simp)
  have h10 : fderiv ℝ φ₂ (0, 0) (1, 0) = deriv φ 0 := by
    have hd := (hφ.differentiableAt (by norm_num)).hasDerivAt
    have hc := (hasDerivAt_parameterCurve (hφ₂.differentiableAt (by norm_num))).unique hd
    simpa [timeFDeriv_apply, φ₂] using hc
  have h20 : fderiv ℝ (fderiv ℝ φ₂) (0, 0) (1, 0) (1, 0) = iteratedDeriv 2 φ 0 := by
    have hc := TauCeti.iteratedDeriv_two_comp (by simpa using hφ₂.of_le (by norm_num))
      (contDiffAt_id.prodMk contDiffAt_const : ContDiffAt ℝ 2 (fun x : ℝ ↦ (x, (0 : ℝ))) 0)
    have hd1 : deriv (fun x : ℝ ↦ (x, (0 : ℝ))) 0 = (1, (0 : ℝ)) :=
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).deriv
    have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ (x, (0 : ℝ))) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun x : ℝ ↦ (x, (0 : ℝ))) = fun _ ↦ (1, (0 : ℝ)) from
          funext fun x ↦ ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))).deriv,
        deriv_const]
    simp only [id_eq] at hc
    rw [hd1, hd2, map_zero, add_zero] at hc; exact hc.symm
  have h30 : fderiv ℝ (fderiv ℝ (fderiv ℝ φ₂)) (0, 0) (1, 0) (1, 0) (1, 0) =
      iteratedDeriv 3 φ 0 := by
    simpa [φ₂] using (deriv3_comp_dir2 hφ₂ ((1 : ℝ), (0 : ℝ))).symm
  simp only [φ₂, mul_zero, zero_mul, add_zero, zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 2 ≠ 0), h10, h20, h30] at h2_sc
  exact h2_sc

private lemma net6_psi_yyy_eq {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 3 g (0, 0)) (hh : ContDiffAt ℝ 3 h (0, 0, 0))
    (hg0 : g (0, 0) = 0) (hbc_cd : ContDiffAt ℝ 3 b_c 0) (hbc0 : b_c 0 = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + 3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0) :
    let ψ := tailReducedPsi 3 net6W2 g h b_c 3 net6V net6V (by decide) hg hh hdiff hbc_cd hbc0
      hcond hh1 rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
      net6V_transpose_mulVec
    let gxx := iteratedDeriv 2 (fun x ↦ g (x, 0)) 0
    let h1 := deriv (fun u ↦ h (u, 0, 0)) 0
    let h11 := iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0
    let h12 := fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0)
    let gxxx := fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (0, 0) (1, 0) (1, 0) (1, 0)
    let h111 := fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (1, 0, 0) (1, 0, 0) (1, 0, 0)
    let h122 := fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (1, 0, 0) (0, 1, 0) (0, 1, 0)
    iteratedDeriv 3 (fun y ↦ ψ (0, y)) 0 =
      (2 * gxxx * h1 + 6 * h1 * h111 + 12 * h1 * h122 + 3 * gxx ^ 2 +
        12 * gxx * h11 - 6 * gxx * h12 + 9 * h11 ^ 2 - 30 * h11 * h12 - 24 * h12 ^ 2) /
      (4 * h1) := by
  intro ψ gxx h1 h11 h12 gxxx h111 h122
  let W := tailComplementW 3 net6W2 g h b_c 3 net6V net6V (by decide) hg hh hdiff hbc_cd hbc0
    hcond hh1 rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
    net6V_transpose_mulVec
  have hg2 : ContDiffAt ℝ 2 g (0, 0) := hg.of_le (by norm_num)
  have hh2 : ContDiffAt ℝ 2 h (0, 0, 0) := hh.of_le (by norm_num)
  have hh1_d : h1 = fderiv ℝ h (0, 0, 0) (1, 0, 0) :=
    deriv_h_eq_fderiv (hh.differentiableAt (by norm_num))
  have hh1_ne0 : h1 ≠ 0 := by rw [hh1_d]; exact hh1
  let c : ℝ := 1 / Real.sqrt 2
  have hc_sq : c ^ 2 = 1 / 2 := by
    dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hW_cd : ContDiffAt ℝ 3 W (0, 0) :=
    contDiffAt_tailComplementW 3 net6W2 g h b_c 3 net6V net6V (by decide) hg hh hdiff hbc_cd hbc0
      hcond hh1 rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
      net6V_transpose_mulVec
  let a : ℝ → ℝ := fun y ↦ W (0, y) 0
  have ha_cd : ContDiffAt ℝ 3 a 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt.comp 0
      (hW_cd.comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id))
  have ha0 : a 0 = 0 := by
    simpa [a] using congrFun (tailComplementW_zero 3 net6W2 g h b_c 3 net6V net6V (by decide)
      hg hh hdiff hbc_cd hbc0 hcond hh1 rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec
      net6V_ne_zero net6V_transpose_mulVec) 0
  have ha1 : deriv a 0 = 0 := by
    have hw1 : deriv (fun y ↦ W (0, y)) 0 = 0 :=
      deriv_tailComplementW_y_zero 3 net6W2 g h b_c 3 net6V net6V (by decide) hg hh hdiff hbc_cd
        hbc0 hcond hh1 rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
        net6V_transpose_mulVec
    have hw_d := ((hW_cd.comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)).hasDerivAt
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      0).hasFDerivAt.comp_hasDerivAt 0 hw_d).deriv
    change deriv a 0 = deriv (fun y ↦ W (0, y)) 0 0 at hp
    rw [hp, hw1, Pi.zero_apply]
  have hW_symm (y : ℝ) : W (0, y) 1 = a y := by
    have hd := dotProduct_tailComplementW 3 net6W2 g h b_c 3 net6V net6V (by decide) hg hh hdiff
      hbc_cd hbc0 hcond hh1 rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec
      net6V_ne_zero net6V_transpose_mulVec (0, y)
    change net6V ⬝ᵥ W (0, y) = 0 at hd
    have hv0' : net6V 0 = 1 / Real.sqrt 2 := by simp [net6V]
    have hv1' : net6V 1 = -(1 / Real.sqrt 2) := by simp [net6V]
    rw [dotProduct, Fin.sum_univ_two, hv0', hv1'] at hd
    have hsq_pos : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
    have : W (0, y) 0 - W (0, y) 1 = 0 := by
      have h' : (1 / Real.sqrt 2) * (W (0, y) 0 - W (0, y) 1) = 0 := by linear_combination hd
      exact (mul_eq_zero.mp h').resolve_left hsq_pos.ne'
    linarith
  let α : ℝ → ℝ := fun y ↦ c * y + a y
  let β : ℝ → ℝ := fun y ↦ -c * y + a y
  have hα_cd : ContDiffAt ℝ 3 α 0 := (contDiffAt_const.mul contDiffAt_id).add ha_cd
  have hβ_cd : ContDiffAt ℝ 3 β 0 := (contDiffAt_const.mul contDiffAt_id).add ha_cd
  have hα0 : α 0 = 0 := by simp [α, ha0]
  have hβ0 : β 0 = 0 := by simp [β, ha0]
  have hα1 : deriv α 0 = c := by
    have hd := ((hasDerivAt_id (0 : ℝ)).const_mul c).fun_add
      ((ha_cd.differentiableAt (by norm_num)).hasDerivAt)
    simpa [α, ha1] using hd.deriv
  have hβ1 : deriv β 0 = -c := by
    have hd := ((hasDerivAt_id (0 : ℝ)).const_mul (-c)).fun_add
      ((ha_cd.differentiableAt (by norm_num)).hasDerivAt)
    simpa [β, ha1] using hd.deriv
  have hα2 : iteratedDeriv 2 α 0 = iteratedDeriv 2 a 0 := by
    have hc2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ c * y) 0 :=
      (contDiffAt_const.mul contDiffAt_id : ContDiffAt ℝ 2 (fun y : ℝ ↦ c * y) 0)
    rw [show α = fun y ↦ c * y + a y from rfl,
      iteratedDeriv_fun_add hc2 (ha_cd.of_le (by norm_num))]
    have hlin2 : iteratedDeriv 2 (fun y : ℝ ↦ c * y) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun y : ℝ ↦ c * y) = fun _ ↦ c from
          funext fun y ↦ ((hasDerivAt_id y).const_mul c).congr_deriv (mul_one c) |>.deriv,
        deriv_const]
    rw [hlin2, zero_add]
  have hβ2 : iteratedDeriv 2 β 0 = iteratedDeriv 2 a 0 := by
    have hc2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ -c * y) 0 :=
      (contDiffAt_const.mul contDiffAt_id : ContDiffAt ℝ 2 (fun y : ℝ ↦ -c * y) 0)
    rw [show β = fun y ↦ -c * y + a y from rfl,
      iteratedDeriv_fun_add hc2 (ha_cd.of_le (by norm_num))]
    have hlin2 : iteratedDeriv 2 (fun y : ℝ ↦ -c * y) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun y : ℝ ↦ -c * y) = fun _ ↦ -c from
          funext fun y ↦ ((hasDerivAt_id y).const_mul (-c)).congr_deriv (mul_one (-c)) |>.deriv,
        deriv_const]
    rw [hlin2, zero_add]
  have hα3 : iteratedDeriv 3 α 0 = iteratedDeriv 3 a 0 := by
    have hc3 : ContDiffAt ℝ 3 (fun y : ℝ ↦ c * y) 0 :=
      (contDiffAt_const.mul contDiffAt_id : ContDiffAt ℝ 3 (fun y : ℝ ↦ c * y) 0)
    rw [show α = fun y ↦ c * y + a y from rfl, iteratedDeriv_fun_add hc3 ha_cd]
    have hlin3 : iteratedDeriv 3 (fun y : ℝ ↦ c * y) 0 = 0 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_one,
        show deriv (fun y : ℝ ↦ c * y) = fun _ ↦ c from
          funext fun y ↦ ((hasDerivAt_id y).const_mul c).congr_deriv (mul_one c) |>.deriv,
        deriv_const']
      simp
    rw [hlin3, zero_add]
  have hβ3 : iteratedDeriv 3 β 0 = iteratedDeriv 3 a 0 := by
    have hc3 : ContDiffAt ℝ 3 (fun y : ℝ ↦ -c * y) 0 :=
      (contDiffAt_const.mul contDiffAt_id : ContDiffAt ℝ 3 (fun y : ℝ ↦ -c * y) 0)
    rw [show β = fun y ↦ -c * y + a y from rfl, iteratedDeriv_fun_add hc3 ha_cd]
    have hlin3 : iteratedDeriv 3 (fun y : ℝ ↦ -c * y) 0 = 0 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_one,
        show deriv (fun y : ℝ ↦ -c * y) = fun _ ↦ -c from
          funext fun y ↦ ((hasDerivAt_id y).const_mul (-c)).congr_deriv (mul_one (-c)) |>.deriv,
        deriv_const']
      simp
    rw [hlin3, zero_add]
  let F₀ : ℝ × ℝ → ℝ := fun q ↦ g (q.1, 0) + h (q.1, 0, 0) + h (q.1, q.2, 0)
  let fh : ℝ × ℝ → ℝ := fun q ↦ h (q.1, q.2, 0)
  have hfh_cd : ContDiffAt ℝ 3 fh (0, 0) :=
    hh.comp (0, 0) (f := fun q : ℝ × ℝ ↦ (q.1, q.2, (0 : ℝ)))
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have hF₀_cd : ContDiffAt ℝ 3 F₀ (0, 0) :=
    ((hg.comp (0, 0) (f := fun q : ℝ × ℝ ↦ (q.1, (0 : ℝ)))
      (contDiffAt_fst.prodMk contDiffAt_const)).add
      (hh.comp (0, 0) (f := fun q : ℝ × ℝ ↦ (q.1, (0 : ℝ), (0 : ℝ)))
        (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_const)))).add hfh_cd
  have hfh_eq := fderiv_h_slice_eq hh
  have hfh_sum := isDiffusive_thirdDeriv_sum_eq_zero hdiff hh
  have hφ_row (y : ℝ) :
      reducedTailPhi net6W2 g h b_c (0, y • net6V + W (0, y)) =
        ![F₀ (α y, β y), F₀ (β y, α y)] := by
    have hvec : y • net6V + W (0, y) = ![α y, β y] := by
      ext j; fin_cases j
      · simp [net6V, α, c, mul_comm, a]
      · simp [net6V, β, c, hW_symm y]; ring
    rw [hvec, reducedTailPhi_apply, hbc0]
    ext j; fin_cases j <;>
      simp [tailSystem_apply, Fin.sum_univ_two, net6W2_apply, hdiff _ 0, F₀, add_assoc]
  have hev_span := eventually_reducedTailPhi_tailComplementW_eq_smul (k := 3) (by decide) net6W2
    g h b_c 3 net6V net6V hg hh hdiff hbc_cd hbc0 hg0 hcond hh1
    rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero net6V_transpose_mulVec
  have hev_y : ∀ᶠ y : ℝ in 𝓝 0, F₀ (α y, β y) + F₀ (β y, α y) = 0 := by
    have hy := ((continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun y : ℝ ↦ ((0 : ℝ), y)) 0).tendsto).eventually hev_span
    filter_upwards [hy] with y hy_eq
    have h0 := congrFun hy_eq 0
    have h1 := congrFun hy_eq 1
    have hr := hφ_row y
    change reducedTailPhi net6W2 g h b_c (0, y • net6V + W (0, y)) 0 = _ at h0
    change reducedTailPhi net6W2 g h b_c (0, y • net6V + W (0, y)) 1 = _ at h1
    rw [hr] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, net6V]
      at h0 h1
    linarith
  have hpsi_eq (y : ℝ) : ψ (0, y) = c * (F₀ (α y, β y) - F₀ (β y, α y)) := by
    dsimp only [ψ]
    rw [tailReducedPsi_apply]
    change net6V ⬝ᵥ reducedTailPhi net6W2 g h b_c (0, y • net6V + W (0, y)) = _
    rw [hφ_row y]
    simp [net6V, c, dotProduct, Fin.sum_univ_two]; ring
  have hF0_cd2 : ContDiffAt ℝ 2 F₀ (0, 0) := hF₀_cd.of_le (by norm_num)
  have hF_fd10 : fderiv ℝ F₀ (0, 0) (1, 0) = -h1 := by
    have hd := hasDerivAt_parameterCurve (hF₀_cd.differentiableAt (by norm_num))
    have hg_d := hasDerivAt_parameterCurve (hg.differentiableAt (by norm_num))
    have hh_d := hasDerivAt_parameterCurve (x := ((0 : ℝ), (0 : ℝ)))
      (hh.differentiableAt (by norm_num))
    have hgx_eq : fderiv ℝ g (0, 0) (1, 0) = -3 * h1 := by rw [hh1_d]; linarith
    have htot := hd.unique ((hg_d.fun_add hh_d).fun_add hh_d)
    simp only [timeFDeriv_apply, show ((1 : ℝ), (0 : ℝ × ℝ)) = (1, 0, 0) from rfl, ← hh1_d,
      hgx_eq] at htot
    linarith
  have hF_fd01 : fderiv ℝ F₀ (0, 0) (0, 1) = -h1 := by
    have hd := (hF₀_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
    have hh_d := ((hh.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_id' (0 : ℝ)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)))))
    have htot := hd.unique (((hasDerivAt_const (0 : ℝ) (g (0, 0) + h (0, 0, 0))).fun_add hh_d))
    have hdiff2 : fderiv ℝ h (0, 0, 0) (0, 1, 0) = -h1 := by
      rw [hh1_d]; exact eq_neg_of_add_eq_zero_right
        (isDiffusive_deriv_add_eq_zero hdiff (hh.differentiableAt (by norm_num)))
    rw [htot, zero_add, hdiff2]
  have hid2 : iteratedDeriv 2 (id : ℝ → ℝ) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from funext fun x ↦ (hasDerivAt_id x).deriv,
      deriv_const]
  have hF_d2_10 : fderiv ℝ (fderiv ℝ F₀) (0, 0) (1, 0) (1, 0) = gxx + 2 * h11 := by
    have h1 := iteratedDeriv_two_comp_prod hF0_cd2 (contDiffAt_id (E := ℝ))
      (contDiffAt_const (c := (0 : ℝ))) rfl rfl
    have h1' : iteratedDeriv 2 (fun x : ℝ ↦ F₀ (x, 0)) 0 =
        fderiv ℝ (fderiv ℝ F₀) (0, 0) (1, 0) (1, 0) := by
      simpa [hid2] using h1
    have hg_x2 : ContDiffAt ℝ 2 (fun x : ℝ ↦ g (x, 0)) 0 :=
      (hg.of_le (by norm_num)).comp 0 (f := fun x : ℝ ↦ (x, (0 : ℝ)))
        (contDiffAt_id.prodMk contDiffAt_const)
    have hh_x2 : ContDiffAt ℝ 2 (fun x : ℝ ↦ h (x, 0, 0)) 0 :=
      (hh.of_le (by norm_num)).comp 0 (f := fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ)))
        (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have hs := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv 2 f 0)
      (funext fun x : ℝ ↦ show F₀ (x, 0) = g (x, 0) + 2 * h (x, 0, 0) by dsimp [F₀]; ring)
    rw [iteratedDeriv_fun_add hg_x2 (contDiffAt_const.mul hh_x2),
      iteratedDeriv_const_mul_field] at hs
    dsimp only [gxx, h11]; rw [← h1', hs]
  have hF_d2_01 : fderiv ℝ (fderiv ℝ F₀) (0, 0) (0, 1) (0, 1) = -h11 - 2 * h12 := by
    have h1 := iteratedDeriv_two_comp_prod hF0_cd2 (contDiffAt_const (c := (0 : ℝ)))
      (contDiffAt_id (E := ℝ)) rfl rfl
    have h1' : iteratedDeriv 2 (fun y : ℝ ↦ F₀ (0, y)) 0 =
        fderiv ℝ (fderiv ℝ F₀) (0, 0) (0, 1) (0, 1) := by
      simpa [hid2] using h1
    have hfh2 : iteratedDeriv 2 (fun y : ℝ ↦ fh (0, y)) 0 = -h11 - 2 * h12 := by
      have h2 := iteratedDeriv_two_comp_prod (hfh_cd.of_le (by norm_num))
        (contDiffAt_const (c := (0 : ℝ))) (contDiffAt_id (E := ℝ)) rfl rfl
      have h2' : iteratedDeriv 2 (fun y : ℝ ↦ fh (0, y)) 0 =
          fderiv ℝ (fderiv ℝ fh) (0, 0) (0, 1) (0, 1) := by
        simpa [hid2] using h2
      have hh11' : fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) = h11 :=
        (iteratedDeriv_two_h_eq_fderiv hh2).symm
      have hs := isDiffusive_sndDeriv_sum_eq_zero hdiff hh2
      rw [h2']; dsimp only [fh]; rw [hfh_eq.2.2.1]
      change fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0) = -h11 - 2 * h12
      linarith [hs, hh11']
    have hconst_2 : ContDiffAt ℝ 2 (fun _ : ℝ ↦ g (0, 0) + h (0, 0, 0)) 0 := contDiffAt_const
    have hfh_y2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ fh (0, y)) 0 :=
      (hfh_cd.of_le (by norm_num)).comp 0 (f := fun y : ℝ ↦ ((0 : ℝ), y))
        (contDiffAt_const.prodMk contDiffAt_id)
    have hc0 : iteratedDeriv 2 (fun _ : ℝ ↦ g (0, 0) + h (0, 0, 0)) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
    have hs : iteratedDeriv 2 (fun y : ℝ ↦ F₀ (0, y)) 0 = -h11 - 2 * h12 := by
      change iteratedDeriv 2 (fun y : ℝ ↦ (g (0, 0) + h (0, 0, 0)) + fh (0, y)) 0 = -h11 - 2 * h12
      rw [iteratedDeriv_fun_add hconst_2 hfh_y2, hc0, zero_add, hfh2]
    rw [← h1', hs]
  have hF_d2_12 : fderiv ℝ (fderiv ℝ F₀) (0, 0) (1, 0) (0, 1) = h12 := by
    have hev_u : (fun u : ℝ ↦ deriv (fun y ↦ F₀ (u, y)) 0) =ᶠ[𝓝 0]
        fun u ↦ fderiv ℝ h (u, 0, 0) (0, 1, 0) := by
      have hev_h : ∀ᶠ u : ℝ in 𝓝 0, DifferentiableAt ℝ h (u, 0, 0) :=
        (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)).tendsto.eventually
          (((hh2.eventually (by simp))).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
      filter_upwards [hev_h] with u hu
      have hc := ((hasDerivAt_const (0 : ℝ) (g (u, 0) + h (u, 0, 0))).fun_add
        (hu.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) u).prodMk
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))))).deriv
      simpa [F₀] using hc
    have hlhs : deriv (fun u ↦ deriv (fun y ↦ F₀ (u, y)) 0) 0 =
        fderiv ℝ (fderiv ℝ F₀) (0, 0) (1, 0) (0, 1) := by
      rw [deriv_deriv_comm (by simpa using hF0_cd2),
        TauCeti.deriv_deriv_slice_left hF0_cd2 (by simp)]
    have hrhs : deriv (fun u ↦ fderiv ℝ h (u, 0, 0) (0, 1, 0)) 0 = h12 := by
      have hhd := ((hh2.hasFDerivAt_fderiv le_rfl).comp 0
        (f := fun u : ℝ ↦ (u, (0 : ℝ), (0 : ℝ)))
        ((hasDerivAt_id' (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).hasFDerivAt).clm_apply
          (hasFDerivAt_const ((0 : ℝ), (1 : ℝ), (0 : ℝ)) (0 : ℝ))
      simpa [h12] using hhd.hasDerivAt.deriv
    rw [← hlhs, hev_u.deriv_eq, hrhs]
  have hg3_id : iteratedDeriv 3 (fun x ↦ g (x, 0)) 0 = gxxx := by
    simpa [Prod.smul_mk] using deriv3_comp_dir2 hg ((1 : ℝ), (0 : ℝ))
  have hh3_id : iteratedDeriv 3 (fun u ↦ h (u, 0, 0)) 0 = h111 := by
    simpa [Prod.smul_mk] using deriv3_comp_dir3 hh ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  have ha2_eq : iteratedDeriv 2 a 0 = (gxx - 4 * h12 + h11) / (4 * h1) := by
    have hg0_2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ g (α y, 0)) 0 :=
      (by rwa [hα0] : ContDiffAt ℝ 2 g (α 0, 0)).comp (0 : ℝ) (f := fun y : ℝ ↦ (α y, (0 : ℝ)))
        ((hα_cd.of_le (by norm_num)).prodMk contDiffAt_const)
    have hh0_2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ h (α y, 0, 0)) 0 :=
      (by rwa [hα0] : ContDiffAt ℝ 2 h (α 0, 0, 0)).comp (0 : ℝ)
        (f := fun y : ℝ ↦ (α y, (0 : ℝ), (0 : ℝ)))
        ((hα_cd.of_le (by norm_num)).prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have hfh0_2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ fh (α y, β y)) 0 :=
      (by rw [hα0, hβ0]; exact hfh_cd.of_le (by norm_num) :
        ContDiffAt ℝ 2 fh (α 0, β 0)).comp (0 : ℝ) (f := fun y : ℝ ↦ (α y, β y))
        ((hα_cd.of_le (by norm_num)).prodMk (hβ_cd.of_le (by norm_num)))
    have hF0_αβ : ContDiffAt ℝ 2 (fun y : ℝ ↦ F₀ (α y, β y)) 0 :=
      (hg0_2.add hh0_2).add hfh0_2
    have hF0_βα : ContDiffAt ℝ 2 (fun y : ℝ ↦ F₀ (β y, α y)) 0 := by
      have hg0_2' : ContDiffAt ℝ 2 (fun y : ℝ ↦ g (β y, 0)) 0 :=
        (by rwa [hβ0] : ContDiffAt ℝ 2 g (β 0, 0)).comp (0 : ℝ)
          (f := fun y : ℝ ↦ (β y, (0 : ℝ)))
          ((hβ_cd.of_le (by norm_num)).prodMk contDiffAt_const)
      have hh0_2' : ContDiffAt ℝ 2 (fun y : ℝ ↦ h (β y, 0, 0)) 0 :=
        (by rwa [hβ0] : ContDiffAt ℝ 2 h (β 0, 0, 0)).comp (0 : ℝ)
          (f := fun y : ℝ ↦ (β y, (0 : ℝ), (0 : ℝ)))
          ((hβ_cd.of_le (by norm_num)).prodMk (contDiffAt_const.prodMk contDiffAt_const))
      have hfh0_2' : ContDiffAt ℝ 2 (fun y : ℝ ↦ fh (β y, α y)) 0 :=
        (by rw [hβ0, hα0]; exact hfh_cd.of_le (by norm_num) :
          ContDiffAt ℝ 2 fh (β 0, α 0)).comp (0 : ℝ) (f := fun y : ℝ ↦ (β y, α y))
          ((hβ_cd.of_le (by norm_num)).prodMk (hα_cd.of_le (by norm_num)))
      exact (hg0_2'.add hh0_2').add hfh0_2'
    have h2_sum : iteratedDeriv 2 (fun y : ℝ ↦ F₀ (α y, β y)) 0 +
        iteratedDeriv 2 (fun y : ℝ ↦ F₀ (β y, α y)) 0 = 0 := by
      have hev_eq : (fun y : ℝ ↦ F₀ (α y, β y) + F₀ (β y, α y)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := hev_y
      rw [← iteratedDeriv_fun_add hF0_αβ hF0_βα, hev_eq.iteratedDeriv_eq 2,
        iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
    have h2_F (u w : ℝ → ℝ) (hu : ContDiffAt ℝ 2 u 0) (hw : ContDiffAt ℝ 2 w 0)
        (hu0 : u 0 = 0) (hw0 : w 0 = 0) {d₁ d₂ : ℝ} (hu1 : deriv u 0 = d₁)
        (hw1 : deriv w 0 = d₂) (hu2 : iteratedDeriv 2 u 0 = iteratedDeriv 2 a 0)
        (hw2 : iteratedDeriv 2 w 0 = iteratedDeriv 2 a 0) :
        iteratedDeriv 2 (fun y : ℝ ↦ F₀ (u y, w y)) 0 =
          d₁ ^ 2 * (gxx + 2 * h11) + 2 * d₁ * d₂ * h12 +
            d₂ ^ 2 * (-h11 - 2 * h12) - 2 * h1 * iteratedDeriv 2 a 0 := by
      have hF_eval := iteratedDeriv_two_comp_prod hF0_cd2 hu hw hu0 hw0
      have hlin_sum : fderiv ℝ F₀ (0, 0) (1, 0) + fderiv ℝ F₀ (0, 0) (0, 1) = -2 * h1 := by
        rw [hF_fd10, hF_fd01]; ring
      rw [hF_d2_10, hF_d2_12, hF_d2_01, hu1, hw1, hu2, hw2] at hF_eval
      rw [hF_eval]; linear_combination iteratedDeriv 2 a 0 * hlin_sum
    have hA := h2_F α β (hα_cd.of_le (by norm_num)) (hβ_cd.of_le (by norm_num)) hα0 hβ0
      hα1 hβ1 hα2 hβ2
    have hB := h2_F β α (hβ_cd.of_le (by norm_num)) (hα_cd.of_le (by norm_num)) hβ0 hα0
      hβ1 hα1 hβ2 hα2
    rw [hA, hB, show (-c) ^ 2 = c ^ 2 by ring,
      show 2 * c * -c = -(2 * c ^ 2) by ring,
      show 2 * -c * c = -(2 * c ^ 2) by ring, hc_sq] at h2_sum
    field_simp [hh1_ne0]; linarith
  have hg1_cd : ContDiffAt ℝ 3 (fun x ↦ g (x, 0)) 0 :=
    hg.comp 0 (f := fun x : ℝ ↦ (x, (0 : ℝ))) (contDiffAt_id.prodMk contDiffAt_const)
  have hh1_cd : ContDiffAt ℝ 3 (fun u ↦ h (u, 0, 0)) 0 :=
    hh.comp 0 (f := fun u : ℝ ↦ (u, (0 : ℝ), (0 : ℝ)))
      (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  have hfh_αβ_cd : ContDiffAt ℝ 3 (fun y ↦ fh (α y, β y)) 0 :=
    (by rwa [hα0, hβ0] : ContDiffAt ℝ 3 fh (α 0, β 0)).comp 0
      (f := fun y : ℝ ↦ (α y, β y)) (hα_cd.prodMk hβ_cd)
  have hfh_βα_cd : ContDiffAt ℝ 3 (fun y ↦ fh (β y, α y)) 0 :=
    (by rwa [hβ0, hα0] : ContDiffAt ℝ 3 fh (β 0, α 0)).comp 0
      (f := fun y : ℝ ↦ (β y, α y)) (hβ_cd.prodMk hα_cd)
  have h_gα_cd : ContDiffAt ℝ 3 (fun y ↦ g (α y, 0)) 0 :=
    (by rwa [hα0] : ContDiffAt ℝ 3 (fun x ↦ g (x, 0)) (α 0)).comp 0 hα_cd
  have h_gβ_cd : ContDiffAt ℝ 3 (fun y ↦ g (β y, 0)) 0 :=
    (by rwa [hβ0] : ContDiffAt ℝ 3 (fun x ↦ g (x, 0)) (β 0)).comp 0 hβ_cd
  have h_hα_cd : ContDiffAt ℝ 3 (fun y ↦ h (α y, 0, 0)) 0 :=
    (by rwa [hα0] : ContDiffAt ℝ 3 (fun u ↦ h (u, 0, 0)) (α 0)).comp 0 hα_cd
  have h_hβ_cd : ContDiffAt ℝ 3 (fun y ↦ h (β y, 0, 0)) 0 :=
    (by rwa [hβ0] : ContDiffAt ℝ 3 (fun u ↦ h (u, 0, 0)) (β 0)).comp 0 hβ_cd
  have hF0_αβ_3 : ContDiffAt ℝ 3 (fun y ↦ F₀ (α y, β y)) 0 :=
    (h_gα_cd.add h_hα_cd).add hfh_αβ_cd
  have hF0_βα_3 : ContDiffAt ℝ 3 (fun y ↦ F₀ (β y, α y)) 0 :=
    (h_gβ_cd.add h_hβ_cd).add hfh_βα_cd
  have hpsi_3 : iteratedDeriv 3 (fun y ↦ ψ (0, y)) 0 =
      c * (iteratedDeriv 3 (fun y ↦ F₀ (α y, β y)) 0 -
        iteratedDeriv 3 (fun y ↦ F₀ (β y, α y)) 0) := by
    have hev_p : (fun y ↦ ψ (0, y)) = fun y ↦ c * (F₀ (α y, β y) - F₀ (β y, α y)) :=
      funext hpsi_eq
    rw [hev_p, iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hF0_αβ_3 hF0_βα_3]
  have hF0_αβ_split : iteratedDeriv 3 (fun y ↦ F₀ (α y, β y)) 0 =
      iteratedDeriv 3 (fun y ↦ g (α y, 0)) 0 + iteratedDeriv 3 (fun y ↦ h (α y, 0, 0)) 0 +
        iteratedDeriv 3 (fun y ↦ fh (α y, β y)) 0 := by
    rw [show (fun y ↦ F₀ (α y, β y)) = fun y ↦ (g (α y, 0) + h (α y, 0, 0)) + fh (α y, β y)
        from rfl,
      iteratedDeriv_fun_add (h_gα_cd.add h_hα_cd) hfh_αβ_cd,
      iteratedDeriv_fun_add h_gα_cd h_hα_cd]
  have hF0_βα_split : iteratedDeriv 3 (fun y ↦ F₀ (β y, α y)) 0 =
      iteratedDeriv 3 (fun y ↦ g (β y, 0)) 0 + iteratedDeriv 3 (fun y ↦ h (β y, 0, 0)) 0 +
        iteratedDeriv 3 (fun y ↦ fh (β y, α y)) 0 := by
    rw [show (fun y ↦ F₀ (β y, α y)) = fun y ↦ (g (β y, 0) + h (β y, 0, 0)) + fh (β y, α y)
        from rfl,
      iteratedDeriv_fun_add (h_gβ_cd.add h_hβ_cd) hfh_βα_cd,
      iteratedDeriv_fun_add h_gβ_cd h_hβ_cd]
  have h_gα := deriv3_comp_scalar (fun x ↦ g (x, 0)) hg1_cd α hα_cd hα0 hα1 hα2 hα3
  have h_gβ := deriv3_comp_scalar (fun x ↦ g (x, 0)) hg1_cd β hβ_cd hβ0 hβ1 hβ2 hβ3
  have h_hα := deriv3_comp_scalar (fun u ↦ h (u, 0, 0)) hh1_cd α hα_cd hα0 hα1 hα2 hα3
  have h_hβ := deriv3_comp_scalar (fun u ↦ h (u, 0, 0)) hh1_cd β hβ_cd hβ0 hβ1 hβ2 hβ3
  have h_fhαβ := iteratedDeriv_three_comp_prod hfh_cd hα_cd hβ_cd hα0 hβ0 hα1 hβ1 hα2 hβ2 hα3 hβ3
  have h_fhβα := iteratedDeriv_three_comp_prod hfh_cd hβ_cd hα_cd hβ0 hα0 hβ1 hα1 hβ2 hα2 hβ3 hα3
  have hfh_11 : fderiv ℝ (fderiv ℝ fh) (0, 0) (1, 0) (1, 0) = h11 := by
    dsimp only [fh, h11]; rw [hfh_eq.1, iteratedDeriv_two_h_eq_fderiv hh2]
  have hfh_22 : fderiv ℝ (fderiv ℝ fh) (0, 0) (0, 1) (0, 1) = -h11 - 2 * h12 := by
    have hh11' : fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) = h11 :=
      (iteratedDeriv_two_h_eq_fderiv hh2).symm
    have hs := isDiffusive_sndDeriv_sum_eq_zero hdiff hh2
    dsimp only [fh]; rw [hfh_eq.2.2.1]
    change fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0) = -h11 - 2 * h12
    linarith [hs, hh11']
  have hfh_111 : fderiv ℝ (fderiv ℝ (fderiv ℝ fh)) (0, 0) (1, 0) (1, 0) (1, 0) = h111 :=
    hfh_eq.2.2.2.1
  have hfh_122 : fderiv ℝ (fderiv ℝ (fderiv ℝ fh)) (0, 0) (1, 0) (0, 1) (0, 1) = h122 :=
    hfh_eq.2.2.2.2
  have hfh_sum' : fderiv ℝ (fderiv ℝ (fderiv ℝ fh)) (0, 0) (0, 1) (0, 1) (0, 1) =
      -h111 - 3 * fderiv ℝ (fderiv ℝ (fderiv ℝ fh)) (0, 0) (1, 0) (1, 0) (0, 1) - 3 * h122 := by
    have hs : fderiv ℝ (fderiv ℝ (fderiv ℝ fh)) (0, 0) (1, 0) (1, 0) (1, 0) +
        3 * fderiv ℝ (fderiv ℝ (fderiv ℝ fh)) (0, 0) (1, 0) (1, 0) (0, 1) +
        3 * fderiv ℝ (fderiv ℝ (fderiv ℝ fh)) (0, 0) (1, 0) (0, 1) (0, 1) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ fh)) (0, 0) (0, 1) (0, 1) (0, 1) = 0 := hfh_sum
    rw [hfh_111, hfh_122] at hs
    linarith
  have hg_diff : iteratedDeriv 3 (fun y ↦ g (α y, 0)) 0 -
      iteratedDeriv 3 (fun y ↦ g (β y, 0)) 0 =
      2 * c ^ 3 * gxxx + 6 * c * iteratedDeriv 2 a 0 * gxx := by
    rw [h_gα, h_gβ, hg3_id]; dsimp only [gxx]; ring
  have hh_diff : iteratedDeriv 3 (fun y ↦ h (α y, 0, 0)) 0 -
      iteratedDeriv 3 (fun y ↦ h (β y, 0, 0)) 0 =
      2 * c ^ 3 * h111 + 6 * c * iteratedDeriv 2 a 0 * h11 := by
    rw [h_hα, h_hβ, hh3_id]; dsimp only [h11]; ring
  have hfh_diff : iteratedDeriv 3 (fun y ↦ fh (α y, β y)) 0 -
      iteratedDeriv 3 (fun y ↦ fh (β y, α y)) 0 =
      4 * c ^ 3 * h111 + 12 * c ^ 3 * h122 +
        12 * c * iteratedDeriv 2 a 0 * (h11 + h12) := by
    rw [h_fhαβ, h_fhβα, hfh_sum', hfh_111, hfh_122, hfh_11, hfh_22]; ring
  have hsq_4 : c ^ 4 = (1 / 4 : ℝ) := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = (1 / 2) ^ 2 := by rw [hc_sq]
      _ = 1 / 4 := by norm_num
  have hsum_diff : iteratedDeriv 3 (fun y ↦ F₀ (α y, β y)) 0 -
      iteratedDeriv 3 (fun y ↦ F₀ (β y, α y)) 0 =
      2 * c ^ 3 * (gxxx + 3 * h111 + 6 * h122) +
        6 * c * iteratedDeriv 2 a 0 * (gxx + 3 * h11 + 2 * h12) := by
    rw [hF0_αβ_split, hF0_βα_split]
    linear_combination hg_diff + hh_diff + hfh_diff
  rw [hpsi_3, hsum_diff, ha2_eq]
  calc
    c * (2 * c ^ 3 * (gxxx + 3 * h111 + 6 * h122) +
          6 * c * ((gxx - 4 * h12 + h11) / (4 * h1)) * (gxx + 3 * h11 + 2 * h12)) =
        2 * c ^ 4 * (gxxx + 3 * h111 + 6 * h122) +
          6 * c ^ 2 * ((gxx - 4 * h12 + h11) * (gxx + 3 * h11 + 2 * h12) / (4 * h1)) := by ring
    _ = 2 * (1 / 4) * (gxxx + 3 * h111 + 6 * h122) +
          6 * (1 / 2) * ((gxx - 4 * h12 + h11) * (gxx + 3 * h11 + 2 * h12) / (4 * h1)) := by
        rw [hsq_4, hc_sq]
    _ = (2 * gxxx * h1 + 6 * h1 * h111 + 12 * h1 * h122 + 3 * gxx ^ 2 +
          12 * gxx * h11 - 6 * gxx * h12 + 9 * h11 ^ 2 - 30 * h11 * h12 - 24 * h12 ^ 2) /
        (4 * h1) := by field_simp [hh1_ne0]; ring

/-- For any `C³` branch `(b_c)` with `b_c(0) = 0`, `g_x + 3 h₁ = 0`, and `h₁ ≠ 0`, the tail
Lyapunov–Schmidt reduction on `net6W2` at `μ = 3` (`v = v* = net6V`) satisfies:
1. `b_c'(0) L_{N₂}^c ∈ Im(\underline{\overline{J}}_F^{N₂})` and
   `H ∈ Im(\underline{\overline{J}}_F^{N₂})`;
2. `W(λ, 0) = ![s(λ), s(λ)]` and `ψ(λ, 0) = 0` near `λ = 0`;
3. `ψ_{yλ}(0, 0) = (g_{xλ} + 3 h_{1λ}) - (1 / 2) * b_c'(0) * (g_{xx} + 3 h_{11})`;
4. the exact repaired third derivative `ψ_{yyy}(0, 0)` (correcting the quadratic sign error in
   `main.tex:1999`). -/
theorem net6_psi_jets_and_triv {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 3 g (0, 0)) (hh : ContDiffAt ℝ 3 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hbc_cd : ContDiffAt ℝ 3 b_c 0) (hbc0 : b_c 0 = 0)
    (hcond : fderiv ℝ g (0, 0) (1, 0) + 3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0) :
    let ψ := tailReducedPsi 3 net6W2 g h b_c 3 net6V net6V (by decide) hg hh hdiff hbc_cd hbc0
      hcond hh1 rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
      net6V_transpose_mulVec
    let W := tailComplementW 3 net6W2 g h b_c 3 net6V net6V (by decide) hg hh hdiff hbc_cd hbc0
      hcond hh1 rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
      net6V_transpose_mulVec
    let gxx := iteratedDeriv 2 (fun x ↦ g (x, 0)) 0
    let h1 := deriv (fun u ↦ h (u, 0, 0)) 0
    let h11 := iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0
    let h12 := fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0)
    let gxxx := fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (0, 0) (1, 0) (1, 0) (1, 0)
    let h111 := fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (1, 0, 0) (1, 0, 0) (1, 0, 0)
    let h122 := fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (1, 0, 0) (0, 1, 0) (0, 1, 0)
    ((deriv b_c 0) • firstCol net6W2.outLaplacian ∈
      LinearMap.range (tailJacobianMatrix net6W2 g h).toLin') ∧
    (hessianQuadH net6W2 g h net6V ∈ LinearMap.range (tailJacobianMatrix net6W2 g h).toLin') ∧
    (∃ s : ℝ → ℝ, ContDiffAt ℝ 3 s 0 ∧ s 0 = 0 ∧
      deriv s 0 = -(1 / 2 : ℝ) * deriv b_c 0 ∧
      (∀ᶠ lam in 𝓝 (0 : ℝ), g (s lam, lam) + h (s lam, b_c lam, lam) = 0) ∧
      (∀ᶠ lam in 𝓝 (0 : ℝ), W (lam, 0) = ![s lam, s lam] ∧ ψ (lam, 0) = 0)) ∧
    deriv (fun lam ↦ deriv (fun y ↦ ψ (lam, y)) 0) 0 =
      (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) -
      (1 / 2 : ℝ) * deriv b_c 0 * (gxx + 3 * h11) ∧
    iteratedDeriv 3 (fun y ↦ ψ (0, y)) 0 =
      (2 * gxxx * h1 + 6 * h1 * h111 + 12 * h1 * h122 + 3 * gxx ^ 2 +
        12 * gxx * h11 - 6 * gxx * h12 + 9 * h11 ^ 2 - 30 * h11 * h12 - 24 * h12 ^ 2) /
      (4 * h1) := by
  intro ψ W gxx h1 h11 h12 gxxx h111 h122
  have hg2 : ContDiffAt ℝ 2 g (0, 0) := hg.of_le (by norm_num)
  have hh2 : ContDiffAt ℝ 2 h (0, 0, 0) := hh.of_le (by norm_num)
  have hh1_d : h1 = fderiv ℝ h (0, 0, 0) (1, 0, 0) :=
    deriv_h_eq_fderiv (hh.differentiableAt (by norm_num))
  have hh1_ne0 : h1 ≠ 0 := by rw [hh1_d]; exact hh1
  have him : (deriv b_c 0) • firstCol net6W2.outLaplacian ∈
      LinearMap.range (tailJacobianMatrix net6W2 g h).toLin' := by
    refine ⟨((deriv b_c 0) / (2 * fderiv ℝ h (0, 0, 0) (1, 0, 0))) • ![1, 1], ?_⟩
    rw [Matrix.toLin'_apply, tailJacobianMatrix_eq_smul net6W2 hcond,
      dropFirstSubmatrix_net6W2_outLaplacian, firstCol_net6W2_outLaplacian]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hh1] <;> ring
  have hH_data := hessianQuadH_net6W2 hdiff hg2 hh2
  have hH_in : hessianQuadH net6W2 g h net6V ∈
      LinearMap.range (tailJacobianMatrix net6W2 g h).toLin' := by
    refine ⟨((gxx - 4 * h12 + h11) / (-4 * fderiv ℝ h (0, 0, 0) (1, 0, 0))) • ![1, 1], ?_⟩
    rw [hH_data.1, Matrix.toLin'_apply, tailJacobianMatrix_eq_smul net6W2 hcond,
      dropFirstSubmatrix_net6W2_outLaplacian]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hh1] <;> ring
  have hsync_ne : fderiv ℝ g (0, 0) (1, 0) + 1 * fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 := by
    have hgx_neg : fderiv ℝ g (0, 0) (1, 0) = -3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) := by linarith
    rw [hgx_neg, one_mul]; intro h0; exact hh1 (by linarith)
  obtain ⟨s, hs_cd, hs0, hs_der, hs_ev, _⟩ :=
    exists_sync_scalar_tail (k := 3) (by decide) 1 hdiff hg hh hg0 hbc_cd hbc0 hsync_ne
  have hs_der' : deriv s 0 = -(1 / 2 : ℝ) * deriv b_c 0 := by
    have hgx_neg : fderiv ℝ g (0, 0) (1, 0) = -3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) := by linarith
    rw [hs_der, hgx_neg]; field_simp [hh1]; ring
  let x₂ : ℝ → Fin 2 → ℝ := fun lam ↦ ![s lam, s lam]
  have hx₂_c : ContinuousAt x₂ 0 :=
    continuousAt_pi.mpr fun j ↦ by fin_cases j <;> exact hs_cd.continuousAt
  have hx₂0 : x₂ 0 = 0 := by ext j; fin_cases j <;> simp [x₂, hs0]
  have hx₂_sol : ∀ᶠ lam in 𝓝 (0 : ℝ), tailSystem net6W2 g h (b_c lam, x₂ lam, lam) = 0 := by
    filter_upwards [hs_ev] with lam hsl
    ext j; fin_cases j <;>
      simp [tailSystem_apply, Fin.sum_univ_two, x₂] <;>
      linarith [hsl, hdiff (s lam) lam]
  have hred := tailReducedPsi_eq_zero_of_tailSystem (k := 3) (by decide) net6W2 g h b_c 3 net6V
    net6V hg hh hdiff hbc_cd hbc0 hg0.self_of_nhds hcond hh1 rootMultiplicity_net6W2_three
    net6V_ne_zero net6V_mulVec net6V_ne_zero net6V_transpose_mulVec hx₂_c hx₂0 hx₂_sol
  have hdot_x₂ (lam : ℝ) : net6V ⬝ᵥ x₂ lam = 0 := by
    simp [net6V, x₂, dotProduct, Fin.sum_univ_two]
  have hW_psi_ev : ∀ᶠ lam in 𝓝 0, W (lam, 0) = ![s lam, s lam] ∧ ψ (lam, 0) = 0 := by
    filter_upwards [hred] with lam hlam
    have hlam' := hlam
    simp only [hdot_x₂ lam, mul_zero, zero_smul, sub_zero] at hlam'
    exact hlam'
  have hWlam0 : deriv (fun lam ↦ W (lam, 0)) 0 = ![deriv s 0, deriv s 0] := by
    have hx₂_d : HasDerivAt x₂ ![deriv s 0, deriv s 0] 0 := by
      have hd := (hs_cd.differentiableAt (by norm_num)).hasDerivAt
      refine hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases j <;> simpa [x₂] using hd
    have hev_W : (fun lam ↦ W (lam, 0)) =ᶠ[𝓝 0] x₂ := hW_psi_ev.mono fun _ h ↦ h.1
    rw [hev_W.deriv_eq]; exact hx₂_d.deriv
  have hψylam_eq :
      deriv (fun lam ↦ deriv (fun y ↦ ψ (lam, y)) 0) 0 =
        (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) -
        (1 / 2 : ℝ) * deriv b_c 0 * (gxx + 3 * h11) := by
    have h1 := deriv_lam_deriv_y_tailReducedPsi_zero 3 net6W2 g h b_c 3 net6V net6V (by decide)
      hg hh hdiff hbc_cd hbc0 hcond hh1 rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec
      net6V_ne_zero net6V_transpose_mulVec
    change deriv (fun lam ↦ deriv (fun y ↦ ψ (lam, y)) 0) 0 = _ at h1
    rw [h1, hWlam0,
      show ![deriv s 0, deriv s 0] = deriv s 0 • (![1, 1] : Fin 2 → ℝ) by
        ext j; fin_cases j <;> simp,
      map_smul, dotProduct_smul, smul_eq_mul,
      sndFDeriv_tailSystem_eq_half_hessianQuadH net6W2 hg2 hh2 net6V ![1, 1],
      dotProduct_smul, dotProduct_sub, dotProduct_sub, smul_eq_mul]
    have hD1 := hH_data.2 (net6V + ![1, 1])
    have hD2 := hH_data.2 net6V
    have hD3 := hH_data.2 ![1, 1]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1_dot : (net6V ⬝ᵥ hessianQuadH net6W2 g h (net6V + ![1, 1]) -
        net6V ⬝ᵥ hessianQuadH net6W2 g h net6V -
        net6V ⬝ᵥ hessianQuadH net6W2 g h ![1, 1]) =
        2 * (gxx + 3 * h11 + 2 * h12) := by
      have hm (z : Fin 2 → ℝ) :
          net6V ⬝ᵥ z = (1 / Real.sqrt 2) * (![1, -1] ⬝ᵥ z) := by
        simp [net6V, dotProduct, Fin.sum_univ_two]; ring
      rw [hm, hm, hm, hD1, hD2, hD3]
      simp only [net6V, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      calc
        (1 / Real.sqrt 2) * ((gxx + 3 * h11 + 2 * h12) *
              ((1 / Real.sqrt 2 * 1 + 1) ^ 2 - (1 / Real.sqrt 2 * -1 + 1) ^ 2)) -
            (1 / Real.sqrt 2) * ((gxx + 3 * h11 + 2 * h12) *
              ((1 / Real.sqrt 2 * 1) ^ 2 - (1 / Real.sqrt 2 * -1) ^ 2)) -
            (1 / Real.sqrt 2) * ((gxx + 3 * h11 + 2 * h12) * (1 ^ 2 - 1 ^ 2)) =
          (4 / Real.sqrt 2 ^ 2) * (gxx + 3 * h11 + 2 * h12) := by ring
        _ = 2 * (gxx + 3 * h11 + 2 * h12) := by rw [hsq2]; norm_num
    have hD1' : net6V ⬝ᵥ hessianQuadH net6W2 g h (net6V + ![1, 1]) -
        net6V ⬝ᵥ hessianQuadH net6W2 g h net6V -
        net6V ⬝ᵥ hessianQuadH net6W2 g h ![1, 1] =
        2 * (gxx + 3 * h11 + 2 * h12) := h1_dot
    have hsum_w : ∑ i : Fin 2, net6V i * (net6W2 i.succ 0 * net6V i) = 1 := by
      have h0 : net6W2 1 0 = 1 := by rw [net6W2_apply]; norm_num
      have h1 : net6W2 2 0 = 1 := by rw [net6W2_apply]; norm_num
      have h_ev :
          ∑ i : Fin 2, net6V i * (net6W2 i.succ 0 * net6V i) = 2 / Real.sqrt 2 ^ 2 := by
        rw [Fin.sum_univ_two]
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h0, h1, net6V, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ring
      rw [h_ev, hsq2]; norm_num
    rw [hD1', net6V_dot_self, hsum_w, hs_der', fderiv_g_xlam_eq hg2, fderiv_h_1lam_eq hh2]
    ring
  exact ⟨him, hH_in, ⟨s, hs_cd, hs0, hs_der', by simpa only [one_mul] using hs_ev, hW_psi_ev⟩,
    hψylam_eq, net6_psi_yyy_eq hdiff hg hh hg0.self_of_nhds hbc_cd hbc0 hcond hh1⟩

end Net6Setup

end Papers.arxiv_2311_13506
