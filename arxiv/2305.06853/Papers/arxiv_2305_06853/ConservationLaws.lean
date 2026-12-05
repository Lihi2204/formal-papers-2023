/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotian Dai, Zhenyun Qin, "Bell Polynomial
   Approach and Wronskian Technique to Good Boussinesq Equation", arXiv:2305.06853 (v1),
   https://arxiv.org/abs/2305.06853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06853.BacklundLax

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Infinite Conservation Laws of the Good Boussinesq Equation (`arXiv:2305.06853v1`)

Formalization of Section 3.4 of Xiaotian Dai and Zhenyun Qin, *"Bell Polynomial Approach and
Wronskian Technique to Good Boussinesq Equation"* (`arXiv:2305.06853v1`):

1. **Riccati Conservation Law**:
   Differential conservation form `∂ₜ η + ∂ₓ (∂ₓ η + η^2 + u) = 0` from the Riccati equation
   `η_x + η^2 + u + ∂ₓ⁻¹ η_t = λ`.
2. **Compiled Source Discrepancies (`Eqs. (3.23)` and `(3.33)–(3.35)`)**:
   Exact identity `∂ₓ 𝒴_{xt}(v, w) - ∂ₜ 𝒴_{2x}(v, w) = ∂ₜ v · ∂ₓ² v - ∂ₓ v · ∂ₓ(∂ₜ v)`,
   counterexample refuting `Eq. (3.23)` on solutions of the binary Bell Bäcklund system, and
   counterexample refuting `∂ₜ I_1 + ∂ₓ F_1 = 0` for the flux `F_1 = 2 I_2` of `Eq. (3.33)`.
3. **Repaired Third-Order Spectral Riccati Conservation-Law Hierarchy (`Section 3.4`)**:
   Recursive spectral Riccati coefficients `boussinesqRiccatiCoeff`, conserved densities
   `boussinesqConservedDensity` (`I_1 = -u / 2`, `I_2 = u_x / 4 + uInt / 4`, ...), repaired
   fluxes `boussinesqConservedFlux` (`F_1 = (1 / 2) uInt`, ...), and proof of
   `∂ₜ I_n + ∂ₓ F_n = 0` for every `n ≥ 1`.

## Main declarations

* `Papers.arxiv_2305_06853.riccati_conservation_law`.
* `Papers.arxiv_2305_06853.twoField_conservation_discrepancy`,
  `Papers.arxiv_2305_06853.paperConservedDensity1`,
  `Papers.arxiv_2305_06853.paperConservedDensity2`,
  `Papers.arxiv_2305_06853.paperConservedFlux1`,
  `Papers.arxiv_2305_06853.erratum_conservation_F1_counterexample`.
* `Papers.arxiv_2305_06853.boussinesqRiccatiCoeff`,
  `Papers.arxiv_2305_06853.boussinesqConservedDensity`,
  `Papers.arxiv_2305_06853.boussinesqConservedFlux`,
  `Papers.arxiv_2305_06853.boussinesqConservedDensity_one`,
  `Papers.arxiv_2305_06853.boussinesqConservedDensity_two`,
  `Papers.arxiv_2305_06853.boussinesqConservedFlux_one`,
  `Papers.arxiv_2305_06853.boussinesq_riccati_conservation_hierarchy`.

## Source correspondence

* `main.tex` (`arXiv:2305.06853v1`), Section 3.4
  (lines 398–447, Eqs. `\label{eq325}`–`\label{eq328}`).

## Formalization Notes

* Compiled equations `(3.23)`, `(3.27)`, `(3.31)`, and `(3.32)–(3.35)` contain algebraic and
  substitution errors; see `README.md#formalization-notes` and
  `twoField_conservation_discrepancy`, `erratum_conservation_F1_counterexample`, and
  `boussinesq_riccati_conservation_hierarchy`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_06853

open Filter Set TauCeti IntegrablePDE
open scoped ContDiff Topology

section Helpers

private lemma diffAt_fst {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1 :=
  (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1

private lemma diffAt_snd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2 :=
  (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.2

private lemma partialX_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) : ∂ₓ (fun q ↦ f q * g q) p = ∂ₓ f p * g p + f p * ∂ₓ g p := by
  rw [partialX_def, partialX_def, partialX_def]
  exact deriv_mul (diffAt_fst hf p) (diffAt_fst hg p)

private lemma partialT_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) : ∂ₜ (fun q ↦ f q * g q) p = ∂ₜ f p * g p + f p * ∂ₜ g p := by
  rw [partialT_def, partialT_def, partialT_def]
  exact deriv_mul (diffAt_snd hf p) (diffAt_snd hg p)

private lemma partialX_const (c : ℝ) (p : ℝ × ℝ) : ∂ₓ (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  rw [partialX_def]; exact deriv_const p.1 c

private lemma partialT_const (c : ℝ) (p : ℝ × ℝ) : ∂ₜ (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  rw [partialT_def]; exact deriv_const p.2 c

private lemma partialX_neg {f : ℝ × ℝ → ℝ} (p : ℝ × ℝ) : ∂ₓ (fun r ↦ -f r) p = -∂ₓ f p := by
  rw [partialX_def]; exact deriv.neg

private lemma travelingExp_laxPair :
    let k : ℝ := Real.sqrt 3 / 2
    let om : ℝ := 1 / 4
    let ψ₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (k * p.1 + om * p.2)
    ContDiff ℝ ∞ ψ₂ ∧ ∂ₓ ψ₂ = (fun p ↦ k * ψ₂ p) ∧ ∂ₜ ψ₂ = (fun p ↦ om * ψ₂ p) ∧
      ∂ₓ^[2] ψ₂ = (fun p ↦ k ^ 2 * ψ₂ p) ∧ ∂ₓ^[3] ψ₂ = (fun p ↦ k ^ 3 * ψ₂ p) ∧
      ∂ₓ (∂ₜ ψ₂) = (fun p ↦ (k * om) * ψ₂ p) ∧ IsGoodBoussinesqLaxPair 1 0 0 ψ₂ := by
  dsimp only
  set k : ℝ := Real.sqrt 3 / 2; set om : ℝ := 1 / 4
  set ψ₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (k * p.1 + om * p.2)
  have hk2 : k ^ 2 = 3 / 4 := by dsimp [k]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk3 : k ^ 3 = (3 / 4 : ℝ) * k := by calc k ^ 3 = k ^ 2 * k := by ring
    _ = (3 / 4 : ℝ) * k := by rw [hk2]
  have hψ₂_eq : ψ₂ = fun p : ℝ × ℝ ↦ Real.exp (k * p.1 + om * p.2 + 0) := by ext p; simp [ψ₂]
  have hψ₂ : ContDiff ℝ ∞ ψ₂ :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))
  have hψ₂x : ∂ₓ ψ₂ = fun p ↦ k * ψ₂ p := by ext p; rw [hψ₂_eq, partialX_exp_affine]
  have hψ₂t : ∂ₜ ψ₂ = fun p ↦ om * ψ₂ p := by ext p; rw [hψ₂_eq, partialT_exp_affine]
  have hψ₂xx : ∂ₓ^[2] ψ₂ = fun p ↦ k ^ 2 * ψ₂ p := by
    ext p; rw [Function.iterate_succ_apply', Function.iterate_one, hψ₂x,
      partialX_const_mul k hψ₂ p, hψ₂x]; ring
  have hψ₂xxx : ∂ₓ^[3] ψ₂ = fun p ↦ k ^ 3 * ψ₂ p := by
    ext p; rw [Function.iterate_succ_apply', hψ₂xx, partialX_const_mul (k ^ 2) hψ₂ p, hψ₂x]; ring
  have hψ₂xt : ∂ₓ (∂ₜ ψ₂) = fun p ↦ (k * om) * ψ₂ p := by
    ext p; rw [hψ₂t, partialX_const_mul om hψ₂ p, hψ₂x]; ring
  refine ⟨hψ₂, hψ₂x, hψ₂t, hψ₂xx, hψ₂xxx, hψ₂xt, ⟨fun p ↦ ?_, fun p ↦ ?_⟩⟩
  · rw [hψ₂xx, hψ₂t]; dsimp only [Pi.zero_apply, om] at *; linear_combination ψ₂ p * hk2
  · rw [hψ₂xxx, hψ₂x, hψ₂xt]; dsimp only [Pi.zero_apply]; rw [hk3]; dsimp [k, om]; ring

end Helpers

/-! ### 5. Infinite Conservation Laws and Source Discrepancy Proofs (Section 3.4) -/

section ConservationLaws

/-- Riccati conservation law: if `vT` is smooth, `∂ₓ vT = ∂ₜ η`, and
`∂ₓ η + η^2 + u + vT = λ`, then `∂ₜ η + ∂ₓ (∂ₓ η + η^2 + u) = 0`. -/
theorem riccati_conservation_law {η u vT : ℝ × ℝ → ℝ} (hvT : ContDiff ℝ ∞ vT)
    (hvT_eq : ∀ p, ∂ₓ vT p = ∂ₜ η p) {lam : ℝ}
    (hric : ∀ p, ∂ₓ η p + (η p) ^ 2 + u p + vT p = lam) (p : ℝ × ℝ) :
    ∂ₜ η p + ∂ₓ (fun r ↦ ∂ₓ η r + (η r) ^ 2 + u r) p = 0 := by
  have hfun : (fun r ↦ ∂ₓ η r + (η r) ^ 2 + u r) = fun r ↦ lam - vT r := by
    ext r; linarith [hric r]
  rw [hfun, partialX_sub contDiff_const hvT p, partialX_const, hvT_eq p]
  ring

/-- Discrepancy in `Eq. (3.23)` of `arXiv:2305.06853v1`:
1. For any smooth `v, w`,
   `∂ₓ 𝒴_{xt}(v, w) - ∂ₜ 𝒴_{2x}(v, w) = ∂ₜ v · ∂ₓ² v - ∂ₓ v · ∂ₓ(∂ₜ v)`.
2. There exist smooth `v, w` satisfying the coupled binary Bell Bäcklund system
   `IsBinaryBellBacklundPair 1 v w` (`Eqs. (3.15)–(3.16)`) for which the left-hand side of
   `Eq. (3.23)` is strictly nonzero at `(0, 0)` (specifically equal to `3 / 16`). -/
theorem twoField_conservation_discrepancy :
    (∀ {v w : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ v → ContDiff ℝ ∞ w → ∀ p,
      ∂ₓ (binaryBell2D 1 1 v w) p - ∂ₜ (binaryBell2D 2 0 v w) p =
        ∂ₜ v p * ∂ₓ^[2] v p - ∂ₓ v p * ∂ₓ (∂ₜ v) p) ∧
    ∃ (lam : ℝ) (v w : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ w ∧ IsBinaryBellBacklundPair lam v w ∧
      ∂ₓ (fun r ↦ (1 / 3 : ℝ) * binaryBell2D 3 0 v w r - binaryBell2D 1 0 v w r +
        lam * binaryBell2D 1 0 v w r) (0, 0) - ∂ₜ (binaryBell2D 2 0 v w) (0, 0) ≠ 0 := by
  have hid : ∀ {v w : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ v → ContDiff ℝ ∞ w → ∀ p,
      ∂ₓ (binaryBell2D 1 1 v w) p - ∂ₜ (binaryBell2D 2 0 v w) p =
        ∂ₜ v p * ∂ₓ^[2] v p - ∂ₓ v p * ∂ₓ (∂ₜ v) p := by
    intro v w hv hw p
    have h11 : binaryBell2D 1 1 v w = fun r ↦ ∂ₓ (∂ₜ w) r + ∂ₓ v r * ∂ₜ v r :=
      funext fun r ↦ binaryBell2D_1_1 hv hw r
    have h20 : binaryBell2D 2 0 v w = fun r ↦ ∂ₓ^[2] w r + (∂ₓ v r) ^ 2 :=
      funext fun r ↦ binaryBell2D_2_0 hv hw r
    have hschw : ∂ₜ (∂ₓ^[2] w) p = ∂ₓ (∂ₓ (∂ₜ w)) p := by
      rw [partialT_partialX_iterate_comm hw 2 p]; rfl
    rw [h11, h20, partialX_add hw.partialT.partialX (hv.partialX.mul hv.partialT) p,
      partialX_mul hv.partialX hv.partialT p,
      partialT_add (contDiff_partialX_iterate hw 2) (hv.partialX.pow 2) p,
      partialT_sq hv.partialX p, (partialX_partialT_comm (hv.of_le (by simp)) p).symm, hschw]
    change ∂ₓ (∂ₓ (∂ₜ w)) p + (∂ₓ^[2] v p * ∂ₜ v p + ∂ₓ v p * ∂ₓ (∂ₜ v) p) -
      (∂ₓ (∂ₓ (∂ₜ w)) p + 2 * ∂ₓ v p * ∂ₓ (∂ₜ v) p) = _; ring
  refine ⟨@hid, ?_⟩
  let k : ℝ := Real.sqrt 3 / 2; let om : ℝ := 1 / 4
  let ψ₁ : ℝ × ℝ → ℝ := fun p ↦ Real.exp p.2
  let ψ₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (k * p.1 + om * p.2)
  let ψ : ℝ × ℝ → ℝ := fun p ↦ ψ₁ p + ψ₂ p
  let v : ℝ × ℝ → ℝ := fun p ↦ Real.log (ψ p)
  have hk2 : k ^ 2 = 3 / 4 := by dsimp [k]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hψ₁ : ContDiff ℝ ∞ ψ₁ := Real.contDiff_exp.comp contDiff_snd
  obtain ⟨hψ₂, hψ₂x, hψ₂t, hψ₂xx, hψ₂xxx, hψ₂xt, hlax₂⟩ := travelingExp_laxPair
  have hψ : ContDiff ℝ ∞ ψ := hψ₁.add hψ₂
  have hψpos : ∀ p, 0 < ψ p := fun p ↦ add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hv_cd : ContDiff ℝ ∞ v := contDiff_log_of_pos hψ hψpos
  have hψ₁_eq : ψ₁ = fun p : ℝ × ℝ ↦ Real.exp (0 * p.1 + 1 * p.2 + 0) := by ext p; simp [ψ₁]
  have hψ₁x : ∂ₓ ψ₁ = 0 := by ext p; rw [hψ₁_eq, partialX_exp_affine]; simp
  have hψ₁t : ∂ₜ ψ₁ = ψ₁ := by ext p; rw [hψ₁_eq, partialT_exp_affine]; simp
  have hψx : ∂ₓ ψ = fun p ↦ k * ψ₂ p := by
    ext p; rw [partialX_add hψ₁ hψ₂ p, hψ₁x, hψ₂x]; simp [k, om, ψ₂]
  have hψt : ∂ₜ ψ = fun p ↦ ψ₁ p + om * ψ₂ p := by
    ext p; rw [partialT_add hψ₁ hψ₂ p, hψ₁t, hψ₂t]
  have hψxx : ∂ₓ^[2] ψ = fun p ↦ k ^ 2 * ψ₂ p := by
    ext p; rw [Function.iterate_succ_apply', Function.iterate_one, hψx,
      partialX_const_mul k hψ₂ p, hψ₂x]; ring
  have hψxxx : ∂ₓ^[3] ψ = fun p ↦ k ^ 3 * ψ₂ p := by
    ext p; rw [Function.iterate_succ_apply', hψxx, partialX_const_mul (k ^ 2) hψ₂ p, hψ₂x]; ring
  have hψxt : ∂ₓ (∂ₜ ψ) = fun p ↦ (k * om) * ψ₂ p := by
    ext p; rw [hψt, partialX_add hψ₁ (contDiff_const.mul hψ₂) p, hψ₁x,
      partialX_const_mul om hψ₂ p, hψ₂x]; simp only [Pi.zero_apply]; ring
  have hlax : IsGoodBoussinesqLaxPair 1 0 0 ψ := ⟨fun p ↦ by
    have h2 := hlax₂.1 p; rw [hψ₂xx, hψ₂t] at h2
    rw [hψxx, hψt]; dsimp only [ψ, ψ₂, k, om, Pi.zero_apply] at h2 ⊢; linarith,
    fun p ↦ by
    have h2 := hlax₂.2 p; rw [hψ₂xxx, hψ₂x, hψ₂xt] at h2
    rw [hψxxx, hψx, hψxt]; dsimp only [ψ₂, k, om, Pi.zero_apply] at h2 ⊢; linarith⟩
  have hbb : IsBinaryBellBacklundPair 1 v v := by
    have h0x : ∂ₓ^[2] (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = 0 := by
      ext p; change ∂ₓ (∂ₓ (fun _ : ℝ × ℝ ↦ (0 : ℝ))) p = 0
      rw [funext (partialX_const 0), partialX_const]
    have h0xt : ∂ₓ (∂ₜ (fun _ : ℝ × ℝ ↦ (0 : ℝ))) = 0 := by
      ext p; rw [funext (partialT_const 0), partialX_const]; rfl
    have h := (isBinaryBellBacklundPair_iff_laxPair contDiff_const hψ hψpos 1).mpr
      (by rwa [h0x, h0xt])
    rwa [show (fun r ↦ Real.log (ψ r) + (0 : ℝ)) = v from by ext r; simp [v]] at h
  refine ⟨1, v, v, hv_cd, hv_cd, hbb, ?_⟩
  rw [show ∂ₓ (fun r ↦ (1 / 3 : ℝ) * binaryBell2D 3 0 v v r - binaryBell2D 1 0 v v r +
      1 * binaryBell2D 1 0 v v r) (0, 0) = ∂ₓ (binaryBell2D 1 1 v v) (0, 0) from by
    rw [show (fun r ↦ (1 / 3 : ℝ) * binaryBell2D 3 0 v v r - binaryBell2D 1 0 v v r +
      1 * binaryBell2D 1 0 v v r) = binaryBell2D 1 1 v v from by ext r; linarith [hbb.2 r]],
    hid hv_cd hv_cd (0, 0)]
  have hψ0 : ψ (0, 0) = 2 := by simp [ψ, ψ₁, ψ₂]; norm_num
  have hψx0 : ∂ₓ ψ (0, 0) = k := by rw [hψx]; simp [ψ₂]
  have hψt0 : ∂ₜ ψ (0, 0) = 5 / 4 := by rw [hψt]; simp [ψ₁, ψ₂, om]; norm_num
  have hψxx0 : ∂ₓ^[2] ψ (0, 0) = 3 / 4 := by rw [hψxx, hk2]; simp [ψ₂]
  have hψxt0 : ∂ₓ (∂ₜ ψ) (0, 0) = k / 4 := by rw [hψxt]; simp [ψ₂, om]; ring
  have hvx0 : ∂ₓ v (0, 0) = k / 2 := by rw [partialX_log_of_pos hψ hψpos (0, 0), hψx0, hψ0]
  have hvt0 : ∂ₜ v (0, 0) = 5 / 8 := by
    rw [partialT_log_of_pos hψ hψpos (0, 0), hψt0, hψ0]; norm_num
  have hvxx0 : ∂ₓ^[2] v (0, 0) = 3 / 16 := by
    rw [partialX_two_log_of_pos hψ hψpos (0, 0), hψ0, hψxx0, hψx0, hk2]; norm_num
  have hvxt0 : ∂ₓ (∂ₜ v) (0, 0) = -(3 / 16 : ℝ) * k := by
    rw [show ∂ₜ v = fun r ↦ ∂ₜ ψ r / ψ r from funext (partialT_log_of_pos hψ hψpos), partialX_def]
    have hd : HasDerivAt (fun x ↦ ∂ₜ ψ (x, (0 : ℝ)) / ψ (x, (0 : ℝ)))
        ((deriv (fun x ↦ ∂ₜ ψ (x, (0 : ℝ))) 0 * ψ (0, 0) -
          ∂ₜ ψ (0, 0) * deriv (fun x ↦ ψ (x, (0 : ℝ))) 0) / ψ (0, 0) ^ 2) 0 :=
      (diffAt_fst hψ.partialT (0, 0)).hasDerivAt.div (diffAt_fst hψ (0, 0)).hasDerivAt
        (hψpos (0, 0)).ne'
    rw [hd.deriv]
    change (∂ₓ (∂ₜ ψ) (0, 0) * ψ (0, 0) - ∂ₜ ψ (0, 0) * ∂ₓ ψ (0, 0)) / ψ (0, 0) ^ 2 = _
    rw [hψxt0, hψ0, hψt0, hψx0]; ring
  rw [hvt0, hvxx0, hvx0, hvxt0]
  have hval : 5 / 8 * (3 / 16) - k / 2 * (-(3 / 16) * k) = 3 / 16 := by
    linear_combination (3 / 32 : ℝ) * hk2
  rw [hval]; norm_num

/-- First conserved density `I₁ = -u / 2` claimed in `Eq. (3.30a)`. -/
def paperConservedDensity1 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * u p

/-- Definitional formula for `paperConservedDensity1`. -/
theorem paperConservedDensity1_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    paperConservedDensity1 u p = -(1 / 2 : ℝ) * u p := rfl

/-- Second conserved density `I₂ = u_x / 4 + uInt / 4` claimed in `Eq. (3.30b)`. -/
def paperConservedDensity2 (u uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∂ₓ u p + (1 / 4 : ℝ) * uInt p

/-- Definitional formula for `paperConservedDensity2`. -/
theorem paperConservedDensity2_def (u uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    paperConservedDensity2 u uInt p = (1 / 4 : ℝ) * ∂ₓ u p + (1 / 4 : ℝ) * uInt p := rfl

/-- First flux `F₁ = 2 I₂ = u_x / 2 + uInt / 2` claimed in `Eq. (3.33)`. -/
def paperConservedFlux1 (u uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * paperConservedDensity2 u uInt p

/-- Definitional formula for `paperConservedFlux1`. -/
theorem paperConservedFlux1_def (u uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    paperConservedFlux1 u uInt p = 2 * paperConservedDensity2 u uInt p := rfl

/-- Refutation of `Eqs. (3.33)–(3.35)` of `arXiv:2305.06853v1`:
for any smooth Good Boussinesq solution `u` with potential `uInt` (`∂ₓ uInt = ∂ₜ u`), the
claimed first conservation law `∂ₜ I₁ + ∂ₓ F₁ = 0` with `I₁ = -u / 2` and `F₁ = 2 I₂` evaluates
to `(1 / 2) u_{xx}`; on the 1-soliton solution `u(x, t) = 2 ∂ₓ² ln(1 + exp(x + √(2/3) t))`,
this equals `-1 / 8 ≠ 0` at `(0, 0)`. -/
theorem erratum_conservation_F1_counterexample :
    (∀ {u uInt : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ uInt →
      (∀ p, ∂ₓ uInt p = ∂ₜ u p) → ∀ p,
      ∂ₜ (paperConservedDensity1 u) p + ∂ₓ (paperConservedFlux1 u uInt) p =
        (1 / 2 : ℝ) * ∂ₓ^[2] u p) ∧
    ∃ (u uInt : ℝ × ℝ → ℝ),
      IsGoodBoussinesqSolution u ∧ ContDiff ℝ ∞ uInt ∧ (∀ p, ∂ₓ uInt p = ∂ₜ u p) ∧
      ∂ₜ (paperConservedDensity1 u) (0, 0) + ∂ₓ (paperConservedFlux1 u uInt) (0, 0) =
        (1 / 2 : ℝ) * ∂ₓ^[2] u (0, 0) ∧
      ∂ₜ (paperConservedDensity1 u) (0, 0) + ∂ₓ (paperConservedFlux1 u uInt) (0, 0) ≠ 0 := by
  have hid : ∀ {u uInt : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ uInt →
      (∀ p, ∂ₓ uInt p = ∂ₜ u p) → ∀ p,
      ∂ₜ (paperConservedDensity1 u) p + ∂ₓ (paperConservedFlux1 u uInt) p =
        (1 / 2 : ℝ) * ∂ₓ^[2] u p := fun {u uInt} hu huInt hint p ↦ by
    have hF1 : paperConservedFlux1 u uInt =
        fun r ↦ (1 / 2 : ℝ) * ∂ₓ u r + (1 / 2 : ℝ) * uInt r := by
      ext r; simp [paperConservedFlux1_def, paperConservedDensity2_def]; ring
    rw [show paperConservedDensity1 u = fun r ↦ -(1 / 2 : ℝ) * u r from rfl, hF1,
      partialT_const_mul (-(1 / 2 : ℝ)) hu p,
      partialX_add (contDiff_const.mul hu.partialX) (contDiff_const.mul huInt) p,
      partialX_const_mul (1 / 2 : ℝ) hu.partialX p,
      partialX_const_mul (1 / 2 : ℝ) huInt p, hint p]
    change -(1 / 2 : ℝ) * ∂ₜ u p + ((1 / 2 : ℝ) * ∂ₓ^[2] u p + (1 / 2 : ℝ) * ∂ₜ u p) = _; ring
  refine ⟨@hid, ?_⟩
  let om : ℝ := Real.sqrt (2 / 3)
  let E : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.1 + om * p.2)
  let F : ℝ × ℝ → ℝ := fun p ↦ 1 + E p
  let q : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.log (F p)
  let u : ℝ × ℝ → ℝ := fun p ↦ 2 * ∂ₓ^[2] (fun r ↦ Real.log (F r)) p
  let uInt : ℝ × ℝ → ℝ := ∂ₓ (∂ₜ q)
  have hom2 : om ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hE_eq : E = fun p : ℝ × ℝ ↦ Real.exp (1 * p.1 + om * p.2 + 0) := by ext p; simp [E]
  have hE : ContDiff ℝ ∞ E :=
    Real.contDiff_exp.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))
  have hF : ContDiff ℝ ∞ F := contDiff_const.add hE
  have hFpos : ∀ p, 0 < F p := fun p ↦ add_pos zero_lt_one (Real.exp_pos _)
  have hEx : ∂ₓ E = E := by ext p; rw [hE_eq, partialX_exp_affine]; simp
  have hEt : ∂ₜ E = fun p ↦ om * E p := by ext p; rw [hE_eq, partialT_exp_affine]
  have hFx : ∂ₓ F = E := by ext p; simp [F, partialX_add contDiff_const hE p, partialX_const, hEx]
  have hFt : ∂ₜ F = fun p ↦ om * E p := by
    ext p; rw [partialT_add contDiff_const hE p, partialT_const, hEt]; ring
  have hFxx : ∂ₓ^[2] F = E := by
    ext p; rw [Function.iterate_succ_apply', Function.iterate_one, hFx, hEx]
  have hFxxx : ∂ₓ^[3] F = E := by ext p; rw [Function.iterate_succ_apply', hFxx, hEx]
  have hFxxxx : ∂ₓ^[4] F = E := by ext p; rw [Function.iterate_succ_apply', hFxxx, hEx]
  have hFtt : ∂ₜ^[2] F = fun p ↦ om ^ 2 * E p := by
    ext p; rw [Function.iterate_succ_apply', Function.iterate_one, hFt,
      partialT_const_mul om hE p, hEt]; ring
  have hbil : ∀ p, bilinearBoussinesqOp F F p = 0 := fun p ↦ by
    rw [bilinearBoussinesqOp_self_eq hF p, hFtt, hFt, hFxx, hFx, hFxxxx, hFxxx]
    dsimp only [F]; linear_combination 2 * E p * hom2
  have husol : IsGoodBoussinesqSolution u := isGoodBoussinesqSolution_of_bilinear hF hFpos hbil
  have hlog : ContDiff ℝ ∞ (fun r ↦ Real.log (F r)) := contDiff_log_of_pos hF hFpos
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul hlog
  have huInt : ContDiff ℝ ∞ uInt := hq.partialT.partialX
  have hu_eq : u = ∂ₓ^[2] q := (partialX_iterate_const_mul 2 2 hlog).symm
  have hint : ∀ p, ∂ₓ uInt p = ∂ₜ u p := fun p ↦ by
    change ∂ₓ^[2] (∂ₜ q) p = _; rw [hu_eq, partialT_partialX_iterate_comm hq 2 p]
  have hu_formula : u = fun p ↦ 2 * E p / (F p) ^ 2 := by
    ext p; dsimp only [u]; rw [partialX_two_log_of_pos hF hFpos p, hFxx, hFx]; dsimp only [F]; ring
  have hu_x : ∂ₓ u = fun p ↦ 2 * E p * (1 - E p) / (F p) ^ 3 := by
    ext p; have hFne : F p ≠ 0 := (hFpos p).ne'
    have hfun : u = fun r ↦ (2 * E r) * ((F r) ^ 2)⁻¹ := by
      ext r; rw [hu_formula]; dsimp only; rw [div_eq_mul_inv]
    have h2E : ContDiff ℝ ∞ (fun r ↦ 2 * E r) := contDiff_const.mul hE
    have hinv : ContDiff ℝ ∞ (fun r ↦ (F r ^ 2)⁻¹) :=
      (hF.pow 2).inv fun r ↦ pow_ne_zero 2 (hFpos r).ne'
    rw [hfun, partialX_mul h2E hinv p, partialX_const_mul 2 hE p, hEx, partialX_def]
    have hd : HasDerivAt (fun x ↦ (F (x, p.2) ^ 2)⁻¹)
        (-(2 * F (p.1, p.2) ^ 1 * deriv (fun x ↦ F (x, p.2)) p.1) / (F (p.1, p.2) ^ 2) ^ 2) p.1 :=
      ((diffAt_fst hF p).hasDerivAt.pow 2).inv (pow_ne_zero 2 (hFpos p).ne')
    rw [hd.deriv]; change 2 * E p * (F p ^ 2)⁻¹ +
      2 * E p * (-(2 * F p ^ 1 * ∂ₓ F p) / (F p ^ 2) ^ 2) = _
    rw [hFx]; dsimp only [F]; field_simp [hFne]; ring
  have hu_xx0 : ∂ₓ^[2] u (0, 0) = -(1 / 4 : ℝ) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hu_x, partialX_def]
    have hnum : ContDiff ℝ ∞ (fun r ↦ 2 * E r * (1 - E r)) :=
      ((contDiff_const (c := (2 : ℝ))).mul hE).mul ((contDiff_const (c := (1 : ℝ))).sub hE)
    have hden := hF.pow 3
    have hd : HasDerivAt (fun x ↦ 2 * E (x, (0 : ℝ)) * (1 - E (x, (0 : ℝ))) / F (x, (0 : ℝ)) ^ 3)
        ((deriv (fun x ↦ 2 * E (x, (0 : ℝ)) * (1 - E (x, (0 : ℝ)))) 0 * F (0, 0) ^ 3 -
          2 * E (0, 0) * (1 - E (0, 0)) * deriv (fun x ↦ F (x, (0 : ℝ)) ^ 3) 0) /
          (F (0, 0) ^ 3) ^ 2) 0 :=
      (diffAt_fst hnum (0, 0)).hasDerivAt.div (diffAt_fst hden (0, 0)).hasDerivAt
        (pow_ne_zero 3 (hFpos (0, 0)).ne')
    rw [hd.deriv]
    change (∂ₓ (fun r ↦ 2 * E r * (1 - E r)) (0, 0) * F (0, 0) ^ 3 -
      2 * E (0, 0) * (1 - E (0, 0)) * ∂ₓ (fun r ↦ (F r) ^ 3) (0, 0)) / (F (0, 0) ^ 3) ^ 2 = _
    have hF3 : ∂ₓ (fun r ↦ (F r) ^ 3) (0, 0) = 3 * (F (0, 0)) ^ 2 * ∂ₓ F (0, 0) := by
      have hfun : (fun r ↦ (F r) ^ 3) = fun r ↦ (F r) ^ 2 * F r := by ext r; ring
      rw [hfun, partialX_mul (hF.pow 2) hF (0, 0), partialX_sq hF (0, 0)]; ring
    rw [partialX_mul (contDiff_const.mul hE) (contDiff_const.sub hE) (0, 0),
      partialX_const_mul 2 hE (0, 0), partialX_sub contDiff_const hE (0, 0),
      partialX_const, hF3, hEx, hFx]
    have hE0 : E (0, 0) = 1 := by simp [E]
    have hF0 : F (0, 0) = 2 := by simp [F, hE0]; norm_num
    rw [hE0, hF0]; norm_num
  have hmain := hid husol.1 huInt hint (0, 0)
  refine ⟨u, uInt, husol, huInt, hint, hmain, ?_⟩
  rw [hmain, hu_xx0]; norm_num

/-! #### Repaired Third-Order Spectral Riccati Conservation-Law Hierarchy -/

private def cauchyProd (f g : ℕ → ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), f i p * g (m - i) p

private def shift1Seq (f : ℕ → ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  if m = 0 then 0 else f (m - 1) p

private lemma cauchyProd_comm (f g : ℕ → ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ × ℝ) :
    cauchyProd f g m p = cauchyProd g f m p := by
  dsimp only [cauchyProd]
  rw [← Finset.sum_range_reflect (fun i ↦ g i p * f (m - i) p) (m + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self him, mul_comm]

private lemma cauchyProd_assoc (f g h : ℕ → ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ × ℝ) :
    cauchyProd (cauchyProd f g) h m p = cauchyProd f (cauchyProd g h) m p := by
  dsimp only [cauchyProd]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ ↦ f x.2 p * g (x.1 - x.2) p * h (m - x.1) p),
    ← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ ↦ f x.1 p * (g x.2 p * h (m - x.1 - x.2) p))]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hx ⊢
    exact ⟨le_trans hx.2 hx.1, Nat.sub_le_sub_right hx.1 x.2⟩
  · intro x hx y hy heq
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hx hy
    have h2 : x.2 = y.2 := congrArg Sigma.fst heq
    have hsub : x.1 - x.2 = y.1 - y.2 := congrArg (fun z : Σ _ : ℕ, ℕ ↦ z.2) heq
    exact Sigma.ext (by omega) (heq_of_eq h2)
  · intro y hy; simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hy
    refine ⟨⟨y.1 + y.2, y.1⟩, ?_, by ext <;> simp⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]; exact ⟨by omega, by omega⟩
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hx
    rw [show m - x.1 = m - x.2 - (x.1 - x.2) by omega, mul_assoc]

private lemma cauchyProd_add_right (f g h : ℕ → ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ × ℝ) :
    cauchyProd f (fun j r ↦ g j r + h j r) m p = cauchyProd f g m p + cauchyProd f h m p := by
  dsimp only [cauchyProd]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma cauchyProd_const_mul_right (c : ℝ × ℝ → ℝ) (f g : ℕ → ℝ × ℝ → ℝ)
    (m : ℕ) (p : ℝ × ℝ) :
    cauchyProd f (fun j r ↦ c r * g j r) m p = c p * cauchyProd f g m p := by
  dsimp only [cauchyProd]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma cauchyProd_succ_right_of_zero {f h : ℕ → ℝ × ℝ → ℝ} (hh0 : ∀ p, h 0 p = 0)
    (m : ℕ) (p : ℝ × ℝ) :
    cauchyProd f (fun j ↦ h (j + 1)) m p = cauchyProd f h (m + 1) p := by
  dsimp only [cauchyProd]
  conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, hh0 p, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show m + 1 - i = m - i + 1 by omega]

private lemma cauchyProd_delta_one (f : ℕ → ℝ × ℝ → ℝ) (c : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    cauchyProd f (fun j r ↦ if j = 1 then c r else 0) (n + 1) p = f n p * c p := by
  dsimp only [cauchyProd]; rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb; simp [show n + 1 - b ≠ 1 by omega]
  · intro h; exfalso; apply h; simp

private lemma contDiff_finset_range (n : ℕ) (F : ℕ → ℝ × ℝ → ℝ)
    (hF : ∀ i < n, ContDiff ℝ ∞ (F i)) :
    ContDiff ℝ ∞ (fun q ↦ ∑ i ∈ Finset.range n, F i q) := by
  induction n with
  | zero => simpa using contDiff_const
  | succ k ih =>
    rw [show (fun q ↦ ∑ i ∈ Finset.range (k + 1), F i q) =
      fun q ↦ (∑ i ∈ Finset.range k, F i q) + F k q from by ext q; exact Finset.sum_range_succ _ k]
    exact (ih fun i hi ↦ hF i (Nat.lt_succ_of_lt hi)).add (hF k (Nat.lt_succ_self k))

private lemma partialX_finset_range (n : ℕ) (F : ℕ → ℝ × ℝ → ℝ)
    (hF : ∀ i < n, ContDiff ℝ ∞ (F i)) (p : ℝ × ℝ) :
    ∂ₓ (fun q ↦ ∑ i ∈ Finset.range n, F i q) p = ∑ i ∈ Finset.range n, ∂ₓ (F i) p := by
  induction n with
  | zero => simp [partialX_const]
  | succ n ih =>
    rw [show (fun q ↦ ∑ i ∈ Finset.range (n + 1), F i q) =
        fun q ↦ (∑ i ∈ Finset.range n, F i q) + F n q from by
          ext q; exact Finset.sum_range_succ _ n,
      partialX_add (contDiff_finset_range n F fun i hi ↦ hF i (Nat.lt_succ_of_lt hi))
        (hF n (Nat.lt_succ_self n)) p, ih fun i hi ↦ hF i (Nat.lt_succ_of_lt hi),
      Finset.sum_range_succ]

private lemma partialT_finset_range (n : ℕ) (F : ℕ → ℝ × ℝ → ℝ)
    (hF : ∀ i < n, ContDiff ℝ ∞ (F i)) (p : ℝ × ℝ) :
    ∂ₜ (fun q ↦ ∑ i ∈ Finset.range n, F i q) p = ∑ i ∈ Finset.range n, ∂ₜ (F i) p := by
  induction n with
  | zero => simp [partialT_const]
  | succ n ih =>
    rw [show (fun q ↦ ∑ i ∈ Finset.range (n + 1), F i q) =
        fun q ↦ (∑ i ∈ Finset.range n, F i q) + F n q from by
          ext q; exact Finset.sum_range_succ _ n,
      partialT_add (contDiff_finset_range n F fun i hi ↦ hF i (Nat.lt_succ_of_lt hi))
        (hF n (Nat.lt_succ_self n)) p, ih fun i hi ↦ hF i (Nat.lt_succ_of_lt hi),
      Finset.sum_range_succ]

private lemma contDiff_cauchyProd {f g : ℕ → ℝ × ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (m : ℕ) : ContDiff ℝ ∞ (cauchyProd f g m) :=
  contDiff_finset_range (m + 1) _ fun i _ ↦ (hf i).mul (hg (m - i))

private lemma partialX_cauchyProd {f g : ℕ → ℝ × ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (m : ℕ) (p : ℝ × ℝ) :
    ∂ₓ (cauchyProd f g m) p =
      cauchyProd (fun i ↦ ∂ₓ (f i)) g m p + cauchyProd f (fun i ↦ ∂ₓ (g i)) m p := by
  rw [show cauchyProd f g m = fun q ↦ ∑ i ∈ Finset.range (m + 1), f i q * g (m - i) q from rfl,
    partialX_finset_range (m + 1) _ (fun i _ ↦ (hf i).mul (hg (m - i))) p]
  dsimp only [cauchyProd]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ partialX_mul (hf i) (hg (m - i)) p

private lemma partialT_cauchyProd {f g : ℕ → ℝ × ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (m : ℕ) (p : ℝ × ℝ) :
    ∂ₜ (cauchyProd f g m) p =
      cauchyProd (fun i ↦ ∂ₜ (f i)) g m p + cauchyProd f (fun i ↦ ∂ₜ (g i)) m p := by
  rw [show cauchyProd f g m = fun q ↦ ∑ i ∈ Finset.range (m + 1), f i q * g (m - i) q from rfl,
    partialT_finset_range (m + 1) _ (fun i _ ↦ (hf i).mul (hg (m - i))) p]
  dsimp only [cauchyProd]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ partialT_mul (hf i) (hg (m - i)) p

private lemma partialX_cauchyProd_sq {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (m : ℕ) (p : ℝ × ℝ) :
    ∂ₓ (cauchyProd f f m) p = 2 * cauchyProd f (fun i ↦ ∂ₓ (f i)) m p := by
  rw [partialX_cauchyProd hf hf m p, cauchyProd_comm (fun i ↦ ∂ₓ (f i)) f m p]; ring

private lemma cauchyProd_cube_leibniz (f df : ℕ → ℝ × ℝ → ℝ) (m : ℕ) (p : ℝ × ℝ) :
    cauchyProd df (cauchyProd f f) m p +
      cauchyProd f (fun j r ↦ cauchyProd df f j r + cauchyProd f df j r) m p =
    3 * cauchyProd (cauchyProd f f) df m p := by
  have h1 : cauchyProd f (fun j r ↦ cauchyProd df f j r + cauchyProd f df j r) m p =
      2 * cauchyProd (cauchyProd f f) df m p := by
    dsimp only [cauchyProd]
    have hcomm : ∀ n, ∑ i ∈ Finset.range (n + 1), df i p * f (n - i) p =
        ∑ i ∈ Finset.range (n + 1), f i p * df (n - i) p := fun n ↦ cauchyProd_comm df f n p
    simp_rw [hcomm]
    have h2 : (∑ i ∈ Finset.range (m + 1),
        f i p * ((∑ x ∈ Finset.range (m - i + 1), f x p * df (m - i - x) p) +
          ∑ x ∈ Finset.range (m - i + 1), f x p * df (m - i - x) p)) =
        2 * ∑ i ∈ Finset.range (m + 1),
          f i p * ∑ x ∈ Finset.range (m - i + 1), f x p * df (m - i - x) p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2]; congr 1; exact (cauchyProd_assoc f f df m p).symm
  rw [cauchyProd_comm df (cauchyProd f f) m p, h1]; ring

private lemma partialX_cauchyProd_cube {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (m : ℕ) (p : ℝ × ℝ) :
    ∂ₓ (cauchyProd f (cauchyProd f f) m) p =
      3 * cauchyProd (cauchyProd f f) (fun i ↦ ∂ₓ (f i)) m p := by
  rw [partialX_cauchyProd hf (contDiff_cauchyProd hf hf) m p,
    show (fun j ↦ ∂ₓ (cauchyProd f f j)) =
      fun j r ↦ cauchyProd (fun i ↦ ∂ₓ (f i)) f j r + cauchyProd f (fun i ↦ ∂ₓ (f i)) j r from
      funext fun j ↦ funext (partialX_cauchyProd hf hf j)]
  exact cauchyProd_cube_leibniz f (fun i ↦ ∂ₓ (f i)) m p

private lemma partialT_cauchyProd_cube {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (m : ℕ) (p : ℝ × ℝ) :
    ∂ₜ (cauchyProd f (cauchyProd f f) m) p =
      3 * cauchyProd (cauchyProd f f) (fun i ↦ ∂ₜ (f i)) m p := by
  rw [partialT_cauchyProd hf (contDiff_cauchyProd hf hf) m p,
    show (fun j ↦ ∂ₜ (cauchyProd f f j)) =
      fun j r ↦ cauchyProd (fun i ↦ ∂ₜ (f i)) f j r + cauchyProd f (fun i ↦ ∂ₜ (f i)) j r from
      funext fun j ↦ funext (partialT_cauchyProd hf hf j)]
  exact cauchyProd_cube_leibniz f (fun i ↦ ∂ₜ (f i)) m p

private lemma partialX2_cauchyProd_self_deriv {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (m : ℕ) (p : ℝ × ℝ) :
    ∂ₓ^[2] (cauchyProd f (fun i ↦ ∂ₓ (f i)) m) p =
      3 * cauchyProd (fun i ↦ ∂ₓ (f i)) (fun i ↦ ∂ₓ^[2] (f i)) m p +
        cauchyProd f (fun i ↦ ∂ₓ^[3] (f i)) m p := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    funext (partialX_cauchyProd hf (fun i ↦ (hf i).partialX) m),
    show (fun x ↦ cauchyProd (fun i ↦ ∂ₓ (f i)) (fun i ↦ ∂ₓ (f i)) m x +
      cauchyProd f (fun i ↦ ∂ₓ (∂ₓ (f i))) m x) =
      fun x ↦ cauchyProd (fun i ↦ ∂ₓ (f i)) (fun i ↦ ∂ₓ (f i)) m x +
        cauchyProd f (fun i ↦ ∂ₓ^[2] (f i)) m x from rfl,
    partialX_add (contDiff_cauchyProd (fun i ↦ (hf i).partialX) (fun i ↦ (hf i).partialX) m)
      (contDiff_cauchyProd hf (fun i ↦ contDiff_partialX_iterate (hf i) 2) m) p,
    partialX_cauchyProd_sq (fun i ↦ (hf i).partialX) m p,
    partialX_cauchyProd hf (fun i ↦ contDiff_partialX_iterate (hf i) 2) m p]
  change 2 * cauchyProd (fun i ↦ ∂ₓ (f i)) (fun i ↦ ∂ₓ^[2] (f i)) m p +
    (cauchyProd (fun i ↦ ∂ₓ (f i)) (fun i ↦ ∂ₓ^[2] (f i)) m p +
      cauchyProd f (fun i ↦ ∂ₓ^[3] (f i)) m p) = _; ring

private lemma partialX2_cauchyProd_cube {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (m : ℕ) (p : ℝ × ℝ) :
    ∂ₓ^[2] (cauchyProd f (cauchyProd f f) m) p =
      6 * cauchyProd f (cauchyProd (fun i ↦ ∂ₓ (f i)) (fun i ↦ ∂ₓ (f i))) m p +
        3 * cauchyProd (cauchyProd f f) (fun i ↦ ∂ₓ^[2] (f i)) m p := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    funext (partialX_cauchyProd_cube hf m),
    partialX_const_mul 3
      (contDiff_cauchyProd (contDiff_cauchyProd hf hf) (fun i ↦ (hf i).partialX) m) p,
    partialX_cauchyProd (contDiff_cauchyProd hf hf) (fun i ↦ (hf i).partialX) m p,
    funext fun i ↦ funext (partialX_cauchyProd_sq hf i),
    cauchyProd_comm (fun i r ↦ 2 * cauchyProd f (fun j ↦ ∂ₓ (f j)) i r),
    cauchyProd_const_mul_right (fun _ ↦ 2), cauchyProd_comm, cauchyProd_assoc]
  change 3 * (2 * cauchyProd f (cauchyProd (fun j ↦ ∂ₓ (f j)) (fun j ↦ ∂ₓ (f j))) m p +
    cauchyProd (cauchyProd f f) (fun i ↦ ∂ₓ^[2] (f i)) m p) = _; ring

/-- Recursive coefficients `a_m` (`m ≥ 0`) of the third-order spectral Riccati expansion
`η = ∑_{m ≥ 0} a_m k^{1 - m}` (`a_0 = 1`, `a_1 = 0`, `a_2 = -u / 2 + 1 / 4`,
`a_3 = u_x / 4 + uInt / 4`, ...) solving
`4 η_{xx} + 12 η η_x + 4 η^3 + (6 u - 3) η + 3 u_x - 3 uInt = 4 k^3`. -/
def boussinesqRiccatiCoeff (u uInt : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf (fun m ih q ↦
    if m = 0 then 1
    else if m = 1 then 0
    else
      let k := m - 2;
      let a : ℕ → ℝ × ℝ → ℝ := fun i ↦ if h : i < m then ih i h else 0;
      -(1 / 12 : ℝ) * (4 * ∂ₓ^[2] (a k) q +
        12 * (∑ j ∈ Finset.range (k + 2), a j q * ∂ₓ (a (k + 1 - j)) q) +
        4 * (∑ i ∈ Finset.range (k + 3),
          a i q * ∑ j ∈ Finset.range (k + 3 - i), a j q * a (k + 2 - i - j) q) +
        (6 * u q - 3) * a k q + (if k = 1 then 3 * ∂ₓ u q - 3 * uInt q else 0))) n p

/-- Conserved density `I_n` (`n ≥ 1`) of the repaired Good Boussinesq spectral Riccati hierarchy
(`I_1 = -u / 2`, `I_2 = u_x / 4 + uInt / 4`, and `I_n = a_{n+1}` for `n ≥ 2`). -/
def boussinesqConservedDensity (u uInt : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  if n = 1 then -(1 / 2 : ℝ) * u p else boussinesqRiccatiCoeff u uInt (n + 1) p

/-- Definitional formula for `boussinesqConservedDensity`. -/
theorem boussinesqConservedDensity_def (u uInt : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    boussinesqConservedDensity u uInt n p =
      if n = 1 then -(1 / 2 : ℝ) * u p else boussinesqRiccatiCoeff u uInt (n + 1) p := rfl

/-- Conserved flux `F_n` (`n ≥ 1`) of the repaired Good Boussinesq spectral Riccati hierarchy,
given by the `k^{-n}` coefficient `∂ₓ a_{n+1} + ∑_{i+j=n+2} a_i a_j` of `η_x + η^2 + u`. -/
def boussinesqConservedFlux (u uInt : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  let a := boussinesqRiccatiCoeff u uInt
  ∂ₓ (a (n + 1)) p + ∑ i ∈ Finset.range (n + 3), a i p * a (n + 2 - i) p

/-- Definitional formula for `boussinesqConservedFlux`. -/
theorem boussinesqConservedFlux_def (u uInt : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    boussinesqConservedFlux u uInt n p =
      ∂ₓ (boussinesqRiccatiCoeff u uInt (n + 1)) p +
        ∑ i ∈ Finset.range (n + 3),
          boussinesqRiccatiCoeff u uInt i p * boussinesqRiccatiCoeff u uInt (n + 2 - i) p := rfl

private lemma boussinesqRiccatiCoeff_zero (u uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boussinesqRiccatiCoeff u uInt 0 p = 1 := by
  rw [boussinesqRiccatiCoeff, WellFounded.fix_eq]; simp

private lemma boussinesqRiccatiCoeff_one (u uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boussinesqRiccatiCoeff u uInt 1 p = 0 := by
  rw [boussinesqRiccatiCoeff, WellFounded.fix_eq]; simp

private lemma boussinesqRiccatiCoeff_succ2 (u uInt : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) :
    boussinesqRiccatiCoeff u uInt (k + 2) p =
      let a : ℕ → ℝ × ℝ → ℝ :=
        fun i ↦ if i < k + 2 then boussinesqRiccatiCoeff u uInt i else 0;
      -(1 / 12 : ℝ) * (4 * ∂ₓ^[2] (a k) p +
        12 * cauchyProd a (fun j ↦ ∂ₓ (a j)) (k + 1) p +
        4 * cauchyProd a (cauchyProd a a) (k + 2) p +
        (6 * u p - 3) * a k p + (if k = 1 then 3 * ∂ₓ u p - 3 * uInt p else 0)) := by
  dsimp only
  rw [boussinesqRiccatiCoeff, WellFounded.fix_eq]; dsimp only [cauchyProd]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  simp only [Nat.add_sub_cancel, dite_eq_ite]
  congr 1; congr 1; congr 1; congr 1; congr 1
  apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi; congr 1
  apply Finset.sum_congr (by congr 1; omega); intro j _; congr 1

private lemma boussinesqRiccatiCoeff_two (u uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boussinesqRiccatiCoeff u uInt 2 p = -(1 / 2 : ℝ) * u p + 1 / 4 := by
  rw [boussinesqRiccatiCoeff_succ2]; dsimp only [cauchyProd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSubDiff, Nat.sub_self,
    Nat.zero_lt_succ, Nat.one_lt_two, ↓reduceIte, lt_self_iff_false, zero_add]
  rw [funext (boussinesqRiccatiCoeff_zero u uInt), funext (boussinesqRiccatiCoeff_one u uInt),
    Function.iterate_succ_apply', Function.iterate_one,
    funext (partialX_const 1), funext (partialX_const 0)]
  simp; ring

private lemma boussinesqRiccatiCoeff_three (u uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boussinesqRiccatiCoeff u uInt 3 p = (1 / 4 : ℝ) * ∂ₓ u p + (1 / 4 : ℝ) * uInt p := by
  rw [boussinesqRiccatiCoeff_succ2]; dsimp only [cauchyProd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSubDiff,
    Nat.sub_self, Nat.lt_add_one, Nat.zero_lt_succ, show (1 : ℕ) < 3 by omega,
    ↓reduceIte, lt_self_iff_false, zero_add]
  rw [funext (boussinesqRiccatiCoeff_zero u uInt), funext (boussinesqRiccatiCoeff_one u uInt),
    funext (boussinesqRiccatiCoeff_two u uInt), Function.iterate_succ_apply',
    Function.iterate_one, funext (partialX_const 1), funext (partialX_const 0),
    partialX_const, partialX_def, deriv_add_const, deriv_const_mul_field]
  simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, Pi.zero_apply]
  change -(1 / 12 : ℝ) * (12 * (-(1 / 2 : ℝ) * ∂ₓ u p) + (3 * ∂ₓ u p - 3 * uInt p)) = _; ring

/-- Explicit first conserved density `I_1 = -u / 2`. -/
theorem boussinesqConservedDensity_one (u uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boussinesqConservedDensity u uInt 1 p = -(1 / 2 : ℝ) * u p := by
  simp [boussinesqConservedDensity_def]

/-- Explicit second conserved density `I_2 = u_x / 4 + uInt / 4`. -/
theorem boussinesqConservedDensity_two (u uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boussinesqConservedDensity u uInt 2 p = (1 / 4 : ℝ) * ∂ₓ u p + (1 / 4 : ℝ) * uInt p := by
  simp [boussinesqConservedDensity_def, boussinesqRiccatiCoeff_three]

/-- Explicit repaired first conserved flux `F_1 = (1 / 2) uInt` (satisfying
`∂ₜ I_1 + ∂ₓ F_1 = -(1 / 2) u_t + (1 / 2) uInt_x = 0`). -/
theorem boussinesqConservedFlux_one {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (uInt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    boussinesqConservedFlux u uInt 1 p = (1 / 2 : ℝ) * uInt p := by
  simp only [boussinesqConservedFlux_def, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceSubDiff, Nat.sub_self, zero_add]
  rw [funext (boussinesqRiccatiCoeff_two u uInt),
    partialX_add (contDiff_const.mul hu) contDiff_const p,
    partialX_const_mul (-(1 / 2 : ℝ)) hu p, partialX_const,
    boussinesqRiccatiCoeff_zero, boussinesqRiccatiCoeff_one, boussinesqRiccatiCoeff_three]
  ring

private lemma contDiff_boussinesqRiccatiCoeff {u uInt : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (huInt : ContDiff ℝ ∞ uInt) (m : ℕ) : ContDiff ℝ ∞ (boussinesqRiccatiCoeff u uInt m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · rw [funext (boussinesqRiccatiCoeff_zero u uInt)]; exact contDiff_const
    · rw [funext (boussinesqRiccatiCoeff_one u uInt)]; exact contDiff_const
    · let a₀ : ℕ → ℝ × ℝ → ℝ :=
        fun i ↦ if i < k + 2 then boussinesqRiccatiCoeff u uInt i else 0
      have ha : ∀ i, ContDiff ℝ ∞ (a₀ i) := fun i ↦ by
        by_cases hi : i < k + 2
        · rw [show a₀ i = boussinesqRiccatiCoeff u uInt i from by ext p; simp [a₀, hi]]
          exact ih i hi
        · rw [show a₀ i = fun _ ↦ 0 from by ext p; simp [a₀, hi]]; exact contDiff_const
      rw [show boussinesqRiccatiCoeff u uInt (k + 2) = fun p ↦
          -(1 / 12 : ℝ) * (((4 * ∂ₓ^[2] (a₀ k) p +
            12 * cauchyProd a₀ (fun j ↦ ∂ₓ (a₀ j)) (k + 1) p) +
            4 * cauchyProd a₀ (cauchyProd a₀ a₀) (k + 2) p) +
            ((6 * u p - 3) * a₀ k p + if k = 1 then 3 * ∂ₓ u p - 3 * uInt p else 0)) from by
        ext p; rw [boussinesqRiccatiCoeff_succ2]; dsimp only [a₀]; ring]
      have ht1 := (contDiff_const (c := (4 : ℝ))).mul (contDiff_partialX_iterate (ha k) 2)
      have ht2 := (contDiff_const (c := (12 : ℝ))).mul
        (contDiff_cauchyProd ha (fun j ↦ (ha j).partialX) (k + 1))
      have ht3 := (contDiff_const (c := (4 : ℝ))).mul
        (contDiff_cauchyProd ha (contDiff_cauchyProd ha ha) (k + 2))
      have ht4 := (((contDiff_const (c := (6 : ℝ))).mul hu).sub
        (contDiff_const (c := (3 : ℝ)))).mul (ha k)
      have ht5 : ContDiff ℝ ∞ (fun p ↦ if k = 1 then 3 * ∂ₓ u p - 3 * uInt p else 0) := by
        split_ifs
        · exact ((contDiff_const (c := (3 : ℝ))).mul hu.partialX).sub
            ((contDiff_const (c := (3 : ℝ))).mul huInt)
        · exact contDiff_const (c := (0 : ℝ))
      exact (contDiff_const (c := -(1 / 12 : ℝ))).mul (((ht1.add ht2).add ht3).add (ht4.add ht5))

private def riccatiSeqSucc2 (u uInt : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  let a := boussinesqRiccatiCoeff u uInt
  4 * ∂ₓ^[2] (a n) p + 12 * cauchyProd a (fun j ↦ ∂ₓ (a j)) (n + 1) p +
    4 * cauchyProd a (cauchyProd a a) (n + 2) p + (6 * u p - 3) * a n p +
    (if n = 1 then 3 * ∂ₓ u p - 3 * uInt p else 0)

private lemma riccatiSeqSucc2_eq_zero (u uInt : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) :
    riccatiSeqSucc2 u uInt k p = 0 := by
  let a := boussinesqRiccatiCoeff u uInt
  let a₀ : ℕ → ℝ × ℝ → ℝ := fun i ↦ if i < k + 2 then a i else 0
  have ha0 : a 0 p = 1 := boussinesqRiccatiCoeff_zero u uInt p
  have ha₀0 : a₀ 0 p = 1 := by simp [a₀, ha0]
  have hsplit_a : ∀ i ≤ k + 2, a i p = a₀ i p + (if i = k + 2 then a (k + 2) p else 0) := by
    intro i hi
    by_cases heq : i = k + 2
    · subst heq; simp [a₀]
    · simp [a₀, Nat.lt_of_le_of_ne hi heq, heq]
  have hsq_split : ∀ j ≤ k + 2, cauchyProd a a j p =
      cauchyProd a₀ a₀ j p + (if j = k + 2 then 2 * a (k + 2) p else 0) := fun j hj ↦ by
    dsimp only [cauchyProd]
    have hlast : a j p * a (j - j) p =
        a₀ j p * a₀ (j - j) p + (if j = k + 2 then a (k + 2) p else 0) := by
      rw [Nat.sub_self, hsplit_a j hj, ha0, ha₀0]; split_ifs <;> ring
    have hinit : ∑ i ∈ Finset.range j, a i p * a (j - i) p =
        (∑ i ∈ Finset.range j, a₀ i p * a₀ (j - i) p) +
          (if j = k + 2 then a (k + 2) p else 0) := by
      cases j with
      | zero => simp
      | succ j' =>
        have h0 : a 0 p * a (j' + 1 - 0) p =
            a₀ 0 p * a₀ (j' + 1 - 0) p + (if j' + 1 = k + 2 then a (k + 2) p else 0) := by
          rw [Nat.sub_zero, hsplit_a (j' + 1) hj, ha0, ha₀0]; split_ifs <;> ring
        have hmid : ∑ i ∈ Finset.range j', a (i + 1) p * a (j' + 1 - (i + 1)) p =
            ∑ i ∈ Finset.range j', a₀ (i + 1) p * a₀ (j' + 1 - (i + 1)) p := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i < j' := Finset.mem_range.mp hi
          simp only [a₀, show i + 1 < k + 2 by omega, show j' + 1 - (i + 1) < k + 2 by omega,
            ↓reduceIte]
        rw [Finset.sum_range_succ', Finset.sum_range_succ', h0, hmid]; ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hinit, hlast]; split_ifs <;> ring
  have hcube : cauchyProd a (cauchyProd a a) (k + 2) p =
      3 * a (k + 2) p + cauchyProd a₀ (cauchyProd a₀ a₀) (k + 2) p := by
    dsimp only [cauchyProd]
    have hlast : a (k + 2) p * cauchyProd a a (k + 2 - (k + 2)) p =
        a₀ (k + 2) p * cauchyProd a₀ a₀ (k + 2 - (k + 2)) p + a (k + 2) p := by
      rw [Nat.sub_self]; simp [cauchyProd, a₀, ha0, ha₀0]
    have h0 : a 0 p * cauchyProd a a (k + 2 - 0) p =
        a₀ 0 p * cauchyProd a₀ a₀ (k + 2 - 0) p + 2 * a (k + 2) p := by
      rw [Nat.sub_zero, hsq_split (k + 2) (le_refl _), ha0, ha₀0]; simp
    have hmid : ∑ i ∈ Finset.range (k + 1),
        a (i + 1) p * cauchyProd a a (k + 2 - (i + 1)) p =
        ∑ i ∈ Finset.range (k + 1),
          a₀ (i + 1) p * cauchyProd a₀ a₀ (k + 2 - (i + 1)) p := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      have h2 : k + 2 - (i + 1) < k + 2 := by omega
      rw [hsq_split (k + 2 - (i + 1)) (Nat.le_of_lt h2)]
      simp only [a₀, show i + 1 < k + 2 by omega, ↓reduceIte, h2.ne, add_zero]
    conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    dsimp only [cauchyProd] at h0 hmid hlast; rw [h0, hmid, hlast]; ring
  have hderiv_prod : cauchyProd a (fun j ↦ ∂ₓ (a j)) (k + 1) p =
      cauchyProd a₀ (fun j ↦ ∂ₓ (a₀ j)) (k + 1) p := by
    dsimp only [cauchyProd]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show a₀ i p = a i p from by simp [a₀, show i < k + 2 by omega],
      show a₀ (k + 1 - i) = a (k + 1 - i) from by ext r; simp [a₀, show k + 1 - i < k + 2 by omega]]
  have hak : a k p = a₀ k p := by simp [a₀]
  have hak_d : ∂ₓ^[2] (a k) p = ∂ₓ^[2] (a₀ k) p := by
    rw [show a₀ k = a k from by ext r; simp [a₀]]
  change 4 * ∂ₓ^[2] (a k) p + 12 * cauchyProd a (fun j ↦ ∂ₓ (a j)) (k + 1) p +
    4 * cauchyProd a (cauchyProd a a) (k + 2) p + (6 * u p - 3) * a k p +
    (if k = 1 then 3 * ∂ₓ u p - 3 * uInt p else 0) = 0
  rw [hcube, hderiv_prod, hak, hak_d,
    show a (k + 2) p =
      -(1 / 12 : ℝ) * (4 * ∂ₓ^[2] (a₀ k) p + 12 * cauchyProd a₀ (fun j ↦ ∂ₓ (a₀ j)) (k + 1) p +
        4 * cauchyProd a₀ (cauchyProd a₀ a₀) (k + 2) p + (6 * u p - 3) * a₀ k p +
        if k = 1 then 3 * ∂ₓ u p - 3 * uInt p else 0) from by
      change boussinesqRiccatiCoeff u uInt (k + 2) p = _; rw [boussinesqRiccatiCoeff_succ2]]
  ring

private lemma partialX_riccatiSeqSucc2 {u uInt : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (huInt : ContDiff ℝ ∞ uInt) (j : ℕ) (r : ℝ × ℝ) :
    let a := boussinesqRiccatiCoeff u uInt
    ∂ₓ (riccatiSeqSucc2 u uInt j) r =
      4 * ∂ₓ^[3] (a j) r +
      (12 * cauchyProd (fun i ↦ ∂ₓ (a i)) (fun i ↦ ∂ₓ (a i)) (j + 1) r +
        12 * cauchyProd a (fun i ↦ ∂ₓ^[2] (a i)) (j + 1) r) +
      12 * cauchyProd (cauchyProd a a) (fun i ↦ ∂ₓ (a i)) (j + 2) r +
      (6 * ∂ₓ u r * a j r + (6 * u r - 3) * ∂ₓ (a j) r) +
      (if j = 1 then 3 * ∂ₓ^[2] u r - 3 * ∂ₓ uInt r else 0) := by
  intro a
  have ha_cd : ∀ m, ContDiff ℝ ∞ (a m) := contDiff_boussinesqRiccatiCoeff hu huInt
  have hric_fn : riccatiSeqSucc2 u uInt j = fun q ↦
      4 * ∂ₓ^[2] (a j) q + 12 * cauchyProd a (fun i ↦ ∂ₓ (a i)) (j + 1) q +
        4 * cauchyProd a (cauchyProd a a) (j + 2) q + (6 * u q - 3) * a j q +
        (if j = 1 then 3 * ∂ₓ u q - 3 * uInt q else 0) := rfl
  have hc1 := (contDiff_const (c := (4 : ℝ))).mul (contDiff_partialX_iterate (ha_cd j) 2)
  have hc2 := (contDiff_const (c := (12 : ℝ))).mul
    (contDiff_cauchyProd ha_cd (fun i ↦ (ha_cd i).partialX) (j + 1))
  have hc3 := (contDiff_const (c := (4 : ℝ))).mul
    (contDiff_cauchyProd ha_cd (contDiff_cauchyProd ha_cd ha_cd) (j + 2))
  have hc4 := (((contDiff_const (c := (6 : ℝ))).mul hu).sub
    (contDiff_const (c := (3 : ℝ)))).mul (ha_cd j)
  have hc5 : ContDiff ℝ ∞ (fun s ↦ if j = 1 then 3 * ∂ₓ u s - 3 * uInt s else 0) := by
    split_ifs
    · exact (contDiff_const.mul hu.partialX).sub (contDiff_const.mul huInt)
    · exact contDiff_const (c := (0 : ℝ))
  rw [hric_fn, partialX_add (((hc1.add hc2).add hc3).add hc4) hc5 r,
    partialX_add ((hc1.add hc2).add hc3) hc4 r,
    partialX_add (hc1.add hc2) hc3 r, partialX_add hc1 hc2 r,
    partialX_const_mul 4 (contDiff_partialX_iterate (ha_cd j) 2) r,
    partialX_const_mul 12 (contDiff_cauchyProd ha_cd (fun i ↦ (ha_cd i).partialX) (j + 1)) r,
    partialX_cauchyProd ha_cd (fun i ↦ (ha_cd i).partialX) (j + 1) r,
    partialX_const_mul 4
      (contDiff_cauchyProd ha_cd (contDiff_cauchyProd ha_cd ha_cd) (j + 2)) r,
    partialX_cauchyProd_cube ha_cd (j + 2) r,
    partialX_mul ((contDiff_const.mul hu).sub contDiff_const) (ha_cd j) r,
    partialX_sub (contDiff_const.mul hu) contDiff_const r, partialX_const_mul 6 hu r,
    partialX_const]
  have hsrc : ∂ₓ (fun s ↦ if j = 1 then 3 * ∂ₓ u s - 3 * uInt s else 0) r =
      if j = 1 then 3 * ∂ₓ^[2] u r - 3 * ∂ₓ uInt r else 0 := by
    by_cases hj1 : j = 1
    · subst hj1; simp only [↓reduceIte]
      rw [partialX_sub (contDiff_const.mul hu.partialX) (contDiff_const.mul huInt) r,
        partialX_const_mul 3 hu.partialX r, partialX_const_mul 3 huInt r]; rfl
    · have hfun : (fun s ↦ if j = 1 then 3 * ∂ₓ u s - 3 * uInt s else 0) =
          fun _ ↦ (0 : ℝ) := by ext s; simp [hj1]
      rw [hfun, partialX_const]; simp [hj1]
  have ha2_eq : (fun i ↦ ∂ₓ (∂ₓ (a i))) = fun i ↦ ∂ₓ^[2] (a i) := rfl
  rw [hsrc, ha2_eq]; change 4 * ∂ₓ^[3] (a j) r + 12 * (_ + _) + 4 * (3 * _) +
    ((6 * ∂ₓ u r - 0) * a j r + (6 * u r - 3) * ∂ₓ (a j) r) + _ = _; ring

private lemma riccati_diff_combination {u uInt : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (huInt : ContDiff ℝ ∞ uInt)
    (hint1 : ∀ p, ∂ₓ uInt p = ∂ₜ u p)
    (hint2 : ∀ p, ∂ₜ uInt p = ∂ₓ u p - 2 * u p * ∂ₓ u p - (1 / 3 : ℝ) * ∂ₓ^[3] u p)
    (k : ℕ) (p : ℝ × ℝ) :
    let a := boussinesqRiccatiCoeff u uInt
    let G : ℕ → ℝ × ℝ → ℝ := fun m p ↦
      shift1Seq (fun j ↦ ∂ₓ (a j)) m p + cauchyProd a a m p + (if m = 2 then u p else 0)
    4 * ∂ₓ^[3] (G (k + 2)) p +
      12 * ∂ₓ (cauchyProd a (fun j ↦ ∂ₓ (G (j + 1))) (k + 2)) p +
      12 * cauchyProd (cauchyProd a a) (fun j ↦ ∂ₓ (G (j + 1))) (k + 3) p +
      (6 * u p - 3) * ∂ₓ (G (k + 2)) p =
      6 * ∂ₜ u p * a (k + 1) p +
        (if k = 0 then 3 * ∂ₓ (∂ₜ u) p - 3 * ∂ₜ uInt p else 0) := by
  intro a G
  have ha_cd : ∀ m, ContDiff ℝ ∞ (a m) := contDiff_boussinesqRiccatiCoeff hu huInt
  have ha0_dx : ∀ s, ∂ₓ (a 0) s = 0 := fun s ↦ by
    rw [show a 0 = fun _ ↦ (1 : ℝ) from funext (boussinesqRiccatiCoeff_zero u uInt), partialX_const]
  have hdG_shift : ∀ j, ∂ₓ (G (j + 1)) = fun r ↦
      ∂ₓ^[2] (a j) r + 2 * cauchyProd a (fun i ↦ ∂ₓ (a i)) (j + 1) r +
        (if j = 1 then ∂ₓ u r else 0) := fun j ↦ by
    ext r
    have h2 : ContDiff ℝ ∞ (fun s ↦ if j = 1 then u s else 0) := by
      split_ifs; exacts [hu, contDiff_const (c := (0 : ℝ))]
    rw [show G (j + 1) = fun s ↦
        ∂ₓ (a j) s + cauchyProd a a (j + 1) s + (if j = 1 then u s else 0) from by
          ext s; simp [G, shift1Seq],
      partialX_add ((ha_cd j).partialX.add (contDiff_cauchyProd ha_cd ha_cd (j + 1))) h2 r,
      partialX_add (ha_cd j).partialX (contDiff_cauchyProd ha_cd ha_cd (j + 1)) r,
      partialX_cauchyProd_sq ha_cd (j + 1) r,
      show ∂ₓ (fun s ↦ if j = 1 then u s else 0) r = if j = 1 then ∂ₓ u r else 0 from by
        split_ifs; exacts [rfl, partialX_const 0 r]]
    rfl
  have hG3 : ∂ₓ^[3] (G (k + 2)) p =
      ∂ₓ^[4] (a (k + 1)) p +
      6 * cauchyProd (fun i ↦ ∂ₓ (a i)) (fun i ↦ ∂ₓ^[2] (a i)) (k + 2) p +
      2 * cauchyProd a (fun i ↦ ∂ₓ^[3] (a i)) (k + 2) p +
      (if k = 0 then ∂ₓ^[3] u p else 0) := by
    have hc1 := (contDiff_partialX_iterate (ha_cd (k + 1)) 2).add
      ((contDiff_const (c := (2 : ℝ))).mul
        (contDiff_cauchyProd ha_cd (fun i ↦ (ha_cd i).partialX) (k + 2)))
    have hc2 : ContDiff ℝ ∞ (fun r ↦ if k + 1 = 1 then ∂ₓ u r else 0) := by
      split_ifs; exacts [hu.partialX, contDiff_const (c := (0 : ℝ))]
    change ∂ₓ^[2] (∂ₓ (G ((k + 1) + 1))) p = _
    rw [hdG_shift (k + 1), partialX_iterate_add 2 hc1 hc2,
      partialX_iterate_add 2 (contDiff_partialX_iterate (ha_cd (k + 1)) 2)
        ((contDiff_const (c := (2 : ℝ))).mul
          (contDiff_cauchyProd ha_cd (fun i ↦ (ha_cd i).partialX) (k + 2))),
      partialX_iterate_const_mul 2 2
        (contDiff_cauchyProd ha_cd (fun i ↦ (ha_cd i).partialX) (k + 2))]
    dsimp only; rw [partialX2_cauchyProd_self_deriv ha_cd (k + 2) p,
      show ∂ₓ^[2] (fun r ↦ if k + 1 = 1 then ∂ₓ u r else 0) p =
        if k = 0 then ∂ₓ^[3] u p else 0 from by
          by_cases hk0 : k = 0
          · subst hk0; rfl
          · rw [show (fun r ↦ if k + 1 = 1 then ∂ₓ u r else 0) = fun _ ↦ (0 : ℝ) from by
              ext r; simp [hk0], Function.iterate_succ_apply', Function.iterate_one,
              funext (partialX_const 0), partialX_const]; simp [hk0]]
    change ∂ₓ^[4] (a (k + 1)) p + 2 * _ + _ = _; ring
  have hprod1 : ∂ₓ (cauchyProd a (fun j ↦ ∂ₓ (G (j + 1))) (k + 2)) p =
      cauchyProd (fun i ↦ ∂ₓ (a i)) (fun i ↦ ∂ₓ^[2] (a i)) (k + 2) p +
      cauchyProd a (fun i ↦ ∂ₓ^[3] (a i)) (k + 2) p +
      4 * cauchyProd a (cauchyProd (fun i ↦ ∂ₓ (a i)) (fun i ↦ ∂ₓ (a i))) (k + 3) p +
      2 * cauchyProd (cauchyProd a a) (fun i ↦ ∂ₓ^[2] (a i)) (k + 3) p +
      ∂ₓ (a (k + 1)) p * ∂ₓ u p + a (k + 1) p * ∂ₓ^[2] u p := by
    have hc1 :=
      (contDiff_cauchyProd ha_cd (fun j ↦ contDiff_partialX_iterate (ha_cd j) 2) (k + 2)).add
      ((contDiff_const (c := (2 : ℝ))).mul (contDiff_cauchyProd ha_cd
        (contDiff_cauchyProd ha_cd (fun i ↦ (ha_cd i).partialX)) (k + 3)))
    rw [show cauchyProd a (fun j ↦ ∂ₓ (G (j + 1))) (k + 2) = fun r ↦
          cauchyProd a (fun j ↦ ∂ₓ^[2] (a j)) (k + 2) r +
          2 * cauchyProd a (cauchyProd a (fun i ↦ ∂ₓ (a i))) (k + 3) r +
          a (k + 1) r * ∂ₓ u r from by
        ext r; rw [funext hdG_shift, cauchyProd_add_right, cauchyProd_add_right,
          cauchyProd_const_mul_right (fun _ ↦ 2),
          cauchyProd_succ_right_of_zero (fun s ↦ by simp [cauchyProd, ha0_dx]),
          cauchyProd_delta_one],
      partialX_add hc1 ((ha_cd (k + 1)).mul hu.partialX) p,
      partialX_add
        (contDiff_cauchyProd ha_cd (fun j ↦ contDiff_partialX_iterate (ha_cd j) 2) (k + 2))
        ((contDiff_const (c := (2 : ℝ))).mul (contDiff_cauchyProd ha_cd
          (contDiff_cauchyProd ha_cd (fun i ↦ (ha_cd i).partialX)) (k + 3))) p,
      partialX_const_mul 2 (contDiff_cauchyProd ha_cd
        (contDiff_cauchyProd ha_cd (fun i ↦ (ha_cd i).partialX)) (k + 3)) p,
      partialX_cauchyProd ha_cd (fun j ↦ contDiff_partialX_iterate (ha_cd j) 2) (k + 2) p,
      partialX_cauchyProd ha_cd (contDiff_cauchyProd ha_cd (fun i ↦ (ha_cd i).partialX)) (k + 3) p,
      funext fun i ↦ funext (partialX_cauchyProd ha_cd (fun j ↦ (ha_cd j).partialX) i),
      cauchyProd_add_right,
      show cauchyProd (fun i ↦ ∂ₓ (a i)) (cauchyProd a (fun i ↦ ∂ₓ (a i))) (k + 3) p =
        cauchyProd a (cauchyProd (fun i ↦ ∂ₓ (a i)) (fun i ↦ ∂ₓ (a i))) (k + 3) p from by
          rw [cauchyProd_comm, cauchyProd_assoc],
      partialX_mul (ha_cd (k + 1)) hu.partialX p]
    simp only [← Function.iterate_succ_apply', Nat.succ_eq_add_one, Nat.reduceAdd]
    rw [show (fun i ↦ ∂ₓ (∂ₓ (a i))) = fun i ↦ ∂ₓ^[2] (a i) from rfl,
      show ∂ₓ (∂ₓ u) p = ∂ₓ^[2] u p from rfl,
      ← cauchyProd_assoc a a (fun i ↦ ∂ₓ^[2] (a i)) (k + 3) p]
    change _ + 2 * (_ + (_ + _)) + _ = _; ring
  have hprod2 : cauchyProd (cauchyProd a a) (fun j ↦ ∂ₓ (G (j + 1))) (k + 3) p =
      cauchyProd (cauchyProd a a) (fun i ↦ ∂ₓ^[2] (a i)) (k + 3) p +
      2 * cauchyProd a (cauchyProd (cauchyProd a a) (fun i ↦ ∂ₓ (a i))) (k + 4) p +
      cauchyProd a a (k + 2) p * ∂ₓ u p := by
    rw [funext hdG_shift, cauchyProd_add_right, cauchyProd_add_right,
      cauchyProd_const_mul_right (fun _ ↦ 2),
      cauchyProd_succ_right_of_zero (fun s ↦ by simp [cauchyProd, ha0_dx]),
      cauchyProd_delta_one, show k + 3 + 1 = k + 4 by omega,
      cauchyProd_assoc a a (cauchyProd a (fun i ↦ ∂ₓ (a i))) (k + 4) p]
    congr 3; dsimp only [cauchyProd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    exact (cauchyProd_assoc a a (fun i ↦ ∂ₓ (a i)) (k + 4 - j) p).symm
  have hRx2 : ∂ₓ^[2] (riccatiSeqSucc2 u uInt (k + 1)) p = 0 := by
    rw [funext (riccatiSeqSucc2_eq_zero u uInt (k + 1)), Function.iterate_succ_apply',
      Function.iterate_one, funext (partialX_const 0), partialX_const]
  have hRx1_sum : cauchyProd a (fun j ↦ ∂ₓ (riccatiSeqSucc2 u uInt j)) (k + 2) p = 0 := by
    dsimp only [cauchyProd]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [funext (riccatiSeqSucc2_eq_zero u uInt (k + 2 - j)), partialX_const, mul_zero]
  have hRx2_exp : ∂ₓ^[2] (riccatiSeqSucc2 u uInt (k + 1)) p =
      4 * ∂ₓ^[4] (a (k + 1)) p +
      36 * cauchyProd (fun i ↦ ∂ₓ (a i)) (fun i ↦ ∂ₓ^[2] (a i)) (k + 2) p +
      12 * cauchyProd a (fun i ↦ ∂ₓ^[3] (a i)) (k + 2) p +
      24 * cauchyProd a (cauchyProd (fun i ↦ ∂ₓ (a i)) (fun i ↦ ∂ₓ (a i))) (k + 3) p +
      12 * cauchyProd (cauchyProd a a) (fun i ↦ ∂ₓ^[2] (a i)) (k + 3) p +
      6 * ∂ₓ^[2] u p * a (k + 1) p + 12 * ∂ₓ u p * ∂ₓ (a (k + 1)) p +
      (6 * u p - 3) * ∂ₓ^[2] (a (k + 1)) p +
      (if k = 0 then 3 * ∂ₓ^[3] u p - 3 * ∂ₓ^[2] uInt p else 0) := by
    rw [Function.iterate_succ_apply', Function.iterate_one,
      funext (partialX_riccatiSeqSucc2 hu huInt (k + 1))]
    have hc1 := (contDiff_const (c := (4 : ℝ))).mul (contDiff_partialX_iterate (ha_cd (k + 1)) 3)
    have hc2a := (contDiff_const (c := (12 : ℝ))).mul
      (contDiff_cauchyProd (fun i ↦ (ha_cd i).partialX) (fun i ↦ (ha_cd i).partialX) (k + 2))
    have hc2b := (contDiff_const (c := (12 : ℝ))).mul
      (contDiff_cauchyProd ha_cd (fun i ↦ contDiff_partialX_iterate (ha_cd i) 2) (k + 2))
    have hc3 := (contDiff_const (c := (12 : ℝ))).mul
      (contDiff_cauchyProd (contDiff_cauchyProd ha_cd ha_cd) (fun i ↦ (ha_cd i).partialX) (k + 3))
    have hc4 := (((contDiff_const (c := (6 : ℝ))).mul hu.partialX).mul (ha_cd (k + 1))).add
      ((((contDiff_const (c := (6 : ℝ))).mul hu).sub
        (contDiff_const (c := (3 : ℝ)))).mul (ha_cd (k + 1)).partialX)
    have hc5 : ContDiff ℝ ∞ (fun r ↦ if k + 1 = 1 then 3 * ∂ₓ^[2] u r - 3 * ∂ₓ uInt r else 0) := by
      split_ifs
      · exact (contDiff_const.mul (contDiff_partialX_iterate hu 2)).sub
          (contDiff_const.mul huInt.partialX)
      · exact contDiff_const (c := (0 : ℝ))
    rw [partialX_add ((((hc1.add (hc2a.add hc2b)).add hc3).add hc4)) hc5 p,
      partialX_add (((hc1.add (hc2a.add hc2b)).add hc3)) hc4 p,
      partialX_add (hc1.add (hc2a.add hc2b)) hc3 p, partialX_add hc1 (hc2a.add hc2b) p,
      partialX_add hc2a hc2b p,
      partialX_const_mul 4 (contDiff_partialX_iterate (ha_cd (k + 1)) 3) p,
      partialX_const_mul 12
        (contDiff_cauchyProd (fun i ↦ (ha_cd i).partialX) (fun i ↦ (ha_cd i).partialX) (k + 2)) p,
      partialX_cauchyProd_sq (fun i ↦ (ha_cd i).partialX) (k + 2) p,
      partialX_const_mul 12
        (contDiff_cauchyProd ha_cd (fun i ↦ contDiff_partialX_iterate (ha_cd i) 2) (k + 2)) p,
      partialX_cauchyProd ha_cd (fun i ↦ contDiff_partialX_iterate (ha_cd i) 2) (k + 2) p,
      partialX_const_mul 12
        (contDiff_cauchyProd (contDiff_cauchyProd ha_cd ha_cd) (fun i ↦ (ha_cd i).partialX)
          (k + 3)) p,
      partialX_cauchyProd (contDiff_cauchyProd ha_cd ha_cd) (fun i ↦ (ha_cd i).partialX) (k + 3) p,
      funext fun i ↦ funext (partialX_cauchyProd_sq ha_cd i),
      cauchyProd_comm (fun i r ↦ 2 * cauchyProd a (fun j ↦ ∂ₓ (a j)) i r),
      cauchyProd_const_mul_right (fun _ ↦ 2),
      show cauchyProd (fun i ↦ ∂ₓ (a i)) (cauchyProd a (fun i ↦ ∂ₓ (a i))) (k + 3) p =
        cauchyProd a (cauchyProd (fun i ↦ ∂ₓ (a i)) (fun i ↦ ∂ₓ (a i))) (k + 3) p from by
          rw [cauchyProd_comm, cauchyProd_assoc],
      partialX_add ((contDiff_const.mul hu.partialX).mul (ha_cd (k + 1)))
        (((contDiff_const.mul hu).sub contDiff_const).mul (ha_cd (k + 1)).partialX) p,
      partialX_mul (contDiff_const.mul hu.partialX) (ha_cd (k + 1)) p,
      partialX_const_mul 6 hu.partialX p,
      partialX_mul ((contDiff_const.mul hu).sub contDiff_const) (ha_cd (k + 1)).partialX p,
      partialX_sub (contDiff_const.mul hu) contDiff_const p, partialX_const_mul 6 hu p,
      partialX_const,
      show ∂ₓ (fun r ↦ if k + 1 = 1 then 3 * ∂ₓ^[2] u r - 3 * ∂ₓ uInt r else 0) p =
        if k = 0 then 3 * ∂ₓ^[3] u p - 3 * ∂ₓ^[2] uInt p else 0 from by
          by_cases hk0 : k = 0
          · subst hk0; simp only [zero_add, ↓reduceIte]
            rw [partialX_sub (contDiff_const.mul (contDiff_partialX_iterate hu 2))
              (contDiff_const.mul huInt.partialX) p,
              partialX_const_mul 3 (contDiff_partialX_iterate hu 2) p,
              partialX_const_mul 3 huInt.partialX p]; rfl
          · rw [show (fun r ↦ if k + 1 = 1 then 3 * ∂ₓ^[2] u r - 3 * ∂ₓ uInt r else 0) =
              fun _ ↦ (0 : ℝ) from by ext r; simp [hk0], partialX_const]; simp [hk0]]
    simp only [← Function.iterate_succ_apply', Nat.succ_eq_add_one, Nat.reduceAdd]
    rw [show (fun i ↦ ∂ₓ (∂ₓ (a i))) = fun i ↦ ∂ₓ^[2] (a i) from rfl]
    change 4 * ∂ₓ^[4] (a (k + 1)) p + (12 * (2 * _) + 12 * (_ + _)) + 12 * (2 * _ + _) +
      ((6 * ∂ₓ^[2] u p * a (k + 1) p + 6 * ∂ₓ u p * ∂ₓ (a (k + 1)) p) +
        ((6 * ∂ₓ u p - 0) * ∂ₓ (a (k + 1)) p + (6 * u p - 3) * ∂ₓ^[2] (a (k + 1)) p)) + _ = _
    ring
  have hRx1_exp : 2 * cauchyProd a (fun j ↦ ∂ₓ (riccatiSeqSucc2 u uInt j)) (k + 2) p =
      8 * cauchyProd a (fun i ↦ ∂ₓ^[3] (a i)) (k + 2) p +
      24 * cauchyProd a (cauchyProd (fun i ↦ ∂ₓ (a i)) (fun i ↦ ∂ₓ (a i))) (k + 3) p +
      24 * cauchyProd (cauchyProd a a) (fun i ↦ ∂ₓ^[2] (a i)) (k + 3) p +
      24 * cauchyProd a (cauchyProd (cauchyProd a a) (fun i ↦ ∂ₓ (a i))) (k + 4) p +
      12 * ∂ₓ u p * cauchyProd a a (k + 2) p +
      2 * (6 * u p - 3) * cauchyProd a (fun i ↦ ∂ₓ (a i)) (k + 2) p +
      (6 * ∂ₓ^[2] u p - 6 * ∂ₓ uInt p) * a (k + 1) p := by
    have ha1_dx : ∀ s, ∂ₓ (a 1) s = 0 := fun s ↦ by
      rw [show a 1 = fun _ ↦ (0 : ℝ) from funext (boussinesqRiccatiCoeff_one u uInt),
        partialX_const]
    have ha0_dx2 : ∀ s, ∂ₓ^[2] (a 0) s = 0 := fun s ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_one, funext ha0_dx, partialX_const]
    rw [funext fun j ↦ funext (partialX_riccatiSeqSucc2 hu huInt j),
      cauchyProd_add_right, cauchyProd_add_right, cauchyProd_add_right, cauchyProd_add_right,
      cauchyProd_add_right, cauchyProd_add_right,
      cauchyProd_const_mul_right (fun _ ↦ 4), cauchyProd_const_mul_right (fun _ ↦ 12),
      cauchyProd_const_mul_right (fun _ ↦ 12), cauchyProd_const_mul_right (fun _ ↦ 12),
      cauchyProd_const_mul_right (fun r ↦ 6 * ∂ₓ u r),
      cauchyProd_const_mul_right (fun r ↦ 6 * u r - 3),
      cauchyProd_succ_right_of_zero
        (h := fun j ↦ cauchyProd (fun i ↦ ∂ₓ (a i)) (fun i ↦ ∂ₓ (a i)) j)
        (fun s ↦ by simp [cauchyProd, ha0_dx]),
      cauchyProd_succ_right_of_zero
        (h := fun j ↦ cauchyProd a (fun i ↦ ∂ₓ^[2] (a i)) j)
        (fun s ↦ by
          dsimp only [cauchyProd]; rw [Finset.sum_range_one, Nat.sub_zero, ha0_dx2 s, mul_zero]),
      cauchyProd_succ_right_of_zero
        (h := fun j ↦ cauchyProd (cauchyProd a a) (fun i ↦ ∂ₓ (a i)) (j + 1))
        (fun s ↦ by simp [cauchyProd, Finset.sum_range_succ, ha0_dx, ha1_dx]),
      cauchyProd_succ_right_of_zero
        (h := fun j ↦ cauchyProd (cauchyProd a a) (fun i ↦ ∂ₓ (a i)) j)
        (fun s ↦ by simp [cauchyProd, ha0_dx]),
      cauchyProd_delta_one, ← cauchyProd_assoc a a (fun i ↦ ∂ₓ^[2] (a i)) (k + 3) p]
    ring
  have hk0_term : (if k = 0 then 4 * ∂ₓ^[3] u p + (6 * u p - 3) * ∂ₓ u p -
      (3 * ∂ₓ^[3] u p - 3 * ∂ₓ^[2] uInt p) else 0) =
      if k = 0 then 3 * ∂ₓ (∂ₜ u) p - 3 * ∂ₜ uInt p else 0 := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]
      rw [show ∂ₓ^[2] uInt p = ∂ₓ (∂ₜ u) p from by
        change ∂ₓ (∂ₓ uInt) p = _; rw [funext hint1], hint2 p]; ring
    · simp [hk0]
  rw [hG3, hprod1, hprod2, hdG_shift (k + 1)]
  rw [hRx2_exp] at hRx2
  have hRx1_sum2 : 2 * cauchyProd a (fun j ↦ ∂ₓ (riccatiSeqSucc2 u uInt j)) (k + 2) p = 0 := by
    rw [hRx1_sum, mul_zero]
  rw [hRx1_exp, hint1 p] at hRx1_sum2
  have hk11 : k + 1 + 1 = k + 2 := by omega
  by_cases hk0 : k = 0
  · subst hk0; simp only [↓reduceIte, hk11] at hk0_term hRx2 ⊢; linarith
  · simp only [hk0, show k + 1 ≠ 1 by omega, ↓reduceIte, hk11] at hk0_term hRx2 ⊢; linarith

/-- Infinite local conservation-law hierarchy of the Good Boussinesq equation (`Section 3.4`):
if `u, uInt : ℝ × ℝ → ℝ` are smooth and satisfy the Good Boussinesq potential system
`∂ₓ uInt = ∂ₜ u` and `∂ₜ uInt = ∂ₓ u - 2 u ∂ₓ u - (1 / 3) ∂ₓ³ u` (so `u` solves the Good
Boussinesq equation), then for every `n ≥ 1` and every `(x, t) ∈ ℝ × ℝ`,
`∂ₜ I_n (x, t) + ∂ₓ F_n (x, t) = 0`. -/
theorem boussinesq_riccati_conservation_hierarchy {u uInt : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (huInt : ContDiff ℝ ∞ uInt)
    (hint1 : ∀ p, ∂ₓ uInt p = ∂ₜ u p)
    (hint2 : ∀ p, ∂ₜ uInt p = ∂ₓ u p - 2 * u p * ∂ₓ u p - (1 / 3 : ℝ) * ∂ₓ^[3] u p) :
    IsGoodBoussinesqSolution u ∧
      ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ × ℝ,
        ∂ₜ (boussinesqConservedDensity u uInt n) p +
          ∂ₓ (boussinesqConservedFlux u uInt n) p = 0 := by
  have husol : IsGoodBoussinesqSolution u := ⟨hu, fun p ↦ by
    have hdt2 : ∂ₜ^[2] u p = ∂ₓ (∂ₜ uInt) p := by
      rw [Function.iterate_succ_apply', Function.iterate_one, ← funext hint1,
        partialX_partialT_comm (huInt.of_le (by simp)) p]
    rw [goodBoussinesqResidual_eq hu p, hdt2, funext hint2,
      partialX_sub (hu.partialX.sub ((contDiff_const.mul hu).mul hu.partialX))
        (contDiff_const.mul (contDiff_partialX_iterate hu 3)) p,
      partialX_sub hu.partialX ((contDiff_const.mul hu).mul hu.partialX) p,
      partialX_mul (contDiff_const.mul hu) hu.partialX p, partialX_const_mul 2 hu p,
      partialX_const_mul (1 / 3 : ℝ) (contDiff_partialX_iterate hu 3) p]
    change (∂ₓ^[2] u p - (2 * ∂ₓ u p * ∂ₓ u p + 2 * u p * ∂ₓ^[2] u p)) -
      (1 / 3 : ℝ) * ∂ₓ^[4] u p - ∂ₓ^[2] u p + 2 * (∂ₓ u p) ^ 2 +
      2 * u p * ∂ₓ^[2] u p + (1 / 3 : ℝ) * ∂ₓ^[4] u p = 0; ring⟩
  refine ⟨husol, ?_⟩
  let a := boussinesqRiccatiCoeff u uInt
  have ha0_eq : a 0 = fun _ ↦ (1 : ℝ) := funext (boussinesqRiccatiCoeff_zero u uInt)
  have ha1_eq : a 1 = fun _ ↦ (0 : ℝ) := funext (boussinesqRiccatiCoeff_one u uInt)
  have ha2_eq : a 2 = fun r ↦ -(1 / 2 : ℝ) * u r + 1 / 4 :=
    funext (boussinesqRiccatiCoeff_two u uInt)
  have ha_cd : ∀ m, ContDiff ℝ ∞ (a m) := contDiff_boussinesqRiccatiCoeff hu huInt
  let G : ℕ → ℝ × ℝ → ℝ := fun m p ↦
    shift1Seq (fun j ↦ ∂ₓ (a j)) m p + cauchyProd a a m p + (if m = 2 then u p else 0)
  have hG_cd : ∀ m, ContDiff ℝ ∞ (G m) := fun m ↦ by
    have hs1 : ContDiff ℝ ∞ (shift1Seq (fun j ↦ ∂ₓ (a j)) m) := by
      cases m with | zero => exact contDiff_const | succ m => exact (ha_cd m).partialX
    refine (hs1.add (contDiff_cauchyProd ha_cd ha_cd m)).add ?_
    split_ifs; exacts [hu, contDiff_const (c := (0 : ℝ))]
  let S : ℕ → ℝ × ℝ → ℝ := fun m p ↦ ∂ₜ (a m) p + ∂ₓ (G (m + 1)) p
  have hS0 : ∀ p, S 0 p = 0 := fun p ↦ by
    have hG1 : G 1 = fun _ ↦ (0 : ℝ) := by
      ext r; simp only [G, shift1Seq, cauchyProd, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.reduceSubDiff, Nat.sub_self, zero_add]; rw [ha0_eq, ha1_eq, partialX_const]; simp
    dsimp only [S]; rw [ha0_eq, hG1, partialT_const, partialX_const]; ring
  have hS1 : ∀ p, S 1 p = 0 := fun p ↦ by
    have hG2 : G 2 = fun _ ↦ (1 / 2 : ℝ) := by
      ext r; simp only [G, shift1Seq, cauchyProd, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.reduceSubDiff, Nat.sub_self, ↓reduceIte, zero_add]
      rw [ha0_eq, ha1_eq, ha2_eq, partialX_const]; simp; ring
    dsimp only [S]; rw [ha1_eq, hG2, partialT_const, partialX_const]; ring
  have hS2 : ∀ p, S 2 p = 0 := fun p ↦ by
    have hG3 : G 3 = fun r ↦ (1 / 2 : ℝ) * uInt r := by
      ext r; simp only [G, shift1Seq, cauchyProd, a, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, add_zero]
      exact boussinesqConservedFlux_one hu uInt r
    dsimp only [S]
    rw [ha2_eq, hG3, partialT_add (contDiff_const.mul hu) contDiff_const p,
      partialT_const_mul (-(1 / 2 : ℝ)) hu p, partialT_const,
      partialX_const_mul (1 / 2 : ℝ) huInt p, hint1 p]; ring
  have hS_all : ∀ m, ∀ p, S m p = 0 := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | _ | _ | k
      · exact hS0
      · exact hS1
      · exact hS2
      · intro p
        have hR : ∂ₜ (riccatiSeqSucc2 u uInt (k + 1)) p = 0 := by
          rw [funext (riccatiSeqSucc2_eq_zero u uInt (k + 1)), partialT_const]
        have ha_dt : ∀ j r, ∂ₜ (a j) r = S j r - ∂ₓ (G (j + 1)) r := fun j r ↦ by
          dsimp only [S]; ring
        have hS_lt : ∀ j < k + 3, ∀ r, ∂ₜ (a j) r = -∂ₓ (G (j + 1)) r := fun j hj r ↦ by
          rw [ha_dt j r, ih j hj r]; ring
        have hS_lt_fun : ∀ j < k + 3, ∂ₜ (a j) = fun r ↦ -∂ₓ (G (j + 1)) r :=
          fun j hj ↦ funext (hS_lt j hj)
        have hcube_eval : ∂ₜ (cauchyProd a (cauchyProd a a) (k + 3)) p =
            3 * (S (k + 3) p - cauchyProd (cauchyProd a a) (fun j ↦ ∂ₓ (G (j + 1))) (k + 3) p) := by
          rw [partialT_cauchyProd_cube ha_cd (k + 3) p]; congr 1
          have hc0 : cauchyProd a a 0 p = 1 := by simp [cauchyProd, ha0_eq]
          have hcp_succ : ∀ g : ℕ → ℝ × ℝ → ℝ, cauchyProd (cauchyProd a a) g (k + 3) p =
              (∑ i ∈ Finset.range (k + 3), cauchyProd a a (i + 1) p * g (k + 3 - (i + 1)) p) +
                g (k + 3) p := fun g ↦ by
            change (∑ i ∈ Finset.range (k + 3 + 1), cauchyProd a a i p * g (k + 3 - i) p) = _
            rw [Finset.sum_range_succ', Nat.sub_zero, hc0, one_mul]
          have hrest : ∑ i ∈ Finset.range (k + 3),
              cauchyProd a a (i + 1) p * ∂ₜ (a (k + 3 - (i + 1))) p =
              -(∑ i ∈ Finset.range (k + 3),
                cauchyProd a a (i + 1) p * ∂ₓ (G (k + 3 - (i + 1) + 1)) p) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hlt : k + 3 - (i + 1) < k + 3 := by have := Finset.mem_range.mp hi; omega
            rw [hS_lt (k + 3 - (i + 1)) hlt p]; ring
          rw [hcp_succ (fun j ↦ ∂ₜ (a j)), hcp_succ (fun j ↦ ∂ₓ (G (j + 1))),
            ha_dt (k + 3) p, hrest]; ring
        have hdx_prod_dt : ∂ₜ (cauchyProd a (fun j ↦ ∂ₓ (a j)) (k + 2)) p =
            -(∂ₓ (cauchyProd a (fun j ↦ ∂ₓ (G (j + 1))) (k + 2)) p) := by
          rw [partialT_cauchyProd ha_cd (fun j ↦ (ha_cd j).partialX) (k + 2) p,
            partialX_cauchyProd ha_cd (fun j ↦ (hG_cd (j + 1)).partialX) (k + 2) p]
          dsimp only [cauchyProd]
          rw [← Finset.sum_range_reflect
            (fun i ↦ ∂ₜ (a i) p * ∂ₓ (a (k + 2 - i)) p) (k + 2 + 1),
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i ≤ k + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [show k + 2 + 1 - 1 - i = k + 2 - i by omega,
            show k + 2 - (k + 2 - i) = i by omega,
            (partialX_partialT_comm ((ha_cd (k + 2 - i)).of_le (by simp)) p).symm,
            hS_lt_fun (k + 2 - i) (by omega), partialX_neg]; dsimp only; ring
        have hdxx_dt : ∂ₜ (∂ₓ^[2] (a (k + 1))) p = -∂ₓ^[3] (G (k + 2)) p := by
          have hneg1 : ∂ₓ (fun r ↦ -∂ₓ (G (k + 2)) r) = fun r ↦ -∂ₓ^[2] (G (k + 2)) r :=
            funext fun r ↦ partialX_neg (f := ∂ₓ (G (k + 2))) r
          rw [partialT_partialX_iterate_comm (ha_cd (k + 1)) 2 p, hS_lt_fun (k + 1) (by omega),
            show k + 1 + 1 = k + 2 by omega, Function.iterate_succ_apply', Function.iterate_one,
            hneg1, partialX_neg]; rfl
        have hu_dt : ∂ₜ (fun r ↦ (6 * u r - 3) * a (k + 1) r) p =
            6 * ∂ₜ u p * a (k + 1) p - (6 * u p - 3) * ∂ₓ (G (k + 2)) p := by
          rw [partialT_mul ((contDiff_const.mul hu).sub contDiff_const) (ha_cd (k + 1)) p,
            partialT_sub (contDiff_const.mul hu) contDiff_const p,
            partialT_const_mul 6 hu p, partialT_const, hS_lt (k + 1) (by omega) p]; ring
        have hsrc_dt : ∂ₜ (fun r ↦ if k + 1 = 1 then 3 * ∂ₓ u r - 3 * uInt r else 0) p =
            if k = 0 then 3 * ∂ₓ (∂ₜ u) p - 3 * ∂ₜ uInt p else 0 := by
          by_cases hk0 : k = 0
          · subst hk0; simp only [zero_add, ↓reduceIte]
            rw [partialT_sub (contDiff_const.mul hu.partialX) (contDiff_const.mul huInt) p,
              partialT_const_mul 3 hu.partialX p, partialT_const_mul 3 huInt p,
              (partialX_partialT_comm (hu.of_le (by simp)) p).symm]
          · rw [show (fun r ↦ if k + 1 = 1 then 3 * ∂ₓ u r - 3 * uInt r else 0) =
              fun _ ↦ (0 : ℝ) from by ext r; simp [hk0], partialT_const,
              ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
        have hc1 :=
          (contDiff_const (c := (4 : ℝ))).mul (contDiff_partialX_iterate (ha_cd (k + 1)) 2)
        have hc2 := (contDiff_const (c := (12 : ℝ))).mul
          (contDiff_cauchyProd ha_cd (fun j ↦ (ha_cd j).partialX) (k + 2))
        have hc3 := (contDiff_const (c := (4 : ℝ))).mul
          (contDiff_cauchyProd ha_cd (contDiff_cauchyProd ha_cd ha_cd) (k + 3))
        have hc4 := (((contDiff_const (c := (6 : ℝ))).mul hu).sub
          (contDiff_const (c := (3 : ℝ)))).mul (ha_cd (k + 1))
        have hc5 : ContDiff ℝ ∞ (fun r ↦ if k + 1 = 1 then 3 * ∂ₓ u r - 3 * uInt r else 0) := by
          split_ifs
          · exact (contDiff_const.mul hu.partialX).sub (contDiff_const.mul huInt)
          · exact contDiff_const (c := (0 : ℝ))
        rw [show riccatiSeqSucc2 u uInt = fun n q ↦
            4 * ∂ₓ^[2] (a n) q + 12 * cauchyProd a (fun j ↦ ∂ₓ (a j)) (n + 1) q +
              4 * cauchyProd a (cauchyProd a a) (n + 2) q + (6 * u q - 3) * a n q +
              (if n = 1 then 3 * ∂ₓ u q - 3 * uInt q else 0) from rfl] at hR
        rw [partialT_add (((hc1.add hc2).add hc3).add hc4) hc5 p,
          partialT_add ((hc1.add hc2).add hc3) hc4 p,
          partialT_add (hc1.add hc2) hc3 p, partialT_add hc1 hc2 p,
          partialT_const_mul 4 (contDiff_partialX_iterate (ha_cd (k + 1)) 2) p,
          partialT_const_mul 12 (contDiff_cauchyProd ha_cd (fun j ↦ (ha_cd j).partialX) (k + 2)) p,
          partialT_const_mul 4
            (contDiff_cauchyProd ha_cd (contDiff_cauchyProd ha_cd ha_cd) (k + 3)) p,
          hdxx_dt, hdx_prod_dt, hcube_eval, hu_dt, hsrc_dt] at hR
        have hG_cancel := riccati_diff_combination hu huInt hint1 hint2 k p
        dsimp only at hG_cancel; linarith
  refine fun n hn p ↦ ?_
  have hS := hS_all (n + 1) p; dsimp only [S] at hS
  rw [show ∂ₜ (boussinesqConservedDensity u uInt n) p = ∂ₜ (a (n + 1)) p from by
      by_cases hn1 : n = 1
      · subst hn1; rw [funext (boussinesqConservedDensity_one u uInt), ha2_eq,
          partialT_add (contDiff_const.mul hu) contDiff_const p, partialT_const, add_zero]
      · rw [show boussinesqConservedDensity u uInt n = a (n + 1) from by
          ext r; simp [boussinesqConservedDensity_def, hn1, a]],
    show boussinesqConservedFlux u uInt n = G (n + 2) from by
      ext r; simp only [boussinesqConservedFlux_def, G, shift1Seq, cauchyProd, a,
        show n + 2 ≠ 0 by omega, show n + 2 ≠ 2 by omega, show n + 2 - 1 = n + 1 by omega,
        ↓reduceIte, add_zero]]
  exact hS

end ConservationLaws

end Papers.arxiv_2305_06853
