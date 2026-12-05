module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v1), https://arxiv.org/abs/2302.05108v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.SolitonBilinear
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Soliton Profiles, Galilean Invariance, and Multi-Soliton Asymptotics

Formalizes Section 4.3 and Remark 4.4 of Matsuno (`arXiv:2302.05108v1`):
- **Section 4.3.1 (`(4.15a)`–`(4.16b)`)**: explicit one-soliton profiles for the focusing and
  defocusing nonlocal NLS equations (using the repaired numerator for `(4.16a)` from `(4.13c)`),
  and Galilean invariance of `(1.1a)` (using the repaired Galilean phase sign).
- **Section 4.3.2 & Remark 4.4 (`(4.17)`–`(4.21)`)**: root localization for `\tilde f(z, t)` as
  `t \to \pm \infty`, Lorentzian decomposition of `|u|^2`, two-soliton and `N`-soliton
  stationary/moving/global distributional asymptotics on `CompactlySupportedContinuousMap ℝ ℝ`,
  defocusing two-soliton asymptotics `(4.18)`, and sine-Hilbert asymptotics `(4.20)`–`(4.21)`.
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex Polynomial MeasureTheory Filter Topology

public section

noncomputable section

/-! ### Section 4.3.1: One-soliton solutions `(4.15)`–`(4.16)` and Galilean invariance -/

/-- Focusing one-soliton solution `(4.15a)`:
`u(x, t) = -{\rm i}\sqrt{2\rho}\,e^{{\rm i}\chi} / (x - x_{10} + {\rm i}\rho)`. -/
theorem oneSolitonSol_eq {S : SolitonParams 1} (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    nSolitonSol S (x : ℂ) (t : ℂ) =
      -Complex.I * (Real.sqrt (2 * S.ρ) : ℂ) * Complex.exp (Complex.I * (S.χ : ℂ)) /
        ((x : ℂ) - (S.x0 0 : ℂ) + Complex.I * (S.ρ : ℂ)) := by
  rw [nSolitonSol_def, solitonTauG_def, solitonTauF_def, solitonG0_def,
    Matrix.det_fin_one, Matrix.det_fin_one]
  simp [solitonMatrixG_apply, solitonMatrixF_apply, solitonXi_apply, hS.v_zero]

/-- Focusing one-soliton squared modulus `(4.15b)`:
`|u(x, t)|^2 = 2\rho / ((x - x_{10})^2 + \rho^2)`. -/
theorem oneSolitonSol_normSq_eq {S : SolitonParams 1} (hS : IsAdmissibleSolitonParams S)
    (x t : ℝ) :
    Complex.normSq (nSolitonSol S (x : ℂ) (t : ℂ)) =
      2 * S.ρ / ((x - S.x0 0) ^ 2 + S.ρ ^ 2) := by
  rw [oneSolitonSol_eq hS x t, normSq_div, normSq_mul, normSq_mul, normSq_neg, normSq_I, one_mul,
    normSq_ofReal, Real.mul_self_sqrt (by linarith [hS.rho_pos]), mul_comm Complex.I,
    normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, mul_one, normSq_apply]
  simp only [add_re, sub_re, ofReal_re, mul_re, I_re, zero_mul, ofReal_im, I_im, mul_zero,
    sub_self, add_zero, add_im, sub_im, mul_im, one_mul, zero_add]
  ring

/-- Repaired defocusing one-soliton solution `(4.16a)` from `(4.13c)` for `N = 1`:
`u(x, t) = e^{{\rm i}\chi}(\xi_1 + {\rm i}(1/a_1 + 2/v_1)) / (\xi_1 + {\rm i}/a_1)`. -/
theorem defocOneSolitonSol_eq {D : DefocSolitonParams 1} (_hD : IsAdmissibleDefocSolitonParams D)
    (x t : ℂ) :
    defocNSolitonSol D x t = Complex.exp (Complex.I * (D.χ : ℂ)) *
      (defocSolitonXi D 0 x t + Complex.I * (1 / (D.a 0 : ℂ) + 2 / (D.v 0 : ℂ))) /
      (defocSolitonXi D 0 x t + Complex.I / (D.a 0 : ℂ)) := by
  rw [defocNSolitonSol_def, defocSolitonTauG_def, defocSolitonTauF_def, defocSolitonG0_def,
    Matrix.det_fin_one, Matrix.det_fin_one]
  simp [defocSolitonMatrixG_apply, defocSolitonMatrixF_apply, mul_div_assoc]

/-- Defocusing one-soliton squared modulus `(4.16b)`:
`|u(x, t)|^2 = 1 - 2 a_1 / (a_1^2 (x - v_1 t - x_{10})^2 + 1)`. -/
theorem defocOneSolitonSol_normSq_eq {D : DefocSolitonParams 1}
    (hD : IsAdmissibleDefocSolitonParams D) (x t : ℝ) :
    Complex.normSq (defocNSolitonSol D (x : ℂ) (t : ℂ)) =
      1 - 2 * D.a 0 / (D.a 0 ^ 2 * (x - D.v 0 * t - D.x0 0) ^ 2 + 1) := by
  have ha : D.a 0 ≠ 0 := (hD.a_pos 0).ne'
  have hv : D.v 0 ≠ 0 := hD.v_ne_zero 0
  have hdisp : D.v 0 * (D.v 0 + 2) + 2 * D.a 0 = 0 := hD.dispersion 0
  have hdiff : (1 / D.a 0 + 2 / D.v 0) ^ 2 - (1 / D.a 0) ^ 2 = -(2 / D.a 0) := by
    field_simp [ha, hv]; linear_combination 2 * D.a 0 * hdisp
  have h1 : Complex.I * (1 / (D.a 0 : ℂ) + 2 / (D.v 0 : ℂ)) =
      Complex.I * (((1 / D.a 0 + 2 / D.v 0 : ℝ) : ℂ)) := by push_cast; ring
  have h2 : Complex.I / (D.a 0 : ℂ) = Complex.I * (((1 / D.a 0 : ℝ) : ℂ)) := by push_cast; ring
  rw [defocOneSolitonSol_eq hD (x : ℂ) (t : ℂ), h1, h2, normSq_div, normSq_mul,
    mul_comm Complex.I (D.χ : ℂ), normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, one_mul,
    defocSolitonXi_apply, normSq_apply, normSq_apply]
  simp only [add_re, sub_re, ofReal_re, mul_re, I_re, zero_mul, ofReal_im, I_im, mul_zero,
    sub_self, add_zero, add_im, sub_im, mul_im, one_mul, zero_add, ← sq]
  simp only [zero_pow two_ne_zero, sub_zero, zero_add]
  have hden : (x - D.v 0 * t - D.x0 0) ^ 2 + (1 / D.a 0) ^ 2 ≠ 0 := by positivity
  have hden2 : D.a 0 ^ 2 * (x - D.v 0 * t - D.x0 0) ^ 2 + 1 ≠ 0 := by positivity
  rw [show ((x - D.v 0 * t - D.x0 0) ^ 2 + (1 / D.a 0 + 2 / D.v 0) ^ 2) =
      ((x - D.v 0 * t - D.x0 0) ^ 2 + (1 / D.a 0) ^ 2) - 2 / D.a 0 by linear_combination hdiff,
    sub_div, div_self hden]
  congr 1; rw [div_eq_div_iff hden hden2]; field_simp [ha]

/-- Repaired Galilean transformation for `(1.1a)`:
`(\mathcal{G}_v u)(x, t) = e^{{\rm i}(v x + v^2 t)} u(x + 2vt, t)`. -/
def galileanTransform (v : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((v : ℂ) * (x : ℂ) + (v : ℂ) ^ 2 * (t : ℂ))) * u (x + 2 * v * t) t

theorem galileanTransform_def : galileanTransform = fun (v : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) ↦
    Complex.exp (Complex.I * ((v : ℂ) * (x : ℂ) + (v : ℂ) ^ 2 * (t : ℂ))) *
      u (x + 2 * v * t) t := by
  unfold galileanTransform; rfl

@[simp] theorem galileanTransform_apply (v : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    galileanTransform v u x t =
      Complex.exp (Complex.I * ((v : ℂ) * (x : ℂ) + (v : ℂ) ^ 2 * (t : ℂ))) *
        u (x + 2 * v * t) t := by
  unfold galileanTransform; rfl

/-- Galilean invariance of `(1.1a)` when `H` commutes with spatial translations. -/
theorem fnnlsResidual_galileanTransform_eq_zero {H : (ℝ → ℂ) → (ℝ → ℂ)}
    (hH_shift : ∀ (f : ℝ → ℂ) (a x : ℝ), H (fun y ↦ f (y + a)) x = H f (x + a))
    {u : ℝ → ℝ → ℂ} (v : ℝ)
    (hu : Differentiable ℝ (Function.uncurry u))
    (hu_xx : ∀ t : ℝ, Differentiable ℝ (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u z t) y))
    (hsol : ∀ x t : ℝ, fnnlsResidual H u x t = 0) (x t : ℝ) :
    fnnlsResidual H (galileanTransform v u) x t = 0 := by
  let E : ℝ → ℝ → ℂ := fun y s ↦
    Complex.exp (Complex.I * ((v : ℂ) * (y : ℂ) + (v : ℂ) ^ 2 * (s : ℂ)))
  have hE_norm (y s : ℝ) : Complex.normSq (E y s) = 1 := by
    dsimp only [E]
    rw [show Complex.I * ((v : ℂ) * (y : ℂ) + (v : ℂ) ^ 2 * (s : ℂ)) =
        (((v * y + v ^ 2 * s : ℝ) : ℂ)) * Complex.I from by push_cast; ring,
      normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have hnorm_eq (y s : ℝ) :
      (Complex.normSq (galileanTransform v u y s) : ℂ) =
        (Complex.normSq (u (y + 2 * v * s) s) : ℂ) := by
    rw [galileanTransform_apply, normSq_mul]
    change ((Complex.normSq (E y s) * Complex.normSq (u (y + 2 * v * s) s) : ℝ) : ℂ) = _
    rw [hE_norm, one_mul]
  have hux (y s : ℝ) : HasDerivAt (fun z : ℝ ↦ u z s)
      (fderiv ℝ (Function.uncurry u) (y, s) (1, 0)) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ ((z, s) : ℝ × ℝ)) (1, 0) y :=
      (hasDerivAt_id' y).prodMk (hasDerivAt_const y s)
    exact (hu (y, s)).hasFDerivAt.comp_hasDerivAt y h1
  have hut (y s : ℝ) : HasDerivAt (fun r : ℝ ↦ u y r)
      (fderiv ℝ (Function.uncurry u) (y, s) (0, 1)) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ ((y, r) : ℝ × ℝ)) (0, 1) s :=
      (hasDerivAt_const s y).prodMk (hasDerivAt_id' s)
    exact (hu (y, s)).hasFDerivAt.comp_hasDerivAt s h1
  have hu_shift_t : HasDerivAt (fun r : ℝ ↦ u (x + 2 * v * r) r)
      (2 * v * deriv (fun z : ℝ ↦ u z t) (x + 2 * v * t) +
        deriv (fun r : ℝ ↦ u (x + 2 * v * t) r) t) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ ((x + 2 * v * r, r) : ℝ × ℝ)) (2 * v, 1) t :=
      (((hasDerivAt_const t x).add ((hasDerivAt_id' t).const_mul (2 * v))).congr_deriv
        (by ring)).prodMk (hasDerivAt_id' t)
    have hcomp : HasDerivAt (fun r : ℝ ↦ Function.uncurry u (x + 2 * v * r, r))
        (fderiv ℝ (Function.uncurry u) (x + 2 * v * t, t) (2 * v, 1)) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ (x + 2 * v * r, r)) t
        (hu (x + 2 * v * t, t)).hasFDerivAt h1
    rw [(hux (x + 2 * v * t) t).deriv, (hut (x + 2 * v * t) t).deriv]
    refine hcomp.congr_deriv ?_
    have hlin : fderiv ℝ (Function.uncurry u) (x + 2 * v * t, t) (2 * v, 1) =
        (2 * v) • fderiv ℝ (Function.uncurry u) (x + 2 * v * t, t) (1, 0) +
        fderiv ℝ (Function.uncurry u) (x + 2 * v * t, t) (0, 1) := by
      rw [← map_smul, ← map_add]; congr 1; ext <;> simp
    simpa [smul_eq_mul] using hlin
  have hE_t : HasDerivAt (fun r : ℝ ↦ E x r) (Complex.I * (v : ℂ) ^ 2 * E x t) t := by
    have hd : HasDerivAt (fun r : ℝ ↦ Complex.I * ((v : ℂ) * (x : ℂ) + (v : ℂ) ^ 2 * (r : ℂ)))
        (Complex.I * (v : ℂ) ^ 2) t := by
      simpa using (((hasDerivAt_id' t).ofReal_comp.const_mul ((v : ℂ) ^ 2)).const_add
        ((v : ℂ) * (x : ℂ))).const_mul Complex.I
    simpa [E, mul_comm (E x t)] using hd.cexp
  have hE_x (y : ℝ) : HasDerivAt (fun z : ℝ ↦ E z t) (Complex.I * (v : ℂ) * E y t) y := by
    have hd : HasDerivAt (fun z : ℝ ↦ Complex.I * ((v : ℂ) * (z : ℂ) + (v : ℂ) ^ 2 * (t : ℂ)))
        (Complex.I * (v : ℂ)) y := by
      simpa using (((hasDerivAt_id' y).ofReal_comp.const_mul (v : ℂ)).add_const
        ((v : ℂ) ^ 2 * (t : ℂ))).const_mul Complex.I
    simpa [E, mul_comm (E y t)] using hd.cexp
  have hwt : deriv (fun r : ℝ ↦ galileanTransform v u x r) t =
      E x t * (Complex.I * (v : ℂ) ^ 2 * u (x + 2 * v * t) t +
        2 * (v : ℂ) * deriv (fun z : ℝ ↦ u z t) (x + 2 * v * t) +
        deriv (fun r : ℝ ↦ u (x + 2 * v * t) r) t) := by
    rw [show (fun r : ℝ ↦ galileanTransform v u x r) = fun r ↦ E x r * u (x + 2 * v * r) r from
      funext fun r ↦ galileanTransform_apply v u x r, (hE_t.fun_mul hu_shift_t).deriv]
    ring
  have hwx (y : ℝ) : deriv (fun z : ℝ ↦ galileanTransform v u z t) y =
      E y t * (Complex.I * (v : ℂ) * u (y + 2 * v * t) t +
        deriv (fun z : ℝ ↦ u z t) (y + 2 * v * t)) := by
    have hux_shift : HasDerivAt (fun z : ℝ ↦ u (z + 2 * v * t) t)
        (deriv (fun z : ℝ ↦ u z t) (y + 2 * v * t)) y :=
      ((hux (y + 2 * v * t) t).comp_add_const y (2 * v * t)).congr_deriv
        (hux (y + 2 * v * t) t).deriv.symm
    rw [show (fun z : ℝ ↦ galileanTransform v u z t) = fun z ↦ E z t * u (z + 2 * v * t) t from
      funext fun z ↦ galileanTransform_apply v u z t, ((hE_x y).fun_mul hux_shift).deriv]
    ring
  have hwxx : deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ galileanTransform v u z t) y) x =
      E x t * (-(v : ℂ) ^ 2 * u (x + 2 * v * t) t +
        2 * Complex.I * (v : ℂ) * deriv (fun z : ℝ ↦ u z t) (x + 2 * v * t) +
        deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u z t) y) (x + 2 * v * t)) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ u (y + 2 * v * t) t)
        (deriv (fun z : ℝ ↦ u z t) (x + 2 * v * t)) x :=
      ((hux (x + 2 * v * t) t).comp_add_const x (2 * v * t)).congr_deriv
        (hux (x + 2 * v * t) t).deriv.symm
    have h2 : HasDerivAt (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u z t) (y + 2 * v * t))
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ u z t) y) (x + 2 * v * t)) x :=
      (hu_xx t (x + 2 * v * t)).hasDerivAt.comp_add_const x (2 * v * t)
    have htot := ((hE_x x).fun_mul ((h1.const_mul (Complex.I * (v : ℂ))).fun_add h2)).deriv
    rw [show (fun y : ℝ ↦ deriv (fun z : ℝ ↦ galileanTransform v u z t) y) =
        fun y : ℝ ↦ E y t * (Complex.I * (v : ℂ) * u (y + 2 * v * t) t +
          deriv (fun z : ℝ ↦ u z t) (y + 2 * v * t)) from funext hwx, htot]
    linear_combination E x t * (v : ℂ) ^ 2 * u (x + 2 * v * t) t * Complex.I_sq
  have hnorm_dx (y : ℝ) :
      deriv (fun z : ℝ ↦ (Complex.normSq (galileanTransform v u z t) : ℂ)) y =
        deriv (fun z : ℝ ↦ (Complex.normSq (u z t) : ℂ)) (y + 2 * v * t) := by
    rw [show (fun z : ℝ ↦ (Complex.normSq (galileanTransform v u z t) : ℂ)) =
        fun z : ℝ ↦ (Complex.normSq (u (z + 2 * v * t) t) : ℂ) from
      funext fun z ↦ hnorm_eq z t]
    have hns : DifferentiableAt ℝ (fun z : ℝ ↦ (Complex.normSq (u z t) : ℂ)) (y + 2 * v * t) := by
      rw [show (fun z : ℝ ↦ (Complex.normSq (u z t) : ℂ)) =
          fun z : ℝ ↦ starRingEnd ℂ (u z t) * u z t from
        funext fun z ↦ Complex.normSq_eq_conj_mul_self]
      exact (hux (y + 2 * v * t) t).differentiableAt.star.mul
        (hux (y + 2 * v * t) t).differentiableAt
    exact (hns.hasDerivAt.comp_add_const y (2 * v * t)).deriv
  have hH_eq : H (fun y ↦ deriv (fun z : ℝ ↦
        (Complex.normSq (galileanTransform v u z t) : ℂ)) y) x =
      H (fun y ↦ deriv (fun z : ℝ ↦ (Complex.normSq (u z t) : ℂ)) y) (x + 2 * v * t) := by
    rw [show (fun y ↦ deriv (fun z : ℝ ↦
        (Complex.normSq (galileanTransform v u z t) : ℂ)) y) =
        fun y ↦ deriv (fun z : ℝ ↦ (Complex.normSq (u z t) : ℂ)) (y + 2 * v * t) from
      funext hnorm_dx]
    exact hH_shift _ (2 * v * t) x
  have hs := hsol (x + 2 * v * t) t
  rw [fnnlsResidual_apply] at hs ⊢
  rw [hwt, hwxx, hnorm_dx x, hH_eq, galileanTransform_apply]
  change Complex.I * (E x t * _) - E x t * _ + Complex.I * (E x t * u (x + 2 * v * t) t) * _ = 0
  linear_combination E x t * hs + E x t * (v : ℂ) ^ 2 * u (x + 2 * v * t) t * Complex.I_sq

/-! ### Section 4.3.2 & Remark 4.4: Root localization and Lorentzian decomposition -/

private lemma poly_eq_prod_of_injective_roots {N : ℕ} {p : ℂ[X]} (hm : p.Monic)
    (hd : p.natDegree = N) {r : Fin N → ℂ} (hr_inj : Function.Injective r)
    (hr_eval : ∀ k : Fin N, p.eval (r k) = 0) (z : ℂ) :
    p.eval z = ∏ k : Fin N, (z - r k) := by
  have hsplits := IsAlgClosed.splits p
  have hcard_roots : p.roots.card = N := by rw [← hsplits.natDegree_eq_card_roots, hd]
  let s : Finset ℂ := Finset.univ.image r
  have hs_le : s.val ≤ p.roots := (Multiset.le_iff_count).mpr fun a ↦ by
    by_cases ha : a ∈ s
    · exact le_trans (Multiset.nodup_iff_count_le_one.mp s.nodup a)
        (Nat.succ_le_of_lt ((count_roots p).symm ▸ (rootMultiplicity_pos hm.ne_zero).mpr
          (let ⟨k, _, hkr⟩ := Finset.mem_image.mp ha; hkr ▸ hr_eval k)))
    · rw [Multiset.count_eq_zero.mpr (mt Finset.mem_val.mp ha)]; exact Nat.zero_le _
  have hs_card : p.roots.card ≤ s.val.card := by
    rw [hcard_roots, Finset.card_val, Finset.card_image_of_injective _ hr_inj, Finset.card_univ,
      Fintype.card_fin]
  have hs_eq : s.val = p.roots := Multiset.eq_of_le_of_card_le hs_le hs_card
  have heq := hsplits.eq_prod_roots
  rw [hm.leadingCoeff, map_one, one_mul, ← hs_eq] at heq
  conv_lhs => rw [heq]
  simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
  change ∏ a ∈ s, (z - a) = _
  exact Finset.prod_image fun a _ b _ hab ↦ hr_inj hab

private lemma cauchyDiag_poly_monic_natDegree {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ)
    (c : Fin N → ℂ) :
    let P : ℂ[X] := (Matrix.of fun j k : Fin N ↦
      (if j = k then Polynomial.X - Polynomial.C (c j) else 0) + Polynomial.C (A j k)).det
    P.Monic ∧ P.natDegree = N ∧
      ∀ z : ℂ, P.eval z =
        (Matrix.of fun j k : Fin N ↦ (if j = k then z - c j else 0) + A j k).det := by
  intro P
  let M : Matrix (Fin N) (Fin N) ℂ[X] := Matrix.of fun j k : Fin N ↦
    (if j = k then Polynomial.X - Polynomial.C (c j) else 0) + Polynomial.C (A j k)
  have hdiag (i : Fin N) : M i i = Polynomial.X + Polynomial.C (A i i - c i) := by
    simp only [M, of_apply, ↓reduceIte, map_sub]; ring
  have hm (i : Fin N) : (M i i).Monic := by rw [hdiag]; exact monic_X_add_C _
  have hd (i : Fin N) : (M i i).natDegree = 1 := by rw [hdiag]; exact natDegree_X_add_C _
  have hr : (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
      Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natDegree < N := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun σ hσ ↦ ?_)
      (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) zero_lt_one)
    rcases not_forall.mp (fun hall ↦ (Finset.mem_erase.mp hσ).1 (Equiv.ext hall)) with ⟨i₀, hi₀⟩
    simp only [Equiv.Perm.coe_one, id_eq] at hi₀
    have hle (i : Fin N) : (M (σ i) i).natDegree ≤ 1 := by
      by_cases h : σ i = i
      · rw [h, hd]
      · simp [M, h]
    have hlt : (M (σ i₀) i₀).natDegree < 1 := by simp [M, hi₀]
    exact Nat.le_pred_of_lt (lt_of_le_of_lt ((natDegree_smul_le _ _).trans (natDegree_prod_le
      Finset.univ _)) (lt_of_lt_of_eq (Finset.sum_lt_sum (fun i _ ↦ hle i)
        ⟨i₀, Finset.mem_univ i₀, hlt⟩) (by simp)))
  have hd1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) •
      ∏ i : Fin N, M ((1 : Equiv.Perm (Fin N)) i) i).natDegree = N := by
    simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [natDegree_prod _ _ fun i _ ↦ (hm i).ne_zero]; simp_rw [hd]; simp
  have hm1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) •
      ∏ i : Fin N, M ((1 : Equiv.Perm (Fin N)) i) i).Monic := by
    simpa only [map_one, one_smul, Equiv.Perm.coe_one, id_eq] using
      monic_prod_of_monic _ _ fun i _ ↦ hm i
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · change M.det.Monic
    rw [det_apply, ← add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin N)))]
    exact hm1.add_of_left (degree_lt_degree (hd1.symm ▸ hr))
  · change M.det.natDegree = N
    rw [det_apply, ← add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin N))),
      natDegree_add_eq_left_of_natDegree_lt (hd1.symm ▸ hr), hd1]
  · change M.det.eval z = _
    rw [← coe_evalRingHom, RingHom.map_det]; congr 1; ext j k
    simp only [RingHom.mapMatrix_apply, map_apply, coe_evalRingHom, M, of_apply, eval_add, eval_C]
    by_cases hjk : j = k <;> simp [hjk]

private lemma sum_subtype_norm_le {N : ℕ} {p : Fin N → Prop} [DecidablePred p]
    (f : Fin N → ℂ) : ∑ j : {j : Fin N // p j}, ‖f j.1‖ ≤ ∑ l : Fin N, ‖f l‖ := by
  rw [← Finset.sum_image (f := fun l ↦ ‖f l‖) (fun _ _ _ _ h ↦ Subtype.ext h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _

private lemma cauchyDiag_root_localization {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ j : Fin N, A j j = 0) (c : Fin N → ℂ) (S : ℝ)
    (hS_bound : 4 * (∑ j : Fin N, ∑ k : Fin N, ‖A j k‖ + 1) ^ 2 + 2 ≤ S)
    (hsep : ∀ j k : Fin N, j ≠ k → S ≤ ‖c j - c k‖) :
    ∃ r : Fin N → ℂ, Function.Injective r ∧
      (∀ k : Fin N, ‖r k - c k‖ ≤ 2 * (∑ j : Fin N, ∑ k : Fin N, ‖A j k‖) ^ 2 / S) ∧
      (∀ z : ℂ, (Matrix.of fun j k : Fin N ↦ (if j = k then z - c j else 0) + A j k).det =
        ∏ k : Fin N, (z - r k)) := by
  let R : ℝ := ∑ j : Fin N, ∑ k : Fin N, ‖A j k‖
  let H : ℝ := S - 1 - R
  have hR_nonneg : 0 ≤ R := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
  have hH_ge : 3 * (R + 1) ^ 2 + 2 ≤ H := by
    have h1 : R + 1 ≤ (R + 1) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    dsimp [H, R]; linarith
  have hH_pos : 0 < H := by
    have h0 : (0 : ℝ) < 3 * (R + 1) ^ 2 + 2 := by positivity
    linarith
  have hS_half : S / 2 ≤ H := by
    have h1 : R + 1 ≤ (R + 1) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    dsimp [H, R]; linarith
  have hS_pos : 0 < S := by linarith
  have hR2_le_H : 2 * R ^ 2 ≤ H := by
    have : R ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
    linarith
  have hR2_le_H2 : 2 * R ^ 2 ≤ H ^ 2 := by nlinarith
  have hrow_le (j : Fin N) : ∑ l : Fin N, ‖A j l‖ ≤ R :=
    single_le_sum (fun m _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ j)
  have hcol_le (k : Fin N) : ∑ j : Fin N, ‖A j k‖ ≤ R :=
    sum_le_sum fun j _ ↦ single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ k)
  let M (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun j k ↦ (if j = k then z - c j else 0) + A j k
  have hloc (k : Fin N) : ∃ rk : ℂ, ‖rk - c k‖ ≤ 2 * R ^ 2 / S ∧ (M rk).det = 0 := by
    let α := {j : Fin N // j ≠ k}
    let D (z : ℂ) : Matrix α α ℂ :=
      Matrix.of fun i j ↦ (if i = j then z - c i.1 else 0) + A i.1 j.1
    let col : α → ℂ := fun i ↦ A i.1 k
    have hcol_norm : ‖col‖ ≤ R := (pi_norm_le_iff_of_nonneg hR_nonneg).mpr fun i ↦
      (single_le_sum (fun j _ ↦ norm_nonneg (A j k)) (mem_univ i.1)).trans (hcol_le k)
    have hD_lb (z : ℂ) (hz : z ∈ Metric.closedBall (c k) 1) (u : α → ℂ) :
        H * ‖u‖ ≤ ‖D z *ᵥ u‖ := by
      by_cases hu : u = 0
      · simp [hu]
      · obtain ⟨i₀, _⟩ := Function.ne_iff.mp hu
        have hne : (Finset.univ : Finset α).Nonempty := ⟨i₀, mem_univ i₀⟩
        obtain ⟨i, _, hi_max⟩ := exists_max_image (Finset.univ : Finset α) (fun j ↦ ‖u j‖) hne
        have hnorm_u : ‖u‖ = ‖u i‖ := le_antisymm
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hi_max j (mem_univ j))
          (norm_le_pi_norm u i)
        have hdist_z : S - 1 ≤ ‖z - c i.1‖ := by
          have h1 := hsep k i.1 i.2.symm
          have h2 : ‖z - c k‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
          have h3 : ‖c k - c i.1‖ ≤ ‖z - c k‖ + ‖z - c i.1‖ := by
            calc ‖c k - c i.1‖ = ‖(c k - z) + (z - c i.1)‖ := by ring_nf
              _ ≤ ‖c k - z‖ + ‖z - c i.1‖ := norm_add_le _ _
              _ = ‖z - c k‖ + ‖z - c i.1‖ := by rw [norm_sub_rev]
          linarith
        have hrow_i : (D z *ᵥ u) i = (z - c i.1) * u i + ∑ j : α, A i.1 j.1 * u j := by
          simp only [mulVec, dotProduct, D, of_apply, add_mul, sum_add_distrib, ite_mul, zero_mul,
            sum_ite_eq, mem_univ, ↓reduceIte]
        have hsum_bd : ‖∑ j : α, A i.1 j.1 * u j‖ ≤ R * ‖u i‖ := by
          calc ‖∑ j : α, A i.1 j.1 * u j‖ ≤ ∑ j : α, ‖A i.1 j.1 * u j‖ := norm_sum_le _ _
            _ ≤ ∑ j : α, ‖A i.1 j.1‖ * ‖u i‖ := sum_le_sum fun j _ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (hi_max j (mem_univ j)) (norm_nonneg _)
            _ = (∑ j : α, ‖A i.1 j.1‖) * ‖u i‖ := by rw [sum_mul]
            _ ≤ R * ‖u i‖ := mul_le_mul_of_nonneg_right
                ((sum_subtype_norm_le (A i.1)).trans (hrow_le i.1)) (norm_nonneg _)
        have htri : (S - 1) * ‖u i‖ ≤ ‖(D z *ᵥ u) i‖ + R * ‖u i‖ := by
          calc (S - 1) * ‖u i‖ ≤ ‖z - c i.1‖ * ‖u i‖ :=
                mul_le_mul_of_nonneg_right hdist_z (norm_nonneg _)
            _ = ‖(z - c i.1) * u i‖ := (norm_mul _ _).symm
            _ = ‖(D z *ᵥ u) i - ∑ j : α, A i.1 j.1 * u j‖ := by rw [hrow_i, add_sub_cancel_right]
            _ ≤ ‖(D z *ᵥ u) i‖ + ‖∑ j : α, A i.1 j.1 * u j‖ := norm_sub_le _ _
            _ ≤ ‖(D z *ᵥ u) i‖ + R * ‖u i‖ := by linarith
        have hfinal : H * ‖u i‖ ≤ ‖(D z *ᵥ u) i‖ := by dsimp [H]; linarith
        rw [hnorm_u]; exact hfinal.trans (norm_le_pi_norm (D z *ᵥ u) i)
    have hD_det_ne (z : ℂ) (hz : z ∈ Metric.closedBall (c k) 1) : (D z).det ≠ 0 := by
      intro hdet0
      obtain ⟨u, hu_ne, hu_mul⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
      have hbd := hD_lb z hz u
      rw [hu_mul, norm_zero] at hbd
      have hu_n0 : ‖u‖ = 0 := le_antisymm (by
        by_contra! hpos; linarith [mul_pos hH_pos hpos]) (norm_nonneg u)
      exact hu_ne (norm_eq_zero.mp hu_n0)
    have hinv_norm (z : ℂ) (hz : z ∈ Metric.closedBall (c k) 1) (y : α → ℂ) :
        ‖(D z)⁻¹ *ᵥ y‖ ≤ H⁻¹ * ‖y‖ := by
      have hmul : D z *ᵥ ((D z)⁻¹ *ᵥ y) = y := by
        rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit (hD_det_ne z hz)), one_mulVec]
      have hbd := hD_lb z hz ((D z)⁻¹ *ᵥ y)
      rw [hmul] at hbd
      exact (le_inv_mul_iff₀ hH_pos).mpr hbd
    have hinv_lip (z₁ z₂ : ℂ) (hz₁ : z₁ ∈ Metric.closedBall (c k) 1)
        (hz₂ : z₂ ∈ Metric.closedBall (c k) 1) (y : α → ℂ) :
        ‖(D z₁)⁻¹ *ᵥ y - (D z₂)⁻¹ *ᵥ y‖ ≤ H⁻¹ ^ 2 * ‖y‖ * ‖z₁ - z₂‖ := by
      have h1 : D z₁ *ᵥ ((D z₁)⁻¹ *ᵥ y) = y := by
        rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit (hD_det_ne z₁ hz₁)), one_mulVec]
      have h2 : D z₂ *ᵥ ((D z₂)⁻¹ *ᵥ y) = y := by
        rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit (hD_det_ne z₂ hz₂)), one_mulVec]
      have hsub : D z₁ *ᵥ ((D z₂)⁻¹ *ᵥ y) - D z₂ *ᵥ ((D z₂)⁻¹ *ᵥ y) =
          (z₁ - z₂) • ((D z₂)⁻¹ *ᵥ y) := by
        rw [← sub_mulVec]
        ext i; simp only [mulVec, dotProduct, Matrix.sub_apply, D, of_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
        simp
      have hdiff : D z₁ *ᵥ ((D z₁)⁻¹ *ᵥ y - (D z₂)⁻¹ *ᵥ y) = (z₂ - z₁) • ((D z₂)⁻¹ *ᵥ y) := by
        rw [mulVec_sub, h1, show y - D z₁ *ᵥ ((D z₂)⁻¹ *ᵥ y) =
          -(D z₁ *ᵥ ((D z₂)⁻¹ *ᵥ y) - D z₂ *ᵥ ((D z₂)⁻¹ *ᵥ y)) by rw [h2]; abel, hsub]
        ext i; simp; ring
      have hbd := hD_lb z₁ hz₁ ((D z₁)⁻¹ *ᵥ y - (D z₂)⁻¹ *ᵥ y)
      rw [hdiff, norm_smul, norm_sub_rev z₂ z₁] at hbd
      have hbd2 := hinv_norm z₂ hz₂ y
      calc ‖(D z₁)⁻¹ *ᵥ y - (D z₂)⁻¹ *ᵥ y‖ ≤ H⁻¹ * (‖z₁ - z₂‖ * ‖(D z₂)⁻¹ *ᵥ y‖) :=
            (le_inv_mul_iff₀ hH_pos).mpr hbd
        _ ≤ H⁻¹ * (‖z₁ - z₂‖ * (H⁻¹ * ‖y‖)) := by gcongr
        _ = H⁻¹ ^ 2 * ‖y‖ * ‖z₁ - z₂‖ := by ring
    let g (z : ℂ) : ℂ := c k + ∑ j : α, A k j.1 * ((D z)⁻¹ *ᵥ col) j
    have hg_sum_bd (v : α → ℂ) (C : ℝ) (hv : ∀ j, ‖v j‖ ≤ C) (hC : 0 ≤ C) :
        ‖∑ j : α, A k j.1 * v j‖ ≤ R * C := by
      calc ‖∑ j : α, A k j.1 * v j‖
          ≤ ∑ j : α, ‖A k j.1‖ * ‖v j‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_mul _ _).le)
        _ ≤ ∑ j : α, ‖A k j.1‖ * C :=
            sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
        _ = (∑ j : α, ‖A k j.1‖) * C := by rw [sum_mul]
        _ ≤ R * C := mul_le_mul_of_nonneg_right ((sum_subtype_norm_le (A k)).trans (hrow_le k)) hC
    have hg_bd (z : ℂ) (hz : z ∈ Metric.closedBall (c k) 1) : ‖g z - c k‖ ≤ R ^ 2 / H := by
      rw [show g z - c k = ∑ j : α, A k j.1 * ((D z)⁻¹ *ᵥ col) j by simp [g]]
      exact (hg_sum_bd _ (H⁻¹ * R) (fun j ↦ (norm_le_pi_norm _ j).trans
        ((hinv_norm z hz col).trans (mul_le_mul_of_nonneg_left hcol_norm
          (inv_nonneg.mpr hH_pos.le)))) (by positivity)).trans (le_of_eq (by ring))
    have hg_maps : Set.MapsTo g (Metric.closedBall (c k) 1) (Metric.closedBall (c k) 1) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hg_bd z hz).trans ((div_le_one hH_pos).mpr (by nlinarith))
    have hg_lip : ContractingWith (1 / 2 : NNReal)
        (hg_maps.restrict g (Metric.closedBall (c k) 1) (Metric.closedBall (c k) 1)) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      change ‖g z₁.1 - g z₂.1‖ ≤ ((1 / 2 : NNReal) : ℝ) * ‖z₁.1 - z₂.1‖
      have h1 : ‖g z₁.1 - g z₂.1‖ ≤ R * (H⁻¹ ^ 2 * R * ‖z₁.1 - z₂.1‖) := by
        rw [show g z₁.1 - g z₂.1 =
            ∑ j : α, A k j.1 * ((D z₁.1)⁻¹ *ᵥ col - (D z₂.1)⁻¹ *ᵥ col) j by
          simp only [g, add_sub_add_left_eq_sub, ← sum_sub_distrib, ← mul_sub, ← Pi.sub_apply]]
        exact hg_sum_bd _ (H⁻¹ ^ 2 * R * ‖z₁.1 - z₂.1‖) (fun j ↦ (norm_le_pi_norm _ j).trans
          ((hinv_lip z₁.1 z₂.1 z₁.2 z₂.2 col).trans (by gcongr))) (by positivity)
      calc ‖g z₁.1 - g z₂.1‖ ≤ (R ^ 2 / H ^ 2) * ‖z₁.1 - z₂.1‖ :=
            h1.trans (le_of_eq (by rw [div_eq_mul_inv, ← inv_pow]; ring))
        _ ≤ ((1 / 2 : NNReal) : ℝ) * ‖z₁.1 - z₂.1‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [div_le_iff₀ (sq_pos_of_pos hH_pos)]; norm_num; linarith
    obtain ⟨rk, hrk_mem, hrk_fix, _⟩ := ContractingWith.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete hg_maps hg_lip
      (Metric.mem_closedBall_self zero_le_one) (edist_ne_top _ _)
    have hnorm_rk : ‖rk - c k‖ ≤ 2 * R ^ 2 / S := hrk_fix ▸ (hg_bd rk hrk_mem).trans
      ((div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) hS_half).trans_eq (by ring))
    have hdet_rk : (M rk).det = 0 := by
      let e : Unit ⊕ α ≃ Fin N :=
        { toFun := Sum.elim (fun _ ↦ k) Subtype.val
          invFun := fun i ↦ if h : i = k then Sum.inl () else Sum.inr ⟨i, h⟩
          left_inv := fun u ↦ by cases u with | inl u => simp | inr j => simp [j.2]
          right_inv := fun i ↦ by by_cases h : i = k <;> simp [h] }
      let A₀ : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ rk - c k
      let B₀ : Matrix Unit α ℂ := Matrix.of fun _ j ↦ A k j.1
      let C₀ : Matrix α Unit ℂ := Matrix.of fun i _ ↦ col i
      have hsub : (M rk).submatrix e e = Matrix.fromBlocks A₀ B₀ C₀ (D rk) := by
        ext u v
        rcases u with _ | i <;> rcases v with _ | j
        · simp [M, e, A₀, hA k]
        · simp [M, e, B₀, j.2.symm]
        · simp [M, e, C₀, col, i.2]
        · simp [M, e, D, Subtype.val_inj]
      let _ : Invertible (D rk) :=
        Matrix.invertibleOfIsUnitDet (D rk) (Ne.isUnit (hD_det_ne rk hrk_mem))
      have hinvOf : ⅟(D rk) = (D rk)⁻¹ := by
        have h2 := mul_nonsing_inv _ (Ne.isUnit (hD_det_ne rk hrk_mem))
        rw [← one_mul (D rk)⁻¹, ← invOf_mul_self (D rk), Matrix.mul_assoc, h2, mul_one]
      rw [← det_submatrix_equiv_self e (M rk), hsub, Matrix.det_fromBlocks₂₂,
        Matrix.det_unique (A₀ - B₀ * ⅟(D rk) * C₀), Matrix.sub_apply, Matrix.mul_assoc]
      have hprod_eq : (B₀ * (⅟(D rk) * C₀)) default default =
          ∑ j : α, A k j.1 * ((D rk)⁻¹ *ᵥ col) j := by
        rw [Matrix.mul_apply]; refine sum_congr rfl fun j _ ↦ ?_
        simp [B₀, hinvOf, mulVec, dotProduct, Matrix.mul_apply, C₀]
      rw [hprod_eq]
      simp only [A₀, of_apply]
      rw [show (rk - c k) - ∑ j : α, A k j.1 * ((D rk)⁻¹ *ᵥ col) j = rk - g rk from by
        dsimp [g]; ring, hrk_fix, sub_self, mul_zero]
    exact ⟨rk, hnorm_rk, hdet_rk⟩
  choose r hr_bd hr_det using hloc
  have hr_le_one (k : Fin N) : ‖r k - c k‖ ≤ 1 := (hr_bd k).trans (by
    rw [div_le_one hS_pos]
    have h1 : R ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
    linarith)
  have hr_inj : Function.Injective r := by
    intro j k hjk
    by_contra hne
    have h1 := hsep j k hne
    have h2 : ‖c j - c k‖ ≤ ‖r j - c j‖ + ‖r k - c k‖ := by
      calc ‖c j - c k‖ = ‖(c j - r j) + (r k - c k)‖ := by rw [hjk]; ring_nf
        _ ≤ ‖c j - r j‖ + ‖r k - c k‖ := norm_add_le _ _
        _ = ‖r j - c j‖ + ‖r k - c k‖ := by rw [norm_sub_rev]
    have h3 : ‖r j - c j‖ + ‖r k - c k‖ ≤ 2 := by linarith [hr_le_one j, hr_le_one k]
    have hS6 : 6 ≤ S := by
      have : 0 ≤ (R + 1) ^ 2 := sq_nonneg _
      change 4 * (R + 1) ^ 2 + 2 ≤ S at hS_bound; linarith
    linarith
  obtain ⟨hm, hd, heval⟩ := cauchyDiag_poly_monic_natDegree A c
  refine ⟨r, hr_inj, hr_bd, fun z ↦ ?_⟩
  rw [← heval z]
  exact poly_eq_prod_of_injective_roots hm hd hr_inj (fun k ↦ by rw [heval]; exact hr_det k) z

private lemma cauchyDiag_linear_localized_roots {N : ℕ} [NeZero N] (v x0 b : Fin N → ℝ)
    (hv_inj : Function.Injective v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in cocompact ℝ, ∃ r : Fin N → ℂ,
      (∀ z : ℂ, (Matrix.of fun j k : Fin N ↦
        if j = k then z - (((v j * t + x0 j : ℝ) : ℂ) - Complex.I * (b j : ℂ))
        else -(2 * Complex.I) / ((v j - v k : ℝ) : ℂ)).det = ∏ m : Fin N, (z - r m)) ∧
      (∀ j : Fin N,
        ‖r j - (((v j * t + x0 j : ℝ) : ℂ) - Complex.I * (b j : ℂ))‖ ≤ C / |t|) := by
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j k : Fin N ↦
    if j = k then 0 else -(2 * Complex.I) / ((v j - v k : ℝ) : ℂ)
  let R : ℝ := ∑ j : Fin N, ∑ k : Fin N, ‖A j k‖
  have hA_diag (j : Fin N) : A j j = 0 := by simp [A]
  by_cases hN1 : N = 1
  · subst hN1
    refine ⟨0, le_rfl, Filter.Eventually.of_forall fun t ↦
      ⟨fun j ↦ ((v j * t + x0 j : ℝ) : ℂ) - Complex.I * (b j : ℂ), fun z ↦ ?_, fun j ↦ ?_⟩⟩
    · rw [Fin.prod_univ_one, Matrix.det_fin_one]; simp
    · simp
  · have hN2 : 2 ≤ N := by have := Nat.pos_of_ne_zero (NeZero.ne N); omega
    let pairs := (Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 ≠ p.2
    have hp_ne : pairs.Nonempty := ⟨(0, ⟨1, hN2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [Fin.ext_iff]⟩⟩
    let v_min : ℝ := pairs.inf' hp_ne fun p ↦ |v p.1 - v p.2|
    have hv_min_pos : 0 < v_min := (lt_inf'_iff _).mpr fun p hp ↦ abs_pos.mpr
      (sub_ne_zero.mpr (hv_inj.ne (Finset.mem_filter.mp hp).2))
    let x_max : ℝ := pairs.sup' hp_ne fun p ↦ |x0 p.1 - x0 p.2|
    let T₀ : ℝ := max 1 ((4 * (R + 1) ^ 2 + 2 + x_max) / v_min + (2 * x_max) / v_min)
    refine ⟨4 * R ^ 2 / v_min, by positivity, ?_⟩
    refine (tendsto_norm_cocompact_atTop.eventually_ge_atTop T₀).mono fun t ht ↦ ?_
    have ht_pos : 0 < |t| := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ht
    let c : Fin N → ℂ := fun j ↦ ((v j * t + x0 j : ℝ) : ℂ) - Complex.I * (b j : ℂ)
    have hsep_val (j k : Fin N) (hjk : j ≠ k) :
        max (4 * (R + 1) ^ 2 + 2) ((v_min / 2) * |t|) ≤ ‖c j - c k‖ := by
      have hmem : (j, k) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
      have hv_le : v_min ≤ |v j - v k| := inf'_le _ hmem
      have hx_le : |x0 j - x0 k| ≤ x_max := le_sup' (fun p : Fin N × Fin N ↦
        |x0 p.1 - x0 p.2|) hmem
      have hx0 : 0 ≤ x_max := le_trans (abs_nonneg _) hx_le
      have hre : |(c j - c k).re| ≤ ‖c j - c k‖ := abs_re_le_norm _
      have hre_eq : (c j - c k).re = (v j - v k) * t + (x0 j - x0 k) := by simp [c]; ring
      have htri : v_min * |t| - x_max ≤ |(c j - c k).re| := by
        rw [hre_eq]
        have hsub := abs_sub_abs_le_abs_sub ((v j - v k) * t) (-(x0 j - x0 k))
        rw [sub_neg_eq_add, abs_neg, abs_mul] at hsub
        calc v_min * |t| - x_max ≤ |v j - v k| * |t| - |x0 j - x0 k| := by gcongr
          _ ≤ |(v j - v k) * t + (x0 j - x0 k)| := hsub
      have hT1 : (4 * (R + 1) ^ 2 + 2 + x_max) / v_min ≤ |t| :=
        le_trans (le_add_of_nonneg_right (by positivity)) (le_trans (le_max_right _ _) ht)
      have hT2 : (2 * x_max) / v_min ≤ |t| :=
        le_trans (le_add_of_nonneg_left (by positivity)) (le_trans (le_max_right _ _) ht)
      refine max_le (hre.trans' (by linarith [(div_le_iff₀ hv_min_pos).mp hT1])) ?_
      have h2 : x_max ≤ (v_min / 2) * |t| := by
        have := (div_le_iff₀ hv_min_pos).mp hT2; linarith
      exact hre.trans' (by linarith)
    obtain ⟨r, _, hr_bd, hr_fac⟩ := cauchyDiag_root_localization A hA_diag c
      (max (4 * (R + 1) ^ 2 + 2) ((v_min / 2) * |t|)) (le_max_left _ _) hsep_val
    refine ⟨r, fun z ↦ ?_, fun j ↦ ?_⟩
    · rw [← hr_fac z]; congr 1; ext j k
      by_cases hjk : j = k <;> simp [A, c, hjk]
    · have hden_pos : 0 < (v_min / 2) * |t| := mul_pos (half_pos hv_min_pos) ht_pos
      calc ‖r j - c j‖ ≤ 2 * R ^ 2 / max (4 * (R + 1) ^ 2 + 2) ((v_min / 2) * |t|) := hr_bd j
        _ ≤ 2 * R ^ 2 / ((v_min / 2) * |t|) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos (le_max_right _ _)
        _ = (4 * R ^ 2 / v_min) / |t| := by ring

/-- Asymptotic root localization for the focusing denominator `solitonTauF` as `t → ±∞`. -/
theorem exists_solitonTauF_localized_roots {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in cocompact ℝ, ∃ r : Fin N → ℂ,
      (∀ m : Fin N, (r m).im < 0) ∧
      (∀ z : ℂ, solitonTauF S z (t : ℂ) = ∏ m : Fin N, (z - r m)) ∧
      ‖r 0 - ((S.x0 0 : ℂ) - Complex.I * (S.ρ : ℂ))‖ ≤ C / |t| ∧
      (∀ j : Fin N, j ≠ 0 → ‖r j - ((S.v j * t + S.x0 j : ℝ) : ℂ)‖ ≤ C / |t|) := by
  obtain ⟨C, hC0, hev⟩ := cauchyDiag_linear_localized_roots S.v S.x0
    (fun j ↦ if j = 0 then S.ρ else 0) hS.v_strictMono.injective
  refine ⟨C, hC0, hev.mono fun t ⟨r, hfac0, hbd⟩ ↦ ?_⟩
  have hfac (z : ℂ) : solitonTauF S z (t : ℂ) = ∏ m : Fin N, (z - r m) := by
    rw [← hfac0 z, solitonTauF_def]; congr 1; ext j k
    by_cases hjk : j = k
    · subst hjk; simp only [Matrix.of_apply, ↓reduceIte, solitonMatrixF_apply, solitonXi_apply]
      split_ifs <;> · push_cast; ring
    · simp [hjk]
  have him (m : Fin N) : (r m).im < 0 := by
    by_contra! hm
    exact solitonTauF_ne_zero_of_im_nonneg hS hm t (by
      rw [hfac (r m)]; exact prod_eq_zero (mem_univ m) (sub_self _))
  refine ⟨r, him, hfac, ?_, fun j hj ↦ ?_⟩
  · simpa [hS.v_zero] using hbd 0
  · simpa [hj] using hbd j

/-- Asymptotic root localization for the defocusing denominator `defocSolitonTauF` as `t → ±∞`. -/
theorem exists_defocSolitonTauF_localized_roots {N : ℕ} [NeZero N] {D : DefocSolitonParams N}
    (hD : IsAdmissibleDefocSolitonParams D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in cocompact ℝ, ∃ w : Fin N → ℂ,
      (∀ m : Fin N, (w m).im < 0) ∧
      (∀ z : ℂ, defocSolitonTauF D z (t : ℂ) = ∏ m : Fin N, (z - w m)) ∧
      (∀ j : Fin N, ‖w j - (((D.v j * t + D.x0 j : ℝ) : ℂ) - Complex.I / (D.a j : ℂ))‖ ≤
        C / |t|) := by
  obtain ⟨C, hC0, hev⟩ := cauchyDiag_linear_localized_roots D.v D.x0
    (fun j ↦ (D.a j)⁻¹) hD.v_injective
  refine ⟨C, hC0, hev.mono fun t ⟨w, hfac0, hbd⟩ ↦ ?_⟩
  have hfac (z : ℂ) : defocSolitonTauF D z (t : ℂ) = ∏ m : Fin N, (z - w m) := by
    rw [← hfac0 z, defocSolitonTauF_def]; congr 1; ext j k
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  have him (m : Fin N) : (w m).im < 0 := by
    by_contra! hm
    exact defocSolitonTauF_ne_zero_of_im_nonneg hD hm t (by
      rw [hfac (w m)]; exact prod_eq_zero (mem_univ m) (sub_self _))
  refine ⟨w, him, hfac, fun j ↦ ?_⟩
  simpa [div_eq_mul_inv, mul_comm] using hbd j

private lemma neg_I_mul_star_inv_sub_inv (x : ℝ) {r : ℂ} (hr : r.im < 0) :
    -Complex.I * (star (((x : ℂ) - r)⁻¹) - ((x : ℂ) - r)⁻¹) =
      (((2 * (-r.im) / ((x - r.re) ^ 2 + r.im ^ 2) : ℝ)) : ℂ) := by
  let z : ℂ := (x : ℂ) - r
  have hz_ne : z ≠ 0 := fun h ↦ by have := congrArg im h; simp [z] at this; linarith
  have hns : (Complex.normSq z : ℂ) = (((x - r.re) ^ 2 + r.im ^ 2 : ℝ) : ℂ) := by
    simp [z, Complex.normSq_apply, ← sq]
  have hmul : star z * z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have hdiff : star z⁻¹ - z⁻¹ = (z - star z) / (Complex.normSq z : ℂ) := by
    rw [star_inv₀, ← hmul]; field_simp [hz_ne, star_ne_zero.mpr hz_ne]
  have hsub : z - star z = 2 * Complex.I * (-r.im : ℂ) := by
    rw [Complex.star_def, Complex.sub_conj]; simp [z]; ring
  rw [hdiff, hsub, hns]
  push_cast
  rw [show -Complex.I * (2 * Complex.I * -(r.im : ℂ) / (((x : ℂ) - r.re) ^ 2 + (r.im : ℂ) ^ 2)) =
      (-Complex.I * Complex.I) *
        (2 * -(r.im : ℂ) / (((x : ℂ) - r.re) ^ 2 + (r.im : ℂ) ^ 2)) by ring,
    neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- Lorentzian decomposition of `|u|^2` for the focusing rational `N`-soliton solution. -/
theorem nSolitonSol_normSq_eq_lorentzian {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {t : ℝ} {r : Fin N → ℂ}
    (hr : ∀ m : Fin N, (r m).im < 0)
    (hfac : ∀ z : ℂ, solitonTauF S z (t : ℂ) = ∏ m : Fin N, (z - r m)) (x : ℝ) :
    Complex.normSq (nSolitonSol S (x : ℂ) (t : ℂ)) =
      ∑ m : Fin N, 2 * (-(r m).im) / ((x - (r m).re) ^ 2 + (r m).im ^ 2) := by
  have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x :=
    (hasDerivAt_solitonTauF_x hS x t).differentiableAt
  have hlog : deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x /
      solitonTauF S (x : ℂ) (t : ℂ) = ∑ m : Fin N, ((x : ℂ) - r m)⁻¹ := by
    have h1 := (deriv_solitonTauF_logDeriv_eq r hr hfac).1 (x : ℂ) (by simp)
    have hhd : HasDerivAt (fun w : ℂ ↦ solitonTauF S w (t : ℂ))
        (deriv (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) (x : ℂ)) (x : ℂ) := by
      have : DifferentiableAt ℂ (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) (x : ℂ) := by
        rw [show (fun w : ℂ ↦ solitonTauF S w (t : ℂ)) = fun w ↦ ∏ m : Fin N, (w - r m) from
          funext hfac]
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty => simp [differentiableAt_const]
        | @insert a s ha ih =>
          rw [show (fun w : ℂ ↦ ∏ m ∈ insert a s, (w - r m)) =
              fun w ↦ (w - r a) * ∏ m ∈ s, (w - r m) from funext fun w ↦ prod_insert ha]
          exact (differentiableAt_id.sub_const _).mul ih
      exact this.hasDerivAt
    rw [hhd.comp_ofReal.deriv]
    exact h1
  have hlog_star : deriv (fun y : ℝ ↦ star (solitonTauF S (y : ℂ) (t : ℂ))) x /
      star (solitonTauF S (x : ℂ) (t : ℂ)) = ∑ m : Fin N, star (((x : ℂ) - r m)⁻¹) := by
    rw [hdiff.hasDerivAt.star.deriv, ← star_div₀, hlog, star_sum]
  have hC := nSolitonSol_normSq_eq hS x t
  rw [hlog_star, hlog, ← sum_sub_distrib, mul_sum] at hC
  have hC' : (Complex.normSq (nSolitonSol S (x : ℂ) (t : ℂ)) : ℂ) =
      (((∑ m : Fin N, 2 * (-(r m).im) / ((x - (r m).re) ^ 2 + (r m).im ^ 2) : ℝ)) : ℂ) := by
    rw [hC, ofReal_sum]
    exact sum_congr rfl fun m _ ↦ neg_I_mul_star_inv_sub_inv x (hr m)
  exact ofReal_inj.mp hC'

/-- Lorentzian decomposition of `|u|^2` for the defocusing rational `N`-soliton solution. -/
theorem defocNSolitonSol_normSq_eq_lorentzian {N : ℕ} {D : DefocSolitonParams N}
    (hD : IsAdmissibleDefocSolitonParams D) {t : ℝ} {w : Fin N → ℂ}
    (hw : ∀ m : Fin N, (w m).im < 0)
    (hfac : ∀ z : ℂ, defocSolitonTauF D z (t : ℂ) = ∏ m : Fin N, (z - w m)) (x : ℝ) :
    Complex.normSq (defocNSolitonSol D (x : ℂ) (t : ℂ)) =
      1 - ∑ m : Fin N, 2 * (-(w m).im) / ((x - (w m).re) ^ 2 + (w m).im ^ 2) := by
  have hne (z : ℂ) (hz : 0 ≤ z.im) (m : Fin N) : z - w m ≠ 0 := fun h ↦ by
    have := congrArg im h; simp only [sub_im, zero_im] at this; linarith [hw m]
  have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ defocSolitonTauF D (y : ℂ) (t : ℂ)) x :=
    (hasDerivAt_defocSolitonTauF_x hD x t).differentiableAt
  have hlog : deriv (fun y : ℝ ↦ defocSolitonTauF D (y : ℂ) (t : ℂ)) x /
      defocSolitonTauF D (x : ℂ) (t : ℂ) = ∑ m : Fin N, ((x : ℂ) - w m)⁻¹ := by
    have hprod_d : HasDerivAt (fun z : ℂ ↦ ∏ m : Fin N, (z - w m))
        (∑ m : Fin N, ∏ l ∈ Finset.univ.erase m, ((x : ℂ) - w l)) (x : ℂ) := by
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simpa using hasDerivAt_const (x : ℂ) (1 : ℂ)
      | @insert a s ha ih =>
        rw [show (fun z : ℂ ↦ ∏ m ∈ insert a s, (z - w m)) =
            fun z : ℂ ↦ (z - w a) * ∏ m ∈ s, (z - w m) from funext fun z ↦ prod_insert ha]
        convert ((hasDerivAt_id' (x : ℂ)).sub_const (w a)).fun_mul ih using 1
        rw [sum_insert ha, erase_insert ha, one_mul, mul_sum]; congr 1
        exact sum_congr rfl fun m hm ↦ by rw [erase_insert_of_ne (by rintro rfl; exact ha hm),
          prod_insert (fun h ↦ ha (mem_of_mem_erase h))]
    rw [show (fun z : ℂ ↦ ∏ m : Fin N, (z - w m)) = fun z ↦ defocSolitonTauF D z (t : ℂ) from
      (funext hfac).symm] at hprod_d
    rw [hprod_d.comp_ofReal.deriv, hfac (x : ℂ),
      div_eq_iff (prod_ne_zero_iff.mpr fun m _ ↦ hne (x : ℂ) (by simp) m), sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← mul_prod_erase Finset.univ (fun l ↦ (x : ℂ) - w l) (mem_univ m)]
    field_simp [hne (x : ℂ) (by simp) m]
  have hlog_star : deriv (fun y : ℝ ↦ star (defocSolitonTauF D (y : ℂ) (t : ℂ))) x /
      star (defocSolitonTauF D (x : ℂ) (t : ℂ)) = ∑ m : Fin N, star (((x : ℂ) - w m)⁻¹) := by
    rw [hdiff.hasDerivAt.star.deriv, ← star_div₀, hlog, star_sum]
  have hC := defocNSolitonSol_normSq_eq hD x t
  rw [hlog_star, hlog, ← sum_sub_distrib] at hC
  have hC' : (Complex.normSq (defocNSolitonSol D (x : ℂ) (t : ℂ)) : ℂ) =
      (((1 - ∑ m : Fin N, 2 * (-(w m).im) / ((x - (w m).re) ^ 2 + (w m).im ^ 2) : ℝ)) : ℂ) := by
    rw [hC, ofReal_sub, ofReal_one, ofReal_sum, sub_eq_add_neg, ← sum_neg_distrib, mul_sum]
    congr 1; exact sum_congr rfl fun m _ ↦ by
      have h1 := neg_I_mul_star_inv_sub_inv x (hw m)
      linear_combination -h1
  exact ofReal_inj.mp hC'

/-! ### Lorentzian approximate-identity lemmas and Section 4.3.2 / Remark 4.4 asymptotics -/

private lemma abs_lorentzian_sub_le (x α₁ α₀ : ℝ) {β₁ β₀ : ℝ} (hβ₁ : 0 < β₁) (hβ₀ : 0 < β₀) :
    |2 * β₁ / ((x - α₁) ^ 2 + β₁ ^ 2) - 2 * β₀ / ((x - α₀) ^ 2 + β₀ ^ 2)| ≤
      (2 / β₀ ^ 2) * |α₁ - α₀| + (2 / (β₁ * β₀) + 2 / β₀ ^ 2) * |β₁ - β₀| := by
  let s := x - α₁; let y := x - α₀
  have hs1 : 0 < s ^ 2 + β₁ ^ 2 := by positivity
  have hs0 : 0 < s ^ 2 + β₀ ^ 2 := by positivity
  have hy0 : 0 < y ^ 2 + β₀ ^ 2 := by positivity
  have hT1 : |2 * β₁ / (s ^ 2 + β₁ ^ 2) - 2 * β₀ / (s ^ 2 + β₀ ^ 2)| ≤
      (2 / (β₁ * β₀) + 2 / β₀ ^ 2) * |β₁ - β₀| := by
    have heq : 2 * β₁ / (s ^ 2 + β₁ ^ 2) - 2 * β₀ / (s ^ 2 + β₀ ^ 2) =
        2 * (β₁ - β₀) * (s ^ 2 - β₁ * β₀) / ((s ^ 2 + β₁ ^ 2) * (s ^ 2 + β₀ ^ 2)) := by
      field_simp [hs1.ne', hs0.ne']; ring
    rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (mul_pos hs1 hs0)]
    have hnum : |s ^ 2 - β₁ * β₀| ≤ s ^ 2 + β₁ * β₀ := by
      have := abs_sub (s ^ 2) (β₁ * β₀)
      simpa [abs_of_nonneg (sq_nonneg s), abs_of_pos (mul_pos hβ₁ hβ₀)] using this
    have h1 : s ^ 2 / ((s ^ 2 + β₁ ^ 2) * (s ^ 2 + β₀ ^ 2)) ≤ 1 / β₀ ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hs1 hs0) (sq_pos_of_pos hβ₀)]
      nlinarith [sq_nonneg s, sq_nonneg β₁, sq_nonneg β₀]
    have h2 : β₁ * β₀ / ((s ^ 2 + β₁ ^ 2) * (s ^ 2 + β₀ ^ 2)) ≤ 1 / (β₁ * β₀) := by
      rw [div_le_div_iff₀ (mul_pos hs1 hs0) (mul_pos hβ₁ hβ₀)]
      nlinarith [sq_nonneg s, sq_nonneg β₁, sq_nonneg β₀]
    calc 2 * |β₁ - β₀| * |s ^ 2 - β₁ * β₀| / ((s ^ 2 + β₁ ^ 2) * (s ^ 2 + β₀ ^ 2))
        ≤ 2 * |β₁ - β₀| * (s ^ 2 + β₁ * β₀) / ((s ^ 2 + β₁ ^ 2) * (s ^ 2 + β₀ ^ 2)) := by
          gcongr
      _ = 2 * |β₁ - β₀| * (s ^ 2 / ((s ^ 2 + β₁ ^ 2) * (s ^ 2 + β₀ ^ 2)) +
            β₁ * β₀ / ((s ^ 2 + β₁ ^ 2) * (s ^ 2 + β₀ ^ 2))) := by ring
      _ ≤ 2 * |β₁ - β₀| * (1 / β₀ ^ 2 + 1 / (β₁ * β₀)) := by gcongr
      _ = (2 / (β₁ * β₀) + 2 / β₀ ^ 2) * |β₁ - β₀| := by ring
  have hT2 : |2 * β₀ / (s ^ 2 + β₀ ^ 2) - 2 * β₀ / (y ^ 2 + β₀ ^ 2)| ≤
      (2 / β₀ ^ 2) * |α₁ - α₀| := by
    have heq : 2 * β₀ / (s ^ 2 + β₀ ^ 2) - 2 * β₀ / (y ^ 2 + β₀ ^ 2) =
        2 * β₀ * (α₁ - α₀) * (s + y) / ((s ^ 2 + β₀ ^ 2) * (y ^ 2 + β₀ ^ 2)) := by
      dsimp [s, y]; field_simp [hs0.ne', hy0.ne']; ring
    rw [heq, abs_div, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hβ₀, abs_of_pos (mul_pos hs0 hy0)]
    have hs_am : 2 * β₀ * |s| ≤ s ^ 2 + β₀ ^ 2 := by
      have : 0 ≤ (|s| - β₀) ^ 2 := sq_nonneg _; rw [← sq_abs s]; linarith
    have hy_am : 2 * β₀ * |y| ≤ y ^ 2 + β₀ ^ 2 := by
      have : 0 ≤ (|y| - β₀) ^ 2 := sq_nonneg _; rw [← sq_abs y]; linarith
    have h1 : 2 * β₀ * |s| / ((s ^ 2 + β₀ ^ 2) * (y ^ 2 + β₀ ^ 2)) ≤ 1 / β₀ ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hs0 hy0) (sq_pos_of_pos hβ₀)]
      nlinarith [sq_nonneg y, sq_nonneg β₀]
    have h2 : 2 * β₀ * |y| / ((s ^ 2 + β₀ ^ 2) * (y ^ 2 + β₀ ^ 2)) ≤ 1 / β₀ ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hs0 hy0) (sq_pos_of_pos hβ₀)]
      nlinarith [sq_nonneg s, sq_nonneg β₀]
    calc 2 * β₀ * |α₁ - α₀| * |s + y| / ((s ^ 2 + β₀ ^ 2) * (y ^ 2 + β₀ ^ 2))
        ≤ 2 * β₀ * |α₁ - α₀| * (|s| + |y|) / ((s ^ 2 + β₀ ^ 2) * (y ^ 2 + β₀ ^ 2)) := by
          gcongr; exact abs_add_le s y
      _ = |α₁ - α₀| * (2 * β₀ * |s| / ((s ^ 2 + β₀ ^ 2) * (y ^ 2 + β₀ ^ 2)) +
            2 * β₀ * |y| / ((s ^ 2 + β₀ ^ 2) * (y ^ 2 + β₀ ^ 2))) := by ring
      _ ≤ |α₁ - α₀| * (1 / β₀ ^ 2 + 1 / β₀ ^ 2) := by gcongr
      _ = (2 / β₀ ^ 2) * |α₁ - α₀| := by ring
  calc |2 * β₁ / (s ^ 2 + β₁ ^ 2) - 2 * β₀ / (y ^ 2 + β₀ ^ 2)|
      = |(2 * β₁ / (s ^ 2 + β₁ ^ 2) - 2 * β₀ / (s ^ 2 + β₀ ^ 2)) +
          (2 * β₀ / (s ^ 2 + β₀ ^ 2) - 2 * β₀ / (y ^ 2 + β₀ ^ 2))| := by ring_nf
    _ ≤ |2 * β₁ / (s ^ 2 + β₁ ^ 2) - 2 * β₀ / (s ^ 2 + β₀ ^ 2)| +
          |2 * β₀ / (s ^ 2 + β₀ ^ 2) - 2 * β₀ / (y ^ 2 + β₀ ^ 2)| := abs_add_le _ _
    _ ≤ (2 / β₀ ^ 2) * |α₁ - α₀| + (2 / (β₁ * β₀) + 2 / β₀ ^ 2) * |β₁ - β₀| := by linarith

private lemma integrable_lorentzian (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ 2 * β / ((x - α) ^ 2 + β ^ 2)) volume := by
  refine (((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hβ.ne')).comp_sub_right
    α).const_mul (2 * β⁻¹)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  field_simp [hβ.ne']; ring

private lemma integral_lorentzian (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∫ x : ℝ, 2 * β / ((x - α) ^ 2 + β ^ 2) = 2 * Real.pi := by
  have hint := integrable_lorentzian α hβ
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ 2 * Real.arctan ((y - α) / β))
      (2 * β / ((x - α) ^ 2 + β ^ 2)) x := by
    have h1 := ((Real.hasDerivAt_arctan ((x - α) / β)).comp x
      (((hasDerivAt_id' x).sub_const α).div_const β)).const_mul 2
    refine h1.congr_deriv ?_; field_simp [hβ.ne']; ring
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), 2 * β / ((x - α) ^ 2 + β ^ 2))
      atTop (𝓝 (2 * Real.pi)) := by
    have heq (n : ℕ) : ∫ x in (-(n : ℝ))..(n : ℝ), 2 * β / ((x - α) ^ 2 + β ^ 2) =
        2 * Real.arctan (((n : ℝ) - α) / β) - 2 * Real.arctan ((-(n : ℝ) - α) / β) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) hint.intervalIntegrable
    simp_rw [heq]
    have htop : Tendsto (fun n : ℕ ↦ ((n : ℝ) - α) / β) atTop atTop :=
      ((tendsto_atTop_add_const_right atTop (-α) tendsto_natCast_atTop_atTop).congr
        fun _ ↦ (sub_eq_add_neg _ _).symm).atTop_div_const hβ
    have hbot : Tendsto (fun n : ℕ ↦ (-(n : ℝ) - α) / β) atTop atBot :=
      ((tendsto_atBot_add_const_right atTop (-α)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).congr
        fun _ ↦ (sub_eq_add_neg _ _).symm).atBot_div_const hβ
    have ht1 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htop).const_mul 2
    have ht2 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hbot).const_mul 2
    have h := ht1.sub ht2
    rw [show 2 * (Real.pi / 2) - 2 * -(Real.pi / 2) = 2 * Real.pi by ring] at h; exact h
  have hlim2 := MeasureTheory.intervalIntegral_tendsto_integral hint
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique hlim2 hlim

private lemma ccMap_exists_bound (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |φ x| ≤ M := by
  have hkc : IsCompact (tsupport (φ : ℝ → ℝ)) := φ.hasCompactSupport.isCompact
  rcases (hkc.image (map_continuous φ).abs).bddAbove with ⟨M, hM⟩
  refine ⟨max 0 M, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
  · exact le_trans (hM ⟨x, hx, rfl⟩) (le_max_right _ _)
  · have hx0 : φ x = 0 := by
      by_contra hne; exact hx (subset_tsupport _ (Function.mem_support.mpr hne))
    simp [hx0]

private lemma ccMap_exists_support_radius (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, R < |x| → φ x = 0 := by
  rcases isBounded_iff_forall_norm_le.mp φ.hasCompactSupport.isCompact.isBounded with ⟨R, hR⟩
  refine ⟨max 0 R, le_max_left _ _, fun x hx ↦ ?_⟩
  by_contra hne
  have hmem : x ∈ tsupport (φ : ℝ → ℝ) := subset_tsupport _ (Function.mem_support.mpr hne)
  have hle : |x| ≤ R := by simpa [Real.norm_eq_abs] using hR x hmem
  linarith [le_max_right 0 R]

private lemma integrable_lorentzian_mul_ccMap (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    Integrable (fun x : ℝ ↦ (2 * β / ((x - α) ^ 2 + β ^ 2)) * φ x) volume := by
  rcases ccMap_exists_bound φ with ⟨M, _, hM⟩
  refine ((integrable_lorentzian α hβ).const_mul M).mono' ?_
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((Continuous.div continuous_const (((continuous_id.sub continuous_const).pow 2).add
      continuous_const) fun y ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos hβ)).ne').mul (map_continuous φ)).aestronglyMeasurable
  · have hpos : 0 < 2 * β / ((x - α) ^ 2 + β ^ 2) :=
      div_pos (mul_pos zero_lt_two hβ) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hβ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM x) hpos.le

private lemma tendsto_integral_lorentzian_steady {ι : Type*} {l : Filter ι}
    {α β : ι → ℝ} {α₀ β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hα : Tendsto α l (𝓝 α₀)) (hβ : Tendsto β l (𝓝 β₀))
    (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t ↦ ∫ x : ℝ, (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * φ x) l
      (𝓝 (∫ x : ℝ, (2 * β₀ / ((x - α₀) ^ 2 + β₀ ^ 2)) * φ x)) := by
  have hint_φ : Integrable (fun x : ℝ ↦ |φ x|) volume :=
    ((map_continuous φ).integrable_of_hasCompactSupport φ.hasCompactSupport).norm
  have hβ_ev : ∀ᶠ t in l, β₀ / 2 < β t := hβ.eventually (Ioi_mem_nhds (half_lt_self hβ₀))
  have ht1 : Tendsto (fun t ↦ |α t - α₀|) l (𝓝 0) := by
    have h := continuous_abs.continuousAt.tendsto.comp (hα.sub (tendsto_const_nhds (x := α₀)))
    rw [sub_self, abs_zero] at h; exact h
  have ht2 : Tendsto (fun t ↦ |β t - β₀|) l (𝓝 0) := by
    have h := continuous_abs.continuousAt.tendsto.comp (hβ.sub (tendsto_const_nhds (x := β₀)))
    rw [sub_self, abs_zero] at h; exact h
  have hbound : Tendsto (fun t ↦ ((2 / β₀ ^ 2) * |α t - α₀| +
      (2 / ((β₀ / 2) * β₀) + 2 / β₀ ^ 2) * |β t - β₀|) * ∫ x : ℝ, |φ x|) l (𝓝 0) := by
    have h := ((ht1.const_mul (2 / β₀ ^ 2)).add
      (ht2.const_mul (2 / ((β₀ / 2) * β₀) + 2 / β₀ ^ 2))).mul_const (∫ x : ℝ, |φ x|)
    rw [mul_zero, mul_zero, add_zero, zero_mul] at h; exact h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound)
  filter_upwards [hβ_ev] with t ht
  have hβt : 0 < β t := lt_trans (half_pos hβ₀) ht
  rw [← integral_sub (integrable_lorentzian_mul_ccMap (α t) hβt φ)
    (integrable_lorentzian_mul_ccMap α₀ hβ₀ φ)]
  let C : ℝ := (2 / β₀ ^ 2) * |α t - α₀| + (2 / ((β₀ / 2) * β₀) + 2 / β₀ ^ 2) * |β t - β₀|
  calc ‖∫ x : ℝ, ((2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * φ x -
          (2 * β₀ / ((x - α₀) ^ 2 + β₀ ^ 2)) * φ x)‖
      ≤ ∫ x : ℝ, ‖(2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * φ x -
          (2 * β₀ / ((x - α₀) ^ 2 + β₀ ^ 2)) * φ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, C * |φ x| := integral_mono ((integrable_lorentzian_mul_ccMap (α t) hβt φ).sub
        (integrable_lorentzian_mul_ccMap α₀ hβ₀ φ)).norm (hint_φ.const_mul C) fun x ↦ by
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (abs_lorentzian_sub_le x (α t) α₀ hβt hβ₀).trans ?_
        have : 2 / (β t * β₀) ≤ 2 / ((β₀ / 2) * β₀) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
        dsimp [C]; gcongr
    _ = C * ∫ x : ℝ, |φ x| := integral_const_mul C _

private lemma tendsto_integral_lorentzian_escaping {ι : Type*} {l : Filter ι}
    {α β : ι → ℝ} (hα : Tendsto (fun t ↦ |α t|) l atTop)
    (hβ_pos : ∀ᶠ t in l, 0 < β t) (hβ_bdd : ∃ B : ℝ, ∀ᶠ t in l, β t ≤ B)
    (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t ↦ ∫ x : ℝ, (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * φ x) l (𝓝 0) := by
  rcases ccMap_exists_support_radius φ with ⟨R, _, hR⟩
  rcases hβ_bdd with ⟨B, hB⟩
  have hint_φ : Integrable (fun x : ℝ ↦ |φ x|) volume :=
    ((map_continuous φ).integrable_of_hasCompactSupport φ.hasCompactSupport).norm
  have hev_α : ∀ᶠ t in l, R + 1 ≤ |α t| := hα.eventually_ge_atTop (R + 1)
  have hbound : Tendsto (fun t ↦ (2 * B / (|α t| - R) ^ 2) * ∫ x : ℝ, |φ x|) l (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ |α t| - R) l atTop :=
      (tendsto_atTop_add_const_right l (-R) hα).congr fun _ ↦ (sub_eq_add_neg _ _).symm
    have h2 : Tendsto (fun t ↦ (|α t| - R) ^ 2) l atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
    simpa using (tendsto_const_nhds.div_atTop h2).mul_const (∫ x : ℝ, |φ x|)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound)
  filter_upwards [hβ_pos, hB, hev_α] with t hβt hBt hαt
  calc ‖∫ x : ℝ, (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * φ x‖
      ≤ ∫ x : ℝ, ‖(2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * φ x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (2 * B / (|α t| - R) ^ 2) * |φ x| := by
        refine integral_mono (integrable_lorentzian_mul_ccMap (α t) hβt φ).norm
          (hint_φ.const_mul _) fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity :
          0 < 2 * β t / ((x - α t) ^ 2 + β t ^ 2))]
        by_cases hx : R < |x|
        · simp [hR x hx]
        · have hxR : |x| ≤ R := not_lt.mp hx
          have hgap : |α t| - R ≤ |x - α t| := by
            have := abs_sub_abs_le_abs_sub (α t) x; rw [abs_sub_comm] at this; linarith
          have hgap_pos : 0 < |α t| - R := by linarith
          have hden : (|α t| - R) ^ 2 ≤ (x - α t) ^ 2 + β t ^ 2 := by
            have : (|α t| - R) ^ 2 ≤ |x - α t| ^ 2 := by nlinarith
            rw [sq_abs] at this; linarith [sq_nonneg (β t)]
          exact mul_le_mul_of_nonneg_right
            (div_le_div₀ (by linarith [hβt.le]) (by linarith) (sq_pos_of_pos hgap_pos) hden)
            (abs_nonneg _)
    _ = (2 * B / (|α t| - R) ^ 2) * ∫ x : ℝ, |φ x| := integral_const_mul _ _

private lemma tendsto_integral_lorentzian_pinching_at {ι : Type*} {l : Filter ι}
    {α β : ι → ℝ} {α₀ : ℝ} (hα : Tendsto α l (𝓝 α₀)) (hβ : Tendsto β l (𝓝 0))
    (hβ_pos : ∀ᶠ t in l, 0 < β t) (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t ↦ ∫ x : ℝ, (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * φ x) l
      (𝓝 (2 * Real.pi * φ α₀)) := by
  rcases ccMap_exists_bound φ with ⟨M, _, hM⟩
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hφ_cont⟩ := Metric.continuousAt_iff.mp
    ((map_continuous φ).continuousAt (x := α₀)) (ε / (4 * Real.pi)) (by positivity)
  let δ₀ : ℝ := δ / 2
  have hδ₀ : 0 < δ₀ := half_pos hδ
  let Cδ : ℝ := 4 * M * (1 + δ₀⁻¹ ^ 2) * Real.pi
  have hev_α : ∀ᶠ t in l, |α t - α₀| ≤ δ₀ :=
    (hα.eventually (Metric.closedBall_mem_nhds α₀ hδ₀)).mono fun _ h ↦ by
      simpa [Real.dist_eq] using h
  have hev_β : ∀ᶠ t in l, Cδ * β t < ε / 2 := by
    have : Tendsto (fun t ↦ Cδ * β t) l (𝓝 0) := by simpa using hβ.const_mul Cδ
    exact this.eventually (Iio_mem_nhds (half_pos hε))
  filter_upwards [hβ_pos, hev_α, hev_β] with t hβt hαt hβ_small
  have hint_sub : Integrable (fun x : ℝ ↦ (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) *
      (φ x - φ α₀)) volume :=
    ((integrable_lorentzian_mul_ccMap (α t) hβt φ).sub
      ((integrable_lorentzian (α t) hβt).mul_const (φ α₀))).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hsub_eq : (∫ x : ℝ, (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * φ x) - 2 * Real.pi * φ α₀ =
      ∫ x : ℝ, (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * (φ x - φ α₀) := by
    rw [show (fun x : ℝ ↦ (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * (φ x - φ α₀)) =
        fun x ↦ (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * φ x -
          (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * φ α₀ from funext fun x ↦ by ring,
      integral_sub (integrable_lorentzian_mul_ccMap (α t) hβt φ)
        ((integrable_lorentzian (α t) hβt).mul_const (φ α₀)),
      integral_mul_const, integral_lorentzian (α t) hβt]
  have hint_shift : Integrable (fun x : ℝ ↦ (1 + (x - α t) ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.comp_sub_right (α t)
  have hint_rhs : Integrable (fun x : ℝ ↦ (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) *
      (ε / (4 * Real.pi)) + (4 * M * (1 + δ₀⁻¹ ^ 2) * β t) * (1 + (x - α t) ^ 2)⁻¹) volume :=
    ((integrable_lorentzian (α t) hβt).mul_const _).add (hint_shift.const_mul _)
  have hmono : ∫ x : ℝ, ‖(2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * (φ x - φ α₀)‖ ≤
      ε / 2 + Cδ * β t := by
    calc ∫ x : ℝ, ‖(2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * (φ x - φ α₀)‖
        ≤ ∫ x : ℝ, ((2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * (ε / (4 * Real.pi)) +
            (4 * M * (1 + δ₀⁻¹ ^ 2) * β t) * (1 + (x - α t) ^ 2)⁻¹) := by
          refine integral_mono hint_sub.norm hint_rhs fun x ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity :
            0 < 2 * β t / ((x - α t) ^ 2 + β t ^ 2))]
          by_cases hx : |x - α₀| < δ
          · have hφ_loc : |φ x - φ α₀| < ε / (4 * Real.pi) := by
              simpa [Real.dist_eq] using hφ_cont (by simpa [Real.dist_eq] using hx)
            have h1 : (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * |φ x - φ α₀| ≤
                (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * (ε / (4 * Real.pi)) :=
              mul_le_mul_of_nonneg_left hφ_loc.le (by positivity)
            have h2 : 0 ≤ (4 * M * (1 + δ₀⁻¹ ^ 2) * β t) * (1 + (x - α t) ^ 2)⁻¹ := by positivity
            linarith
          · have hxδ : δ ≤ |x - α₀| := not_lt.mp hx
            have hgap : δ₀ ≤ |x - α t| := by
              have := abs_sub_abs_le_abs_sub (x - α₀) (α t - α₀)
              rw [show (x - α₀) - (α t - α₀) = x - α t by ring] at this
              dsimp [δ₀] at hαt ⊢; linarith
            have hsq : δ₀ ^ 2 ≤ (x - α t) ^ 2 := by
              have : δ₀ ^ 2 ≤ |x - α t| ^ 2 := by nlinarith
              simpa [sq_abs] using this
            have hinv : ((x - α t) ^ 2 + β t ^ 2)⁻¹ ≤
                (1 + δ₀⁻¹ ^ 2) * (1 + (x - α t) ^ 2)⁻¹ := by
              have hx_pos : 0 < (x - α t) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hδ₀) hsq
              have h1 : ((x - α t) ^ 2 + β t ^ 2)⁻¹ ≤ ((x - α t) ^ 2)⁻¹ :=
                inv_anti₀ hx_pos (by linarith [sq_nonneg (β t)])
              have h2 : ((x - α t) ^ 2)⁻¹ ≤ (1 + δ₀⁻¹ ^ 2) * (1 + (x - α t) ^ 2)⁻¹ := by
                have h3 : 1 ≤ δ₀⁻¹ ^ 2 * (x - α t) ^ 2 := by
                  rw [inv_pow, inv_mul_eq_div, one_le_div (sq_pos_of_pos hδ₀)]; exact hsq
                rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hx_pos (by positivity)]
                linarith
              exact h1.trans h2
            have hdiff_bd : |φ x - φ α₀| ≤ 2 * M :=
              (abs_sub _ _).trans (by linarith [hM x, hM α₀])
            have hlor : (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * |φ x - φ α₀| ≤
                (4 * M * (1 + δ₀⁻¹ ^ 2) * β t) * (1 + (x - α t) ^ 2)⁻¹ := by
              calc (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * |φ x - φ α₀|
                  ≤ (2 * β t * ((x - α t) ^ 2 + β t ^ 2)⁻¹) * (2 * M) := by
                    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hdiff_bd (by positivity)
                _ ≤ (2 * β t * ((1 + δ₀⁻¹ ^ 2) * (1 + (x - α t) ^ 2)⁻¹)) * (2 * M) := by gcongr
                _ = (4 * M * (1 + δ₀⁻¹ ^ 2) * β t) * (1 + (x - α t) ^ 2)⁻¹ := by ring
            have hpos1 : 0 ≤ (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * (ε / (4 * Real.pi)) := by
              positivity
            linarith
      _ = (∫ x : ℝ, (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * (ε / (4 * Real.pi))) +
            ∫ x : ℝ, (4 * M * (1 + δ₀⁻¹ ^ 2) * β t) * (1 + (x - α t) ^ 2)⁻¹ :=
          integral_add ((integrable_lorentzian (α t) hβt).mul_const _) (hint_shift.const_mul _)
      _ = (2 * Real.pi) * (ε / (4 * Real.pi)) +
            (4 * M * (1 + δ₀⁻¹ ^ 2) * β t) * ∫ x : ℝ, (1 + (x - α t) ^ 2)⁻¹ := by
          rw [integral_mul_const, integral_lorentzian (α t) hβt, integral_const_mul]
      _ = ε / 2 + Cδ * β t := by
          rw [integral_sub_right_eq_self (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (α t),
            integral_univ_inv_one_add_sq]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          dsimp [Cδ]; field_simp [hpi]; ring
  rw [Real.dist_eq, hsub_eq, ← Real.norm_eq_abs]
  linarith [norm_integral_le_integral_norm (μ := volume)
    (fun x : ℝ ↦ (2 * β t / ((x - α t) ^ 2 + β t ^ 2)) * (φ x - φ α₀))]

private lemma tendsto_abs_linear_shift_atTop {a b : ℝ} (ha : a ≠ 0) {d : ℝ → ℝ}
    (hd : Tendsto d (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ |a * t + b + d t|) (cocompact ℝ) atTop := by
  have hd_abs : Tendsto (fun t ↦ |d t|) (cocompact ℝ) (𝓝 0) := by
    have h := hd.abs; rw [abs_zero] at h; exact h
  have ht_lim : Tendsto (fun t : ℝ ↦ |a| * |t| - |b| - |d t|) (cocompact ℝ) atTop :=
    tendsto_atTop.mpr fun B ↦
      ((tendsto_norm_cocompact_atTop.const_mul_atTop (abs_pos.mpr ha)).eventually_ge_atTop
        (B + |b| + 1)).and (hd_abs.eventually (Iic_mem_nhds zero_lt_one)) |>.mono
        fun t ⟨h1, h2⟩ ↦ by rw [Real.norm_eq_abs] at h1; linarith
  refine tendsto_atTop_mono (fun t ↦ ?_) ht_lim
  have h1 := abs_sub_abs_le_abs_sub (a * t + b) (-d t)
  have h2 := abs_sub_abs_le_abs_sub (a * t) (-b)
  rw [sub_neg_eq_add, abs_neg] at h1 h2; rw [abs_mul] at h2; linarith

private lemma exists_solitonTauF_rootFn {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) :
    ∃ rFn : ℝ → Fin N → ℂ,
      (∀ᶠ t : ℝ in cocompact ℝ, (∀ m : Fin N, (rFn t m).im < 0) ∧
        (∀ z : ℂ, solitonTauF S z (t : ℂ) = ∏ m : Fin N, (z - rFn t m))) ∧
      Tendsto (fun t ↦ (rFn t 0).re) (cocompact ℝ) (𝓝 (S.x0 0)) ∧
      Tendsto (fun t ↦ -(rFn t 0).im) (cocompact ℝ) (𝓝 S.ρ) ∧
      (∀ k : Fin N,
        Tendsto (fun t ↦ (rFn t k).re - (S.v k * t + S.x0 k)) (cocompact ℝ) (𝓝 0)) ∧
      (∀ k : Fin N, k ≠ 0 → Tendsto (fun t ↦ -(rFn t k).im) (cocompact ℝ) (𝓝 0)) ∧
      (∀ k : Fin N, ∃ B : ℝ, ∀ᶠ t in cocompact ℝ, -(rFn t k).im ≤ B) := by
  classical
  rcases exists_solitonTauF_localized_roots hS with ⟨C, _, hev⟩
  let rFn (t : ℝ) : Fin N → ℂ :=
    if h : ∃ r : Fin N → ℂ, (∀ m, (r m).im < 0) ∧
        (∀ z, solitonTauF S z (t : ℂ) = ∏ m, (z - r m)) ∧
        ‖r 0 - ((S.x0 0 : ℂ) - Complex.I * (S.ρ : ℂ))‖ ≤ C / |t| ∧
        (∀ k, k ≠ 0 → ‖r k - ((S.v k * t + S.x0 k : ℝ) : ℂ)‖ ≤ C / |t|)
    then Classical.choose h else fun _ ↦ -Complex.I
  have hr_ev : ∀ᶠ t : ℝ in cocompact ℝ, (∀ m, (rFn t m).im < 0) ∧
      (∀ z, solitonTauF S z (t : ℂ) = ∏ m, (z - rFn t m)) ∧
      ‖rFn t 0 - ((S.x0 0 : ℂ) - Complex.I * (S.ρ : ℂ))‖ ≤ C / |t| ∧
      (∀ k, k ≠ 0 → ‖rFn t k - ((S.v k * t + S.x0 k : ℝ) : ℂ)‖ ≤ C / |t|) :=
    hev.mono fun t ht ↦ by
      have hspec := Classical.choose_spec ht
      dsimp [rFn]; rwa [dite_eq_left_of_eq_true (eq_true ht)]
  have hrate : Tendsto (fun t ↦ C / |t|) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
  have h0_re : Tendsto (fun t ↦ (rFn t 0).re) (cocompact ℝ) (𝓝 (S.x0 0)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrate)
    filter_upwards [hr_ev] with t ⟨_, _, h0, _⟩
    have h1 := abs_re_le_norm (rFn t 0 - ((S.x0 0 : ℂ) - Complex.I * (S.ρ : ℂ)))
    rw [show (rFn t 0 - ((S.x0 0 : ℂ) - Complex.I * (S.ρ : ℂ))).re = (rFn t 0).re - S.x0 0 by
      simp] at h1
    rw [Real.norm_eq_abs]; exact h1.trans h0
  have h0_im : Tendsto (fun t ↦ -(rFn t 0).im) (cocompact ℝ) (𝓝 S.ρ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrate)
    filter_upwards [hr_ev] with t ⟨_, _, h0, _⟩
    have h1 := abs_im_le_norm (rFn t 0 - ((S.x0 0 : ℂ) - Complex.I * (S.ρ : ℂ)))
    rw [show (rFn t 0 - ((S.x0 0 : ℂ) - Complex.I * (S.ρ : ℂ))).im = (rFn t 0).im + S.ρ by
      simp] at h1
    rw [Real.norm_eq_abs, show -(rFn t 0).im - S.ρ = -((rFn t 0).im + S.ρ) by ring, abs_neg]
    exact h1.trans h0
  have hre_0 (k : Fin N) :
      Tendsto (fun t ↦ (rFn t k).re - (S.v k * t + S.x0 k)) (cocompact ℝ) (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrate)
    filter_upwards [hr_ev] with t ⟨_, _, h0, hbd⟩
    by_cases hk : k = 0
    · subst hk
      have h1 := abs_re_le_norm (rFn t 0 - ((S.x0 0 : ℂ) - Complex.I * (S.ρ : ℂ)))
      rw [show (rFn t 0 - ((S.x0 0 : ℂ) - Complex.I * (S.ρ : ℂ))).re = (rFn t 0).re - S.x0 0 by
        simp] at h1
      rw [Real.norm_eq_abs, sub_zero, hS.v_zero, zero_mul, zero_add]; exact h1.trans h0
    · have h1 := abs_re_le_norm (rFn t k - ((S.v k * t + S.x0 k : ℝ) : ℂ))
      rw [show (rFn t k - ((S.v k * t + S.x0 k : ℝ) : ℂ)).re =
        (rFn t k).re - (S.v k * t + S.x0 k) by simp] at h1
      rw [Real.norm_eq_abs, sub_zero]; exact h1.trans (hbd k hk)
  have him_0 (k : Fin N) (hk : k ≠ 0) : Tendsto (fun t ↦ -(rFn t k).im) (cocompact ℝ) (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrate)
    filter_upwards [hr_ev] with t ⟨_, _, _, hbd⟩
    have h1 := abs_im_le_norm (rFn t k - ((S.v k * t + S.x0 k : ℝ) : ℂ))
    rw [show (rFn t k - ((S.v k * t + S.x0 k : ℝ) : ℂ)).im = (rFn t k).im by simp] at h1
    rw [Real.norm_eq_abs, sub_zero, abs_neg]; exact h1.trans (hbd k hk)
  have him_bdd (k : Fin N) : ∃ B : ℝ, ∀ᶠ t in cocompact ℝ, -(rFn t k).im ≤ B := by
    by_cases hk : k = 0
    · subst hk; exact ⟨S.ρ + 1, h0_im.eventually (Iic_mem_nhds (by linarith))⟩
    · exact ⟨1, (him_0 k hk).eventually (Iic_mem_nhds zero_lt_one)⟩
  exact ⟨rFn, hr_ev.mono fun _ h ↦ ⟨h.1, h.2.1⟩, h0_re, h0_im, hre_0, him_0, him_bdd⟩

/-- Uniform asymptotic profile `(4.18)` for the defocusing rational `N`-soliton solution. -/
theorem defocNSolitonSol_uniform_asymptotic {N : ℕ} [NeZero N] {D : DefocSolitonParams N}
    (hD : IsAdmissibleDefocSolitonParams D) :
    ∀ ε > 0, ∀ᶠ t : ℝ in cocompact ℝ, ∀ x : ℝ,
      |Complex.normSq (defocNSolitonSol D (x : ℂ) (t : ℂ)) -
        (1 - ∑ j : Fin N, 2 * D.a j / (D.a j ^ 2 * (x - D.v j * t - D.x0 j) ^ 2 + 1))| < ε := by
  classical
  rcases exists_defocSolitonTauF_localized_roots hD with ⟨C, _, hev⟩
  let wFn (t : ℝ) : Fin N → ℂ :=
    if h : ∃ w : Fin N → ℂ, (∀ m, (w m).im < 0) ∧
        (∀ z, defocSolitonTauF D z (t : ℂ) = ∏ m, (z - w m)) ∧
        (∀ j, ‖w j - (((D.v j * t + D.x0 j : ℝ) : ℂ) - Complex.I / (D.a j : ℂ))‖ ≤ C / |t|)
    then Classical.choose h else fun _ ↦ -Complex.I
  have hw_ev : ∀ᶠ t : ℝ in cocompact ℝ, (∀ m, (wFn t m).im < 0) ∧
      (∀ z, defocSolitonTauF D z (t : ℂ) = ∏ m, (z - wFn t m)) ∧
      (∀ j, ‖wFn t j - (((D.v j * t + D.x0 j : ℝ) : ℂ) - Complex.I / (D.a j : ℂ))‖ ≤
        C / |t|) := hev.mono fun t ht ↦ by
      have hspec := Classical.choose_spec ht
      dsimp [wFn]; rwa [dite_eq_left_of_eq_true (eq_true ht)]
  have hrate : Tendsto (fun t ↦ C / |t|) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
  intro ε hε
  have hsum_ev : ∀ᶠ t : ℝ in cocompact ℝ, ∀ j : Fin N,
      1 / (2 * D.a j) < -(wFn t j).im ∧
      ((2 / (1 / D.a j) ^ 2) * |(wFn t j).re - (D.v j * t + D.x0 j)| +
        (2 / ((1 / (2 * D.a j)) * (1 / D.a j)) + 2 / (1 / D.a j) ^ 2) *
          |-(wFn t j).im - 1 / D.a j|) < ε / (N : ℝ) := by
    rw [eventually_all]
    intro j
    have ha_pos : 0 < D.a j := hD.a_pos j
    have hre_0 : Tendsto (fun t ↦ |(wFn t j).re - (D.v j * t + D.x0 j)|)
        (cocompact ℝ) (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hrate
      filter_upwards [hw_ev] with t ⟨_, _, hbd⟩
      have h1 := abs_re_le_norm (wFn t j -
        (((D.v j * t + D.x0 j : ℝ) : ℂ) - Complex.I / (D.a j : ℂ)))
      rw [show (wFn t j - (((D.v j * t + D.x0 j : ℝ) : ℂ) - Complex.I / (D.a j : ℂ))).re =
        (wFn t j).re - (D.v j * t + D.x0 j) by simp] at h1
      exact h1.trans (hbd j)
    have him_0 : Tendsto (fun t ↦ |-(wFn t j).im - 1 / D.a j|) (cocompact ℝ) (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hrate
      filter_upwards [hw_ev] with t ⟨_, _, hbd⟩
      have h1 := abs_im_le_norm (wFn t j -
        (((D.v j * t + D.x0 j : ℝ) : ℂ) - Complex.I / (D.a j : ℂ)))
      rw [show (wFn t j - (((D.v j * t + D.x0 j : ℝ) : ℂ) - Complex.I / (D.a j : ℂ))).im =
        (wFn t j).im + 1 / D.a j by simp] at h1
      rw [show -(wFn t j).im - 1 / D.a j = -((wFn t j).im + 1 / D.a j) by ring, abs_neg]
      exact h1.trans (hbd j)
    have hhalf : ∀ᶠ t : ℝ in cocompact ℝ, 1 / (2 * D.a j) < -(wFn t j).im :=
      (him_0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (2 * D.a j) by positivity))).mono
        fun t ht ↦ by
          have hsub : 1 / D.a j - 1 / (2 * D.a j) = 1 / (2 * D.a j) := by
            field_simp [ha_pos.ne']; ring
          linarith [(abs_lt.mp ht).1]
    have hterm0 : Tendsto (fun t ↦ (2 / (1 / D.a j) ^ 2) * |(wFn t j).re - (D.v j * t + D.x0 j)|
        + (2 / ((1 / (2 * D.a j)) * (1 / D.a j)) + 2 / (1 / D.a j) ^ 2) *
          |-(wFn t j).im - 1 / D.a j|) (cocompact ℝ) (𝓝 0) := by
      simpa using (hre_0.const_mul _).add (him_0.const_mul _)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    exact hhalf.and (hterm0.eventually (Iio_mem_nhds (div_pos hε hN_pos)))
  filter_upwards [hw_ev, hsum_ev] with t ⟨hw_im, hw_fac, _⟩ hbd x
  rw [defocNSolitonSol_normSq_eq_lorentzian hD hw_im hw_fac x]
  have heq : 1 - ∑ j : Fin N, 2 * (-(wFn t j).im) / ((x - (wFn t j).re) ^ 2 + (wFn t j).im ^ 2)
      - (1 - ∑ j : Fin N, 2 * D.a j / (D.a j ^ 2 * (x - D.v j * t - D.x0 j) ^ 2 + 1)) =
      ∑ j : Fin N, (2 * (1 / D.a j) / ((x - (D.v j * t + D.x0 j)) ^ 2 + (1 / D.a j) ^ 2) -
        2 * (-(wFn t j).im) / ((x - (wFn t j).re) ^ 2 + (wFn t j).im ^ 2)) := by
    rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have ha : D.a j ≠ 0 := (hD.a_pos j).ne'
    have hden : D.a j ^ 2 * (x - D.v j * t - D.x0 j) ^ 2 + 1 ≠ 0 := by positivity
    have hden2 : (x - (D.v j * t + D.x0 j)) ^ 2 + (1 / D.a j) ^ 2 ≠ 0 := by positivity
    rw [show 2 * D.a j / (D.a j ^ 2 * (x - D.v j * t - D.x0 j) ^ 2 + 1) =
        2 * (1 / D.a j) / ((x - (D.v j * t + D.x0 j)) ^ 2 + (1 / D.a j) ^ 2) by
      field_simp [ha, hden, hden2]; ring]
  rw [heq]
  have htri : |∑ j : Fin N, (2 * (1 / D.a j) / ((x - (D.v j * t + D.x0 j)) ^ 2 + (1 / D.a j) ^ 2)
      - 2 * (-(wFn t j).im) / ((x - (wFn t j).re) ^ 2 + (wFn t j).im ^ 2))| ≤
      ∑ j : Fin N, |2 * (-(wFn t j).im) / ((x - (wFn t j).re) ^ 2 + (-(wFn t j).im) ^ 2) -
        2 * (1 / D.a j) / ((x - (D.v j * t + D.x0 j)) ^ 2 + (1 / D.a j) ^ 2)| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ by rw [abs_sub_comm, neg_sq])
  have hlt_j (j : Fin N) : |2 * (-(wFn t j).im) /
      ((x - (wFn t j).re) ^ 2 + (-(wFn t j).im) ^ 2) -
      2 * (1 / D.a j) / ((x - (D.v j * t + D.x0 j)) ^ 2 + (1 / D.a j) ^ 2)| < ε / (N : ℝ) := by
    have ha_pos := hD.a_pos j
    have hbd_est := abs_lorentzian_sub_le x (wFn t j).re (D.v j * t + D.x0 j)
      (neg_pos.mpr (hw_im j)) (one_div_pos.mpr ha_pos)
    have h1 : 2 / (-(wFn t j).im * (1 / D.a j)) ≤ 2 / ((1 / (2 * D.a j)) * (1 / D.a j)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (hbd j).1.le (by positivity))
    have h2 : (2 / (-(wFn t j).im * (1 / D.a j)) + 2 / (1 / D.a j) ^ 2) *
        |-(wFn t j).im - 1 / D.a j| ≤ (2 / ((1 / (2 * D.a j)) * (1 / D.a j)) +
        2 / (1 / D.a j) ^ 2) * |-(wFn t j).im - 1 / D.a j| :=
      mul_le_mul_of_nonneg_right (add_le_add_left h1 _) (abs_nonneg _)
    linarith [(hbd j).2]
  have hlt := Finset.sum_lt_sum (fun j _ ↦ (hlt_j j).le) ⟨0, Finset.mem_univ 0, hlt_j 0⟩
  have hsum_eq : (∑ _j : Fin N, ε / (N : ℝ)) = ε := by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  linarith

/-- Defocusing two-soliton asymptotic profile `(4.18)`: uniform convergence on `ℝ` as `t → ±∞`. -/
theorem defocNSolitonSol_twoSoliton_asymptotic {D : DefocSolitonParams 2}
    (hD : IsAdmissibleDefocSolitonParams D) :
    ∀ ε > 0, ∀ᶠ t : ℝ in cocompact ℝ, ∀ x : ℝ,
      |Complex.normSq (defocNSolitonSol D (x : ℂ) (t : ℂ)) -
        (1 - ∑ j : Fin 2, 2 * D.a j / (D.a j ^ 2 * (x - D.v j * t - D.x0 j) ^ 2 + 1))| < ε :=
  defocNSolitonSol_uniform_asymptotic hD

/-- Stationary-frame asymptotic limit `(4.19)` for the focusing `N`-soliton solution:
for every `φ ∈ C_c(ℝ, ℝ)`, `|u(x, t)|^2` converges weakly to `2ρ / ((x - x₁₀)^2 + ρ^2)`. -/
theorem nSolitonSol_stationary_asymptotic {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, (Complex.normSq (nSolitonSol S (x : ℂ) (t : ℂ)) -
      2 * S.ρ / ((x - S.x0 0) ^ 2 + S.ρ ^ 2)) * φ x) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨rFn, hr_ev, h0_re, h0_im, hre_0, _, him_bdd⟩ := exists_solitonTauF_rootFn hS
  have h0_lim : Tendsto (fun t ↦ (∫ x : ℝ, (2 * -(rFn t 0).im /
      ((x - (rFn t 0).re) ^ 2 + (-(rFn t 0).im) ^ 2)) * φ x) -
      ∫ x : ℝ, (2 * S.ρ / ((x - S.x0 0) ^ 2 + S.ρ ^ 2)) * φ x) (cocompact ℝ) (𝓝 0) := by
    have h := (tendsto_integral_lorentzian_steady hS.rho_pos h0_re h0_im φ).sub
      (tendsto_const_nhds (x := ∫ x : ℝ, (2 * S.ρ / ((x - S.x0 0) ^ 2 + S.ρ ^ 2)) * φ x))
    rw [sub_self] at h; exact h
  have hj_lim (j : Fin N) (hj : j ≠ 0) : Tendsto (fun t ↦ ∫ x : ℝ, (2 * -(rFn t j).im /
      ((x - (rFn t j).re) ^ 2 + (-(rFn t j).im) ^ 2)) * φ x) (cocompact ℝ) (𝓝 0) := by
    have hα : Tendsto (fun t ↦ |(rFn t j).re|) (cocompact ℝ) atTop :=
      (tendsto_abs_linear_shift_atTop (b := S.x0 j) (hS.v_pos hj).ne' (hre_0 j)).congr
        fun t ↦ by congr 1; ring
    exact tendsto_integral_lorentzian_escaping hα
      (hr_ev.mono fun t ⟨him, _⟩ ↦ neg_pos.mpr (him j)) (him_bdd j) φ
  have htot := h0_lim.add (tendsto_finsetSum (Finset.univ.erase 0) fun j hj ↦
    hj_lim j (mem_erase.mp hj).1)
  rw [Finset.sum_const_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [hr_ev] with t ⟨him, hfac⟩
  have hint_m (m : Fin N) : Integrable (fun x : ℝ ↦ (2 * -(rFn t m).im /
      ((x - (rFn t m).re) ^ 2 + (-(rFn t m).im) ^ 2)) * φ x) volume :=
    integrable_lorentzian_mul_ccMap (rFn t m).re (neg_pos.mpr (him m)) φ
  have hint_0 : Integrable (fun x : ℝ ↦ (2 * S.ρ / ((x - S.x0 0) ^ 2 + S.ρ ^ 2)) * φ x)
      volume := integrable_lorentzian_mul_ccMap (S.x0 0) hS.rho_pos φ
  have hsub_int : Integrable (fun x : ℝ ↦ (2 * -(rFn t 0).im /
      ((x - (rFn t 0).re) ^ 2 + (-(rFn t 0).im) ^ 2)) * φ x -
      (2 * S.ρ / ((x - S.x0 0) ^ 2 + S.ρ ^ 2)) * φ x) volume := (hint_m 0).sub hint_0
  rw [← integral_finsetSum _ fun j _ ↦ hint_m j, ← integral_sub (hint_m 0) hint_0,
    ← integral_add hsub_int (integrable_finsetSum _ fun j _ ↦ hint_m j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [nSolitonSol_normSq_eq_lorentzian hS him hfac x, sub_mul, sum_mul,
    ← add_sum_erase Finset.univ _ (mem_univ (0 : Fin N))]
  simp only [neg_sq]; ring

/-- Focusing two-soliton stationary-frame asymptotic `(4.17)`. -/
theorem nSolitonSol_twoSoliton_stationary_asymptotic {S : SolitonParams 2}
    (hS : IsAdmissibleSolitonParams S) (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, (Complex.normSq (nSolitonSol S (x : ℂ) (t : ℂ)) -
      2 * S.ρ / ((x - S.x0 0) ^ 2 + S.ρ ^ 2)) * φ x) (cocompact ℝ) (𝓝 0) :=
  nSolitonSol_stationary_asymptotic hS φ

/-- Moving-frame delta-function limit for the `j`-th moving soliton (`j ≠ 0`):
in the frame `x ↦ x + v_j t + x_{j0}`, `|u|^2` converges weakly to `2π δ_0`. -/
theorem nSolitonSol_moving_delta_asymptotic {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {j : Fin N} (hj : j ≠ 0)
    (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ,
      Complex.normSq (nSolitonSol S ((x + S.v j * t + S.x0 j : ℝ) : ℂ) (t : ℂ)) * φ x)
      (cocompact ℝ) (𝓝 (2 * Real.pi * φ 0)) := by
  obtain ⟨rFn, hr_ev, _, _, hre_0, him_0, him_bdd⟩ := exists_solitonTauF_rootFn hS
  have him_pos (k : Fin N) : ∀ᶠ t in cocompact ℝ, 0 < -(rFn t k).im :=
    hr_ev.mono fun t ⟨him, _⟩ ↦ neg_pos.mpr (him k)
  have hj_lim := tendsto_integral_lorentzian_pinching_at (hre_0 j) (him_0 j hj) (him_pos j) φ
  have hk_lim (k : Fin N) (hkj : k ≠ j) : Tendsto (fun t ↦ ∫ x : ℝ, (2 * -(rFn t k).im /
      ((x - ((rFn t k).re - (S.v j * t + S.x0 j))) ^ 2 + (-(rFn t k).im) ^ 2)) * φ x)
      (cocompact ℝ) (𝓝 0) := by
    have hα : Tendsto (fun t ↦ |(rFn t k).re - (S.v j * t + S.x0 j)|) (cocompact ℝ) atTop :=
      (tendsto_abs_linear_shift_atTop (b := S.x0 k - S.x0 j) (hS.v_sub_v_ne_zero hkj)
        (hre_0 k)).congr fun t ↦ by congr 1; ring
    exact tendsto_integral_lorentzian_escaping hα (him_pos k) (him_bdd k) φ
  have htot := hj_lim.add (tendsto_finsetSum (Finset.univ.erase j) fun k hk ↦
    hk_lim k (mem_erase.mp hk).1)
  rw [Finset.sum_const_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [hr_ev] with t ⟨him, hfac⟩
  have hint_m (m : Fin N) : Integrable (fun x : ℝ ↦ (2 * -(rFn t m).im /
      ((x - ((rFn t m).re - (S.v j * t + S.x0 j))) ^ 2 + (-(rFn t m).im) ^ 2)) * φ x) volume :=
    integrable_lorentzian_mul_ccMap ((rFn t m).re - (S.v j * t + S.x0 j))
      (neg_pos.mpr (him m)) φ
  rw [← integral_finsetSum _ fun k _ ↦ hint_m k,
    ← integral_add (hint_m j) (integrable_finsetSum _ fun k _ ↦ hint_m k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [nSolitonSol_normSq_eq_lorentzian hS him hfac (x + S.v j * t + S.x0 j), sum_mul,
    ← add_sum_erase Finset.univ _ (mem_univ j)]
  simp only [neg_sq]
  congr 1
  · congr 1; ring
  · refine sum_congr rfl fun k _ ↦ ?_; congr 1; ring

/-- Global distributional asymptotic form `(4.19)` with moving delta terms included:
for every `φ ∈ C_c(ℝ, ℝ)`,
`∫ (|u|^2 - 2ρ/((x - x₁₀)^2 + ρ^2)) φ - 2π ∑_{j ≠ 0} φ(v_j t + x_{j0}) → 0`. -/
theorem nSolitonSol_global_delta_asymptotic {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t : ℝ ↦ (∫ x : ℝ, (Complex.normSq (nSolitonSol S (x : ℂ) (t : ℂ)) -
      2 * S.ρ / ((x - S.x0 0) ^ 2 + S.ρ ^ 2)) * φ x) -
      2 * Real.pi * ∑ j ∈ Finset.univ.erase (0 : Fin N), φ (S.v j * t + S.x0 j))
      (cocompact ℝ) (𝓝 0) := by
  rcases ccMap_exists_support_radius φ with ⟨R, _, hR⟩
  have hzero (j : Fin N) (hj : j ≠ 0) :
      Tendsto (fun t : ℝ ↦ φ (S.v j * t + S.x0 j)) (cocompact ℝ) (𝓝 0) := by
    have hvj : 0 < |S.v j| := abs_pos.mpr (hS.v_pos hj).ne'
    have h1 : ∀ᶠ t : ℝ in cocompact ℝ, R + |S.x0 j| < |S.v j| * |t| :=
      (tendsto_norm_cocompact_atTop.const_mul_atTop hvj).eventually_gt_atTop (R + |S.x0 j|)
    refine tendsto_const_nhds.congr' (h1.mono fun t ht ↦ ?_)
    have htri := abs_sub_abs_le_abs_sub (S.v j * t) (-S.x0 j)
    rw [sub_neg_eq_add, abs_neg, abs_mul] at htri
    exact (hR _ (by linarith)).symm
  have hsum := (tendsto_finsetSum (Finset.univ.erase (0 : Fin N)) fun j hj ↦
    hzero j (mem_erase.mp hj).1).const_mul (2 * Real.pi)
  rw [Finset.sum_const_zero, mul_zero] at hsum
  have hres := (nSolitonSol_stationary_asymptotic hS φ).sub hsum
  rw [sub_zero] at hres; exact hres

/-- Sine-Hilbert equation residual `(4.20)`: `H θ_t + \sin θ = 0`. -/
def sineHilbertResidual (H : (ℝ → ℝ) → (ℝ → ℝ)) (θ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  H (fun y ↦ deriv (fun s ↦ θ y s) t) x + Real.sin (θ x t)

theorem sineHilbertResidual_def (H : (ℝ → ℝ) → (ℝ → ℝ)) (θ : ℝ → ℝ → ℝ) (x t : ℝ) :
    sineHilbertResidual H θ x t = H (fun y ↦ deriv (fun s ↦ θ y s) t) x + Real.sin (θ x t) := by
  unfold sineHilbertResidual; rfl

@[simp] theorem sineHilbertResidual_apply (H : (ℝ → ℝ) → (ℝ → ℝ)) (θ : ℝ → ℝ → ℝ) (x t : ℝ) :
    sineHilbertResidual H θ x t = H (fun y ↦ deriv (fun s ↦ θ y s) t) x + Real.sin (θ x t) := by
  unfold sineHilbertResidual; rfl

/-- Sine-Hilbert `N`-soliton asymptotic distribution `(4.21)` in Remark 4.4: for a rational
`(M + 1)`-pole gradient `θ_x` with one moving pole `r₀(t) → a₁ t + b₁ - a₂/a₁ - {\rm i} a₁`
and `M` pinching poles `r_j(t) → α_j`, `θ_x` converges weakly on `C_c(ℝ, ℝ)` to
`2π ∑_j δ(x - α_j)` in the stationary frame and to `2 a₁ / (x^2 + a₁^2)` in the moving frame. -/
theorem sineHilbert_asymptotic_distribution {M : ℕ} (a₁ a₂ b₁ : ℝ) (ha₁ : 0 < a₁)
    (α : Fin M → ℝ) (r₀ : ℝ → ℂ) (r : ℝ → Fin M → ℂ) (θ_x : ℝ → ℝ → ℝ)
    (hr₀_im : ∀ᶠ t in cocompact ℝ, (r₀ t).im < 0)
    (hr_im : ∀ᶠ t in cocompact ℝ, ∀ j : Fin M, (r t j).im < 0)
    (hr₀_lim : Tendsto (fun t ↦
      r₀ t - (((a₁ * t + b₁ - a₂ / a₁ : ℝ) : ℂ) - Complex.I * (a₁ : ℂ))) (cocompact ℝ) (𝓝 0))
    (hr_lim : ∀ j : Fin M, Tendsto (fun t ↦ r t j - (α j : ℂ)) (cocompact ℝ) (𝓝 0))
    (hprof : ∀ᶠ t in cocompact ℝ, ∀ x : ℝ,
      θ_x x t = 2 * (-(r₀ t).im) / ((x - (r₀ t).re) ^ 2 + (r₀ t).im ^ 2) +
        ∑ j : Fin M, 2 * (-(r t j).im) / ((x - (r t j).re) ^ 2 + (r t j).im ^ 2))
    (φ : CompactlySupportedContinuousMap ℝ ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, θ_x x t * φ x) (cocompact ℝ)
      (𝓝 (2 * Real.pi * ∑ j : Fin M, φ (α j))) ∧
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, θ_x (x + a₁ * t + b₁ - a₂ / a₁) t * φ x) (cocompact ℝ)
      (𝓝 (∫ x : ℝ, (2 * a₁ / (x ^ 2 + a₁ ^ 2)) * φ x)) := by
  have hr₀_re : Tendsto (fun t ↦ (r₀ t).re - (a₁ * t + b₁ - a₂ / a₁)) (cocompact ℝ) (𝓝 0) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp hr₀_lim).congr fun t ↦ ?_; simp
  have hr₀_im_lim : Tendsto (fun t ↦ -(r₀ t).im) (cocompact ℝ) (𝓝 a₁) := by
    have h := (Complex.continuous_im.neg.continuousAt.tendsto.comp hr₀_lim).add
      (tendsto_const_nhds (x := a₁))
    change Tendsto (fun t ↦ -(r₀ t - (((a₁ * t + b₁ - a₂ / a₁ : ℝ) : ℂ) -
      Complex.I * (a₁ : ℂ))).im + a₁) (cocompact ℝ) (𝓝 (-(0 : ℂ).im + a₁)) at h
    rw [zero_im, neg_zero, zero_add] at h
    refine h.congr fun t ↦ ?_; simp
  have hr_re (j : Fin M) : Tendsto (fun t ↦ (r t j).re - α j) (cocompact ℝ) (𝓝 0) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp (hr_lim j)).congr fun t ↦ ?_; simp
  have hr_im_lim (j : Fin M) : Tendsto (fun t ↦ -(r t j).im) (cocompact ℝ) (𝓝 0) := by
    have h := Complex.continuous_im.neg.continuousAt.tendsto.comp (hr_lim j)
    change Tendsto (fun t ↦ -(r t j - (α j : ℂ)).im) (cocompact ℝ) (𝓝 (-(0 : ℂ).im)) at h
    rw [zero_im, neg_zero] at h
    refine h.congr fun t ↦ ?_; simp
  have hr_pos (j : Fin M) : ∀ᶠ t in cocompact ℝ, 0 < -(r t j).im :=
    hr_im.mono fun t h ↦ neg_pos.mpr (h j)
  have hr₀_pos : ∀ᶠ t in cocompact ℝ, 0 < -(r₀ t).im := hr₀_im.mono fun _ h ↦ neg_pos.mpr h
  refine ⟨?_, ?_⟩
  · have h₀ : Tendsto (fun t ↦ ∫ x : ℝ, (2 * -(r₀ t).im /
        ((x - (r₀ t).re) ^ 2 + (-(r₀ t).im) ^ 2)) * φ x) (cocompact ℝ) (𝓝 0) := by
      have hα : Tendsto (fun t ↦ |(r₀ t).re|) (cocompact ℝ) atTop :=
        (tendsto_abs_linear_shift_atTop (b := b₁ - a₂ / a₁) ha₁.ne' hr₀_re).congr
          fun t ↦ by congr 1; ring
      exact tendsto_integral_lorentzian_escaping hα hr₀_pos
        ⟨a₁ + 1, hr₀_im_lim.eventually (Iic_mem_nhds (by linarith))⟩ φ
    have hst (j : Fin M) : Tendsto (fun t ↦ ∫ x : ℝ, (2 * -(r t j).im /
        ((x - (r t j).re) ^ 2 + (-(r t j).im) ^ 2)) * φ x)
        (cocompact ℝ) (𝓝 (2 * Real.pi * φ (α j))) := by
      have hr_re' := (hr_re j).add (tendsto_const_nhds (x := α j))
      rw [zero_add] at hr_re'
      exact tendsto_integral_lorentzian_pinching_at
        (hr_re'.congr fun t ↦ sub_add_cancel _ _) (hr_im_lim j) (hr_pos j) φ
    have htot1 := h₀.add (tendsto_finsetSum Finset.univ fun j _ ↦ hst j)
    rw [zero_add, ← mul_sum] at htot1
    refine htot1.congr' ?_
    filter_upwards [hprof, hr₀_pos, hr_im] with t hpt hr₀t hrt
    have hint0 : Integrable (fun x : ℝ ↦ (2 * -(r₀ t).im /
        ((x - (r₀ t).re) ^ 2 + (-(r₀ t).im) ^ 2)) * φ x) volume :=
      integrable_lorentzian_mul_ccMap (r₀ t).re hr₀t φ
    have hintj (j : Fin M) : Integrable (fun x : ℝ ↦ (2 * -(r t j).im /
        ((x - (r t j).re) ^ 2 + (-(r t j).im) ^ 2)) * φ x) volume :=
      integrable_lorentzian_mul_ccMap (r t j).re (neg_pos.mpr (hrt j)) φ
    rw [← integral_finsetSum _ fun j _ ↦ hintj j,
      ← integral_add hint0 (integrable_finsetSum _ fun j _ ↦ hintj j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hpt x, add_mul, sum_mul]; simp only [neg_sq]
  · have h₀_mov : Tendsto (fun t ↦ ∫ x : ℝ, (2 * -(r₀ t).im /
        ((x - ((r₀ t).re - (a₁ * t + b₁ - a₂ / a₁))) ^ 2 + (-(r₀ t).im) ^ 2)) * φ x)
        (cocompact ℝ) (𝓝 (∫ x : ℝ, (2 * a₁ / (x ^ 2 + a₁ ^ 2)) * φ x)) := by
      simpa using tendsto_integral_lorentzian_steady ha₁ hr₀_re hr₀_im_lim φ
    have hj_mov (j : Fin M) : Tendsto (fun t ↦ ∫ x : ℝ, (2 * -(r t j).im /
        ((x - ((r t j).re - (a₁ * t + b₁ - a₂ / a₁))) ^ 2 + (-(r t j).im) ^ 2)) * φ x)
        (cocompact ℝ) (𝓝 0) := by
      have hα : Tendsto (fun t ↦ |(r t j).re - (a₁ * t + b₁ - a₂ / a₁)|) (cocompact ℝ) atTop :=
        (tendsto_abs_linear_shift_atTop (b := α j - (b₁ - a₂ / a₁)) (neg_ne_zero.mpr ha₁.ne')
          (hr_re j)).congr fun t ↦ by congr 1; ring
      exact tendsto_integral_lorentzian_escaping hα (hr_pos j)
        ⟨1, (hr_im_lim j).eventually (Iic_mem_nhds zero_lt_one)⟩ φ
    have htot2 := h₀_mov.add (tendsto_finsetSum Finset.univ fun j _ ↦ hj_mov j)
    rw [Finset.sum_const_zero, add_zero] at htot2
    refine htot2.congr' ?_
    filter_upwards [hprof, hr₀_pos, hr_im] with t hpt hr₀t hrt
    have hint0 : Integrable (fun x : ℝ ↦ (2 * -(r₀ t).im /
        ((x - ((r₀ t).re - (a₁ * t + b₁ - a₂ / a₁))) ^ 2 + (-(r₀ t).im) ^ 2)) * φ x) volume :=
      integrable_lorentzian_mul_ccMap ((r₀ t).re - (a₁ * t + b₁ - a₂ / a₁)) hr₀t φ
    have hintj (j : Fin M) : Integrable (fun x : ℝ ↦ (2 * -(r t j).im /
        ((x - ((r t j).re - (a₁ * t + b₁ - a₂ / a₁))) ^ 2 + (-(r t j).im) ^ 2)) * φ x) volume :=
      integrable_lorentzian_mul_ccMap ((r t j).re - (a₁ * t + b₁ - a₂ / a₁))
        (neg_pos.mpr (hrt j)) φ
    rw [← integral_finsetSum _ fun j _ ↦ hintj j,
      ← integral_add hint0 (integrable_finsetSum _ fun j _ ↦ hintj j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hpt (x + a₁ * t + b₁ - a₂ / a₁), add_mul, sum_mul]; simp only [neg_sq]
    congr 1
    · congr 1; ring
    · refine sum_congr rfl fun j _ ↦ ?_; congr 1; ring

end

end

end Papers.arxiv_2302_05108
