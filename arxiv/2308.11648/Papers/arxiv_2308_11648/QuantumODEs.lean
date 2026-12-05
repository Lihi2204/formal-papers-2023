module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Qi Chen, Zhao-Feng Ge, "A Regularized
   $(XP)^2$ Model", arXiv:2308.11648 (v2), https://arxiv.org/abs/2308.11648, DOI:
   https://doi.org/10.1088/1402-4896/ad25d4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2308_11648.QuantumHamiltonians

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Position-Space Quantum Hamiltonians and Eigenvalue ODEs for the Regularized $(XP)^2$ Model

This module extends `Papers.arxiv_2308_11648.QuantumHamiltonians` to Section 4b
(`article2-v5.tex:367, 424-527`) of Yu-Qi Chen and Zhao-Feng Ge,
*A Regularized $(XP)^2$ Model* (`arXiv:2308.11648v2`):

1. **Abstract self-adjointness and lower bounds** (`article2-v5.tex:367, 374, 380, 390, 402`):
   self-adjointness of `algH1`, `algH1Prime`, `algH1DoublePrime`, and `algH1DoublePrimeCorr` in
   any complex star-algebra, together with `l2Inner` nonnegativity of `algH1Prime` and lower
   bounds on `algH1` in `SchwartzAdjointOp`.
2. **Position-space differential operators (`H-1` L374, `H-2` L411, `H-3` L419, `Q-Wave` L427)**:
   `qHam1`, `qHam2`, `qHam3`, their real-valued counterparts `qHam1Real`, `qHam2Real`, `qHam3Real`,
   and the exact identification `algH1_schwartz_eq_qHam1` on `𝓢(ℝ, ℂ)`.
3. **Formal $L^2(\mathbb{R})$ symmetry** (`article2-v5.tex:367, 411, 419, 431`):
   integration-by-parts proofs of `l2Inner_qHam1_symm`, `l2Inner_qHam2_symm`, and
   `l2Inner_qHam3_symm` on compactly supported `C^2` functions, plus
   `l2Inner_qHam1_schwartz_symm` on `𝓢(ℝ, ℂ)`.
4. **Parity invariance and even/odd decomposition** (`Wave-parity` L461, `φ'(0)=0` L520,
   `φ(0)=0` L525): parity invariance of `qHam1`, `qHam2`, `qHam3`, `evenPart`/`oddPart` boundary
   conditions at `0`, and parity invariance of `unifiedODE`.
5. **Second-order eigenvalue ODEs and Form III erratum (`eq:1` L470, `eq:2` L479, `eq:2-1` L486,
   `eq:3` L492, `eq:3-1` L498, `eq:123` L507)**: equivalence of `qHamI ψ = (E^2 + a^4) ψ` with
   `odeForm1`, `odeForm2`/`odeForm2Reduced`, and repaired `odeForm3`/`odeForm3Reduced`; proof and
   explicit `ContDiff ℝ ⊤` witness refuting compiled `odeForm3Paper` (`article2-v5.tex:492`,
   still `+(E^2 + a^4)` in v2); and the unified ODE `unifiedODE` with real/complex compatibility
   (for the v2 `e^{±|a x|}` and `e^{-|a x|}` asymptotics in `Wave-inf` L436 and `wave-inf-pm`
   L447, see `waveUInf_asymptotic_equiv` in `SchrodingerReduction`).

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_11648

open scoped SchwartzMap

noncomputable section

section AbstractSelfAdjointnessAndPositivity

section StarAlgebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Form I Hamiltonian `algH1 a x p` is self-adjoint whenever `x` and `p` are self-adjoint
(`article2-v5.tex:367, 374`, Eq. `H-1`). -/
theorem isSelfAdjoint_algH1 (a : ℝ) {x p : A} (hx : IsSelfAdjoint x) (hp : IsSelfAdjoint p) :
    IsSelfAdjoint (algH1 a x p) := by
  rw [isSelfAdjoint_iff, algH1_def]
  have hsq : ∀ {y : A}, IsSelfAdjoint y →
      star (y ^ 2 + ((a : ℂ) ^ 2) • (1 : A)) = y ^ 2 + ((a : ℂ) ^ 2) • (1 : A) := by
    intro y hy
    simp [star_add, star_smul, star_pow, hy.star_eq]
  simp only [star_smul, star_add, star_mul, hsq hx, hsq hp, add_comm]
  simp

private theorem isSelfAdjoint_half_star_quad (C : A) :
    IsSelfAdjoint ((1 / 2 : ℂ) • (C * star C + star C * C)) := by
  rw [isSelfAdjoint_iff]
  simp [star_smul, star_add, star_mul]

/-- Factorized Hamiltonian `algH1Prime a x p = (1/2)(A A^* + A^* A)` is self-adjoint
(`article2-v5.tex:380`, Eq. `H-4`). -/
theorem isSelfAdjoint_algH1Prime (a : ℝ) (x p : A) : IsSelfAdjoint (algH1Prime a x p) := by
  rw [algH1Prime_def]
  exact isSelfAdjoint_half_star_quad _

/-- Compiled second factorized Hamiltonian `algH1DoublePrime a x p = (1/2)(B B^* + B^* B)` is
self-adjoint (`article2-v5.tex:390`, Eq. `H-5`, `H''_1` typo fixed in v2). -/
theorem isSelfAdjoint_algH1DoublePrime (a : ℝ) (x p : A) :
    IsSelfAdjoint (algH1DoublePrime a x p) := by
  rw [algH1DoublePrime_def]
  exact isSelfAdjoint_half_star_quad _

/-- Repaired second factorized Hamiltonian `algH1DoublePrimeCorr a x p` is self-adjoint. -/
theorem isSelfAdjoint_algH1DoublePrimeCorr (a : ℝ) (x p : A) :
    IsSelfAdjoint (algH1DoublePrimeCorr a x p) := by
  rw [algH1DoublePrimeCorr_def]
  exact isSelfAdjoint_half_star_quad _

end StarAlgebra

section SchwartzPositivity

open MeasureTheory

private theorem l2Inner_self_eq_ofReal (φ : 𝓢(ℝ, ℂ)) :
    l2Inner φ φ = ((∫ x : ℝ, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [l2Inner_def]
  have hpt : ∀ x : ℝ, star (φ x) * φ x = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hpt]
  exact integral_ofReal

/-- The real part of the `L²(ℝ)` self-inner product on `𝓢(ℝ, ℂ)` is nonnegative. -/
theorem l2Inner_self_re_nonneg (φ : 𝓢(ℝ, ℂ)) : 0 ≤ (l2Inner φ φ).re := by
  rw [l2Inner_self_eq_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private theorem l2Inner_self_im_zero (φ : 𝓢(ℝ, ℂ)) : (l2Inner φ φ).im = 0 := by
  rw [l2Inner_self_eq_ofReal, Complex.ofReal_im]

private theorem l2Inner_half_star_quad_re_nonneg (T : SchwartzAdjointOp) (ψ : 𝓢(ℝ, ℂ)) :
    0 ≤ (l2Inner ψ (((1 / 2 : ℂ) • (T * star T + star T * T)).op ψ)).re := by
  have hop : ((1 / 2 : ℂ) • (T * star T + star T * T)).op ψ =
      (1 / 2 : ℂ) • (T.op (T.adj ψ) + T.adj (T.op ψ)) := rfl
  have h1 : l2Inner ψ (T.op (T.adj ψ)) = l2Inner (T.adj ψ) (T.adj ψ) :=
    T.adjoint_eq ψ (T.adj ψ)
  have h2 : l2Inner ψ (T.adj (T.op ψ)) = l2Inner (T.op ψ) (T.op ψ) :=
    (star T).adjoint_eq ψ (T.op ψ)
  rw [hop, l2Inner_smul_right, l2Inner_add_right, h1, h2]
  have hre : ((1 / 2 : ℂ) * (l2Inner (T.adj ψ) (T.adj ψ) + l2Inner (T.op ψ) (T.op ψ))).re =
      (1 / 2 : ℝ) * ((l2Inner (T.adj ψ) (T.adj ψ)).re + (l2Inner (T.op ψ) (T.op ψ)).re) := by
    simp [Complex.mul_re]
  rw [hre]
  exact mul_nonneg (by norm_num)
    (add_nonneg (l2Inner_self_re_nonneg (T.adj ψ)) (l2Inner_self_re_nonneg (T.op ψ)))

/-- Nonnegativity of `algH1Prime` on `𝓢(ℝ, ℂ)`:
`0 ≤ (l2Inner ψ ((algH1Prime a xOpStar pOpStar).op ψ)).re` (`article2-v5.tex:380`, Eq. `H-4`). -/
theorem l2Inner_algH1Prime_nonneg (a : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    0 ≤ (l2Inner ψ ((algH1Prime a xOpStar pOpStar).op ψ)).re := by
  rw [algH1Prime_def]
  exact l2Inner_half_star_quad_re_nonneg _ ψ

/-- Nonnegativity of `algH1DoublePrimeCorr` on `𝓢(ℝ, ℂ)`. -/
theorem l2Inner_algH1DoublePrimeCorr_nonneg (a : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    0 ≤ (l2Inner ψ ((algH1DoublePrimeCorr a xOpStar pOpStar).op ψ)).re := by
  rw [algH1DoublePrimeCorr_def]
  exact l2Inner_half_star_quad_re_nonneg _ ψ

/-- Sharp lower bound on `algH1Prime`: `a ^ 4 * ‖ψ‖² ≤ ⟪ψ, H'₁ ψ⟫` on `𝓢(ℝ, ℂ)`. -/
theorem l2Inner_algH1Prime_re_ge (a : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    a ^ 4 * (l2Inner ψ ψ).re ≤ (l2Inner ψ ((algH1Prime a xOpStar pOpStar).op ψ)).re := by
  have hpA := algH1Prime_eq a isSelfAdjoint_xOpStar isSelfAdjoint_pOpStar
    xOpStar_pOpStar_commutator
  have hp0 := algH1Prime_eq 0 isSelfAdjoint_xOpStar isSelfAdjoint_pOpStar
    xOpStar_pOpStar_commutator
  have hexpA := algH1_expand a xOpStar pOpStar
  have hexp0 := algH1_expand 0 xOpStar pOpStar
  have hsplit : algH1Prime a xOpStar pOpStar =
      algH1Prime 0 xOpStar pOpStar + ((a : ℂ) ^ 2) • (xOpStar ^ 2 + pOpStar ^ 2) +
        ((a : ℂ) ^ 4) • (1 : SchwartzAdjointOp) := by
    rw [hpA, hp0, hexpA, hexp0]
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_smul, add_zero]
    abel
  have hop : (algH1Prime a xOpStar pOpStar).op ψ =
      (algH1Prime 0 xOpStar pOpStar).op ψ +
        ((a : ℂ) ^ 2) • (xOpStar.op (xOpStar.op ψ) + pOpStar.op (pOpStar.op ψ)) +
        ((a : ℂ) ^ 4) • ψ := by
    rw [hsplit]
    rfl
  have hx2 : l2Inner ψ (xOpStar.op (xOpStar.op ψ)) = l2Inner (xOpStar.op ψ) (xOpStar.op ψ) := by
    rw [xOpStar.adjoint_eq, xOpStar_adj, xOpStar_op]
  have hp2 : l2Inner ψ (pOpStar.op (pOpStar.op ψ)) = l2Inner (pOpStar.op ψ) (pOpStar.op ψ) := by
    rw [pOpStar.adjoint_eq, pOpStar_adj, pOpStar_op]
  rw [hop, l2Inner_add_right, l2Inner_add_right, l2Inner_smul_right, l2Inner_add_right,
    l2Inner_smul_right, hx2, hp2]
  have hre :
      (l2Inner ψ ((algH1Prime 0 xOpStar pOpStar).op ψ) +
          (a : ℂ) ^ 2 *
            (l2Inner (xOpStar.op ψ) (xOpStar.op ψ) + l2Inner (pOpStar.op ψ) (pOpStar.op ψ)) +
          (a : ℂ) ^ 4 * l2Inner ψ ψ).re =
        (l2Inner ψ ((algH1Prime 0 xOpStar pOpStar).op ψ)).re +
          a ^ 2 *
            ((l2Inner (xOpStar.op ψ) (xOpStar.op ψ)).re +
              (l2Inner (pOpStar.op ψ) (pOpStar.op ψ)).re) +
          a ^ 4 * (l2Inner ψ ψ).re := by
    have hca2 : ((a : ℂ) ^ 2).im = 0 := by norm_cast
    have hca4 : ((a : ℂ) ^ 4).im = 0 := by norm_cast
    have hca2re : ((a : ℂ) ^ 2).re = a ^ 2 := by norm_cast
    have hca4re : ((a : ℂ) ^ 4).re = a ^ 4 := by norm_cast
    simp [Complex.add_re, Complex.mul_re, hca2, hca4, hca2re, hca4re]
  rw [hre]
  have h0 := l2Inner_algH1Prime_nonneg 0 ψ
  have hxpos := l2Inner_self_re_nonneg (xOpStar.op ψ)
  have hppos := l2Inner_self_re_nonneg (pOpStar.op ψ)
  nlinarith [sq_nonneg a]

/-- Lower bound on Form I Hamiltonian `algH1` on `𝓢(ℝ, ℂ)`:
`(a ^ 4 - 3 / 4) * ‖ψ‖² ≤ ⟪ψ, H₁ ψ⟫` (`article2-v5.tex:374, 402`, Eqs. `H-1`, `H1-H4,5`). -/
theorem l2Inner_algH1_re_ge (a : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    a ^ 4 * (l2Inner ψ ψ).re - (3 / 4 : ℝ) * (l2Inner ψ ψ).re ≤
      (l2Inner ψ ((algH1 a xOpStar pOpStar).op ψ)).re := by
  have hpA := algH1Prime_eq a isSelfAdjoint_xOpStar isSelfAdjoint_pOpStar
    xOpStar_pOpStar_commutator
  have hop : (algH1Prime a xOpStar pOpStar).op ψ =
      (algH1 a xOpStar pOpStar).op ψ + (3 / 4 : ℂ) • ψ := by
    rw [hpA]; rfl
  have hinner : l2Inner ψ ((algH1Prime a xOpStar pOpStar).op ψ) =
      l2Inner ψ ((algH1 a xOpStar pOpStar).op ψ) + (3 / 4 : ℂ) * l2Inner ψ ψ := by
    rw [hop, l2Inner_add_right, l2Inner_smul_right]
  have hre := congrArg Complex.re hinner
  simp only [Complex.add_re, Complex.mul_re, show (3 / 4 : ℂ).re = 3 / 4 by norm_num,
    show (3 / 4 : ℂ).im = 0 by norm_num, zero_mul, sub_zero] at hre
  linarith [l2Inner_algH1Prime_re_ge a ψ]

/-- Corollary of `l2Inner_algH1Prime_nonneg` and `algH1Prime_eq`:
`-(3 / 4 : ℝ) * ‖ψ‖² ≤ ⟪ψ, H₁ ψ⟫` on `𝓢(ℝ, ℂ)`. -/
theorem l2Inner_algH1_re_ge_neg_three_fourths (a : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    -(3 / 4 : ℝ) * (l2Inner ψ ψ).re ≤ (l2Inner ψ ((algH1 a xOpStar pOpStar).op ψ)).re := by
  have hge := l2Inner_algH1_re_ge a ψ
  have ha4 : 0 ≤ a ^ 4 * (l2Inner ψ ψ).re :=
    mul_nonneg (by positivity) (l2Inner_self_re_nonneg ψ)
  linarith

end SchwartzPositivity

end AbstractSelfAdjointnessAndPositivity

section PositionSpaceOperators

private theorem deriv_ofReal (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hnd : ¬DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x := fun h ↦ by
      have hcomp : (fun y : ℝ ↦ Complex.reCLM (f y : ℂ)) = f := funext fun _ ↦ rfl
      rw [← hcomp] at hf
      exact hf (Complex.reCLM.differentiableAt.comp x h)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnd,
      Complex.ofReal_zero]

/-- Position-space Form I quantum differential operator (`article2-v5.tex:374, 427`, Eqs. `H-1`,
`Q-Wave`):
`H₁ ψ(x) = -(x^2 + a^2) ψ''(x) - 2 x ψ'(x) - ψ(x) + (a^2 x^2 + a^4) ψ(x)`. -/
def qHam1 (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x - ((2 * x : ℝ) : ℂ) * deriv ψ x - ψ x +
    ((a ^ 2 * x ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x

/-- Definitional formula for `qHam1`. -/
theorem qHam1_def (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    qHam1 a ψ x =
      -((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x - ((2 * x : ℝ) : ℂ) * deriv ψ x - ψ x +
        ((a ^ 2 * x ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x := by rfl

/-- Exact 1-to-1 identification of the abstract Schwartz operator `algH1 a xOpStar pOpStar` with
the position-space differential operator `qHam1 a` on `𝓢(ℝ, ℂ)`. -/
theorem algH1_schwartz_eq_qHam1 (a : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (algH1 a xOpStar pOpStar).op ψ x = qHam1 a ψ x := by
  have hexp := algH1_expand a xOpStar pOpStar
  have hop : (algH1 a xOpStar pOpStar).op ψ x =
      (1 / 2 : ℂ) * (xOp (xOp (pOp (pOp ψ))) x + pOp (pOp (xOp (xOp ψ))) x) +
        ((a : ℂ) ^ 2) * (xOp (xOp ψ) x + pOp (pOp ψ) x) + ((a : ℂ) ^ 4) * ψ x := by
    rw [hexp]
    simp only [SchwartzAdjointOp.op_add, SchwartzAdjointOp.op_smul, SchwartzAdjointOp.op_mul,
      SchwartzAdjointOp.op_pow, SchwartzAdjointOp.op_one, xOpStar_op, pOpStar_op]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.mul_apply_eq_comp,
      _root_.one_apply_eq_self, sq, smul_eq_mul]
  have hp_fun : ∀ φ : 𝓢(ℝ, ℂ), (pOp φ : ℝ → ℂ) = fun z ↦ -Complex.I * deriv φ z :=
    fun φ ↦ funext (pOp_apply φ)
  have hp2 : ∀ φ : 𝓢(ℝ, ℂ), ∀ y : ℝ, pOp (pOp φ) y = -deriv (deriv φ) y := by
    intro φ y
    rw [pOp_apply, hp_fun φ, deriv_const_mul_field (-Complex.I)]
    calc -Complex.I * (-Complex.I * deriv (deriv φ) y)
        = (Complex.I * Complex.I) * deriv (deriv φ) y := by ring
      _ = -deriv (deriv φ) y := by rw [Complex.I_mul_I]; ring
  have hx2_fun : (xOp (xOp ψ) : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) ^ 2 * ψ y := by
    ext y; simp [xOp_apply, sq, mul_assoc]
  have hx2_d1 :
      deriv (xOp (xOp ψ)) = fun y : ℝ ↦ 2 * (y : ℂ) * ψ y + (y : ℂ) ^ 2 * deriv ψ y := by
    ext y
    rw [hx2_fun]
    have hd : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ 2 * ψ z)
        ((2 * (y : ℂ) ^ 1 * 1) * ψ y + (y : ℂ) ^ 2 * deriv ψ y) y :=
      (((hasDerivAt_id y).ofReal_comp).fun_pow 2).fun_mul (ψ.hasDerivAt y)
    simpa [pow_one] using hd.deriv
  have hx2_d2 : deriv (deriv (xOp (xOp ψ))) x =
      2 * ψ x + 4 * (x : ℂ) * deriv ψ x + (x : ℂ) ^ 2 * deriv (deriv ψ) x := by
    rw [hx2_d1]
    have hdψ_fun : ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ :=
      funext (SchwartzMap.derivCLM_apply ℂ ψ)
    have hdψ : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := by
      rw [← hdψ_fun]
      exact (SchwartzMap.derivCLM ℂ ℂ ψ).hasDerivAt x
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * (y : ℂ) * ψ y)
        (2 * ψ x + 2 * (x : ℂ) * deriv ψ x) x := by
      have ht := (((hasDerivAt_id x).ofReal_comp).const_mul (2 : ℂ)).fun_mul (ψ.hasDerivAt x)
      simpa [mul_assoc] using ht
    have h2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2 * deriv ψ y)
        (2 * (x : ℂ) * deriv ψ x + (x : ℂ) ^ 2 * deriv (deriv ψ) x) x := by
      have ht := (((hasDerivAt_id x).ofReal_comp).fun_pow 2).fun_mul hdψ
      simpa [pow_one] using ht
    have hsum := h1.fun_add h2
    simpa [show 2 * ψ x + 2 * (x : ℂ) * deriv ψ x +
        (2 * (x : ℂ) * deriv ψ x + (x : ℂ) ^ 2 * deriv (deriv ψ) x) =
      2 * ψ x + 4 * (x : ℂ) * deriv ψ x + (x : ℂ) ^ 2 * deriv (deriv ψ) x by ring] using
      hsum.deriv
  rw [hop, xOp_apply, xOp_apply, xOp_apply, xOp_apply, hp2 ψ x, hp2 (xOp (xOp ψ)) x, hx2_d2,
    qHam1_def]
  push_cast
  ring

/-- Position-space Form II quantum differential operator (`article2-v5.tex:411, 427`, Eqs. `H-2`,
`Q-Wave`):
`H₂ ψ(x) = -(x^2+a^2)^(1/4) ((x^2+a^2)^(1/2) ((x^2+a^2)^(1/4) ψ)')' + a^2 (x^2+a^2) ψ(x)`. -/
def qHam2 (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      deriv (fun y ↦ (((y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ψ z) y) x +
    ((a ^ 2 * (x ^ 2 + a ^ 2) : ℝ) : ℂ) * ψ x

/-- Definitional formula for `qHam2`. -/
theorem qHam2_def (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    qHam2 a ψ x =
      -(((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          deriv (fun y ↦ (((y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ψ z) y) x +
        ((a ^ 2 * (x ^ 2 + a ^ 2) : ℝ) : ℂ) * ψ x := by rfl

/-- Position-space Form III quantum differential operator (`article2-v5.tex:419, 427`, Eqs. `H-3`,
`Q-Wave`):
`H₃ ψ(x) = (x^2+a^2)^(1/2) (-( (x^2+a^2)^(1/2) ψ )''(x) + a^2 (x^2+a^2)^(1/2) ψ(x))`. -/
def qHam3 (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    (-deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z)) x +
      ((a ^ 2 : ℝ) : ℂ) * ((((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ x))

/-- Definitional formula for `qHam3`. -/
theorem qHam3_def (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    qHam3 a ψ x =
      (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (-deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z)) x +
          ((a ^ 2 : ℝ) : ℂ) * ((((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ x)) := by rfl

/-- Real-valued Form I quantum differential operator. -/
def qHam1Real (a : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(x ^ 2 + a ^ 2) * deriv (deriv φ) x - (2 * x) * deriv φ x - φ x +
    (a ^ 2 * x ^ 2 + a ^ 4) * φ x

/-- Definitional formula for `qHam1Real`. -/
theorem qHam1Real_def (a : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    qHam1Real a φ x =
      -(x ^ 2 + a ^ 2) * deriv (deriv φ) x - (2 * x) * deriv φ x - φ x +
        (a ^ 2 * x ^ 2 + a ^ 4) * φ x := by rfl

/-- Real-valued Form II quantum differential operator. -/
def qHam2Real (a : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(x ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) *
      deriv (fun y ↦ (y ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) *
        deriv (fun z ↦ (z ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) * φ z) y) x +
    (a ^ 2 * (x ^ 2 + a ^ 2)) * φ x

/-- Definitional formula for `qHam2Real`. -/
theorem qHam2Real_def (a : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    qHam2Real a φ x =
      -(x ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) *
          deriv (fun y ↦ (y ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) *
            deriv (fun z ↦ (z ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) * φ z) y) x +
        (a ^ 2 * (x ^ 2 + a ^ 2)) * φ x := by rfl

/-- Real-valued Form III quantum differential operator. -/
def qHam3Real (a : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) *
    (-deriv (deriv (fun z ↦ (z ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) * φ z)) x +
      a ^ 2 * ((x ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) * φ x))

/-- Definitional formula for `qHam3Real`. -/
theorem qHam3Real_def (a : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    qHam3Real a φ x =
      (x ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) *
        (-deriv (deriv (fun z ↦ (z ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) * φ z)) x +
          a ^ 2 * ((x ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) * φ x)) := by rfl

/-- Compatibility of `qHam1` with real-valued functions. -/
theorem qHam1_ofReal (a : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    qHam1 a (fun y ↦ (φ y : ℂ)) x = (qHam1Real a φ x : ℂ) := by
  have hd1 : deriv (fun z ↦ (φ z : ℂ)) = fun y ↦ ((deriv φ y : ℝ) : ℂ) :=
    funext (deriv_ofReal φ)
  rw [qHam1_def, qHam1Real_def, hd1, deriv_ofReal (deriv φ) x]
  push_cast; ring

/-- Compatibility of `qHam2` with real-valued functions. -/
theorem qHam2_ofReal (a : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    qHam2 a (fun y ↦ (φ y : ℂ)) x = (qHam2Real a φ x : ℂ) := by
  have h1 : (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (φ z : ℂ)) =
      fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) * φ z : ℝ) : ℂ) := by
    ext z; push_cast; rfl
  have h2 : (fun y ↦ (((y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) * φ z : ℝ) : ℂ)) y) =
      fun y ↦ (((y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) *
        deriv (fun z ↦ (z ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) * φ z) y : ℝ) : ℂ) := by
    ext y
    rw [deriv_ofReal (fun z ↦ (z ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) * φ z) y]
    push_cast; rfl
  rw [qHam2_def, qHam2Real_def, h1, h2, deriv_ofReal]
  push_cast; ring

/-- Compatibility of `qHam3` with real-valued functions. -/
theorem qHam3_ofReal (a : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    qHam3 a (fun y ↦ (φ y : ℂ)) x = (qHam3Real a φ x : ℂ) := by
  have h1 : (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (φ z : ℂ)) =
      fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) * φ z : ℝ) : ℂ) := by
    ext z; push_cast; rfl
  have hd : deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) * φ z : ℝ) : ℂ)) =
      fun y ↦ ((deriv (fun z ↦ (z ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) * φ z) y : ℝ) : ℂ) :=
    funext (deriv_ofReal _)
  rw [qHam3_def, qHam3Real_def, h1, hd, deriv_ofReal]
  push_cast; ring

end PositionSpaceOperators

section L2Symmetry

open MeasureTheory

private theorem contDiff_rpow_poly {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    ContDiff ℝ ⊤ (fun z : ℝ ↦ (z ^ 2 + a ^ 2 : ℝ) ^ r) :=
  ((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne fun z ↦ by positivity

private theorem contDiff_rpow_poly_complex {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    ContDiff ℝ ⊤ (fun z : ℝ ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ r : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_rpow_poly ha r)

private theorem hasDerivAt_rpow_poly_complex {a : ℝ} (ha : a ≠ 0) (r x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ r : ℝ) : ℂ))
      (((r * (x ^ 2 + a ^ 2) ^ (r - 1) * (2 * x) : ℝ) : ℂ)) x := by
  have hpoly : HasDerivAt (fun z : ℝ ↦ z ^ 2 + a ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const (a ^ 2)
  have hrpow : HasDerivAt (fun z : ℝ ↦ (z ^ 2 + a ^ 2) ^ r)
      (r * (x ^ 2 + a ^ 2) ^ (r - 1) * (2 * x)) x := by
    convert hpoly.rpow_const (Or.inl (by positivity)) using 1
    ring
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hrpow

private theorem integral_star_mul_deriv_weight_deriv_eq {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    {u v : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v) :
    ∫ x : ℝ, star (u x) * deriv (fun y ↦ (w y : ℂ) * deriv v y) x =
      ∫ x : ℝ, star (deriv (fun y ↦ (w y : ℂ) * deriv u y) x) * v x := by
  let wc : ℝ → ℂ := fun y ↦ (w y : ℂ)
  have hwc : ContDiff ℝ 1 wc := Complex.ofRealCLM.contDiff.comp hw
  have hu' : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have hv' : ContDiff ℝ 1 (deriv v) := hv.deriv'
  have hwu' : ContDiff ℝ 1 (fun y ↦ wc y * deriv u y) := hwc.mul hu'
  have hwv' : ContDiff ℝ 1 (fun y ↦ wc y * deriv v y) := hwc.mul hv'
  have hsu_star : HasCompactSupport (fun y ↦ star (u y)) := hsu.comp_left (star_zero ℂ)
  have hswu : HasCompactSupport (fun y ↦ wc y * deriv u y) := hsu.deriv.mul_left
  have hswv : HasCompactSupport (fun y ↦ wc y * deriv v y) := hsv.deriv.mul_left
  have hswu_star : HasCompactSupport (fun y ↦ star (wc y * deriv u y)) :=
    hswu.comp_left (star_zero ℂ)
  have hstep1 :
      ∫ x : ℝ, star (u x) * deriv (fun y ↦ wc y * deriv v y) x =
        -∫ x : ℝ, star (deriv u x) * (wc x * deriv v x) := by
    refine integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun y ↦ star (u y)) (v := fun y ↦ wc y * deriv v y)
      (u' := fun y ↦ star (deriv u y)) (v' := deriv (fun y ↦ wc y * deriv v y))
      (fun x _ ↦ Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x
        ((hu.differentiable (by norm_num) x).hasDerivAt))
      (fun x _ ↦ (hwv'.differentiable one_ne_zero x).hasDerivAt) ?_ ?_ ?_
    · exact ((Complex.conjCLE.continuous.comp hu.continuous).mul
        (hwv'.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hsu_star.mul_right
    · exact ((Complex.conjCLE.continuous.comp hu'.continuous).mul
        hwv'.continuous).integrable_of_hasCompactSupport hswv.mul_left
    · exact ((Complex.conjCLE.continuous.comp hu.continuous).mul
        hwv'.continuous).integrable_of_hasCompactSupport hsu_star.mul_right
  have hmid :
      (fun x : ℝ ↦ star (deriv u x) * (wc x * deriv v x)) =
        fun x : ℝ ↦ star (wc x * deriv u x) * deriv v x := by
    ext x
    have hwc_star : star (wc x) = wc x := by simp [wc]
    rw [star_mul', hwc_star]
    ring
  have hstep2 :
      ∫ x : ℝ, star (wc x * deriv u x) * deriv v x =
        -∫ x : ℝ, star (deriv (fun y ↦ wc y * deriv u y) x) * v x := by
    refine integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun y ↦ star (wc y * deriv u y)) (v := v)
      (u' := fun y ↦ star (deriv (fun y ↦ wc y * deriv u y) y)) (v' := deriv v)
      (fun x _ ↦ Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x
        ((hwu'.differentiable one_ne_zero x).hasDerivAt))
      (fun x _ ↦ (hv.differentiable (by norm_num) x).hasDerivAt) ?_ ?_ ?_
    · exact ((Complex.conjCLE.continuous.comp hwu'.continuous).mul
        hv'.continuous).integrable_of_hasCompactSupport hswu_star.mul_right
    · exact ((Complex.conjCLE.continuous.comp (hwu'.continuous_deriv le_rfl)).mul
        hv.continuous).integrable_of_hasCompactSupport hsv.mul_left
    · exact ((Complex.conjCLE.continuous.comp hwu'.continuous).mul
        hv.continuous).integrable_of_hasCompactSupport hsv.mul_left
  rw [hstep1, hmid, hstep2, neg_neg]

private theorem l2Inner_weighted_second_order_symm
    {outer mid pot : ℝ → ℝ} (houter : ContDiff ℝ 2 outer) (hmid : ContDiff ℝ 1 mid)
    (hpot : Continuous pot) {L : (ℝ → ℂ) → ℝ → ℂ}
    (hL : ∀ {f : ℝ → ℂ}, ContDiff ℝ 2 f → ∀ x : ℝ,
      L f x = -((outer x : ℂ) * deriv (fun y ↦ (mid y : ℂ) *
        deriv (fun z ↦ (outer z : ℂ) * f z) y) x) + (pot x : ℂ) * f x)
    {η ψ : ℝ → ℂ} (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) :
    ∫ x : ℝ, star (η x) * L ψ x = ∫ x : ℝ, star (L η x) * ψ x := by
  let wout : ℝ → ℂ := fun z ↦ (outer z : ℂ)
  let u : ℝ → ℂ := fun z ↦ wout z * η z
  let v : ℝ → ℂ := fun z ↦ wout z * ψ z
  have hwout : ContDiff ℝ 2 wout := Complex.ofRealCLM.contDiff.comp houter
  have hu : ContDiff ℝ 2 u := hwout.mul hη
  have hv : ContDiff ℝ 2 v := hwout.mul hψ
  have hsu : HasCompactSupport u := hsη.mul_left
  have hsv : HasCompactSupport v := hsψ.mul_left
  have hibp := integral_star_mul_deriv_weight_deriv_eq hmid hu hv hsu hsv
  have hmidc : ContDiff ℝ 1 (fun y ↦ (mid y : ℂ)) := Complex.ofRealCLM.contDiff.comp hmid
  have hpotc : Continuous (fun y ↦ (pot y : ℂ)) := Complex.ofRealCLM.continuous.comp hpot
  have hi_l1 : Integrable
      (fun x : ℝ ↦ -(star (u x) * deriv (fun y ↦ (mid y : ℂ) * deriv v y) x)) :=
    ((Complex.conjCLE.continuous.comp hu.continuous).mul
      ((hmidc.mul hv.deriv').continuous_deriv le_rfl)).neg.integrable_of_hasCompactSupport
      ((hsu.comp_left (star_zero ℂ)).mul_right.neg)
  have hi_l2 : Integrable (fun x : ℝ ↦ star (η x) * ((pot x : ℂ) * ψ x)) :=
    ((Complex.conjCLE.continuous.comp hη.continuous).mul
      (hpotc.mul hψ.continuous)).integrable_of_hasCompactSupport
      ((hsη.comp_left (star_zero ℂ)).mul_right)
  have hi_r1 : Integrable
      (fun x : ℝ ↦ -(star (deriv (fun y ↦ (mid y : ℂ) * deriv u y) x) * v x)) :=
    (((Complex.conjCLE.continuous.comp
      ((hmidc.mul hu.deriv').continuous_deriv le_rfl)).mul
      hv.continuous).neg).integrable_of_hasCompactSupport (hsv.mul_left.neg)
  have hi_r2 : Integrable (fun x : ℝ ↦ star ((pot x : ℂ) * η x) * ψ x) :=
    ((Complex.conjCLE.continuous.comp (hpotc.mul hη.continuous)).mul
      hψ.continuous).integrable_of_hasCompactSupport (hsψ.mul_left)
  have hlhs :
      (fun x : ℝ ↦ star (η x) * L ψ x) =
        fun x ↦ -(star (u x) * deriv (fun y ↦ (mid y : ℂ) * deriv v y) x) +
          star (η x) * ((pot x : ℂ) * ψ x) := by
    ext x
    rw [hL hψ x, mul_add]
    congr 1
    have hmul : star (η x) * -((outer x : ℂ) * deriv (fun y ↦ (mid y : ℂ) * deriv v y) x) =
        -(star (u x) * deriv (fun y ↦ (mid y : ℂ) * deriv v y) x) := by
      dsimp [u, wout]
      simp only [map_mul, Complex.conj_ofReal]
      ring
    rw [hmul]
  have hrhs :
      (fun x : ℝ ↦ star (L η x) * ψ x) =
        fun x ↦ -(star (deriv (fun y ↦ (mid y : ℂ) * deriv u y) x) * v x) +
          star ((pot x : ℂ) * η x) * ψ x := by
    ext x
    rw [hL hη x, star_add, add_mul]
    congr 1
    have hmul : star (-((outer x : ℂ) * deriv (fun y ↦ (mid y : ℂ) * deriv u y) x)) * ψ x =
        -(star (deriv (fun y ↦ (mid y : ℂ) * deriv u y) x) * v x) := by
      dsimp [v, wout]
      simp only [map_neg, map_mul, Complex.conj_ofReal]
      ring
    rw [hmul]
  have hpot_eq :
      (fun x : ℝ ↦ star (η x) * ((pot x : ℂ) * ψ x)) =
        fun x ↦ star ((pot x : ℂ) * η x) * ψ x := by
    ext x; simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
  rw [hlhs, hrhs, integral_add hi_l1 hi_l2, integral_add hi_r1 hi_r2, integral_neg, integral_neg,
    hibp, hpot_eq]

/-- Formal $L^2(\mathbb{R})$ symmetry of `qHam1` on `𝓢(ℝ, ℂ)` (`article2-v5.tex:367, 431`). -/
theorem l2Inner_qHam1_schwartz_symm (a : ℝ) (η ψ : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, star (η x) * qHam1 a ψ x = ∫ x : ℝ, star (qHam1 a η x) * ψ x := by
  have hadj : (algH1 a xOpStar pOpStar).adj = (algH1 a xOpStar pOpStar).op :=
    congrArg SchwartzAdjointOp.op
      (isSelfAdjoint_algH1 a isSelfAdjoint_xOpStar isSelfAdjoint_pOpStar).star_eq
  have heq := (algH1 a xOpStar pOpStar).adjoint_eq η ψ
  rw [hadj, l2Inner_def, l2Inner_def] at heq
  simpa [algH1_schwartz_eq_qHam1] using heq

/-- Formal $L^2(\mathbb{R})$ symmetry of `qHam1` on compactly supported `C^2` functions
(`article2-v5.tex:367, 431`). -/
theorem l2Inner_qHam1_symm (a : ℝ) {η ψ : ℝ → ℂ} (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 2 ψ)
    (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) :
    ∫ x : ℝ, star (η x) * qHam1 a ψ x = ∫ x : ℝ, star (qHam1 a η x) * ψ x := by
  refine l2Inner_weighted_second_order_symm (outer := fun _ ↦ (1 : ℝ))
    (mid := fun y ↦ y ^ 2 + a ^ 2) (pot := fun y ↦ a ^ 2 * y ^ 2 + a ^ 4 - 1)
    contDiff_const (((contDiff_id.pow 2).add contDiff_const).of_le le_top) (by fun_prop)
    ?_ hη hψ hsη hsψ
  intro f hf x
  have hw_d : HasDerivAt (fun y : ℝ ↦ ((y ^ 2 + a ^ 2 : ℝ) : ℂ)) ((2 * x : ℝ) : ℂ) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + a ^ 2) (2 * x) x := by
      convert ((hasDerivAt_id' x).fun_pow 2).add_const (a ^ 2) using 1
      ring
    simpa using h1.ofReal_comp
  have hf'_d : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    (hf.deriv'.differentiable one_ne_zero x).hasDerivAt
  have hprod := hw_d.mul hf'_d
  have h1f : (fun z : ℝ ↦ ((1 : ℝ) : ℂ) * f z) = f := by ext z; simp
  have hprod_fun :
      (fun y : ℝ ↦ ((y ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (fun z ↦ ((1 : ℝ) : ℂ) * f z) y) =
        (fun y : ℝ ↦ ((y ^ 2 + a ^ 2 : ℝ) : ℂ)) * deriv f := by
    rw [h1f]; rfl
  rw [qHam1_def, hprod_fun, hprod.deriv]
  push_cast; ring

/-- Formal $L^2(\mathbb{R})$ symmetry of `qHam2` on compactly supported `C^2` functions for
`a ≠ 0` (`article2-v5.tex:367, 411, 431`, Eq. `H-2`). -/
theorem l2Inner_qHam2_symm {a : ℝ} (ha : a ≠ 0) {η ψ : ℝ → ℂ} (hη : ContDiff ℝ 2 η)
    (hψ : ContDiff ℝ 2 ψ) (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) :
    ∫ x : ℝ, star (η x) * qHam2 a ψ x = ∫ x : ℝ, star (qHam2 a η x) * ψ x := by
  refine l2Inner_weighted_second_order_symm
    (outer := fun z ↦ (z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ))
    (mid := fun y ↦ (y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ))
    (pot := fun y ↦ a ^ 2 * (y ^ 2 + a ^ 2))
    ((contDiff_rpow_poly ha (1 / 4 : ℝ)).of_le le_top)
    ((contDiff_rpow_poly ha (1 / 2 : ℝ)).of_le le_top) (by fun_prop)
    ?_ hη hψ hsη hsψ
  intro f _ x
  rw [qHam2_def]
  ring

/-- Formal $L^2(\mathbb{R})$ symmetry of `qHam3` on compactly supported `C^2` functions for
`a ≠ 0` (`article2-v5.tex:367, 419, 431`, Eq. `H-3`). -/
theorem l2Inner_qHam3_symm {a : ℝ} (ha : a ≠ 0) {η ψ : ℝ → ℂ} (hη : ContDiff ℝ 2 η)
    (hψ : ContDiff ℝ 2 ψ) (hsη : HasCompactSupport η) (hsψ : HasCompactSupport ψ) :
    ∫ x : ℝ, star (η x) * qHam3 a ψ x = ∫ x : ℝ, star (qHam3 a η x) * ψ x := by
  refine l2Inner_weighted_second_order_symm
    (outer := fun z ↦ (z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ))
    (mid := fun _ ↦ (1 : ℝ)) (pot := fun y ↦ a ^ 2 * (y ^ 2 + a ^ 2))
    ((contDiff_rpow_poly ha (1 / 2 : ℝ)).of_le le_top) contDiff_const (by fun_prop)
    ?_ hη hψ hsη hsψ
  intro f _ x
  have hsq : (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((x ^ 2 + a ^ 2 : ℝ) : ℂ) := by
    norm_cast
    rw [← Real.rpow_add (by positivity : 0 < x ^ 2 + a ^ 2)]
    norm_num
  rw [qHam3_def]
  simp only [Complex.ofReal_one, one_mul]
  calc (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (-deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * f z)) x +
          ((a ^ 2 : ℝ) : ℂ) * ((((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * f x))
      = -((((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * f z)) x) +
          ((a ^ 2 : ℝ) : ℂ) * ((((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * f x := by ring
    _ = _ := by rw [hsq]; push_cast; ring

end L2Symmetry

section ParityAndDecomposition

private theorem deriv_deriv_comp_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (x : ℝ) :
    deriv (deriv (fun y ↦ f (-y))) (-x) = deriv (deriv f) x := by
  have h1 : deriv (fun y ↦ f (-y)) = fun y ↦ -deriv f (-y) := funext (deriv_comp_neg f)
  rw [h1, deriv.fun_neg, deriv_comp_neg (deriv f) (-x), neg_neg, neg_neg]

/-- Parity invariance of `qHam1`: `H₁(ψ ∘ neg)(-x) = H₁(ψ)(x)`
(`article2-v5.tex:456, 461`, Eq. `Wave-parity`). -/
theorem qHam1_parity (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    qHam1 a (fun y ↦ ψ (-y)) (-x) = qHam1 a ψ x := by
  rw [qHam1_def, qHam1_def, deriv_deriv_comp_neg, deriv_comp_neg]
  simp only [neg_sq, neg_neg]
  push_cast; ring

/-- Parity invariance of `qHam2`: `H₂(ψ ∘ neg)(-x) = H₂(ψ)(x)`
(`article2-v5.tex:456, 461`, Eq. `Wave-parity`). -/
theorem qHam2_parity (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    qHam2 a (fun y ↦ ψ (-y)) (-x) = qHam2 a ψ x := by
  let g : ℝ → ℂ := fun w ↦ (((w ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ψ w
  let h : ℝ → ℂ := fun u ↦ (((u ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * deriv g u
  have hinner : ∀ y : ℝ,
      deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ψ (-z)) y =
        -deriv g (-y) := by
    intro y
    have hfn : (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ψ (-z)) =
        fun z ↦ g (-z) := by
      ext z; simp [g]
    rw [hfn, deriv_comp_neg]
  have houter :
      (fun y ↦ (((y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ψ (-z)) y) =
        fun y ↦ -h (-y) := by
    ext y
    rw [hinner y]
    simp [h]
  rw [qHam2_def, qHam2_def, houter, deriv.fun_neg, deriv_comp_neg]
  simp [h, g]

/-- Parity invariance of `qHam3`: `H₃(ψ ∘ neg)(-x) = H₃(ψ)(x)`
(`article2-v5.tex:456, 461`, Eq. `Wave-parity`). -/
theorem qHam3_parity (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    qHam3 a (fun y ↦ ψ (-y)) (-x) = qHam3 a ψ x := by
  let g : ℝ → ℂ := fun w ↦ (((w ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ w
  have hfn : (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ (-z)) =
      fun z ↦ g (-z) := by
    ext z; simp [g]
  rw [qHam3_def, qHam3_def, hfn, deriv_deriv_comp_neg]
  simp [g]

/-- Even part `(1/2)(f x + f (-x))` of `f : ℝ → 𝕜`
(`article2-v5.tex:461, 516`, Eq. `Wave-parity`). -/
def evenPart {𝕜 : Type*} [DivisionRing 𝕜] (f : ℝ → 𝕜) (x : ℝ) : 𝕜 :=
  (1 / 2 : 𝕜) * (f x + f (-x))

/-- Definitional formula for `evenPart`. -/
theorem evenPart_def {𝕜 : Type*} [DivisionRing 𝕜] (f : ℝ → 𝕜) (x : ℝ) :
    evenPart f x = (1 / 2 : 𝕜) * (f x + f (-x)) := by rfl

/-- Pointwise evaluation of `evenPart`. -/
@[simp]
theorem evenPart_apply {𝕜 : Type*} [DivisionRing 𝕜] (f : ℝ → 𝕜) (x : ℝ) :
    evenPart f x = (1 / 2 : 𝕜) * (f x + f (-x)) := by rw [evenPart_def]

/-- Odd part `(1/2)(f x - f (-x))` of `f : ℝ → 𝕜`
(`article2-v5.tex:461, 516`, Eq. `Wave-parity`). -/
def oddPart {𝕜 : Type*} [DivisionRing 𝕜] (f : ℝ → 𝕜) (x : ℝ) : 𝕜 :=
  (1 / 2 : 𝕜) * (f x - f (-x))

/-- Definitional formula for `oddPart`. -/
theorem oddPart_def {𝕜 : Type*} [DivisionRing 𝕜] (f : ℝ → 𝕜) (x : ℝ) :
    oddPart f x = (1 / 2 : 𝕜) * (f x - f (-x)) := by rfl

/-- Pointwise evaluation of `oddPart`. -/
@[simp]
theorem oddPart_apply {𝕜 : Type*} [DivisionRing 𝕜] (f : ℝ → 𝕜) (x : ℝ) :
    oddPart f x = (1 / 2 : 𝕜) * (f x - f (-x)) := by rw [oddPart_def]

/-- Reconstruction `evenPart f x + oddPart f x = f x`. -/
theorem evenPart_add_oddPart {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜] (f : ℝ → 𝕜) (x : ℝ) :
    evenPart f x + oddPart f x = f x := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  calc evenPart f x + oddPart f x
      = (1 / 2 : 𝕜) * ((f x + f (-x)) + (f x - f (-x))) := by
        rw [evenPart_def, oddPart_def, ← mul_add]
    _ = (1 / 2 : 𝕜) * (2 * f x) := by rw [add_add_sub_cancel, two_mul]
    _ = ((1 / 2 : 𝕜) * 2) * f x := by rw [mul_assoc]
    _ = f x := by rw [one_div, inv_mul_cancel₀ h2, one_mul]

/-- `evenPart f` is even: `evenPart f (-x) = evenPart f x`. -/
theorem evenPart_neg {𝕜 : Type*} [DivisionRing 𝕜] (f : ℝ → 𝕜) (x : ℝ) :
    evenPart f (-x) = evenPart f x := by
  simp [add_comm]

/-- `oddPart f` is odd: `oddPart f (-x) = -oddPart f x`. -/
theorem oddPart_neg {𝕜 : Type*} [DivisionRing 𝕜] (f : ℝ → 𝕜) (x : ℝ) :
    oddPart f (-x) = -oddPart f x := by
  rw [oddPart_def, oddPart_def, neg_neg, ← neg_sub (f x) (f (-x)), mul_neg]

/-- Boundary condition at `0` for parity-odd functions (`article2-v5.tex:525`, `φ(0)=0`):
`oddPart f 0 = 0`. -/
theorem oddPart_zero {𝕜 : Type*} [DivisionRing 𝕜] (f : ℝ → 𝕜) : oddPart f 0 = 0 := by
  simp

/-- Boundary condition at `0` for parity-even functions (`article2-v5.tex:520`, `φ'(0)=0`):
`deriv (evenPart f) 0 = 0`. -/
theorem deriv_evenPart_zero {𝕜 : Type*} [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜] [CharZero 𝕜]
    (f : ℝ → 𝕜) : deriv (evenPart f) 0 = 0 := by
  have hneg : (fun x : ℝ ↦ evenPart f (-x)) = evenPart f := funext (evenPart_neg f)
  have h0 : deriv (evenPart f) 0 = -deriv (evenPart f) 0 := by
    have hc := deriv_comp_neg (evenPart f) 0
    rw [hneg, neg_zero] at hc
    exact hc
  have hsum : (2 : 𝕜) * deriv (evenPart f) 0 = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h0
  exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero

end ParityAndDecomposition

section EigenvalueODEs

/-- Second-order eigenvalue ODE for Form I (`article2-v5.tex:470`, Eq. `eq:1`):
`(x^2 + a^2) ψ'' + 2 x ψ' + (E^2 + 1 - a^2 x^2) ψ = 0`. -/
def odeForm1 (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x + ((2 * x : ℝ) : ℂ) * deriv ψ x +
    ((E ^ 2 + 1 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x

/-- Definitional formula for `odeForm1`. -/
theorem odeForm1_def (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    odeForm1 a E ψ x =
      ((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x + ((2 * x : ℝ) : ℂ) * deriv ψ x +
        ((E ^ 2 + 1 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x := by rfl

/-- Equivalence of `H₁ ψ = (E^2 + a^4) ψ` (`Q-Wave`, `L427`) with Eq. (`eq:1`, `L470`). -/
theorem qHam1_eigen_iff_odeForm1 (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    qHam1 a ψ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x ↔ odeForm1 a E ψ x = 0 := by
  have hdiff : ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x - qHam1 a ψ x = odeForm1 a E ψ x := by
    rw [qHam1_def, odeForm1_def]
    push_cast; ring
  rw [← hdiff, sub_eq_zero, eq_comm]

/-- Second-order eigenvalue ODE for Form II (`article2-v5.tex:479`, Eq. `eq:2`):
`(x^2+a^2)^(1/4) ((x^2+a^2)^(1/2) ((x^2+a^2)^(1/4) ψ)')' + (E^2 - a^2 x^2) ψ = 0`. -/
def odeForm2 (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      deriv (fun y ↦ (((y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ψ z) y) x +
    ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x

/-- Definitional formula for `odeForm2`. -/
theorem odeForm2_def (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    odeForm2 a E ψ x =
      (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          deriv (fun y ↦ (((y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ψ z) y) x +
        ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x := by rfl

/-- Equivalence of `H₂ ψ = (E^2 + a^4) ψ` (`Q-Wave`, `L427`) with Eq. (`eq:2`, `L479`). -/
theorem qHam2_eigen_iff_odeForm2 (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    qHam2 a ψ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x ↔ odeForm2 a E ψ x = 0 := by
  have hdiff : ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x - qHam2 a ψ x = odeForm2 a E ψ x := by
    rw [qHam2_def, odeForm2_def]
    push_cast; ring
  rw [← hdiff, sub_eq_zero, eq_comm]

/-- Reduced Form II ODE (`article2-v5.tex:486`, Eq. `eq:2-1`):
`(x^2 + a^2) φ₂'' + x φ₂' + (E^2 - a^2 x^2) φ₂ = 0`. -/
def odeForm2Reduced (a E : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv φ) x + (x : ℂ) * deriv φ x +
    ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * φ x

/-- Definitional formula for `odeForm2Reduced`. -/
theorem odeForm2Reduced_def (a E : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    odeForm2Reduced a E φ x =
      ((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv φ) x + (x : ℂ) * deriv φ x +
        ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * φ x := by rfl

/-- Equivalence between Eq. (`eq:2`) for `ψ` and Eq. (`eq:2-1`) for
`φ₂(x) = (x^2 + a^2)^(1/4) ψ(x)` (`a ≠ 0`, `ψ ∈ C^2`). -/
theorem odeForm2_iff_odeForm2Reduced {a : ℝ} (ha : a ≠ 0) (E : ℝ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    odeForm2 a E ψ x = 0 ↔
      odeForm2Reduced a E (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ψ z) x = 0 := by
  let φ : ℝ → ℂ := fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ψ z
  have hpos : 0 < x ^ 2 + a ^ 2 := by positivity
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((contDiff_rpow_poly_complex ha (1 / 4 : ℝ)).of_le le_top).mul hψ
  have hw2_d : HasDerivAt (fun y : ℝ ↦ (((y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ))
      (((x * (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) x := by
    convert hasDerivAt_rpow_poly_complex ha (1 / 2 : ℝ) x using 2
    ring_nf
  have hφ'_d : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    (hφ_cd.deriv'.differentiable one_ne_zero x).hasDerivAt
  have hprod :
      deriv (fun y ↦ (((y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * deriv φ y) x =
        (((x * (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) * deriv φ x +
          (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * deriv (deriv φ) x :=
    (hw2_d.mul hφ'_d).deriv
  have hr1 : (x ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) * (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) =
      (x ^ 2 + a ^ 2) ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_add hpos]; norm_num
  have hr2 : (x ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) * (x ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) =
      (x ^ 2 + a ^ 2) ^ (-1 / 4 : ℝ) * (x ^ 2 + a ^ 2) := by
    calc (x ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) * (x ^ 2 + a ^ 2) ^ (1 / 2 : ℝ)
        = (x ^ 2 + a ^ 2) ^ (1 / 4 + 1 / 2 : ℝ) := (Real.rpow_add hpos _ _).symm
      _ = (x ^ 2 + a ^ 2) ^ (-1 / 4 + 1 : ℝ) := by norm_num
      _ = (x ^ 2 + a ^ 2) ^ (-1 / 4 : ℝ) * (x ^ 2 + a ^ 2) ^ (1 : ℝ) := Real.rpow_add hpos _ _
      _ = (x ^ 2 + a ^ 2) ^ (-1 / 4 : ℝ) * (x ^ 2 + a ^ 2) := by rw [Real.rpow_one]
  have hr3 : (x ^ 2 + a ^ 2) ^ (-1 / 4 : ℝ) * (x ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hpos]; norm_num
  have hfac : odeForm2 a E ψ x =
      (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * odeForm2Reduced a E φ x := by
    rw [odeForm2_def, odeForm2Reduced_def]
    change (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        deriv (fun y ↦ (((y ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * deriv φ y) x +
      ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x = _
    rw [hprod]
    calc (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            ((((x * (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) * deriv φ x +
              (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * deriv (deriv φ) x) +
          ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x
        = (((x ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) * (x ^ 2 + a ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
            (x : ℂ) * deriv φ x +
          (((x ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) * (x ^ 2 + a ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            deriv (deriv φ) x +
          (((x ^ 2 + a ^ 2) ^ (-1 / 4 : ℝ) * (x ^ 2 + a ^ 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            (((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x) := by
          rw [hr3, Complex.ofReal_one]; push_cast; ring
      _ = (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
            (((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv φ) x + (x : ℂ) * deriv φ x +
              ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * φ x) := by
          rw [hr1, hr2]; dsimp [φ]; push_cast; ring
  have hnz : (((x ^ 2 + a ^ 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'
  rw [hfac, mul_eq_zero]
  exact or_iff_right hnz

/-- Compiled Form III ODE from `article2-v5.tex:492`, Eq. (`eq:3`, still `+(E^2 + a^4)` in v2):
`(x^2 + a^2)^(1/2) ((x^2 + a^2)^(1/2) ψ)'' + (E^2 + a^4) ψ = 0`. -/
def odeForm3Paper (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z)) x +
    ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x

/-- Definitional formula for `odeForm3Paper`. -/
theorem odeForm3Paper_def (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    odeForm3Paper a E ψ x =
      (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z)) x +
        ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x := by rfl

/-- Repaired Form III ODE (correcting `+(E^2 + a^4)` in `article2-v5.tex:492`, Eq. `eq:3`, to
`+(E^2 - a^2 x^2)`):
`(x^2 + a^2)^(1/2) ((x^2 + a^2)^(1/2) ψ)'' + (E^2 - a^2 x^2) ψ = 0`. -/
def odeForm3 (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z)) x +
    ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x

/-- Definitional formula for `odeForm3`. -/
theorem odeForm3_def (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    odeForm3 a E ψ x =
      (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z)) x +
        ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x := by rfl

private theorem rpow_half_mul_self_nonneg (y : ℝ) (hy : 0 ≤ y) :
    y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.mul_self_sqrt hy

/-- Equivalence of `H₃ ψ = (E^2 + a^4) ψ` (`Q-Wave`, `L427`) with the repaired Form III ODE
`odeForm3`. -/
theorem qHam3_eigen_iff_odeForm3 (a E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    qHam3 a ψ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x ↔ odeForm3 a E ψ x = 0 := by
  have hsq : (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((x ^ 2 + a ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast rpow_half_mul_self_nonneg (x ^ 2 + a ^ 2)
      (add_nonneg (sq_nonneg x) (sq_nonneg a))
  have hdiff : ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x - qHam3 a ψ x = odeForm3 a E ψ x := by
    rw [qHam3_def, odeForm3_def]
    calc ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x -
          (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (-deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z)) x +
              ((a ^ 2 : ℝ) : ℂ) * ((((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ x))
        = (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z)) x +
            ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x -
            ((a ^ 2 : ℝ) : ℂ) * ((((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * ψ x := by ring
      _ = (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            deriv (deriv (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z)) x +
          ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * ψ x := by
          rw [hsq]; push_cast; ring
  rw [← hdiff, sub_eq_zero, eq_comm]

/-- Reduced Form III ODE (`article2-v5.tex:498`, Eq. `eq:3-1`):
`(x^2 + a^2) φ₃'' + (E^2 - a^2 x^2) φ₃ = 0`. -/
def odeForm3Reduced (a E : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv φ) x +
    ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * φ x

/-- Definitional formula for `odeForm3Reduced`. -/
theorem odeForm3Reduced_def (a E : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    odeForm3Reduced a E φ x =
      ((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv φ) x +
        ((E ^ 2 - a ^ 2 * x ^ 2 : ℝ) : ℂ) * φ x := by rfl

/-- Equivalence between repaired `odeForm3` for `ψ` and Eq. (`eq:3-1`, `L498`) for
`φ₃(x) = (x^2 + a^2)^(1/2) ψ(x)` (`a ≠ 0`). -/
theorem odeForm3_iff_odeForm3Reduced {a : ℝ} (ha : a ≠ 0) (E : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    odeForm3 a E ψ x = 0 ↔
      odeForm3Reduced a E
        (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z) x = 0 := by
  have hpos : 0 < x ^ 2 + a ^ 2 := by positivity
  have hsq : (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((x ^ 2 + a ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast rpow_half_mul_self_nonneg (x ^ 2 + a ^ 2) hpos.le
  have hfac : (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * odeForm3 a E ψ x =
      odeForm3Reduced a E
        (fun z ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ z) x := by
    rw [odeForm3_def, odeForm3Reduced_def, mul_add, ← mul_assoc, hsq]
    ring
  have hnz : (((x ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'
  rw [← hfac, mul_eq_zero]
  exact (or_iff_right hnz).symm

/-- Erratum counterexample (`article2-v5.tex:492`, Eq. `eq:3`): for every `a ≠ 0`, `E`, `x`, and
any `ψ` solving `qHam3 a ψ x = (E^2 + a^4) ψ x` with `ψ x ≠ 0`, the compiled `odeForm3Paper`
equals `a^2 (x^2 + a^2) ψ x ≠ 0`. -/
theorem odeForm3Paper_counterexample {a E x : ℝ} (ha : a ≠ 0) {ψ : ℝ → ℂ}
    (hψ : qHam3 a ψ x = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ x) (hx : ψ x ≠ 0) :
    odeForm3Paper a E ψ x = ((a ^ 2 * (x ^ 2 + a ^ 2) : ℝ) : ℂ) * ψ x ∧
      odeForm3Paper a E ψ x ≠ 0 := by
  have hode3 : odeForm3 a E ψ x = 0 := (qHam3_eigen_iff_odeForm3 a E ψ x).mp hψ
  have hsub : odeForm3Paper a E ψ x - odeForm3 a E ψ x =
      ((a ^ 2 * (x ^ 2 + a ^ 2) : ℝ) : ℂ) * ψ x := by
    rw [odeForm3Paper_def, odeForm3_def]
    push_cast; ring
  have heq : odeForm3Paper a E ψ x = ((a ^ 2 * (x ^ 2 + a ^ 2) : ℝ) : ℂ) * ψ x := by
    rw [← hsub, hode3, sub_zero]
  have hcoeff : ((a ^ 2 * (x ^ 2 + a ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  exact ⟨heq, heq ▸ mul_ne_zero hcoeff hx⟩

/-- Explicit `ContDiff ℝ ⊤` witness refuting compiled `odeForm3Paper` (`article2-v5.tex:492`, Eq.
`eq:3`): `ψ₀ z = (z^2 + a^2)^(-1/2) (1 - (E^2 / (2 a^2)) z^2)` solves
`qHam3 a ψ₀ 0 = (E^2 + a^4) ψ₀ 0` with `ψ₀ 0 ≠ 0` and `odeForm3Paper a E ψ₀ 0 ≠ 0`. -/
theorem odeForm3Paper_witness {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    ContDiff ℝ ⊤
        (fun z : ℝ ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          (1 - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2)) ∧
      (fun z : ℝ ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          (1 - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2)) 0 ≠ 0 ∧
      qHam3 a
          (fun z : ℝ ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
            (1 - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2)) 0 =
        ((E ^ 2 + a ^ 4 : ℝ) : ℂ) *
          ((fun z : ℝ ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
            (1 - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2)) 0) ∧
      odeForm3Paper a E
          (fun z : ℝ ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
            (1 - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2)) 0 ≠ 0 := by
  let ψ₀ : ℝ → ℂ := fun z ↦
    (((z ^ 2 + a ^ 2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      (1 - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2)
  have hsmooth : ContDiff ℝ ⊤ ψ₀ :=
    (contDiff_rpow_poly_complex ha (-1 / 2 : ℝ)).mul
      (contDiff_const.sub
        (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow 2)))
  have hpos0 : 0 < (0 : ℝ) ^ 2 + a ^ 2 := by positivity
  have hψ0_val : ψ₀ 0 = (((a ^ 2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    simp [ψ₀]
  have hψ0_nz : ψ₀ 0 ≠ 0 := by
    rw [hψ0_val]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (sq_pos_of_ne_zero ha) _).ne'
  have hφ3 : (fun z : ℝ ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ₀ z) =
      fun z : ℝ ↦ (1 : ℂ) - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2 := by
    ext z
    have hposz : 0 < z ^ 2 + a ^ 2 := by positivity
    have hinv : (z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) * (z ^ 2 + a ^ 2 : ℝ) ^ (-1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hposz]; norm_num
    dsimp [ψ₀]
    calc (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((((z ^ 2 + a ^ 2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
            (1 - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2))
        = (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) *
              (z ^ 2 + a ^ 2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
            (1 - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2) := by
          push_cast; ring
      _ = 1 - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2 := by
          rw [hinv, Complex.ofReal_one, one_mul]
  have hd1 :
      deriv (fun z : ℝ ↦ (1 : ℂ) - ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) * (z : ℂ) ^ 2) =
        fun y : ℝ ↦ -((E ^ 2 / a ^ 2 : ℝ) : ℂ) * (y : ℂ) := by
    ext y
    have hpow := (((hasDerivAt_id' y).ofReal_comp).fun_pow 2).const_mul
      ((E ^ 2 / (2 * a ^ 2) : ℝ) : ℂ)
    have hd := (hasDerivAt_const y (1 : ℂ)).fun_sub hpow
    rw [hd.deriv]
    push_cast; ring
  have hd2 :
      deriv (deriv (fun z : ℝ ↦ (((z ^ 2 + a ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ψ₀ z)) 0 =
        -((E ^ 2 / a ^ 2 : ℝ) : ℂ) := by
    rw [hφ3, hd1]
    have hd := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul (-((E ^ 2 / a ^ 2 : ℝ) : ℂ))
    simpa using hd.deriv
  have hode3 : odeForm3 a E ψ₀ 0 = 0 := by
    rw [odeForm3_def, hd2, hψ0_val]
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hpow : (a ^ 2) ^ (1 / 2 : ℝ) * (a ^ 2)⁻¹ = (a ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one (a ^ 2), ← Real.rpow_add ha2]
      norm_num
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, sub_zero, mul_neg]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hreal :
        -((a ^ 2) ^ (1 / 2 : ℝ) * (E ^ 2 / a ^ 2)) + E ^ 2 * (a ^ 2) ^ (-1 / 2 : ℝ) = 0 := by
      calc -((a ^ 2) ^ (1 / 2 : ℝ) * (E ^ 2 / a ^ 2)) + E ^ 2 * (a ^ 2) ^ (-1 / 2 : ℝ)
          = -E ^ 2 * ((a ^ 2) ^ (1 / 2 : ℝ) * (a ^ 2)⁻¹) + E ^ 2 * (a ^ 2) ^ (-1 / 2 : ℝ) := by
            ring
        _ = 0 := by rw [hpow]; ring
    exact_mod_cast hreal
  have hqham : qHam3 a ψ₀ 0 = ((E ^ 2 + a ^ 4 : ℝ) : ℂ) * ψ₀ 0 :=
    (qHam3_eigen_iff_odeForm3 a E ψ₀ 0).mpr hode3
  exact ⟨hsmooth, hψ0_nz, hqham, (odeForm3Paper_counterexample ha hqham hψ0_nz).2⟩

/-- Unified second-order ODE (`article2-v5.tex:507`, Eq. `eq:123`) indexed by `I : Fin 3`
(`0, 1, 2` corresponding to Forms I, II, III):
`(x^2 + a^2) φ'' + (2 - I) x φ' + (E^2 + c_I - a^2 x^2) φ = 0` with `c₀ = 1`, `c₁ = c₂ = 0`. -/
def unifiedODE (I : Fin 3) (a E : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv φ) x +
    (((2 - (I : ℝ)) * x : ℝ) : ℂ) * deriv φ x +
    ((E ^ 2 + (if I = 0 then (1 : ℝ) else 0) - a ^ 2 * x ^ 2 : ℝ) : ℂ) * φ x

/-- Definitional formula for `unifiedODE`. -/
theorem unifiedODE_def (I : Fin 3) (a E : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    unifiedODE I a E φ x =
      ((x ^ 2 + a ^ 2 : ℝ) : ℂ) * deriv (deriv φ) x +
        (((2 - (I : ℝ)) * x : ℝ) : ℂ) * deriv φ x +
        ((E ^ 2 + (if I = 0 then (1 : ℝ) else 0) - a ^ 2 * x ^ 2 : ℝ) : ℂ) * φ x := by rfl

/-- `unifiedODE 0` coincides with `odeForm1` (`eq:1`, `L470`). -/
theorem unifiedODE_zero (a E : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    unifiedODE 0 a E φ x = odeForm1 a E φ x := by
  rw [unifiedODE_def, odeForm1_def]
  simp

/-- `unifiedODE 1` coincides with `odeForm2Reduced` (`eq:2-1`, `L486`). -/
theorem unifiedODE_one (a E : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    unifiedODE 1 a E φ x = odeForm2Reduced a E φ x := by
  rw [unifiedODE_def, odeForm2Reduced_def]
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have hcoeff : ((2 - ((1 : Fin 3) : ℝ)) * x : ℝ) = x := by norm_num
  simp only [ite_eq_right h1, hcoeff, add_zero]

/-- `unifiedODE 2` coincides with `odeForm3Reduced` (`eq:3-1`, `L498`). -/
theorem unifiedODE_two (a E : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    unifiedODE 2 a E φ x = odeForm3Reduced a E φ x := by
  rw [unifiedODE_def, odeForm3Reduced_def]
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have hcoeff : ((2 - ((2 : Fin 3) : ℝ)) * x : ℝ) = 0 := by norm_num
  simp only [ite_eq_right h2, hcoeff, Complex.ofReal_zero, zero_mul, add_zero]

/-- Real-valued unified second-order ODE (`article2-v5.tex:507`, Eq. `eq:123`). -/
def unifiedODEReal (I : Fin 3) (a E : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x ^ 2 + a ^ 2) * deriv (deriv φ) x +
    ((2 - (I : ℝ)) * x) * deriv φ x +
    (E ^ 2 + (if I = 0 then (1 : ℝ) else 0) - a ^ 2 * x ^ 2) * φ x

/-- Definitional formula for `unifiedODEReal`. -/
theorem unifiedODEReal_def (I : Fin 3) (a E : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    unifiedODEReal I a E φ x =
      (x ^ 2 + a ^ 2) * deriv (deriv φ) x +
        ((2 - (I : ℝ)) * x) * deriv φ x +
        (E ^ 2 + (if I = 0 then (1 : ℝ) else 0) - a ^ 2 * x ^ 2) * φ x := by rfl

/-- Compatibility of `unifiedODE` with real-valued functions. -/
theorem unifiedODE_ofReal (I : Fin 3) (a E : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    unifiedODE I a E (fun y ↦ (φ y : ℂ)) x = (unifiedODEReal I a E φ x : ℂ) := by
  have hd1 : deriv (fun z ↦ (φ z : ℂ)) = fun y ↦ ((deriv φ y : ℝ) : ℂ) :=
    funext (deriv_ofReal φ)
  rw [unifiedODE_def, unifiedODEReal_def, hd1, deriv_ofReal (deriv φ) x]
  push_cast; ring

/-- Real/complex solution equivalence for `unifiedODE`. -/
theorem unifiedODEReal_iff_unifiedODE (I : Fin 3) (a E : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    unifiedODEReal I a E φ x = 0 ↔ unifiedODE I a E (fun y ↦ (φ y : ℂ)) x = 0 := by
  rw [unifiedODE_ofReal, Complex.ofReal_eq_zero]

/-- Reflection invariance of `unifiedODE`: `unifiedODE I a E (φ ∘ neg) (-x) = unifiedODE I a E φ x`
(`article2-v5.tex:456, 516`, Eq. `Wave-parity` `L461`). -/
theorem unifiedODE_comp_neg (I : Fin 3) (a E : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    unifiedODE I a E (fun y ↦ φ (-y)) (-x) = unifiedODE I a E φ x := by
  rw [unifiedODE_def, unifiedODE_def, deriv_deriv_comp_neg, deriv_comp_neg]
  simp only [neg_sq, neg_neg]
  push_cast; ring

/-- Solution invariance of `unifiedODE` under `φ ↦ (y ↦ φ (-y))`. -/
theorem unifiedODE_comp_neg_eq_zero (I : Fin 3) (a E : ℝ) {φ : ℝ → ℂ}
    (hφ : ∀ x : ℝ, unifiedODE I a E φ x = 0) (x : ℝ) :
    unifiedODE I a E (fun y ↦ φ (-y)) x = 0 := by
  have h := unifiedODE_comp_neg I a E φ (-x)
  rw [neg_neg] at h
  rw [h, hφ (-x)]

private theorem unifiedODE_evenPart_eq (I : Fin 3) (a E : ℝ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    unifiedODE I a E (evenPart φ) x =
      (1 / 2 : ℂ) * (unifiedODE I a E φ x + unifiedODE I a E φ (-x)) := by
  have hφ_neg : ContDiff ℝ 2 (fun y ↦ φ (-y)) := hφ.comp contDiff_neg
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hdφ_neg : Differentiable ℝ (fun y ↦ φ (-y)) := hφ_neg.differentiable (by norm_num)
  have hd1 : deriv (evenPart φ) =
      fun y ↦ (1 / 2 : ℂ) * (deriv φ y - deriv φ (-y)) := by
    ext y
    have hfun : evenPart φ = fun z ↦ (1 / 2 : ℂ) * (φ z + φ (-z)) :=
      funext (evenPart_apply φ)
    rw [hfun, deriv_const_mul_field (1 / 2 : ℂ),
      deriv_fun_add (hdφ y) (hdφ_neg y), deriv_comp_neg, sub_eq_add_neg]
  have hd2 : deriv (deriv (evenPart φ)) x =
      (1 / 2 : ℂ) * (deriv (deriv φ) x + deriv (deriv φ) (-x)) := by
    rw [hd1, deriv_const_mul_field (1 / 2 : ℂ)]
    have hda : DifferentiableAt ℝ (deriv φ) x := hφ.deriv'.differentiable one_ne_zero x
    have hdb : DifferentiableAt ℝ (fun y ↦ deriv φ (-y)) x :=
      (hφ.deriv'.comp contDiff_neg).differentiable one_ne_zero x
    rw [deriv_fun_sub hda hdb, deriv_comp_neg, sub_neg_eq_add]
  rw [unifiedODE_def, hd2, hd1, evenPart_apply, unifiedODE_def, unifiedODE_def]
  simp only [neg_sq]
  push_cast; ring

private theorem unifiedODE_oddPart_eq (I : Fin 3) (a E : ℝ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    unifiedODE I a E (oddPart φ) x =
      (1 / 2 : ℂ) * (unifiedODE I a E φ x - unifiedODE I a E φ (-x)) := by
  have hφ_neg : ContDiff ℝ 2 (fun y ↦ φ (-y)) := hφ.comp contDiff_neg
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hdφ_neg : Differentiable ℝ (fun y ↦ φ (-y)) := hφ_neg.differentiable (by norm_num)
  have hd1 : deriv (oddPart φ) =
      fun y ↦ (1 / 2 : ℂ) * (deriv φ y + deriv φ (-y)) := by
    ext y
    have hfun : oddPart φ = fun z ↦ (1 / 2 : ℂ) * (φ z - φ (-z)) :=
      funext (oddPart_apply φ)
    rw [hfun, deriv_const_mul_field (1 / 2 : ℂ),
      deriv_fun_sub (hdφ y) (hdφ_neg y), deriv_comp_neg, sub_neg_eq_add]
  have hd2 : deriv (deriv (oddPart φ)) x =
      (1 / 2 : ℂ) * (deriv (deriv φ) x - deriv (deriv φ) (-x)) := by
    rw [hd1, deriv_const_mul_field (1 / 2 : ℂ)]
    have hda : DifferentiableAt ℝ (deriv φ) x := hφ.deriv'.differentiable one_ne_zero x
    have hdb : DifferentiableAt ℝ (fun y ↦ deriv φ (-y)) x :=
      (hφ.deriv'.comp contDiff_neg).differentiable one_ne_zero x
    rw [deriv_fun_add hda hdb, deriv_comp_neg, ← sub_eq_add_neg]
  rw [unifiedODE_def, hd2, hd1, oddPart_apply, unifiedODE_def, unifiedODE_def]
  simp only [neg_sq]
  push_cast; ring

/-- The even part `evenPart φ` of any `C^2` solution `φ` of `unifiedODE` is again a solution
(`article2-v5.tex:461, 516`, Eq. `Wave-parity`). -/
theorem unifiedODE_evenPart_eq_zero (I : Fin 3) (a E : ℝ) {φ : ℝ → ℂ} (hφ_cd : ContDiff ℝ 2 φ)
    (hφ : ∀ x : ℝ, unifiedODE I a E φ x = 0) (x : ℝ) :
    unifiedODE I a E (evenPart φ) x = 0 := by
  rw [unifiedODE_evenPart_eq I a E hφ_cd x, hφ x, hφ (-x), add_zero, mul_zero]

/-- The odd part `oddPart φ` of any `C^2` solution `φ` of `unifiedODE` is again a solution
(`article2-v5.tex:461, 516`, Eq. `Wave-parity`). -/
theorem unifiedODE_oddPart_eq_zero (I : Fin 3) (a E : ℝ) {φ : ℝ → ℂ} (hφ_cd : ContDiff ℝ 2 φ)
    (hφ : ∀ x : ℝ, unifiedODE I a E φ x = 0) (x : ℝ) :
    unifiedODE I a E (oddPart φ) x = 0 := by
  rw [unifiedODE_oddPart_eq I a E hφ_cd x, hφ x, hφ (-x), sub_zero, mul_zero]

end EigenvalueODEs

end

end Papers.arxiv_2308_11648
