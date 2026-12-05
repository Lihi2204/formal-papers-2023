module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne,
   "Rational extensions of an oscillator-shaped quantum well potential in a position-dependent mass
   background", arXiv:2309.11364 (rat-ext-PDM-1-copie.tex; Phys. Scr. 98 (2023) 125264),
   https://arxiv.org/abs/2309.11364.
   Original paper copyright (c) 2023 C. Quesne, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2309_11364.PointCanonicalTransform
public import Papers.arxiv_2309_11364.ScarfI

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Oscillator-Shaped Position-Dependent Mass Quantum Well (`arXiv:2309.11364`, Section 2)

Formalizes the Jafarov–Nagiyev oscillator-shaped quantum well potential in a position-dependent
mass (PDM) background on `(a, b)` with `0 < a < b` and its exact derivation via the point canonical
transformation (PCT) from the constant-mass Scarf I system on `(-π/2, π/2)`, from Section 2 of C.
Quesne, *Rational extensions of an oscillator-shaped quantum well potential in a position-dependent
mass background* (`arXiv:2309.11364`, `rat-ext-PDM-1-copie.tex`).

## Main declarations

* `oscMass`, `oscMass_def`, `oscMass_pos`, `contDiffAt_oscMass`, `oscMass_pctMassPotential`.
* `oscPotential`, `oscPotential_def`, `oscPotential_eq_quarter_mul_mass`.
* `oscEnergy`, `oscEnergy_def`, `oscEnergy_zero`, `oscNorm`, `oscNorm_def`, `oscNorm_pos`,
  `oscNorm_sq`, `oscWave`, `oscWave_def`, `oscWave_zero`, `contDiffAt_oscWave`.
* `oscPctCoord`, `oscPctCoord_def`, `oscPctCoord_sin`, `oscPctCoord_cos`, `oscPctCoord_mem_Ioo`,
  `oscPctCoord_injOn`, `oscPctCoord_image_Ioo`, `hasDerivAt_oscPctCoord`,
  `contDiffAt_oscPctCoord`, `intervalIntegral_sqrt_oscMass`,
  `oscPctCoord_eq_integral_sqrt_oscMass`, `oscPctABar`, `oscPctABar_def`, `oscPctCBar`,
  `oscPctCBar_def`, `oscPctLam`, `oscPctLam_def`, `oscPctA`, `oscPctA_def`, `oscPctB`,
  `oscPctB_def`, `oscPct_scarfI_params_iff`, `oscPct_scarfI_sharp_params`.
* `pctPotential_osc_eq`, `oscPctABar_sq_mul_scarfIEnergy_add_cBar_eq`, `oscNorm_eq_pct_scarfINorm`,
  `pctWave_scarfIWave_eq_oscWave`.
* `pdmSchrodingerOp_oscWave`, `tendsto_oscPotential_atTop_right`, `tendsto_oscPotential_atTop_left`,
  `tendsto_oscWave_right`, `tendsto_oscWave_left`, `integrableOn_oscWave_mul`,
  `integral_oscWave_mul_Ioo`, `intervalIntegral_oscWave_mul`,
  `ae_eq_zero_on_Ioo_of_forall_integral_oscWave_mul_eq_zero`.
* `osc_benchmark_witness`.

## Source correspondence

* `rat-ext-PDM-1-copie.tex`, Section 2, eqs. (2.2)–(2.5) and
  (2.16)–(2.22):
  - `\label{eq:mass}` (eq. (2.2)): `oscMass`, `oscPotential`, `oscPotential_eq_quarter_mul_mass`.
  - `\label{eq:E}` (eq. (2.3)): `oscEnergy`.
  - `\label{eq:psi}` (eq. (2.4)): `oscWave`.
  - `\label{eq:N}` (eq. (2.5)): `oscNorm`, `oscNorm_eq_pct_scarfINorm`.
  - Eq. (2.16): `oscMass_pctMassPotential`.
  - Eq. (2.17): `intervalIntegral_sqrt_oscMass`, `oscPctCoord_eq_integral_sqrt_oscMass`.
  - `\label{eq:a-bar}` (eq. (2.18)) and eq. (2.19): `oscPctCoord`, `oscPctABar`.
  - `\label{eq:A-B}` (eq. (2.20)) and line 221: `oscPctA`, `oscPctB`, `oscPct_scarfI_params_iff`,
    `oscPct_scarfI_sharp_params`.
  - `\label{eq:N-N-bis}` (eq. (2.21)) and line 238 (`λ = (a b)^(-1/4)`): `oscPctLam`,
    `oscNorm_eq_pct_scarfINorm`.
  - `\label{eq:c-bar}` (eq. (2.22)): `oscPctCBar`, `pctPotential_osc_eq`,
    `oscPctABar_sq_mul_scarfIEnergy_add_cBar_eq`, `pctWave_scarfIWave_eq_oscWave`,
    `pdmSchrodingerOp_oscWave`, infinite-wall singularities (`tendsto_oscPotential_atTop_right`,
    `tendsto_oscPotential_atTop_left`), boundary vanishing, `L²(a, b)` orthonormality, and
    `L²(a, b)` completeness.
  - Benchmark `ω = a = 1, b = 3` (via `\label{eq:A-B}` (eq. (2.20)) and `\label{eq:pot-ext}`
    (eq. (3.7))): `osc_benchmark_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2309_11364

open ODE

/-! ### 1. Position-Dependent Mass, Oscillator-Shaped Potential, Spectrum, and Wavefunctions -/

/-- The position-dependent mass profile `M(x) = a b / ((x - a)(b - x))` on `(a, b)`. -/
noncomputable def oscMass (a b x : ℝ) : ℝ :=
  a * b / ((x - a) * (b - x))

/-- Definitional formula for `oscMass`. -/
theorem oscMass_def (a b x : ℝ) :
    oscMass a b x = a * b / ((x - a) * (b - x)) := rfl

/-- Strict positivity of `oscMass a b x` for `0 < a`, `a < b`, and `x ∈ (a, b)`. -/
theorem oscMass_pos {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) :
    0 < oscMass a b x := by
  rw [oscMass_def]
  exact div_pos (mul_pos ha (ha.trans hab))
    (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))

/-- Smoothness (`C^k` for every `k`) of `oscMass a b` at `x ∈ (a, b)`. -/
theorem contDiffAt_oscMass (a b : ℝ) {k : WithTop ℕ∞} {x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ k (oscMass a b) x := by
  have hfn : oscMass a b = fun t ↦ a * b / ((t - a) * (b - t)) := funext (oscMass_def a b)
  have hden : (x - a) * (b - x) ≠ 0 :=
    mul_ne_zero (sub_pos.mpr hx.1).ne' (sub_pos.mpr hx.2).ne'
  rw [hfn]
  exact contDiffAt_const.div
    ((contDiffAt_id.sub contDiffAt_const).mul (contDiffAt_const.sub contDiffAt_id)) hden

/-- Exact quantum effective mass potential identity:
`pctMassPotential (oscMass a b) x = (1 + (b - a)^2 / (4 (x - a)(b - x))) / (4 a b)`. -/
theorem oscMass_pctMassPotential {a b x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ∈ Ioo a b) :
    pctMassPotential (oscMass a b) x =
      (1 + (b - a) ^ 2 / (4 * (x - a) * (b - x))) / (4 * a * b) := by
  have hx1 : x - a ≠ 0 := (sub_pos.mpr hx.1).ne'
  have hx2 : b - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hfn : oscMass a b = fun t ↦ a * b / ((t - a) * (b - t)) := funext (oscMass_def a b)
  have hd1_ev : deriv (oscMass a b) =ᶠ[𝓝 x]
      fun t ↦ a * b * (2 * t - a - b) / ((t - a) ^ 2 * (b - t) ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have hden_ne : (t - a) * (b - t) ≠ 0 :=
      mul_ne_zero (sub_pos.mpr ht.1).ne' (sub_pos.mpr ht.2).ne'
    have hden_deriv : HasDerivAt (fun s : ℝ ↦ (s - a) * (b - s)) (a + b - 2 * t) t := by
      refine (((hasDerivAt_id' t).sub_const a).fun_mul
        ((hasDerivAt_const t b).fun_sub (hasDerivAt_id' t))).congr_deriv ?_
      ring
    have hd := ((hasDerivAt_const t (a * b)).fun_div hden_deriv hden_ne).deriv
    rw [hfn, hd]
    field_simp [(sub_pos.mpr ht.1).ne', (sub_pos.mpr ht.2).ne']
    ring
  have hd1 :
      HasDerivAt (oscMass a b) (a * b * (2 * x - a - b) / ((x - a) ^ 2 * (b - x) ^ 2)) x := by
    have hden_ne : (x - a) * (b - x) ≠ 0 := mul_ne_zero hx1 hx2
    have hden_deriv : HasDerivAt (fun s : ℝ ↦ (s - a) * (b - s)) (a + b - 2 * x) x := by
      refine (((hasDerivAt_id' x).sub_const a).fun_mul
        ((hasDerivAt_const x b).fun_sub (hasDerivAt_id' x))).congr_deriv ?_
      ring
    rw [hfn]
    refine ((hasDerivAt_const x (a * b)).fun_div hden_deriv hden_ne).congr_deriv ?_
    field_simp [hx1, hx2]
    ring
  have hd2_expr :
      HasDerivAt (fun t ↦ a * b * (2 * t - a - b) / ((t - a) ^ 2 * (b - t) ^ 2))
        ((2 * a * b * ((x - a) * (b - x)) -
            2 * a * b * (2 * x - a - b) * (a + b - 2 * x)) /
          ((x - a) ^ 3 * (b - x) ^ 3)) x := by
    have hnum : HasDerivAt (fun t ↦ a * b * (2 * t - a - b)) (2 * a * b) x := by
      refine ((((hasDerivAt_id' x).const_mul 2).sub_const a).sub_const b).const_mul (a * b)
        |>.congr_deriv ?_
      ring
    have hden : HasDerivAt (fun t ↦ (t - a) ^ 2 * (b - t) ^ 2)
        (2 * (x - a) * (b - x) * (a + b - 2 * x)) x := by
      have h1 : HasDerivAt (fun t ↦ (t - a) ^ 2) (2 * (x - a)) x := by
        simpa using ((hasDerivAt_id' x).sub_const a).fun_pow 2
      have h2 : HasDerivAt (fun t ↦ (b - t) ^ 2) (-2 * (b - x)) x := by
        refine (((hasDerivAt_const x b).fun_sub (hasDerivAt_id' x)).fun_pow 2).congr_deriv ?_
        ring
      refine (h1.fun_mul h2).congr_deriv ?_
      ring
    have hden_ne : (x - a) ^ 2 * (b - x) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hx1) (pow_ne_zero 2 hx2)
    refine (hnum.fun_div hden hden_ne).congr_deriv ?_
    field_simp [hx1, hx2]
  rw [pctMassPotential_def, hd1_ev.deriv_eq, hd2_expr.deriv, hd1.deriv, oscMass_def]
  field_simp [ha, hb, hx1, hx2]
  ring

/-- The oscillator-shaped PDM effective potential
`V_eff(x) = a b ω^2 x^2 / (4 (x - a)(b - x))` on `(a, b)`. -/
noncomputable def oscPotential (ω a b x : ℝ) : ℝ :=
  a * b * ω ^ 2 * x ^ 2 / (4 * (x - a) * (b - x))

/-- Definitional formula for `oscPotential`. -/
theorem oscPotential_def (ω a b x : ℝ) :
    oscPotential ω a b x = a * b * ω ^ 2 * x ^ 2 / (4 * (x - a) * (b - x)) := rfl

/-- Relation `V_eff(x) = (1 / 4) M(x) ω^2 x^2` for the oscillator-shaped potential. -/
theorem oscPotential_eq_quarter_mul_mass (ω a b x : ℝ) :
    oscPotential ω a b x = (1 / 4 : ℝ) * oscMass a b x * ω ^ 2 * x ^ 2 := by
  rw [oscPotential_def, oscMass_def, show 4 * (x - a) * (b - x) = 4 * ((x - a) * (b - x)) by ring,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Bound-state eigenvalues `E_n` of the oscillator-shaped PDM quantum well. -/
noncomputable def oscEnergy (ω a b : ℝ) (n : ℕ) : ℝ :=
  (b + a) / (b - a) * ω * (n + 1 / 2) + (n : ℝ) * (n + 1) / (a * b) +
    ω ^ 2 * (a ^ 2 * b ^ 2) / (b - a) ^ 2

/-- Definitional formula for `oscEnergy`. -/
theorem oscEnergy_def (ω a b : ℝ) (n : ℕ) :
    oscEnergy ω a b n =
      (b + a) / (b - a) * ω * (n + 1 / 2) + (n : ℝ) * (n + 1) / (a * b) +
        ω ^ 2 * (a ^ 2 * b ^ 2) / (b - a) ^ 2 := rfl

/-- Ground-state energy `E₀ = (b + a) ω / (2 (b - a)) + ω^2 a^2 b^2 / (b - a)^2`. -/
@[simp, grind =]
theorem oscEnergy_zero (ω a b : ℝ) :
    oscEnergy ω a b 0 =
      (b + a) / (b - a) * ω * (1 / 2) + ω ^ 2 * (a ^ 2 * b ^ 2) / (b - a) ^ 2 := by
  simp [oscEnergy_def]

/-- `L²(a, b)` normalization constant `N_n` of the `n`-th oscillator PDM eigenfunction. -/
noncomputable def oscNorm (ω a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt
    (((ω * a * b * (a + b) / (b - a) + 2 * n + 1) * (n ! : ℝ) *
        Real.Gamma (ω * a * b * (a + b) / (b - a) + n + 1)) /
      ((b - a) ^ (ω * a * b * (a + b) / (b - a) + 1) *
        Real.Gamma (ω * (a * b ^ 2) / (b - a) + n + 1) *
        Real.Gamma (ω * (a ^ 2 * b) / (b - a) + n + 1)))

/-- Definitional formula for `oscNorm`. -/
theorem oscNorm_def (ω a b : ℝ) (n : ℕ) :
    oscNorm ω a b n =
      Real.sqrt
        (((ω * a * b * (a + b) / (b - a) + 2 * n + 1) * (n ! : ℝ) *
            Real.Gamma (ω * a * b * (a + b) / (b - a) + n + 1)) /
          ((b - a) ^ (ω * a * b * (a + b) / (b - a) + 1) *
            Real.Gamma (ω * (a * b ^ 2) / (b - a) + n + 1) *
            Real.Gamma (ω * (a ^ 2 * b) / (b - a) + n + 1))) := rfl

private lemma oscNorm_radicand_pos {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (n : ℕ) :
    0 < ((ω * a * b * (a + b) / (b - a) + 2 * n + 1) * (n ! : ℝ) *
        Real.Gamma (ω * a * b * (a + b) / (b - a) + n + 1)) /
      ((b - a) ^ (ω * a * b * (a + b) / (b - a) + 1) *
        Real.Gamma (ω * (a * b ^ 2) / (b - a) + n + 1) *
        Real.Gamma (ω * (a ^ 2 * b) / (b - a) + n + 1)) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpar1 : 0 < ω * a * b * (a + b) / (b - a) := by positivity
  have hpar2 : 0 < ω * (a * b ^ 2) / (b - a) := by positivity
  have hpar3 : 0 < ω * (a ^ 2 * b) / (b - a) := by positivity
  exact div_pos
    (mul_pos (mul_pos (by linarith) (Nat.cast_pos.mpr n.factorial_pos))
      (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hba _) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))

/-- Strict positivity of `oscNorm ω a b n` for `0 < ω` and `0 < a < b`. -/
theorem oscNorm_pos {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    0 < oscNorm ω a b n := by
  rw [oscNorm_def]
  exact Real.sqrt_pos.mpr (oscNorm_radicand_pos hω ha hab n)

/-- Squared normalization constant `oscNorm ω a b n ^ 2` for `0 < ω` and `0 < a < b`. -/
theorem oscNorm_sq {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    oscNorm ω a b n ^ 2 =
      ((ω * a * b * (a + b) / (b - a) + 2 * n + 1) * (n ! : ℝ) *
          Real.Gamma (ω * a * b * (a + b) / (b - a) + n + 1)) /
        ((b - a) ^ (ω * a * b * (a + b) / (b - a) + 1) *
          Real.Gamma (ω * (a * b ^ 2) / (b - a) + n + 1) *
          Real.Gamma (ω * (a ^ 2 * b) / (b - a) + n + 1)) := by
  rw [oscNorm_def]
  exact Real.sq_sqrt (oscNorm_radicand_pos hω ha hab n).le

/-- Normalized `n`-th bound-state wavefunction `ψ_n(x)` of the oscillator PDM well. -/
noncomputable def oscWave (ω a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  oscNorm ω a b n *
    (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) *
    (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) *
    (jacobiPoly ℝ (ω * (a * b ^ 2 / (b - a))) (ω * (a ^ 2 * b / (b - a))) n).eval
      ((2 * x - a - b) / (b - a))

/-- Definitional formula for `oscWave`. -/
theorem oscWave_def (ω a b : ℝ) (n : ℕ) (x : ℝ) :
    oscWave ω a b n x =
      oscNorm ω a b n *
        (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) *
        (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) *
        (jacobiPoly ℝ (ω * (a * b ^ 2 / (b - a))) (ω * (a ^ 2 * b / (b - a))) n).eval
          ((2 * x - a - b) / (b - a)) := rfl

/-- Ground-state wavefunction `ψ₀(x)` simplified at `n = 0`. -/
@[simp, grind =]
theorem oscWave_zero (ω a b x : ℝ) :
    oscWave ω a b 0 x =
      oscNorm ω a b 0 *
        (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) *
        (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) := by
  simp [oscWave_def]

private lemma contDiffAt_poly_eval (P : ℝ[X]) {k : WithTop ℕ∞} (y : ℝ) :
    ContDiffAt ℝ k (fun t ↦ P.eval t) y :=
  P.induction_on' (fun _ _ hp hq ↦ by simpa only [eval_add] using hp.add hq) fun m c ↦ by
    simpa only [eval_monomial] using
      (contDiffAt_const.mul (contDiffAt_id.pow m) : ContDiffAt ℝ k (fun t : ℝ ↦ c * t ^ m) y)

/-- Smoothness (`C^k` for every `k`) of `oscWave ω a b n` at any `x ∈ (a, b)`. -/
theorem contDiffAt_oscWave (ω a b : ℝ) (n : ℕ) {k : WithTop ℕ∞} {x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ k (oscWave ω a b n) x := by
  have hfn : oscWave ω a b n = fun t ↦
      oscNorm ω a b n *
        (t - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) *
        (b - t) ^ (ω / 2 * (a * b ^ 2 / (b - a))) *
        (jacobiPoly ℝ (ω * (a * b ^ 2 / (b - a))) (ω * (a ^ 2 * b / (b - a))) n).eval
          ((2 * t - a - b) / (b - a)) := funext (oscWave_def ω a b n)
  rw [hfn]
  have hxa : x - a ≠ 0 := (sub_pos.mpr hx.1).ne'
  have hbx : b - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have haff : ContDiffAt ℝ k (fun t : ℝ ↦ (2 * t - a - b) / (b - a)) x :=
    (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).sub contDiffAt_const).div_const _
  exact (((contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne hxa)).mul
    ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne hbx)).mul
    ((contDiffAt_poly_eval _ _).comp x haff))

/-! ### 2. PCT Dictionary and Coordinate Change from Scarf I -/

/-- PCT coordinate change `u(x) = -arcsin((2 x - a - b) / (b - a))`. -/
noncomputable def oscPctCoord (a b x : ℝ) : ℝ :=
  -Real.arcsin ((2 * x - a - b) / (b - a))

/-- Definitional formula for `oscPctCoord`. -/
theorem oscPctCoord_def (a b x : ℝ) :
    oscPctCoord a b x = -Real.arcsin ((2 * x - a - b) / (b - a)) := rfl

/-- PCT scaling parameter `aBar = -1 / √(a b)`. -/
noncomputable def oscPctABar (a b : ℝ) : ℝ := -1 / Real.sqrt (a * b)

/-- Definitional formula for `oscPctABar`. -/
theorem oscPctABar_def (a b : ℝ) : oscPctABar a b = -1 / Real.sqrt (a * b) := rfl

/-- PCT energy shift `cBar = -ω^2 a b / 4 - 1 / (4 a b)`. -/
noncomputable def oscPctCBar (ω a b : ℝ) : ℝ := -(ω ^ 2) / 4 * (a * b) - 1 / (4 * a * b)

/-- Definitional formula for `oscPctCBar`. -/
theorem oscPctCBar_def (ω a b : ℝ) :
    oscPctCBar ω a b = -(ω ^ 2) / 4 * (a * b) - 1 / (4 * a * b) := rfl

/-- PCT wavefunction normalization factor `lam = (a b)^(-1 / 4)`. -/
noncomputable def oscPctLam (a b : ℝ) : ℝ := (a * b) ^ (-(1 / 4 : ℝ))

/-- Definitional formula for `oscPctLam`. -/
theorem oscPctLam_def (a b : ℝ) : oscPctLam a b = (a * b) ^ (-(1 / 4 : ℝ)) := rfl

/-- Scarf I parameter `A = (ω a b (a + b) / (b - a) + 1) / 2`. -/
noncomputable def oscPctA (ω a b : ℝ) : ℝ := (ω * (a * b / (b - a)) * (a + b) + 1) / 2

/-- Definitional formula for `oscPctA`. -/
theorem oscPctA_def (ω a b : ℝ) :
    oscPctA ω a b = (ω * (a * b / (b - a)) * (a + b) + 1) / 2 := rfl

/-- Scarf I parameter `B = ω a b / 2`. -/
noncomputable def oscPctB (ω a b : ℝ) : ℝ := ω * a * b / 2

/-- Definitional formula for `oscPctB`. -/
theorem oscPctB_def (ω a b : ℝ) : oscPctB ω a b = ω * a * b / 2 := rfl

/-- Equivalence between the Scarf I condition `0 < B < A - 1` and the PDM parameter condition
`0 < ω ∧ b - a < 2 ω a^2 b`. -/
theorem oscPct_scarfI_params_iff {ω a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (0 < oscPctB ω a b ∧ oscPctB ω a b < oscPctA ω a b - 1) ↔
      (0 < ω ∧ b - a < 2 * ω * a ^ 2 * b) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hab_pos : 0 < a * b := mul_pos ha hb
  rw [oscPctA_def, oscPctB_def]
  have hdiff : (ω * (a * b / (b - a)) * (a + b) + 1) / 2 - 1 - ω * a * b / 2 =
      (2 * ω * a ^ 2 * b - (b - a)) / (2 * (b - a)) := by
    field_simp [hba.ne']
    ring
  constructor
  · rintro ⟨hBpos, hBlt⟩
    have hω : 0 < ω := by
      have : 0 < ω * (a * b / 2) := by linarith
      exact pos_of_mul_pos_left this (by positivity)
    have h2 : 0 < (2 * ω * a ^ 2 * b - (b - a)) / (2 * (b - a)) := by linarith
    have hnum : 0 < 2 * ω * a ^ 2 * b - (b - a) := (div_pos_iff_of_pos_right (by positivity)).mp h2
    exact ⟨hω, by linarith⟩
  · rintro ⟨hω, hcon⟩
    have hBpos : 0 < ω * a * b / 2 := by positivity
    have hnum : 0 < (2 * ω * a ^ 2 * b - (b - a)) / (2 * (b - a)) :=
      div_pos (by linarith) (by positivity)
    exact ⟨hBpos, by linarith⟩

/-- The broader sharp Scarf I parameter bounds `0 < A`, `-(1/2) < A - B`, `-(1/2) < A + B` hold
for every `0 < ω` and `0 < a < b`. -/
theorem oscPct_scarfI_sharp_params {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) :
    0 < oscPctA ω a b ∧ -(1 / 2) < oscPctA ω a b - oscPctB ω a b ∧
      -(1 / 2) < oscPctA ω a b + oscPctB ω a b := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [oscPctA_def, oscPctB_def]
  have hsub : (ω * (a * b / (b - a)) * (a + b) + 1) / 2 - ω * a * b / 2 =
      ω * a ^ 2 * b / (b - a) + 1 / 2 := by
    field_simp [hba.ne']; ring
  have hadd : (ω * (a * b / (b - a)) * (a + b) + 1) / 2 + ω * a * b / 2 =
      ω * a * b ^ 2 / (b - a) + 1 / 2 := by
    field_simp [hba.ne']; ring
  have hA : 0 < (ω * (a * b / (b - a)) * (a + b) + 1) / 2 := by positivity
  have hp1 : 0 < ω * a ^ 2 * b / (b - a) := by positivity
  have hp2 : 0 < ω * a * b ^ 2 / (b - a) := by positivity
  exact ⟨hA, by linarith, by linarith⟩

private lemma affine_mem_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) :
    (2 * x - a - b) / (b - a) ∈ Ioo (-1 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr (hx.1.trans hx.2)
  rw [mem_Ioo, lt_div_iff₀ hba, div_lt_iff₀ hba]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma affine_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    (2 * x - a - b) / (b - a) ∈ Icc (-1 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Exact trigonometric evaluation `sin (oscPctCoord a b x) = -(2 x - a - b) / (b - a)` on
`[a, b]`. -/
theorem oscPctCoord_sin {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    Real.sin (oscPctCoord a b x) = -((2 * x - a - b) / (b - a)) := by
  have hz := affine_mem_Icc hab hx
  rw [oscPctCoord_def, Real.sin_neg, Real.sin_arcsin hz.1 hz.2]

/-- Exact cosine evaluation `cos (oscPctCoord a b x) = 2 √((x - a)(b - x)) / (b - a)` on
`[a, b]`. -/
theorem oscPctCoord_cos {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    Real.cos (oscPctCoord a b x) = 2 * Real.sqrt ((x - a) * (b - x)) / (b - a) := by
  have hz := affine_mem_Icc hab hx
  have hba : 0 < b - a := sub_pos.mpr hab
  have hprod : 0 ≤ (x - a) * (b - x) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have halg : 1 - ((2 * x - a - b) / (b - a)) ^ 2 = 4 * (x - a) * (b - x) / (b - a) ^ 2 := by
    field_simp [hba.ne']; ring
  rw [oscPctCoord_def, Real.cos_neg, Real.cos_arcsin, halg,
    show 4 * (x - a) * (b - x) / (b - a) ^ 2 = (2 ^ 2 * ((x - a) * (b - x))) / (b - a) ^ 2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num), Real.sqrt_sq hba.le]

/-- `oscPctCoord a b` maps `Ioo a b` into `Ioo (-π/2) (π/2)`. -/
theorem oscPctCoord_mem_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) :
    oscPctCoord a b x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hz : -((2 * x - a - b) / (b - a)) ∈ Ioo (-1 : ℝ) 1 := by
    have h := affine_mem_Ioo hx
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [oscPctCoord_def, ← Real.arcsin_neg]
  exact Real.sinPartialHomeomorph.map_target' hz

/-- Exact inverse coordinate formula `(a + b - (b - a) sin(oscPctCoord a b x)) / 2 = x` on
`[a, b]`. -/
private lemma inv_oscPctCoord_left {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    (a + b - (b - a) * Real.sin (oscPctCoord a b x)) / 2 = x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [oscPctCoord_sin hab hx]
  field_simp [hba.ne']
  ring

private lemma inv_oscPctCoord_right {a b y : ℝ} (hab : a < b)
    (hy : y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (a + b - (b - a) * Real.sin y) / 2 ∈ Ioo a b ∧
      oscPctCoord a b ((a + b - (b - a) * Real.sin y) / 2) = y := by
  have hs : Real.sin y ∈ Ioo (-1 : ℝ) 1 := Real.sinPartialHomeomorph.map_source' hy
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmem : (a + b - (b - a) * Real.sin y) / 2 ∈ Ioo a b :=
    ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
  refine ⟨hmem, ?_⟩
  rw [oscPctCoord_def, show (2 * ((a + b - (b - a) * Real.sin y) / 2) - a - b) / (b - a) =
      -Real.sin y by field_simp [hba.ne']; ring,
    Real.arcsin_neg, neg_neg, Real.arcsin_sin hy.1.le hy.2.le]

/-- Injectivity of `oscPctCoord a b` on `(a, b)`. -/
theorem oscPctCoord_injOn (a b : ℝ) (hab : a < b) : InjOn (oscPctCoord a b) (Ioo a b) := by
  intro x hx y hy hxy
  have h1 := inv_oscPctCoord_left hab (Ioo_subset_Icc_self hx)
  have h2 := inv_oscPctCoord_left hab (Ioo_subset_Icc_self hy)
  rw [← h1, ← h2, hxy]

/-- Surjective image `oscPctCoord a b '' (a, b) = (-π/2, π/2)`. -/
theorem oscPctCoord_image_Ioo {a b : ℝ} (hab : a < b) :
    oscPctCoord a b '' Ioo a b = Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact oscPctCoord_mem_Ioo hx
  · intro hy
    obtain ⟨hx, hux⟩ := inv_oscPctCoord_right hab hy
    exact ⟨_, hx, hux⟩

/-- Pointwise derivative `u'(x) = aBar √(M(x))` on `(a, b)` for `0 < a < b`. -/
theorem hasDerivAt_oscPctCoord {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) :
    HasDerivAt (oscPctCoord a b) (oscPctABar a b * Real.sqrt (oscMass a b x)) x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hx1 : 0 < x - a := sub_pos.mpr hx.1
  have hx2 : 0 < b - x := sub_pos.mpr hx.2
  have hb : 0 < b := ha.trans hab
  have haff : HasDerivAt (fun t : ℝ ↦ (2 * t - a - b) / (b - a)) (2 / (b - a)) x := by
    refine ((((hasDerivAt_id' x).const_mul 2).sub_const a).sub_const b).div_const (b - a)
      |>.congr_deriv ?_
    ring
  have h1z : 1 - ((2 * x - a - b) / (b - a)) ^ 2 = 4 * (x - a) * (b - x) / (b - a) ^ 2 := by
    field_simp [hba.ne']; ring
  have hsqrt_eq : Real.sqrt (1 - ((2 * x - a - b) / (b - a)) ^ 2) =
      2 * Real.sqrt ((x - a) * (b - x)) / (b - a) := by
    rw [h1z,
      show 4 * (x - a) * (b - x) / (b - a) ^ 2 =
          (2 ^ 2 * ((x - a) * (b - x))) / (b - a) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num), Real.sqrt_sq hba.le]
  have hz := affine_mem_Ioo hx
  have harc := ((Real.hasDerivAt_arcsin hz.1.ne' hz.2.ne).comp x haff).neg
  have hmass : Real.sqrt (oscMass a b x) = Real.sqrt (a * b) / Real.sqrt ((x - a) * (b - x)) := by
    rw [oscMass_def, Real.sqrt_div (mul_pos ha hb).le]
  have hprod_ne : Real.sqrt ((x - a) * (b - x)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hx1 hx2)).ne'
  have hab_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  refine harc.congr_deriv ?_
  rw [hsqrt_eq, oscPctABar_def, hmass]
  field_simp [hba.ne', hprod_ne, hab_ne]

/-- Smoothness (`C^k` for every `k`) of `oscPctCoord a b` at `x ∈ (a, b)`. -/
theorem contDiffAt_oscPctCoord (a b : ℝ) {k : WithTop ℕ∞} {x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ k (oscPctCoord a b) x := by
  have hfn : oscPctCoord a b = fun t ↦ -Real.arcsin ((2 * t - a - b) / (b - a)) :=
    funext (oscPctCoord_def a b)
  have hz := affine_mem_Ioo hx
  have haff : ContDiffAt ℝ k (fun t : ℝ ↦ (2 * t - a - b) / (b - a)) x :=
    (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).sub contDiffAt_const).div_const _
  rw [hfn]
  exact ((Real.contDiffAt_arcsin hz.1.ne' hz.2.ne).comp x haff).neg

/-- Explicit primitive of `√(M(x))` on `(a, b)`:
`∫ t in ((a + b) / 2)..x, √(oscMass a b t) = √(a b) arcsin((2 x - a - b) / (b - a))`. -/
theorem intervalIntegral_sqrt_oscMass {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) :
    ∫ t in ((a + b) / 2)..x, Real.sqrt (oscMass a b t) =
      Real.sqrt (a * b) * Real.arcsin ((2 * x - a - b) / (b - a)) := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hsub : uIcc ((a + b) / 2) x ⊆ Ioo a b := fun t ht ↦
    ⟨lt_of_lt_of_le (lt_min hmid.1 hx.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hmid.2 hx.2)⟩
  have hsq_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha (ha.trans hab))).ne'
  let F : ℝ → ℝ := fun t ↦ Real.sqrt (a * b) * Real.arcsin ((2 * t - a - b) / (b - a))
  have hF_deriv : ∀ t ∈ uIcc ((a + b) / 2) x, HasDerivAt F (Real.sqrt (oscMass a b t)) t := by
    intro t ht
    have hF_eq : F = fun s ↦ -Real.sqrt (a * b) * oscPctCoord a b s := by
      ext s; simp only [F, oscPctCoord_def]; ring
    rw [hF_eq]
    refine ((hasDerivAt_oscPctCoord ha hab (hsub ht)).const_mul (-Real.sqrt (a * b))).congr_deriv ?_
    rw [oscPctABar_def]
    field_simp [hsq_ne]
  have hcont : ContinuousOn (fun t ↦ Real.sqrt (oscMass a b t)) (uIcc ((a + b) / 2) x) := by
    intro t ht
    exact ((contDiffAt_oscMass a b (k := 0) (hsub ht)).continuousAt.sqrt).continuousWithinAt
  have hint : IntervalIntegrable (fun t ↦ Real.sqrt (oscMass a b t)) volume ((a + b) / 2) x :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  have hF0 : F ((a + b) / 2) = 0 := by
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hz : (2 * ((a + b) / 2) - a - b) / (b - a) = 0 := by field_simp [hba]; ring
    simp [F, hz]
  simpa only [F, hF0, sub_zero] using hftc

/-- Integral representation of the PCT coordinate `oscPctCoord a b x` on `(a, b)`:
`oscPctABar a b * ∫ t in ((a + b) / 2)..x, √(oscMass a b t) = oscPctCoord a b x`. -/
theorem oscPctCoord_eq_integral_sqrt_oscMass {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Ioo a b) :
    oscPctABar a b * ∫ t in ((a + b) / 2)..x, Real.sqrt (oscMass a b t) =
      oscPctCoord a b x := by
  have hsq_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha (ha.trans hab))).ne'
  rw [intervalIntegral_sqrt_oscMass ha hab hx, oscPctABar_def, oscPctCoord_def]
  field_simp [hsq_ne]

/-! ### 3. PCT Equivalence of Potentials, Energies, Normalizations, and Wavefunctions -/

/-- Exact potential matching under PCT:
`pctPotential (oscMass a b) (scarfIPotential (oscPctA ω a b) (oscPctB ω a b)) (oscPctCoord a b)
  (oscPctABar a b) (oscPctCBar ω a b) x = oscPotential ω a b x`. -/
theorem pctPotential_osc_eq {ω a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) :
    pctPotential (oscMass a b) (scarfIPotential (oscPctA ω a b) (oscPctB ω a b))
        (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) x =
      oscPotential ω a b x := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hx1 : x - a ≠ 0 := (sub_pos.mpr hx.1).ne'
  have hx2 : b - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hcos_sq : Real.cos (oscPctCoord a b x) ^ 2 = 4 * (x - a) * (b - x) / (b - a) ^ 2 := by
    rw [Real.cos_sq', oscPctCoord_sin hab (Ioo_subset_Icc_self hx)]
    field_simp [hba.ne']; ring
  rw [pctPotential_def, scarfIPotential_def, oscMass_pctMassPotential ha.ne' hb.ne' hx,
    oscPctCoord_sin hab (Ioo_subset_Icc_self hx), hcos_sq, oscPctA_def, oscPctB_def,
    oscPctABar_def, oscPctCBar_def, oscPotential_def]
  have hsqab : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have hsqab_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  rw [div_pow, neg_one_sq, hsqab]
  field_simp [ha.ne', hb.ne', hba.ne', hx1, hx2, hsqab_ne]
  ring

/-- Exact energy matching under PCT: `aBar^2 * ε_n + cBar = E_n`. -/
theorem oscPctABar_sq_mul_scarfIEnergy_add_cBar_eq (ω : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (n : ℕ) :
    oscPctABar a b ^ 2 * scarfIEnergy (oscPctA ω a b) n + oscPctCBar ω a b =
      oscEnergy ω a b n := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [oscPctABar_def, scarfIEnergy_def, oscPctA_def, oscPctCBar_def, oscEnergy_def, div_pow,
    neg_one_sq, Real.sq_sqrt (mul_pos ha hb).le]
  field_simp [ha.ne', hb.ne', hba.ne']
  ring

private lemma oscPctLam_mul_ab_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    oscPctLam a b * (a * b) ^ (1 / 4 : ℝ) = 1 := by
  rw [oscPctLam_def, ← Real.rpow_add (mul_pos ha hb), neg_add_cancel, Real.rpow_zero]

private lemma oscPctLam_sq_eq_abs_oscPctABar {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    oscPctLam a b ^ 2 = |oscPctABar a b| := by
  have hab : 0 < a * b := mul_pos ha hb
  rw [oscPctLam_def, oscPctABar_def, abs_div, abs_neg, abs_one,
    abs_of_pos (Real.sqrt_pos.mpr hab), Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hab.le, show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hab.le, (one_div _).symm]

/-- Exact normalization matching under PCT for `λ = (a b)^(-1/4)`:
`oscNorm ω a b n = λ * scarfINorm A B n * (a b)^(1/4) * (2 / (b - a))^A`. -/
theorem oscNorm_eq_pct_scarfINorm {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    oscNorm ω a b n =
      oscPctLam a b * scarfINorm (oscPctA ω a b) (oscPctB ω a b) n * (a * b) ^ (1 / 4 : ℝ) *
        (2 / (b - a)) ^ oscPctA ω a b := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨hA, hAB₁, hAB₂⟩ := oscPct_scarfI_sharp_params hω ha hab
  have hlhs : 0 ≤ oscNorm ω a b n := (oscNorm_pos hω ha hab n).le
  have hrhs : 0 ≤ oscPctLam a b * scarfINorm (oscPctA ω a b) (oscPctB ω a b) n *
      (a * b) ^ (1 / 4 : ℝ) * (2 / (b - a)) ^ oscPctA ω a b := by
    have hlam : oscPctLam a b * (a * b) ^ (1 / 4 : ℝ) = 1 := oscPctLam_mul_ab_rpow ha hb
    calc 0 ≤ scarfINorm (oscPctA ω a b) (oscPctB ω a b) n * (2 / (b - a)) ^ oscPctA ω a b :=
          mul_nonneg (scarfINorm_pos hA hAB₁ hAB₂ n).le (Real.rpow_nonneg (by positivity) _)
      _ = _ := by
          linear_combination -((scarfINorm (oscPctA ω a b) (oscPctB ω a b) n *
            (2 / (b - a)) ^ oscPctA ω a b) * hlam)
  refine (sq_eq_sq₀ hlhs hrhs).mp ?_
  have hlam : oscPctLam a b * (a * b) ^ (1 / 4 : ℝ) = 1 := oscPctLam_mul_ab_rpow ha hb
  have hsq_eq : (oscPctLam a b * scarfINorm (oscPctA ω a b) (oscPctB ω a b) n *
      (a * b) ^ (1 / 4 : ℝ) * (2 / (b - a)) ^ oscPctA ω a b) ^ 2 =
      scarfINorm (oscPctA ω a b) (oscPctB ω a b) n ^ 2 *
        (2 / (b - a)) ^ (2 * oscPctA ω a b) := by
    have hrpow : ((2 / (b - a)) ^ oscPctA ω a b) ^ 2 = (2 / (b - a)) ^ (2 * oscPctA ω a b) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm]
    calc (oscPctLam a b * scarfINorm (oscPctA ω a b) (oscPctB ω a b) n * (a * b) ^ (1 / 4 : ℝ) *
          (2 / (b - a)) ^ oscPctA ω a b) ^ 2
        = (oscPctLam a b * (a * b) ^ (1 / 4 : ℝ)) ^ 2 *
            scarfINorm (oscPctA ω a b) (oscPctB ω a b) n ^ 2 *
            ((2 / (b - a)) ^ oscPctA ω a b) ^ 2 := by ring
      _ = _ := by rw [hlam, one_pow, one_mul, hrpow]
  rw [oscNorm_sq hω ha hab n, hsq_eq, scarfINorm_sq hA hAB₁ hAB₂ n,
    Real.div_rpow (by norm_num) hba.le]
  have h2A : 2 * oscPctA ω a b = ω * a * b * (a + b) / (b - a) + 1 := by
    rw [oscPctA_def]; field_simp [hba.ne']
  have h2An : 2 * oscPctA ω a b + (n : ℝ) = ω * a * b * (a + b) / (b - a) + n + 1 := by
    linear_combination h2A
  have h2A2n : 2 * oscPctA ω a b + 2 * (n : ℝ) = ω * a * b * (a + b) / (b - a) + 2 * n + 1 := by
    linear_combination h2A
  have hAmB : oscPctA ω a b - oscPctB ω a b + n + 1 / 2 = ω * (a ^ 2 * b) / (b - a) + n + 1 := by
    rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring
  have hApB : oscPctA ω a b + oscPctB ω a b + n + 1 / 2 = ω * (a * b ^ 2) / (b - a) + n + 1 := by
    rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring
  rw [h2A2n, h2An, h2A, hAmB, hApB]
  have h2pow : (2 : ℝ) ^ (ω * a * b * (a + b) / (b - a) + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos two_pos _).ne'
  have hbapow : (b - a) ^ (ω * a * b * (a + b) / (b - a) + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos hba _).ne'
  have hG1 : Real.Gamma (ω * (a * b ^ 2) / (b - a) + n + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (ω * (a ^ 2 * b) / (b - a) + n + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [h2pow, hbapow, hG1, hG2]

/-- Exact wavefunction matching under PCT up to the alternating sign factor `(-1)^n`:
`pctWave (oscMass a b) (scarfIWave (oscPctA ω a b) (oscPctB ω a b) n) (oscPctCoord a b)
  (oscPctLam a b) x = (-1)^n * oscWave ω a b n x`. -/
theorem pctWave_scarfIWave_eq_oscWave {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (n : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) :
    pctWave (oscMass a b) (scarfIWave (oscPctA ω a b) (oscPctB ω a b) n) (oscPctCoord a b)
        (oscPctLam a b) x =
      (-1 : ℝ) ^ n * oscWave ω a b n x := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hx1 : 0 < x - a := sub_pos.mpr hx.1
  have hx2 : 0 < b - x := sub_pos.mpr hx.2
  have hM : oscMass a b x ^ (1 / 4 : ℝ) =
      (a * b) ^ (1 / 4 : ℝ) * (x - a) ^ (-(1 / 4 : ℝ)) * (b - x) ^ (-(1 / 4 : ℝ)) := by
    rw [oscMass_def, Real.div_rpow (mul_pos ha hb).le (mul_pos hx1 hx2).le,
      Real.mul_rpow hx1.le hx2.le, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hx1.le,
      ← Real.rpow_neg hx2.le, mul_assoc]
  have hs_sub : 1 - Real.sin (oscPctCoord a b x) = 2 * (x - a) / (b - a) := by
    rw [oscPctCoord_sin hab (Ioo_subset_Icc_self hx)]
    field_simp [hba.ne']; ring
  have hs_add : 1 + Real.sin (oscPctCoord a b x) = 2 * (b - x) / (b - a) := by
    rw [oscPctCoord_sin hab (Ioo_subset_Icc_self hx)]
    field_simp [hba.ne']; ring
  have hp1 : (1 - Real.sin (oscPctCoord a b x)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) =
      (2 / (b - a)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
        (x - a) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) := by
    rw [hs_sub, show 2 * (x - a) / (b - a) = (2 / (b - a)) * (x - a) by ring,
      Real.mul_rpow (by positivity) hx1.le]
  have hp2 : (1 + Real.sin (oscPctCoord a b x)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) =
      (2 / (b - a)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) *
        (b - x) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) := by
    rw [hs_add, show 2 * (b - x) / (b - a) = (2 / (b - a)) * (b - x) by ring,
      Real.mul_rpow (by positivity) hx2.le]
  have hp2ba : (2 / (b - a)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
      (2 / (b - a)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) = (2 / (b - a)) ^ oscPctA ω a b := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  have hxa_exp : -(1 / 4 : ℝ) + (oscPctA ω a b - oscPctB ω a b) / 2 =
      ω / 2 * (a ^ 2 * b / (b - a)) := by
    rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring
  have hbx_exp : -(1 / 4 : ℝ) + (oscPctA ω a b + oscPctB ω a b) / 2 =
      ω / 2 * (a * b ^ 2 / (b - a)) := by
    rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring
  have hxa : (x - a) ^ (-(1 / 4 : ℝ)) * (x - a) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) =
      (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) := by
    rw [← Real.rpow_add hx1, hxa_exp]
  have hbx : (b - x) ^ (-(1 / 4 : ℝ)) * (b - x) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) =
      (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) := by
    rw [← Real.rpow_add hx2, hbx_exp]
  have hjac : (jacobiPoly ℝ (oscPctA ω a b - oscPctB ω a b - 1 / 2)
        (oscPctA ω a b + oscPctB ω a b - 1 / 2) n).eval (Real.sin (oscPctCoord a b x)) =
      (-1 : ℝ) ^ n * (jacobiPoly ℝ (ω * (a * b ^ 2 / (b - a))) (ω * (a ^ 2 * b / (b - a))) n).eval
        ((2 * x - a - b) / (b - a)) := by
    rw [oscPctCoord_sin hab (Ioo_subset_Icc_self hx), jacobiPoly_eval_neg]
    have hα : oscPctA ω a b + oscPctB ω a b - 1 / 2 = ω * (a * b ^ 2 / (b - a)) := by
      rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring
    have hβ : oscPctA ω a b - oscPctB ω a b - 1 / 2 = ω * (a ^ 2 * b / (b - a)) := by
      rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring
    rw [hα, hβ]
  rw [pctWave_def, scarfIWave_def, scarfIGround_def, hM, hp1, hp2, hjac,
    oscWave_def, oscNorm_eq_pct_scarfINorm hω ha hab n]
  calc oscPctLam a b *
        ((a * b) ^ (1 / 4 : ℝ) * (x - a) ^ (-(1 / 4 : ℝ)) * (b - x) ^ (-(1 / 4 : ℝ))) *
        (scarfINorm (oscPctA ω a b) (oscPctB ω a b) n *
          ((2 / (b - a)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
            (x - a) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
            ((2 / (b - a)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) *
              (b - x) ^ ((oscPctA ω a b + oscPctB ω a b) / 2))) *
          ((-1 : ℝ) ^ n * (jacobiPoly ℝ (ω * (a * b ^ 2 / (b - a)))
            (ω * (a ^ 2 * b / (b - a))) n).eval ((2 * x - a - b) / (b - a))))
      = (-1 : ℝ) ^ n *
          ((oscPctLam a b * scarfINorm (oscPctA ω a b) (oscPctB ω a b) n * (a * b) ^ (1 / 4 : ℝ) *
            ((2 / (b - a)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
              (2 / (b - a)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2))) *
            ((x - a) ^ (-(1 / 4 : ℝ)) * (x - a) ^ ((oscPctA ω a b - oscPctB ω a b) / 2)) *
            ((b - x) ^ (-(1 / 4 : ℝ)) * (b - x) ^ ((oscPctA ω a b + oscPctB ω a b) / 2)) *
            (jacobiPoly ℝ (ω * (a * b ^ 2 / (b - a))) (ω * (a ^ 2 * b / (b - a))) n).eval
              ((2 * x - a - b) / (b - a))) := by ring
    _ = _ := by rw [hp2ba, hxa, hbx]

/-! ### 4. PDM Schrödinger Equation, Infinite Walls, Boundary Vanishing, and `L²` Spectral Theory -/

/-- **Main PDM Schrödinger Eigenvalue Theorem**:
for `0 < ω`, `0 < a < b`, `n : ℕ`, and `x ∈ (a, b)`, `oscWave ω a b n` solves the BenDaniel–Duke
PDM Schrödinger equation with mass `oscMass a b`, potential `oscPotential ω a b`, and eigenvalue
`oscEnergy ω a b n`. -/
theorem pdmSchrodingerOp_oscWave {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (n : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) :
    pdmSchrodingerOp (oscMass a b) (oscPotential ω a b) (oscWave ω a b n) x =
      oscEnergy ω a b n * oscWave ω a b n x := by
  have hMcd : ContDiffAt ℝ 2 (oscMass a b) x := contDiffAt_oscMass a b hx
  have hMpos : 0 < oscMass a b x := oscMass_pos ha hab hx
  have hucd : ContDiffAt ℝ 2 (oscPctCoord a b) x := contDiffAt_oscPctCoord a b hx
  have hdu : deriv (oscPctCoord a b) =ᶠ[𝓝 x]
      fun t ↦ oscPctABar a b * Real.sqrt (oscMass a b t) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ (hasDerivAt_oscPctCoord ha hab ht).deriv
  have hu_mem : oscPctCoord a b x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := oscPctCoord_mem_Ioo hx
  have hφcd : ContDiffAt ℝ 2 (scarfIWave (oscPctA ω a b) (oscPctB ω a b) n) (oscPctCoord a b x) :=
    contDiffAt_scarfIWave _ _ n hu_mem
  have heig_scarf : schrodingerOp (scarfIPotential (oscPctA ω a b) (oscPctB ω a b))
      (scarfIWave (oscPctA ω a b) (oscPctB ω a b) n) (oscPctCoord a b x) =
      scarfIEnergy (oscPctA ω a b) n *
        scarfIWave (oscPctA ω a b) (oscPctB ω a b) n (oscPctCoord a b x) :=
    schrodingerOp_scarfIWave _ _ n hu_mem
  have hpct := pdmSchrodingerOp_pctWave_eigen hMcd hMpos hucd hdu hφcd heig_scarf
    (cBar := oscPctCBar ω a b) (lam := oscPctLam a b)
  rw [oscPctABar_sq_mul_scarfIEnergy_add_cBar_eq ω ha hab n] at hpct
  have hpot_ev : pctPotential (oscMass a b) (scarfIPotential (oscPctA ω a b) (oscPctB ω a b))
      (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) =ᶠ[𝓝 x] oscPotential ω a b :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ pctPotential_osc_eq ha hab ht
  have hwave_ev : pctWave (oscMass a b) (scarfIWave (oscPctA ω a b) (oscPctB ω a b) n)
      (oscPctCoord a b) (oscPctLam a b) =ᶠ[𝓝 x]
      fun t ↦ (-1 : ℝ) ^ n * oscWave ω a b n t :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦
      pctWave_scarfIWave_eq_oscWave hω ha hab n ht
  rw [pdmSchrodingerOp_congr EventuallyEq.rfl hpot_ev hwave_ev, pdmSchrodingerOp_const_mul,
    hwave_ev.eq_of_nhds] at hpct
  exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))
    (by linear_combination hpct)

/-- Infinite-wall singularity of `oscPotential ω a b` at the left wall `x → a⁺`
(`ω ≠ 0`, `0 < a < b`). -/
theorem tendsto_oscPotential_atTop_right {ω a b : ℝ} (hω : ω ≠ 0) (ha : 0 < a) (hab : a < b) :
    Tendsto (oscPotential ω a b) (𝓝[>] a) atTop := by
  have hb : 0 < b := ha.trans hab
  have hnum : Tendsto (fun x : ℝ ↦ a * b * ω ^ 2 * x ^ 2) (𝓝[>] a) (𝓝 (a * b * ω ^ 2 * a ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hden0 : Tendsto (fun x : ℝ ↦ 4 * (x - a) * (b - x)) (𝓝[>] a) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ 4 * (x - a) * (b - x)) (𝓝 a) (𝓝 (4 * (a - a) * (b - a))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).mul
        (continuous_const.sub continuous_id)).continuousAt.tendsto
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hden_pos : ∀ᶠ x in 𝓝[>] a, 0 < 4 * (x - a) * (b - x) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab)] with x hxa hxb
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hxa)) (sub_pos.mpr hxb)
  have hinv : Tendsto (fun x : ℝ ↦ (4 * (x - a) * (b - x))⁻¹) (𝓝[>] a) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0
      hden_pos)
  rw [show oscPotential ω a b = fun x ↦ a * b * ω ^ 2 * x ^ 2 * (4 * (x - a) * (b - x))⁻¹ from
    funext fun x ↦ by rw [oscPotential_def, div_eq_mul_inv]]
  exact hnum.pos_mul_atTop (by positivity : 0 < a * b * ω ^ 2 * a ^ 2) hinv

/-- Infinite-wall singularity of `oscPotential ω a b` at the right wall `x → b⁻`
(`ω ≠ 0`, `0 < a < b`). -/
theorem tendsto_oscPotential_atTop_left {ω a b : ℝ} (hω : ω ≠ 0) (ha : 0 < a) (hab : a < b) :
    Tendsto (oscPotential ω a b) (𝓝[<] b) atTop := by
  have hb : 0 < b := ha.trans hab
  have hnum : Tendsto (fun x : ℝ ↦ a * b * ω ^ 2 * x ^ 2) (𝓝[<] b) (𝓝 (a * b * ω ^ 2 * b ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hden0 : Tendsto (fun x : ℝ ↦ 4 * (x - a) * (b - x)) (𝓝[<] b) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ 4 * (x - a) * (b - x)) (𝓝 b) (𝓝 (4 * (b - a) * (b - b))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).mul
        (continuous_const.sub continuous_id)).continuousAt.tendsto
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hden_pos : ∀ᶠ x in 𝓝[<] b, 0 < 4 * (x - a) * (b - x) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with x hxa hxb
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hxa)) (sub_pos.mpr hxb)
  have hinv : Tendsto (fun x : ℝ ↦ (4 * (x - a) * (b - x))⁻¹) (𝓝[<] b) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0
      hden_pos)
  rw [show oscPotential ω a b = fun x ↦ a * b * ω ^ 2 * x ^ 2 * (4 * (x - a) * (b - x))⁻¹ from
    funext fun x ↦ by rw [oscPotential_def, div_eq_mul_inv]]
  exact hnum.pos_mul_atTop (by positivity : 0 < a * b * ω ^ 2 * b ^ 2) hinv

private lemma continuous_oscWave {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    Continuous (oscWave ω a b n) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hp1 : 0 < ω / 2 * (a ^ 2 * b / (b - a)) := by positivity
  have hp2 : 0 < ω / 2 * (a * b ^ 2 / (b - a)) := by positivity
  have hfn : oscWave ω a b n = fun x ↦ oscNorm ω a b n *
      (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) *
      (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) *
      (jacobiPoly ℝ (ω * (a * b ^ 2 / (b - a))) (ω * (a ^ 2 * b / (b - a))) n).eval
        ((2 * x - a - b) / (b - a)) := funext (oscWave_def ω a b n)
  rw [hfn]
  exact ((continuous_const.mul
      ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hp1.le)).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp2.le)).mul
    ((jacobiPoly _ _ _ _).continuous.comp
      ((((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const).div_const
        _))

/-- Dirichlet boundary vanishing `ψ_n(x) → 0` as `x → a` (in particular as `x → a⁺`) for
`0 < ω` and `0 < a < b`. -/
theorem tendsto_oscWave_right {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    Tendsto (oscWave ω a b n) (𝓝 a) (𝓝 0) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hp1 : ω / 2 * (a ^ 2 * b / (b - a)) ≠ 0 :=
    (by positivity : 0 < ω / 2 * (a ^ 2 * b / (b - a))).ne'
  have hval : oscWave ω a b n a = 0 := by
    rw [oscWave_def, sub_self, Real.zero_rpow hp1, mul_zero, zero_mul, zero_mul]
  simpa [hval] using ((continuous_oscWave hω ha hab n).continuousAt (x := a)).tendsto

/-- Dirichlet boundary vanishing `ψ_n(x) → 0` as `x → b` (in particular as `x → b⁻`) for
`0 < ω` and `0 < a < b`. -/
theorem tendsto_oscWave_left {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    Tendsto (oscWave ω a b n) (𝓝 b) (𝓝 0) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hp2 : ω / 2 * (a * b ^ 2 / (b - a)) ≠ 0 :=
    (by positivity : 0 < ω / 2 * (a * b ^ 2 / (b - a))).ne'
  have hval : oscWave ω a b n b = 0 := by
    rw [oscWave_def, sub_self, Real.zero_rpow hp2, mul_zero, zero_mul]
  simpa [hval] using ((continuous_oscWave hω ha hab n).continuousAt (x := b)).tendsto

private lemma oscWave_mul_eq_pctWave_mul {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (m n : ℕ) :
    EqOn (fun x ↦ oscWave ω a b m x * oscWave ω a b n x)
      (fun x ↦ ((-1 : ℝ) ^ m * (-1 : ℝ) ^ n) *
        (pctWave (oscMass a b) (scarfIWave (oscPctA ω a b) (oscPctB ω a b) m)
          (oscPctCoord a b) (oscPctLam a b) x *
        pctWave (oscMass a b) (scarfIWave (oscPctA ω a b) (oscPctB ω a b) n)
          (oscPctCoord a b) (oscPctLam a b) x))
      (Ioo a b) := by
  intro x hx
  dsimp only
  rw [pctWave_scarfIWave_eq_oscWave hω ha hab m hx, pctWave_scarfIWave_eq_oscWave hω ha hab n hx]
  have hm : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  have hn : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc oscWave ω a b m x * oscWave ω a b n x
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (oscWave ω a b m x * oscWave ω a b n x) := by rw [hm, hn, one_mul, one_mul]
    _ = _ := by ring

/-- Integrability of `x ↦ oscWave ω a b m x * oscWave ω a b n x` on `(a, b)` for `0 < ω` and
`0 < a < b`. -/
theorem integrableOn_oscWave_mul {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (m n : ℕ) :
    IntegrableOn (fun x ↦ oscWave ω a b m x * oscWave ω a b n x) (Ioo a b) := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨_, hAB₁, hAB₂⟩ := oscPct_scarfI_sharp_params hω ha hab
  have haBar_ne : oscPctABar a b ≠ 0 := by
    rw [oscPctABar_def]
    exact div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  have hlam_ne : oscPctLam a b ≠ 0 := by
    rw [oscPctLam_def]
    exact (Real.rpow_pos_of_pos (mul_pos ha hb) _).ne'
  have hint_pct : IntegrableOn
      (fun x ↦ pctWave (oscMass a b) (scarfIWave (oscPctA ω a b) (oscPctB ω a b) m)
          (oscPctCoord a b) (oscPctLam a b) x *
        pctWave (oscMass a b) (scarfIWave (oscPctA ω a b) (oscPctB ω a b) n)
          (oscPctCoord a b) (oscPctLam a b) x)
      (Ioo a b) := by
    rw [integrableOn_pctWave_mul_iff haBar_ne hlam_ne (fun _ hx ↦ oscMass_pos ha hab hx)
      (fun _ hx ↦ (hasDerivAt_oscPctCoord ha hab hx).hasDerivWithinAt)
      (oscPctCoord_injOn a b hab), oscPctCoord_image_Ioo hab]
    exact integrableOn_scarfIWave_mul hAB₁ hAB₂ m n
  exact IntegrableOn.congr_fun (hint_pct.const_mul ((-1 : ℝ) ^ m * (-1 : ℝ) ^ n))
    (oscWave_mul_eq_pctWave_mul hω ha hab m n).symm measurableSet_Ioo

/-- **Exact `L²(a, b)` orthonormality** of `oscWave` for `0 < ω` and `0 < a < b`:
`∫ x in Ioo a b, ψ_m(x) ψ_n(x) = δ_{mn}`. -/
theorem integral_oscWave_mul_Ioo {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (m n : ℕ) :
    ∫ x in Ioo a b, oscWave ω a b m x * oscWave ω a b n x = if m = n then 1 else 0 := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨hA, hAB₁, hAB₂⟩ := oscPct_scarfI_sharp_params hω ha hab
  have haBar_ne : oscPctABar a b ≠ 0 := by
    rw [oscPctABar_def]
    exact div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  rw [setIntegral_congr_fun measurableSet_Ioo (oscWave_mul_eq_pctWave_mul hω ha hab m n),
    integral_const_mul,
    pct_orthonormal_transfer haBar_ne (fun _ hx ↦ oscMass_pos ha hab hx)
      (fun _ hx ↦ (hasDerivAt_oscPctCoord ha hab hx).hasDerivWithinAt)
      (oscPctCoord_injOn a b hab) (oscPctCoord_image_Ioo hab)
      (oscPctLam_sq_eq_abs_oscPctABar ha hb),
    integral_scarfIWave_mul_Ioo hA hAB₁ hAB₂ m n]
  split_ifs with hmn
  · subst hmn
    rw [← mul_pow]; norm_num
  · rw [mul_zero]

/-- Interval-integral form of `L²(a, b)` orthonormality of `oscWave` for `0 < ω` and
`0 < a < b`. -/
theorem intervalIntegral_oscWave_mul {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (m n : ℕ) :
    ∫ x in a..b, oscWave ω a b m x * oscWave ω a b n x = if m = n then 1 else 0 := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_oscWave_mul_Ioo hω ha hab m n]

/-- **Completeness of `oscWave` in `L²(a, b)`**: for `0 < ω` and `0 < a < b`, any
`f ∈ L²(a, b)` orthogonal to every `oscWave ω a b n` vanishes Lebesgue-almost everywhere on
`(a, b)`. -/
theorem ae_eq_zero_on_Ioo_of_forall_integral_oscWave_mul_eq_zero {ω a b : ℝ} (hω : 0 < ω)
    (ha : 0 < a) (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hzero : ∀ n : ℕ, ∫ x in Ioo a b, f x * oscWave ω a b n x = 0) :
    f =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨hA, hAB₁, hAB₂⟩ := oscPct_scarfI_sharp_params hω ha hab
  let S := Ioo a b
  let T := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let xOfU : ℝ → ℝ := fun y ↦ (a + b - (b - a) * Real.sin y) / 2
  have hxOfU_mem : ∀ {y : ℝ}, y ∈ T → xOfU y ∈ S := fun hy ↦ (inv_oscPctCoord_right hab hy).1
  have hu_xOfU : ∀ {y : ℝ}, y ∈ T → oscPctCoord a b (xOfU y) = y :=
    fun hy ↦ (inv_oscPctCoord_right hab hy).2
  let g : ℝ → ℝ := fun y ↦
    f (xOfU y) / (oscPctLam a b * oscMass a b (xOfU y) ^ (1 / 4 : ℝ))
  have haBar_ne : oscPctABar a b ≠ 0 := by
    rw [oscPctABar_def]
    exact div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  have hlam_ne : oscPctLam a b ≠ 0 := by
    rw [oscPctLam_def]
    exact (Real.rpow_pos_of_pos (mul_pos ha hb) _).ne'
  have hdu_within : ∀ x ∈ S, HasDerivWithinAt (oscPctCoord a b)
      (oscPctABar a b * Real.sqrt (oscMass a b x)) S x := fun _ hx ↦
    (hasDerivAt_oscPctCoord ha hab hx).hasDerivWithinAt
  have h_diff_u : DifferentiableOn ℝ (oscPctCoord a b) S := fun x hx ↦
    (hasDerivAt_oscPctCoord ha hab hx).differentiableAt.differentiableWithinAt
  have hxOfU_cont : Continuous xOfU :=
    ((continuous_const.sub (continuous_const.mul Real.continuous_sin)).div_const 2)
  have hg_meas : AEStronglyMeasurable g (volume.restrict T) := by
    let f₀ : ℝ → ℝ := hf.aestronglyMeasurable.mk f
    have hae_f : f =ᵐ[volume.restrict S] f₀ := hf.aestronglyMeasurable.ae_eq_mk
    dsimp only [S] at hae_f
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae_f
    simp only [not_imp] at hae_f
    have hnull_img : volume (oscPctCoord a b '' {x | x ∈ S ∧ f x ≠ f₀ x}) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (h_diff_u.mono fun _ hx ↦ hx.1) hae_f
    have hsub : {y | y ∈ T ∧ f (xOfU y) ≠ f₀ (xOfU y)} ⊆
        oscPctCoord a b '' {x | x ∈ S ∧ f x ≠ f₀ x} := by
      rintro y ⟨hyT, hyne⟩
      exact ⟨xOfU y, ⟨hxOfU_mem hyT, hyne⟩, hu_xOfU hyT⟩
    have hae_comp : (fun y ↦ f (xOfU y)) =ᵐ[volume.restrict T] fun y ↦ f₀ (xOfU y) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]
      simp only [not_imp]
      exact measure_mono_null hsub hnull_img
    have hf₀_meas : AEStronglyMeasurable (fun y ↦ f₀ (xOfU y)) (volume.restrict T) :=
      (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
        hxOfU_cont.measurable).stronglyMeasurable.aestronglyMeasurable
    have hcomp_meas : AEStronglyMeasurable (fun y ↦ f (xOfU y)) (volume.restrict T) :=
      hf₀_meas.congr hae_comp.symm
    have hden_meas : Measurable (fun y ↦ oscPctLam a b * oscMass a b (xOfU y) ^ (1 / 4 : ℝ)) := by
      have hM : Measurable (oscMass a b) := by
        have hm_fn : oscMass a b = fun x ↦ a * b / ((x - a) * (b - x)) := funext (oscMass_def a b)
        rw [hm_fn]
        exact measurable_const.div
          ((measurable_id.sub measurable_const).mul (measurable_const.sub measurable_id))
      exact measurable_const.mul ((hM.comp hxOfU_cont.measurable).pow_const _)
    have hg_eq : g = fun y ↦ f (xOfU y) * (oscPctLam a b * oscMass a b (xOfU y) ^ (1 / 4 : ℝ))⁻¹ :=
      funext fun _ ↦ div_eq_mul_inv _ _
    rw [hg_eq]
    exact hcomp_meas.mul hden_meas.inv.stronglyMeasurable.aestronglyMeasurable
  have hpct_g_eq : ∀ x ∈ S,
      pctWave (oscMass a b) g (oscPctCoord a b) (oscPctLam a b) x = f x := by
    intro x hx
    have hx_inv : xOfU (oscPctCoord a b x) = x :=
      inv_oscPctCoord_left hab (Ioo_subset_Icc_self hx)
    have hM_ne : oscMass a b x ^ (1 / 4 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (oscMass_pos ha hab hx) _).ne'
    rw [pctWave_def]
    dsimp only [g]
    rw [hx_inv]
    field_simp [hlam_ne, hM_ne]
  have hf_sq : IntegrableOn (fun x ↦ f x * f x) S := by
    have hsq := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    exact IntegrableOn.congr_fun hsq (fun x _ ↦ sq (f x)) measurableSet_Ioo
  have hpct_sq : IntegrableOn
      (fun x ↦ pctWave (oscMass a b) g (oscPctCoord a b) (oscPctLam a b) x *
        pctWave (oscMass a b) g (oscPctCoord a b) (oscPctLam a b) x) S :=
    hf_sq.congr_fun (fun x hx ↦ by rw [hpct_g_eq x hx]) measurableSet_Ioo
  have hg_sq : IntegrableOn (fun y ↦ g y * g y) T := by
    dsimp only [T]
    rw [← oscPctCoord_image_Ioo hab,
      ← integrableOn_pctWave_mul_iff haBar_ne hlam_ne (fun _ hx ↦ oscMass_pos ha hab hx)
        hdu_within (oscPctCoord_injOn a b hab)]
    exact hpct_sq
  have hg_memLp : MemLp g 2 (volume.restrict T) :=
    (memLp_two_iff_integrable_sq hg_meas).mpr
      (hg_sq.congr_fun (fun y _ ↦ (sq (g y)).symm) measurableSet_Ioo)
  have hg_orth : ∀ n : ℕ, ∫ y in T, g y * scarfIWave (oscPctA ω a b) (oscPctB ω a b) n y = 0 := by
    intro n
    rw [← pct_orthonormal_transfer haBar_ne (fun _ hx ↦ oscMass_pos ha hab hx)
      hdu_within (oscPctCoord_injOn a b hab) (oscPctCoord_image_Ioo hab)
      (oscPctLam_sq_eq_abs_oscPctABar ha hb)]
    have hcongr : ∫ x in S, pctWave (oscMass a b) g (oscPctCoord a b) (oscPctLam a b) x *
          pctWave (oscMass a b) (scarfIWave (oscPctA ω a b) (oscPctB ω a b) n)
            (oscPctCoord a b) (oscPctLam a b) x =
        (-1 : ℝ) ^ n * ∫ x in S, f x * oscWave ω a b n x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [hpct_g_eq x hx, pctWave_scarfIWave_eq_oscWave hω ha hab n hx]
      ring
    rw [hcongr, hzero n, mul_zero]
  have hg_zero : g =ᵐ[volume.restrict T] 0 :=
    ae_eq_zero_on_Ioo_of_forall_integral_scarfIWave_mul_eq_zero hA hAB₁ hAB₂ hg_memLp hg_orth
  dsimp only [T] at hg_zero
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hg_zero
  simp only [Pi.zero_apply, not_imp] at hg_zero
  have hxOfU_diff : DifferentiableOn ℝ xOfU {y | y ∈ T ∧ g y ≠ 0} :=
    (((differentiable_const _).sub
      (Real.differentiable_sin.const_mul _)).div_const _).differentiableOn
  have hnull_S : volume (xOfU '' {y | y ∈ T ∧ g y ≠ 0}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hxOfU_diff hg_zero
  have hsub_S : {x | x ∈ S ∧ f x ≠ 0} ⊆ xOfU '' {y | y ∈ T ∧ g y ≠ 0} := by
    rintro x ⟨hxS, hfx⟩
    have hyT : oscPctCoord a b x ∈ T := oscPctCoord_mem_Ioo hxS
    have hx_inv : xOfU (oscPctCoord a b x) = x :=
      inv_oscPctCoord_left hab (Ioo_subset_Icc_self hxS)
    have hden_ne : oscPctLam a b * oscMass a b x ^ (1 / 4 : ℝ) ≠ 0 :=
      mul_ne_zero hlam_ne (Real.rpow_pos_of_pos (oscMass_pos ha hab hxS) _).ne'
    refine ⟨oscPctCoord a b x, ⟨hyT, ?_⟩, hx_inv⟩
    change f (xOfU (oscPctCoord a b x)) /
      (oscPctLam a b * oscMass a b (xOfU (oscPctCoord a b x)) ^ (1 / 4 : ℝ)) ≠ 0
    rw [hx_inv]
    exact div_ne_zero hfx hden_ne
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]
  simp only [Pi.zero_apply, not_imp]
  exact measure_mono_null hsub_S hnull_S

/-! ### 5. Concrete Benchmark Witness (`ω = a = 1`, `b = 3`) -/

/-- Concrete benchmark witness at `ω = a = 1`, `b = 3`:
verifies `A = 7 / 2`, `B = 3 / 2`, `b - a < 2 ω a^2 b`, eigenvalues `E₀ = 13 / 4`, `E₁ = 71 / 12`,
`E₂ = 37 / 4`, ground-state normalization `4 / (3 √π)`, exact PDM Schrödinger eigenvalue equations,
and unit `L²(1, 3)` norms for all `n : ℕ`. -/
theorem osc_benchmark_witness :
    oscPctA 1 1 3 = 7 / 2 ∧
      oscPctB 1 1 3 = 3 / 2 ∧
      (3 : ℝ) - 1 < 2 * 1 * 1 ^ 2 * 3 ∧
      oscEnergy 1 1 3 0 = 13 / 4 ∧
      oscEnergy 1 1 3 1 = 71 / 12 ∧
      oscEnergy 1 1 3 2 = 37 / 4 ∧
      oscNorm 1 1 3 0 = 4 / (3 * Real.sqrt Real.pi) ∧
      (∀ n : ℕ, ∀ x ∈ Ioo (1 : ℝ) 3,
        pdmSchrodingerOp (oscMass 1 3) (oscPotential 1 1 3) (oscWave 1 1 3 n) x =
          oscEnergy 1 1 3 n * oscWave 1 1 3 n x) ∧
      (∀ n : ℕ, ∫ x in Ioo (1 : ℝ) 3, oscWave 1 1 3 n x * oscWave 1 1 3 n x = 1) := by
  have hA : oscPctA 1 1 3 = 7 / 2 := by rw [oscPctA_def]; norm_num
  have hB : oscPctB 1 1 3 = 3 / 2 := by rw [oscPctB_def]; norm_num
  have hE0 : oscEnergy 1 1 3 0 = 13 / 4 := by rw [oscEnergy_def]; norm_num
  have hE1 : oscEnergy 1 1 3 1 = 71 / 12 := by rw [oscEnergy_def]; norm_num
  have hE2 : oscEnergy 1 1 3 2 = 37 / 4 := by rw [oscEnergy_def]; norm_num
  have hN0 : oscNorm 1 1 3 0 = 4 / (3 * Real.sqrt Real.pi) := by
    rw [oscNorm_eq_pct_scarfINorm (by norm_num) (by norm_num) (by norm_num) 0, hA, hB]
    have hlam : oscPctLam 1 3 * ((1 : ℝ) * 3) ^ (1 / 4 : ℝ) = 1 :=
      oscPctLam_mul_ab_rpow (by norm_num) (by norm_num)
    have h2ba : ((2 : ℝ) / (3 - 1)) ^ (7 / 2 : ℝ) = 1 := by norm_num
    calc oscPctLam 1 3 * scarfINorm (7 / 2) (3 / 2) 0 * ((1 : ℝ) * 3) ^ (1 / 4 : ℝ) *
          ((2 : ℝ) / (3 - 1)) ^ (7 / 2 : ℝ)
        = (oscPctLam 1 3 * ((1 : ℝ) * 3) ^ (1 / 4 : ℝ)) * scarfINorm (7 / 2) (3 / 2) 0 *
            ((2 : ℝ) / (3 - 1)) ^ (7 / 2 : ℝ) := by ring
      _ = scarfINorm (7 / 2) (3 / 2) 0 := by rw [hlam, h2ba, one_mul, mul_one]
      _ = 4 / (3 * Real.sqrt Real.pi) := scarfI_benchmark_witness.2.2.2.1
  refine ⟨hA, hB, by norm_num, hE0, hE1, hE2, hN0,
    fun n x hx ↦ pdmSchrodingerOp_oscWave (by norm_num) (by norm_num) (by norm_num) n hx,
    fun n ↦ ?_⟩
  simpa using integral_oscWave_mul_Ioo (ω := 1) (a := 1) (b := 3)
    (by norm_num) (by norm_num) (by norm_num) n n

end Papers.arxiv_2309_11364
