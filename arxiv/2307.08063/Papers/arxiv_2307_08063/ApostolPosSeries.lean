module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Óscar Ciaurri, Luis M. Navas, Francisco J.
   Ruiz, Juan L. Varona, "The computation of $\zeta(2k)$, $\beta(2k+1)$ and beyond by using
   telescoping series", arXiv:2307.08063, https://arxiv.org/abs/2307.08063, DOI:
   https://doi.org/10.1007/978-3-031-69646-6_3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2307_08063.ApostolDefs

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Papers.arxiv_2307_08063.HerglotzPartialFraction

/-!
# Apostol–Euler Polynomials and the Non-Alternating Shifted Series $\widetilde{\mathcal{Z}}(k; \mu)$

This module formalizes Section 8 (`\label{sec:musinalt}`) of Óscar Ciaurri, Luis M. Navas,
Francisco J. Ruiz, and Juan L. Varona, *"The computation of $\zeta(2k)$, $\beta(2k+1)$ and beyond
by using telescoping series"* (`arXiv:2307.08063v1`) under standard Lean axioms.

## Main declarations

* `apostolPosZ`, `summable_apostolPosZ_term`, `hasSum_apostolPosZ`, `apostolPosZ_eq_tsum`,
  `apostolPosZ_one`, `apostolPosZ_zero`, `apostolPos_rhs_zero_ne`: definition, convergence, base
  case $k = 1$, and $k = 0$ boundary analysis for $\widetilde{\mathcal{Z}}(k; \mu)$.
* `apostolPos_fourier_integral_eq`, `apostolPosModPoly`, `apostolPos_modified_poly_eq`,
  `exp_neg_odd_pi_I_eq_sub_div_two_sin`, `teo_summusa`, `teo_summusa_hasSum`: telescoping-series
  proof of closed forms for $\widetilde{\mathcal{Z}}(k; \mu)$ ($k \ge 1$).
* `apostolCotCoeff`, `apostolCotFun`, `infDist_two_pi_int_pos`, `lem_Ekmutilde`, `cor_summusa`,
  `cor_summusa_hasSum`, `apostolPosZ_succ_eq_deriv_div`, `apostolPosZ_two`–`apostolPosZ_seven`:
  cotangent generating series, real-valuedness, and explicit closed forms for $1 \le k \le 7$.

## Source correspondence (`main.tex`, `arXiv:2307.08063v1`)

* `\label{eq:calZtilde}`, `\label{eq:summu2}`: `apostolPosZ`, `hasSum_apostolPosZ`,
  `apostolPosZ_one`, `neg_exp_I_mul_eq_neg_one_iff`, `apostolPosZ_zero`, `apostolPos_rhs_zero_ne`.
* `\label{eq:FC-AEpares}`, `\label{eq:ektilde}`, `\label{eq:telessinpi}`, `\label{teo:summusa}`,
  `\label{eq:summusa}`: `apostolPos_fourier_integral_eq`, `apostolPos_modified_poly_eq`,
  `exp_neg_odd_pi_I_eq_sub_div_two_sin`, `teo_summusa`, `teo_summusa_hasSum`.
* `\label{lem:Ekmutilde}`, `\label{eq:Ekmutilde}`, `\label{cor:summusa}`: `lem_Ekmutilde`,
  `hasSum_apostolCotFun_sub`, `hasSum_apostolCotFun`, `cor_summusa`, `cor_summusa_hasSum`,
  `apostolPosZ_two`–`apostolPosZ_seven`.
-/

@[expose] public section

namespace Papers.arxiv_2307_08063

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Topology Interval

private lemma tendsto_finset_Icc_int_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  rw [tendsto_atTop_atTop]; refine fun s ↦ ⟨s.sup Int.natAbs, fun N hN z hz ↦ ?_⟩
  have hle : z.natAbs ≤ N := le_trans (Finset.le_sup hz) hN; simp only [Finset.mem_Icc]; omega

private lemma sin_half_eq_zero_iff_mem_two_pi_int (μ : ℝ) :
    Real.sin (μ / 2) = 0 ↔ μ ∈ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi := by
  rw [Real.sin_eq_zero_iff]; exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩, fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩⟩

private lemma sin_half_ne_zero_of_notMem {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) : Real.sin (μ / 2) ≠ 0 :=
  mt (sin_half_eq_zero_iff_mem_two_pi_int μ).mp hμ

private lemma two_mul_pi_sub_ne_zero {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) (m : ℤ) :
    2 * (m : ℝ) * Real.pi - μ ≠ 0 := fun h0 ↦ hμ ⟨m, sub_eq_zero.mp h0⟩

private lemma exp_neg_sub_exp_I_ofReal (t : ℝ) :
    Complex.exp (-(Complex.I * (t : ℂ))) - Complex.exp (Complex.I * (t : ℂ)) =
      -2 * Complex.I * (Real.sin t : ℂ) := by
  rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
    show -((t : ℂ) * Complex.I) = -(t : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

private lemma one_sub_exp_I_ofReal (w : ℝ) :
    1 - Complex.exp (Complex.I * (w : ℂ)) =
      Complex.exp (Complex.I * ((w / 2 : ℝ) : ℂ)) * (-2 * Complex.I * (Real.sin (w / 2) : ℂ)) := by
  let t : ℂ := ((w / 2 : ℝ) : ℂ)
  rw [show (1 : ℂ) = Complex.exp (Complex.I * t) * Complex.exp (-(Complex.I * t)) by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero],
    show Complex.exp (Complex.I * (w : ℂ)) =
      Complex.exp (Complex.I * t) * Complex.exp (Complex.I * t) by
      rw [← Complex.exp_add]; congr 1; dsimp [t]; push_cast; ring,
    ← mul_sub, exp_neg_sub_exp_I_ofReal (w / 2)]

private lemma two_I_mul_exp_div_one_sub_exp {w : ℝ}
    (hw : w ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    2 * Complex.I * Complex.exp (Complex.I * (w : ℂ)) / (1 - Complex.exp (Complex.I * (w : ℂ))) =
      -(1 / Real.tan (w / 2) : ℂ) - Complex.I := by
  have hsC : (Real.sin (w / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_half_ne_zero_of_notMem hw)
  let t : ℂ := ((w / 2 : ℝ) : ℂ)
  have hexp_ne : Complex.exp (Complex.I * t) ≠ 0 := Complex.exp_ne_zero _
  have hpos : Complex.exp (Complex.I * t) =
      (Real.cos (w / 2) : ℂ) + (Real.sin (w / 2) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, one_div, inv_div, one_sub_exp_I_ofReal w,
    show Complex.exp (Complex.I * (w : ℂ)) =
      Complex.exp (Complex.I * t) * Complex.exp (Complex.I * t) by
      rw [← Complex.exp_add]; congr 1; dsimp [t]; push_cast; ring]
  change 2 * Complex.I * (Complex.exp (Complex.I * t) * Complex.exp (Complex.I * t)) /
    (Complex.exp (Complex.I * t) * (-2 * Complex.I * (Real.sin (w / 2) : ℂ))) = _
  field_simp [hexp_ne, hsC, Complex.I_ne_zero]; rw [hpos]; ring

/-- Shifted reciprocal-power series $\widetilde{\mathcal{Z}}(k; \mu) =
\lim_{N \to \infty} \sum_{m = -N}^{N} \frac{1}{(2 m \pi - \mu)^{k + 1}}$. -/
noncomputable def apostolPosZ (k : ℕ) (μ : ℝ) : ℝ := limUnder atTop fun N : ℕ ↦
  ∑ m ∈ Finset.Icc (-(N : ℤ)) N, 1 / ((2 * (m : ℝ) * Real.pi - μ) ^ (k + 1))

/-- Unapplied definitional equation for `apostolPosZ`. -/
theorem apostolPosZ_def : apostolPosZ = fun (k : ℕ) (μ : ℝ) ↦ limUnder atTop fun N : ℕ ↦
    ∑ m ∈ Finset.Icc (-(N : ℤ)) N, 1 / ((2 * (m : ℝ) * Real.pi - μ) ^ (k + 1)) := rfl

/-- Evaluation formula for `apostolPosZ`. -/
@[simp] theorem apostolPosZ_apply (k : ℕ) (μ : ℝ) : apostolPosZ k μ = limUnder atTop fun N : ℕ ↦
    ∑ m ∈ Finset.Icc (-(N : ℤ)) N, 1 / ((2 * (m : ℝ) * Real.pi - μ) ^ (k + 1)) := rfl

/-- Summability of $m \mapsto \frac{1}{(2 m \pi - \mu)^{k + 1}}$ for $1 \le k$,
$\mu \notin 2\pi\mathbb{Z}$. -/
theorem summable_apostolPosZ_term {k : ℕ} (hk : 1 ≤ k) {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    Summable fun m : ℤ ↦ 1 / ((2 * (m : ℝ) * Real.pi - μ) ^ (k + 1)) := by
  refine Summable.of_norm_bounded_eventually (eq_summu2 fun m hm ↦ hμ ⟨m, hm.symm⟩).summable ?_
  let K : ℕ := ⌈(|μ| + 1) / (2 * Real.pi)⌉₊ + 1
  have hfin : ({m : ℤ | |2 * (m : ℝ) * Real.pi - μ| < 1} : Set ℤ).Finite := by
    refine (Set.finite_Icc (-(K : ℤ)) (K : ℤ)).subset fun m hm ↦ ?_
    change |2 * (m : ℝ) * Real.pi - μ| < 1 at hm
    have habs_m : |(m : ℝ)| * (2 * Real.pi) < |μ| + 1 := by
      have htri := abs_sub_abs_le_abs_sub (2 * (m : ℝ) * Real.pi) μ
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, mul_right_comm] at htri
      linarith
    have hm_le : |(m : ℝ)| ≤ (K : ℝ) := by
      have hdiv := (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr habs_m
      have hKlt : (⌈(|μ| + 1) / (2 * Real.pi)⌉₊ : ℝ) < (K : ℝ) := by dsimp [K]; push_cast; linarith
      linarith [Nat.le_ceil ((|μ| + 1) / (2 * Real.pi))]
    exact ⟨by exact_mod_cast (abs_le.mp hm_le).1, by exact_mod_cast (abs_le.mp hm_le).2⟩
  filter_upwards [hfin.compl_mem_cofinite] with m hm
  have hge1 : 1 ≤ |2 * (m : ℝ) * Real.pi - μ| := not_lt.mp hm
  rw [Real.norm_eq_abs, one_div, abs_inv, abs_pow, one_div, ← sq_abs]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hge1 (by omega))

/-- Unconditional `HasSum` for `apostolPosZ k μ` when $1 \le k$ and $\mu \notin 2\pi\mathbb{Z}$. -/
theorem hasSum_apostolPosZ {k : ℕ} (hk : 1 ≤ k) {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    HasSum (fun m : ℤ ↦ 1 / ((2 * (m : ℝ) * Real.pi - μ) ^ (k + 1))) (apostolPosZ k μ) := by
  have hs := (summable_apostolPosZ_term hk hμ).hasSum
  have hlim : apostolPosZ k μ = ∑' m : ℤ, 1 / ((2 * (m : ℝ) * Real.pi - μ) ^ (k + 1)) :=
    (hs.comp tendsto_finset_Icc_int_atTop).limUnder_eq
  rwa [hlim]

/-- Unconditional `tsum` formula for `apostolPosZ k μ` ($1 \le k$, $\mu \notin 2\pi\mathbb{Z}$). -/
theorem apostolPosZ_eq_tsum {k : ℕ} (hk : 1 ≤ k) {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    apostolPosZ k μ = ∑' m : ℤ, 1 / ((2 * (m : ℝ) * Real.pi - μ) ^ (k + 1)) :=
  (hasSum_apostolPosZ hk hμ).tsum_eq.symm

/-- Reciprocal-square value $\widetilde{\mathcal{Z}}(1; \mu) = \frac{1}{4 \sin^2(\mu / 2)}$ for
$\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPosZ_one {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    apostolPosZ 1 μ = 1 / (4 * Real.sin (μ / 2) ^ 2) :=
  (hasSum_apostolPosZ le_rfl hμ).unique (eq_summu2 fun m hm ↦ hμ ⟨m, hm.symm⟩)

/-- Degenerate parameter characterization $-e^{i \mu} = -1 \iff \mu \in 2\pi\mathbb{Z}$. -/
theorem neg_exp_I_mul_eq_neg_one_iff (μ : ℝ) :
    -Complex.exp (Complex.I * (μ : ℂ)) = -1 ↔
      μ ∈ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi := by
  rw [neg_inj, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, by rw [← hm]; push_cast; ring⟩⟩
  exact (Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero
    (by push_cast; linear_combination hm))).symm

/-- Symmetric partial-fraction value $\widetilde{\mathcal{Z}}(0; \mu) =
-\frac{1}{2 \tan(\mu / 2)}$ for $\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPosZ_zero {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    apostolPosZ 0 μ = -1 / (2 * Real.tan (μ / 2)) := by
  rw [apostolPosZ_apply]; simpa [pow_one] using (eq_summu1 hμ).limUnder_eq

/-- Value of the Apostol–Euler formula at $k = 0$ for $\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPos_rhs_zero_eq {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    (1 / (2 * (Nat.factorial 0 : ℂ))) * Complex.I ^ (0 + 1) * Complex.exp (Complex.I * (μ : ℂ)) *
        (Polynomial.apostolEuler (-Complex.exp (Complex.I * (μ : ℂ))) 0).eval 1 =
      -(1 / (2 * Real.tan (μ / 2)) : ℂ) - Complex.I / 2 := by
  have hlam : -Complex.exp (Complex.I * (μ : ℂ)) ≠ -1 := mt (neg_exp_I_mul_eq_neg_one_iff μ).mp hμ
  rw [eval_apostolEuler_zero_deg hlam 1, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add,
    pow_one, show (1 / (2 : ℂ)) * Complex.I * Complex.exp (Complex.I * (μ : ℂ)) *
      (2 / (1 + -Complex.exp (Complex.I * (μ : ℂ)))) =
      (2 * Complex.I * Complex.exp (Complex.I * (μ : ℂ)) /
        (1 - Complex.exp (Complex.I * (μ : ℂ)))) / 2 by
      rw [show 1 + -Complex.exp (Complex.I * (μ : ℂ)) = 1 - Complex.exp (Complex.I * (μ : ℂ))
        by ring]; ring,
    two_I_mul_exp_div_one_sub_exp hμ, sub_div, neg_div, div_div, mul_comm _ (2 : ℂ)]

/-- Non-validity of the Apostol–Euler summation identity at $k = 0$ for
$\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPos_rhs_zero_ne {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    (1 / (2 * (Nat.factorial 0 : ℂ))) * Complex.I ^ (0 + 1) * Complex.exp (Complex.I * (μ : ℂ)) *
        (Polynomial.apostolEuler (-Complex.exp (Complex.I * (μ : ℂ))) 0).eval 1 ≠
      (apostolPosZ 0 μ : ℂ) := by
  rw [apostolPos_rhs_zero_eq hμ, apostolPosZ_zero hμ]; intro h
  have him := congr_arg Complex.im h
  rw [show -(1 / (2 * (Real.tan (μ / 2) : ℂ))) = ((-(1 / (2 * Real.tan (μ / 2))) : ℝ) : ℂ) by
      push_cast; rfl, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im, Complex.div_ofNat_im,
    Complex.I_im] at him; linarith

/-- Weighted odd-harmonic integral of $\mathcal{E}_k(x; -e^{i\mu})$ on $[0, 1]$ for
$\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPos_fourier_integral_eq {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) (k : ℕ) (m : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((μ : ℂ) + Real.pi) * (x : ℂ)) *
        (Polynomial.apostolEuler (-Complex.exp (Complex.I * (μ : ℂ))) k).eval (x : ℂ) *
        Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) =
      2 * (k.factorial : ℂ) / ((2 * (m : ℂ) * Real.pi * Complex.I - Complex.I * (μ : ℂ)) ^ (k + 1))
      := by
  have hlam : -Complex.exp (Complex.I * (μ : ℂ)) ≠ -1 := mt (neg_exp_I_mul_eq_neg_one_iff μ).mp hμ
  have hL : Complex.exp (Complex.I * ((μ : ℂ) + Real.pi)) = -Complex.exp (Complex.I * (μ : ℂ)) := by
    rw [show Complex.I * ((μ : ℂ) + Real.pi) = Complex.I * (μ : ℂ) + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hint := (integral_exp_apostolEuler_eq hL hlam k m).2
  rwa [show (2 * (m : ℂ) + 1) * Real.pi * Complex.I - Complex.I * ((μ : ℂ) + Real.pi) =
    2 * (m : ℂ) * Real.pi * Complex.I - Complex.I * (μ : ℂ) by ring] at hint

/-- Modified Apostol–Euler polynomial $\widetilde{e}_k(X; -\lambda)$ vanishing at $0$ and $1$. -/
noncomputable def apostolPosModPoly (lam : ℂ) (k : ℕ) : ℂ[X] := Polynomial.apostolEuler (-lam) k -
  Polynomial.C (((1 - lam) ^ 2 / 2) * (Polynomial.apostolEuler (-lam) k).eval 1) *
    Polynomial.apostolEuler (-lam) 1

/-- Unapplied definitional equation for `apostolPosModPoly`. -/
theorem apostolPosModPoly_def : apostolPosModPoly = fun (lam : ℂ) (k : ℕ) ↦
    Polynomial.apostolEuler (-lam) k -
      Polynomial.C (((1 - lam) ^ 2 / 2) * (Polynomial.apostolEuler (-lam) k).eval 1) *
        Polynomial.apostolEuler (-lam) 1 := rfl

/-- Evaluation formula for `apostolPosModPoly`. -/
@[simp] theorem apostolPosModPoly_apply (lam : ℂ) (k : ℕ) : apostolPosModPoly lam k =
    Polynomial.apostolEuler (-lam) k -
      Polynomial.C (((1 - lam) ^ 2 / 2) * (Polynomial.apostolEuler (-lam) k).eval 1) *
        Polynomial.apostolEuler (-lam) 1 := rfl

/-- Evaluation formula and endpoint vanishing at $0$ and $1$ for `apostolPosModPoly`. -/
theorem apostolPos_modified_poly_eq {lam : ℂ} (hlam : lam ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    (∀ x : ℂ, (Polynomial.apostolEuler (-lam) k -
          Polynomial.C (((1 - lam) ^ 2 / 2) * (Polynomial.apostolEuler (-lam) k).eval 1) *
            Polynomial.apostolEuler (-lam) 1).eval x =
        (Polynomial.apostolEuler (-lam) k).eval x - (Polynomial.apostolEuler (-lam) k).eval 0 -
          (1 - lam) * x * (Polynomial.apostolEuler (-lam) k).eval 1) ∧
      (Polynomial.apostolEuler (-lam) k -
          Polynomial.C (((1 - lam) ^ 2 / 2) * (Polynomial.apostolEuler (-lam) k).eval 1) *
            Polynomial.apostolEuler (-lam) 1).eval 0 = 0 ∧
      (Polynomial.apostolEuler (-lam) k -
          Polynomial.C (((1 - lam) ^ 2 / 2) * (Polynomial.apostolEuler (-lam) k).eval 1) *
            Polynomial.apostolEuler (-lam) 1).eval 1 = 0 := by
  have heval : ∀ x : ℂ, (apostolPosModPoly lam k).eval x =
      (Polynomial.apostolEuler (-lam) k).eval x - (Polynomial.apostolEuler (-lam) k).eval 0 -
        (1 - lam) * x * (Polynomial.apostolEuler (-lam) k).eval 1 := fun x ↦ by
    rw [apostolPosModPoly_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination -(Polynomial.apostolEuler (-lam) k).eval 1 *
      half_one_sub_sq_mul_eval_apostolEuler_neg_one hlam x +
      eval_zero_apostolEuler_neg_eq_mul_eval_one hlam hk
  exact ⟨fun x ↦ by rw [← apostolPosModPoly_apply, heval x],
    by rw [← apostolPosModPoly_apply, heval 0]; ring,
    by rw [← apostolPosModPoly_apply, heval 1,
      eval_zero_apostolEuler_neg_eq_mul_eval_one hlam hk]; ring⟩

/-- Harmonic telescoping identity for $e^{-(2 m + 1) \pi i x}$ when $\sin(\pi x) \ne 0$. -/
theorem exp_neg_odd_pi_I_eq_sub_div_two_sin {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) (m : ℤ) :
    Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ)) =
      Complex.I * Complex.exp (-(2 * (m : ℂ) + 2) * Real.pi * Complex.I * (x : ℂ)) /
          (2 * Real.sin (Real.pi * x)) -
        Complex.I * Complex.exp (-(2 * (m : ℂ)) * Real.pi * Complex.I * (x : ℂ)) /
          (2 * Real.sin (Real.pi * x)) := by
  have hsC : (Real.sin (Real.pi * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  let θ : ℝ := Real.pi * x
  rw [show -(2 * (m : ℂ) + 2) * Real.pi * Complex.I * (x : ℂ) =
      -(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ) + (-(Complex.I * (θ : ℂ))) by
      dsimp [θ]; push_cast; ring,
    show -(2 * (m : ℂ)) * Real.pi * Complex.I * (x : ℂ) =
      -(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ) + (Complex.I * (θ : ℂ)) by
      dsimp [θ]; push_cast; ring, Complex.exp_add, Complex.exp_add]
  have hdiff := exp_neg_sub_exp_I_ofReal θ; dsimp [θ] at hdiff ⊢
  field_simp [hsC]
  linear_combination -Complex.I * hdiff + 2 * (Real.sin (Real.pi * x) : ℂ) * Complex.I_sq

private lemma factor_poly_zero_one {P : ℂ[X]} (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0) :
    ∃ Q : ℂ[X], P = Polynomial.X * (Polynomial.X - 1) * Q := by
  rcases (by simpa using Polynomial.dvd_iff_isRoot.mpr h0 : Polynomial.X ∣ P) with ⟨P₁, rfl⟩
  rcases (by simpa [Polynomial.C_1] using
    Polynomial.dvd_iff_isRoot.mpr (by simpa using h1 : P₁.eval 1 = 0) :
    Polynomial.X - 1 ∣ P₁) with ⟨Q, rfl⟩
  exact ⟨Q, by ring⟩

private lemma contDiff_eval_poly (P : ℂ[X]) : ContDiff ℂ 1 (fun z : ℂ ↦ P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial] using
      (by fun_prop : ContDiff ℂ 1 (fun z : ℂ ↦ a * z ^ n))

private lemma sin_pi_mul_eq_sinc_prod {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Real.sin (Real.pi * x) = -(Real.pi ^ 2 / 2) * x * (x - 1) *
      Real.sinc (Real.pi * x / 2) * Real.sinc (Real.pi * (1 - x) / 2) := by
  have hne1 : Real.pi * x / 2 ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hx0) two_ne_zero
  have hne2 : Real.pi * (1 - x) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx1.symm)) two_ne_zero
  have hsin : Real.sin (Real.pi * x) =
      2 * Real.sin (Real.pi * x / 2) * Real.sin (Real.pi * (1 - x) / 2) := by
    rw [show Real.pi * (1 - x) / 2 = Real.pi / 2 - Real.pi * x / 2 by ring, Real.sin_pi_div_two_sub,
      ← Real.sin_two_mul, show 2 * (Real.pi * x / 2) = Real.pi * x by ring]
  rw [hsin, Real.sinc_of_ne_zero hne1, Real.sinc_of_ne_zero hne2]; field_simp [hne1, hne2]; ring

private lemma sum_Icc_sub_int {G : Type*} [AddCommGroup G] (f : ℤ → G) (N : ℕ) :
    (∑ m ∈ Finset.Icc (-(N : ℤ)) N, (f (m + 1) - f m)) = f ((N : ℤ) + 1) - f (-(N : ℤ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N)) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      show -((N : ℤ) + 1) + 1 = -(N : ℤ) by omega,
      show (((N + 1 : ℕ) : ℤ) + 1) = (N : ℤ) + 1 + 1 by push_cast; ring,
      show -((N + 1 : ℕ) : ℤ) = -((N : ℤ) + 1) by push_cast; ring]; abel

private lemma tendsto_symmSum_modified_integral_zero {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N, ∫ x in (0 : ℝ)..1,
      Complex.exp (Complex.I * ((μ : ℂ) + Real.pi) * (x : ℂ)) *
        (apostolPosModPoly (Complex.exp (Complex.I * (μ : ℂ))) k).eval (x : ℂ) *
        Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) atTop (𝓝 0) := by
  let lam : ℂ := Complex.exp (Complex.I * (μ : ℂ))
  let L : ℂ := Complex.I * ((μ : ℂ) + Real.pi)
  have hlam : lam ≠ 1 := fun h1 ↦
    hμ ((neg_exp_I_mul_eq_neg_one_iff μ).mp (by dsimp [lam] at h1; rw [h1]))
  obtain ⟨Q, hPQ⟩ := factor_poly_zero_one (apostolPos_modified_poly_eq hlam hk).2.1
    (apostolPos_modified_poly_eq hlam hk).2.2
  let den : ℝ → ℝ := fun x ↦
    -(Real.pi ^ 2) * Real.sinc (Real.pi * x / 2) * Real.sinc (Real.pi * (1 - x) / 2)
  have hsinc_pos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < Real.sinc (Real.pi * t / 2) := fun t ht0 ht1 ↦ by
    refine Real.sinc_pos ?_; have hle : Real.pi * t / 2 ≤ Real.pi * 1 / 2 := by gcongr
    rw [abs_of_nonneg (by positivity)]; linarith [Real.pi_pos]
  have hden_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1, den x ≠ 0 := fun x hx ↦
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 Real.pi_ne_zero))
      (hsinc_pos x hx.1 hx.2).ne')
      (hsinc_pos (1 - x) (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)).ne'
  have hden_smooth : ContDiff ℝ 1 den :=
    (contDiff_const.mul ((PaperLib.Real.contDiff_sinc.of_le le_top).comp (by fun_prop))).mul
      ((PaperLib.Real.contDiff_sinc.of_le le_top).comp (by fun_prop))
  let num : ℝ → ℂ := fun x ↦ Complex.I * Complex.exp (L * (x : ℂ)) * Q.eval (x : ℂ)
  have hnum_smooth : ContDiff ℝ 1 num :=
    (contDiff_const.mul
      ((by fun_prop : ContDiff ℂ 1 (fun z : ℂ ↦ Complex.exp (L * z))).restrict_scalars ℝ |>.comp
        Complex.ofRealCLM.contDiff)).mul
      ((contDiff_eval_poly Q).restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff)
  let q : ℝ → ℂ := fun x ↦ num x * (((den x)⁻¹ : ℝ) : ℂ)
  have hq : ContDiffOn ℝ 1 q (Set.Icc 0 1) := hnum_smooth.contDiffOn.mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hden_smooth.contDiffOn.inv hden_ne))
  let J : ℤ → ℂ := fun m ↦ ∫ x in (0 : ℝ)..1,
    q x * Complex.exp (Complex.I * ((-2 * (m : ℝ) * Real.pi : ℝ) : ℂ) * (x : ℂ))
  have hint_eq : ∀ m : ℤ,
      (∫ x in (0 : ℝ)..1, Complex.exp (L * (x : ℂ)) * (apostolPosModPoly lam k).eval (x : ℂ) *
        Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) = J (m + 1) - J m := by
    intro m
    have hq_cont : ContinuousOn q [[(0 : ℝ), 1]] := by
      rw [Set.uIcc_of_le zero_le_one]; exact hq.continuousOn
    have hintJ : ∀ r : ℝ, IntervalIntegrable
        (fun x : ℝ ↦ q x * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))) volume (0 : ℝ) 1 :=
      fun r ↦ (hq_cont.mul (by fun_prop : Continuous _).continuousOn).intervalIntegrable
    rw [← intervalIntegral.integral_sub (hintJ _) (hintJ _)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx1 hxIoc
    rw [Set.uIoc_of_le zero_le_one] at hxIoc
    have hx0 : x ≠ 0 := hxIoc.1.ne'
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxIoc.1.le, hxIoc.2⟩
    have htwo_sin : 2 * Real.sin (Real.pi * x) = x * (x - 1) * den x := by
      dsimp [den]; linear_combination 2 * sin_pi_mul_eq_sinc_prod hx0 hx1
    have hsin_ne : Real.sin (Real.pi * x) ≠ 0 := fun hs0 ↦
      (mul_eq_zero.mp (by rw [← htwo_sin, hs0, mul_zero] : x * (x - 1) * den x = 0)).elim
        (fun hxx1 ↦ (mul_eq_zero.mp hxx1).elim hx0 (hx1 ∘ sub_eq_zero.mp)) (hden_ne x hx_mem)
    rw [show (apostolPosModPoly lam k).eval (x : ℂ) =
          (x : ℂ) * ((x : ℂ) - 1) * Q.eval (x : ℂ) by
          rw [apostolPosModPoly_apply, hPQ]; simp [Polynomial.eval_mul, Polynomial.eval_sub],
      exp_neg_odd_pi_I_eq_sub_div_two_sin hsin_ne m,
      show (2 : ℂ) * (Real.sin (Real.pi * x) : ℂ) = (x : ℂ) * ((x : ℂ) - 1) * (den x : ℂ) by
        exact_mod_cast htwo_sin,
      show -(2 * (m : ℂ) + 2) * Real.pi * Complex.I * (x : ℂ) =
        Complex.I * ((-2 * ((m + 1 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * (x : ℂ) by push_cast; ring,
      show -(2 * (m : ℂ)) * Real.pi * Complex.I * (x : ℂ) =
        Complex.I * ((-2 * (m : ℝ) * Real.pi : ℝ) : ℂ) * (x : ℂ) by push_cast; ring]
    have hdenC_ne : (den x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hden_ne x hx_mem)
    have hxC_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
    have hx1C_ne : (x : ℂ) - 1 ≠ 0 := fun h ↦ hx1 (Complex.ofReal_inj.mp (sub_eq_zero.mp h))
    dsimp [q, num]; push_cast; field_simp [hdenC_ne, hxC_ne, hx1C_ne]
  have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * (2 * Real.pi)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (by positivity)
  have htop : Tendsto (fun N : ℕ ↦ J ((N : ℤ) + 1)) atTop (𝓝 0) :=
    (tendsto_integral_complex_mul_exp_atBot hq).comp ((tendsto_neg_atTop_atBot.comp h1).congr
      fun N ↦ by simp only [Function.comp_apply]; push_cast; ring)
  have hbot : Tendsto (fun N : ℕ ↦ J (-(N : ℤ))) atTop (𝓝 0) :=
    (tendsto_integral_complex_mul_exp_atTop hq).comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi)).congr
        fun N ↦ by push_cast; ring)
  refine (by simpa using htop.sub hbot :
    Tendsto (fun N : ℕ ↦ J ((N : ℤ) + 1) - J (-(N : ℤ))) atTop (𝓝 0)).congr fun N ↦ ?_
  rw [← sum_Icc_sub_int J N]; exact Finset.sum_congr rfl fun m _ ↦ (hint_eq m).symm

/-- Closed-form Apostol–Euler evaluation of $\widetilde{\mathcal{Z}}(k; \mu)$ for
$\mu \notin 2\pi\mathbb{Z}$ and $1 \le k$. -/
theorem teo_summusa {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi)
    {k : ℕ} (hk : 1 ≤ k) : (apostolPosZ k μ : ℂ) =
      (1 / (2 * (k.factorial : ℂ))) * Complex.I ^ (k + 1) * Complex.exp (Complex.I * μ) *
        (Polynomial.apostolEuler (-Complex.exp (Complex.I * μ)) k).eval 1 := by
  let lam : ℂ := Complex.exp (Complex.I * (μ : ℂ))
  let L : ℂ := Complex.I * ((μ : ℂ) + Real.pi)
  let c : ℂ := ((1 - lam) ^ 2 / 2) * (Polynomial.apostolEuler (-lam) k).eval 1
  have hterm_eq : ∀ m : ℤ,
      (∫ x in (0 : ℝ)..1, Complex.exp (L * (x : ℂ)) * (apostolPosModPoly lam k).eval (x : ℂ) *
          Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) =
        (2 * (k.factorial : ℂ) / Complex.I ^ (k + 1)) *
            ((1 / ((2 * (m : ℝ) * Real.pi - μ) ^ (k + 1)) : ℝ) : ℂ) +
          (1 - lam) ^ 2 * (Polynomial.apostolEuler (-lam) k).eval 1 *
            ((1 / ((2 * (m : ℝ) * Real.pi - μ) ^ 2) : ℝ) : ℂ) := by
    intro m
    have hint_j : ∀ j : ℕ, IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (L * (x : ℂ)) * (Polynomial.apostolEuler (-lam) j).eval (x : ℂ) *
          Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) volume (0 : ℝ) 1 :=
      fun j ↦ (((by fun_prop : Continuous _).mul
        ((Polynomial.apostolEuler (-lam) j).continuous.comp continuous_ofReal)).mul
        (by fun_prop)).intervalIntegrable 0 1
    have hsplit : (∫ x in (0 : ℝ)..1, Complex.exp (L * (x : ℂ)) *
          (apostolPosModPoly lam k).eval (x : ℂ) *
          Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) =
        (∫ x in (0 : ℝ)..1, Complex.exp (L * (x : ℂ)) *
          (Polynomial.apostolEuler (-lam) k).eval (x : ℂ) *
          Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) -
        c * (∫ x in (0 : ℝ)..1, Complex.exp (L * (x : ℂ)) *
          (Polynomial.apostolEuler (-lam) 1).eval (x : ℂ) *
          Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_j k) ((hint_j 1).const_mul c)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [apostolPosModPoly_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      dsimp [c]; ring
    have hpow : ∀ n : ℕ, (2 * (m : ℂ) * Real.pi * Complex.I - Complex.I * (μ : ℂ)) ^ n =
        Complex.I ^ n * (2 * (m : ℂ) * Real.pi - (μ : ℂ)) ^ n := fun n ↦ by
      rw [← mul_pow]; congr 1; ring
    rw [hsplit, apostolPos_fourier_integral_eq hμ k m, apostolPos_fourier_integral_eq hμ 1 m,
      hpow (k + 1), hpow 2, Complex.I_sq, Nat.factorial_one, Nat.cast_one]
    have hden_ne : (2 * (m : ℂ) * Real.pi - (μ : ℂ)) ≠ 0 :=
      fun h ↦ two_mul_pi_sub_ne_zero hμ m (by exact_mod_cast h)
    have hIk_ne : Complex.I ^ (k + 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    dsimp [c]; push_cast; field_simp [hden_ne, hIk_ne]; ring
  have hsum_comb := (((Complex.ofRealCLM.hasSum (hasSum_apostolPosZ hk hμ)).mul_left
    (2 * (k.factorial : ℂ) / Complex.I ^ (k + 1))).add
    ((Complex.ofRealCLM.hasSum (eq_summu2 fun m hm ↦ hμ ⟨m, hm.symm⟩)).mul_left
      ((1 - lam) ^ 2 * (Polynomial.apostolEuler (-lam) k).eval 1))).congr_fun hterm_eq
  have hzero_eq : (2 * (k.factorial : ℂ) / Complex.I ^ (k + 1)) * (apostolPosZ k μ : ℂ) +
      (1 - lam) ^ 2 * (Polynomial.apostolEuler (-lam) k).eval 1 *
        (((1 / (4 * Real.sin (μ / 2) ^ 2) : ℝ) : ℂ)) = 0 :=
    tendsto_nhds_unique (hsum_comb.comp tendsto_finset_Icc_int_atTop)
      (tendsto_symmSum_modified_integral_zero hμ hk)
  have hsC : (Real.sin (μ / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_half_ne_zero_of_notMem hμ)
  have hone_sub_sq : (1 - lam) ^ 2 = -4 * (Real.sin (μ / 2) : ℂ) ^ 2 * lam := by
    rw [one_sub_exp_I_ofReal μ, show (Complex.exp (Complex.I * ((μ / 2 : ℝ) : ℂ)) *
        (-2 * Complex.I * (Real.sin (μ / 2) : ℂ))) ^ 2 =
      (Complex.exp (Complex.I * ((μ / 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * ((μ / 2 : ℝ) : ℂ))) *
        (4 * Complex.I ^ 2 * (Real.sin (μ / 2) : ℂ) ^ 2) by ring,
      show Complex.exp (Complex.I * ((μ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((μ / 2 : ℝ) : ℂ)) = lam by
        dsimp [lam]; rw [← Complex.exp_add]; congr 1; push_cast; ring, Complex.I_sq]; ring
  have hcancel : (-4 * (Real.sin (μ / 2) : ℂ) ^ 2 * lam) * (Polynomial.apostolEuler (-lam) k).eval 1
      * (1 / (4 * (Real.sin (μ / 2) : ℂ) ^ 2)) =
      -lam * (Polynomial.apostolEuler (-lam) k).eval 1 := by field_simp [hsC]
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hIk_ne : Complex.I ^ (k + 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [hone_sub_sq, show (((1 / (4 * Real.sin (μ / 2) ^ 2) : ℝ) : ℂ)) =
      1 / (4 * (Real.sin (μ / 2) : ℂ) ^ 2) by simp, hcancel] at hzero_eq
  dsimp [lam] at hzero_eq ⊢; field_simp [hIk_ne] at hzero_eq; field_simp [hfac_ne]
  linear_combination hzero_eq

/-- Unconditional complex `HasSum` form of `teo_summusa` for $\mu \notin 2\pi\mathbb{Z}$,
$1 \le k$. -/
theorem teo_summusa_hasSum {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi)
    {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℤ ↦ (1 : ℂ) / ((2 * (m : ℂ) * Real.pi - μ) ^ (k + 1)))
      ((1 / (2 * (k.factorial : ℂ))) * Complex.I ^ (k + 1) * Complex.exp (Complex.I * μ) *
        (Polynomial.apostolEuler (-Complex.exp (Complex.I * μ)) k).eval 1) := by
  rw [← teo_summusa hμ hk]
  refine (Complex.ofRealCLM.hasSum (hasSum_apostolPosZ hk hμ)).congr_fun fun m ↦ ?_
  change _ = (((1 / (2 * (m : ℝ) * Real.pi - μ) ^ (k + 1) : ℝ) : ℂ)); push_cast; rfl

/-- Complex Apostol–Euler endpoint sequence
$\widetilde{\mathbf{E}}_k(\mu) = i^{k + 1} e^{i \mu} \mathcal{E}_k(1; -e^{i \mu})$. -/
noncomputable def apostolCotCoeff (k : ℕ) (μ : ℝ) : ℂ :=
  Complex.I ^ (k + 1) * Complex.exp (Complex.I * μ) *
    (Polynomial.apostolEuler (-Complex.exp (Complex.I * μ)) k).eval 1

/-- Unapplied definitional equation for `apostolCotCoeff`. -/
theorem apostolCotCoeff_def :
    apostolCotCoeff = fun (k : ℕ) (μ : ℝ) ↦ Complex.I ^ (k + 1) * Complex.exp (Complex.I * μ) *
      (Polynomial.apostolEuler (-Complex.exp (Complex.I * μ)) k).eval 1 := rfl

/-- Evaluation formula for `apostolCotCoeff`. -/
@[simp] theorem apostolCotCoeff_apply (k : ℕ) (μ : ℝ) :
    apostolCotCoeff k μ = Complex.I ^ (k + 1) * Complex.exp (Complex.I * μ) *
      (Polynomial.apostolEuler (-Complex.exp (Complex.I * μ)) k).eval 1 := rfl

/-- Real cotangent iterated-derivative sequence
$\widetilde{\mathbf{E}}_k(\mu) = -\frac{d^k}{d\mu^k}\left(\frac{1}{\tan(\mu / 2)}\right)$. -/
noncomputable def apostolCotFun (k : ℕ) (μ : ℝ) : ℝ :=
  -iteratedDeriv k (fun u : ℝ ↦ 1 / Real.tan (u / 2)) μ

/-- Unapplied definitional equation for `apostolCotFun`. -/
theorem apostolCotFun_def : apostolCotFun = fun (k : ℕ) (μ : ℝ) ↦
    -iteratedDeriv k (fun u : ℝ ↦ 1 / Real.tan (u / 2)) μ := rfl

/-- Evaluation formula for `apostolCotFun`. -/
@[simp] theorem apostolCotFun_apply (k : ℕ) (μ : ℝ) :
    apostolCotFun k μ = -iteratedDeriv k (fun u : ℝ ↦ 1 / Real.tan (u / 2)) μ := rfl

/-- The lattice $2\pi\mathbb{Z}$ is closed in $\mathbb{R}$. -/
theorem isClosed_two_pi_int : IsClosed (Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) := by
  rw [show (Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) =
      (fun μ : ℝ ↦ Real.sin (μ / 2)) ⁻¹' {(0 : ℝ)} by
    ext μ; exact (sin_half_eq_zero_iff_mem_two_pi_int μ).symm]
  exact isClosed_singleton.preimage (by fun_prop)

/-- Strictly positive distance from $\mu \notin 2\pi\mathbb{Z}$ to $2\pi\mathbb{Z}$. -/
theorem infDist_two_pi_int_pos {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    0 < Metric.infDist μ (Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :=
  (isClosed_two_pi_int.notMem_iff_infDist_pos ⟨0, by simp⟩).mp hμ

/-- Value and imaginary part of `apostolCotCoeff 0 μ` for $\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolCotCoeff_zero {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    apostolCotCoeff 0 μ = -(1 / Real.tan (μ / 2) : ℂ) - Complex.I ∧
      (apostolCotCoeff 0 μ).im = -1 := by
  have hlam : -Complex.exp (Complex.I * (μ : ℂ)) ≠ -1 := mt (neg_exp_I_mul_eq_neg_one_iff μ).mp hμ
  have hval : apostolCotCoeff 0 μ = -(1 / Real.tan (μ / 2) : ℂ) - Complex.I := by
    rw [apostolCotCoeff_apply, zero_add, pow_one, eval_apostolEuler_zero_deg hlam 1,
      show Complex.I * Complex.exp (Complex.I * (μ : ℂ)) *
          (2 / (1 + -Complex.exp (Complex.I * (μ : ℂ)))) =
        2 * Complex.I * Complex.exp (Complex.I * (μ : ℂ)) / (1 - Complex.exp (Complex.I * (μ : ℂ)))
        by rw [show 1 + -Complex.exp (Complex.I * (μ : ℂ)) = 1 - Complex.exp (Complex.I * (μ : ℂ))
          by ring]; ring,
      two_I_mul_exp_div_one_sub_exp hμ]
  refine ⟨hval, ?_⟩
  rw [hval, Complex.sub_im, Complex.neg_im, one_div, ← Complex.ofReal_inv, Complex.ofReal_im,
    Complex.I_im]; ring

private lemma hasSum_apostolCotCoeff_shift {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) {s : ℝ}
    (hs : |s| < Metric.infDist μ (Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi)) :
    HasSum (fun k : ℕ ↦
        apostolCotCoeff (k + 1) μ * ((s ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ))
      (((-1 / Real.tan ((μ + s) / 2) - (-1 / Real.tan (μ / 2)) : ℝ) : ℂ)) := by
  let S : Set ℝ := Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi
  let R : ℝ := Metric.infDist μ S
  let lam : ℂ := -Complex.exp (Complex.I * (μ : ℂ))
  have hlam : lam ≠ -1 := mt (neg_exp_I_mul_eq_neg_one_iff μ).mp hμ
  have hdisk : ∀ z : ℂ, ‖z‖ < R → lam * Complex.exp z + 1 ≠ 0 := fun z hz h0 ↦ by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by
      rw [Complex.exp_add]; dsimp [lam] at h0; linear_combination -h0 :
        Complex.exp (Complex.I * (μ : ℂ) + z) = 1)
    have hnorm : ‖z‖ = dist μ (2 * (m : ℝ) * Real.pi) := by
      rw [show z = Complex.I * ((2 * (m : ℝ) * Real.pi - μ : ℝ) : ℂ) by
          push_cast; linear_combination hm,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq,
        abs_sub_comm]
    have hle : R ≤ dist μ (2 * (m : ℝ) * Real.pi) := Metric.infDist_le_dist_of_mem ⟨m, rfl⟩
    linarith
  have hgen := (hasSum_apostolEuler_gen hlam 1 (infDist_two_pi_int_pos hμ) hdisk (by
    simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hs :
      ‖Complex.I * (s : ℂ)‖ < R)).mul_left (Complex.I * Complex.exp (Complex.I * (μ : ℂ)))
  have hμs_notMem : μ + s ∉ S := fun ⟨m, hm⟩ ↦ by
    dsimp only at hm
    have hle : R ≤ dist μ (2 * (m : ℝ) * Real.pi) := Metric.infDist_le_dist_of_mem ⟨m, rfl⟩
    rw [hm, Real.dist_eq, show μ - (μ + s) = -s by ring, abs_neg] at hle; linarith
  have hexp_add : Complex.exp (Complex.I * (μ : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) =
      Complex.exp (Complex.I * ((μ + s : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [show (Complex.I * Complex.exp (Complex.I * (μ : ℂ))) *
      (2 * Complex.exp (1 * (Complex.I * (s : ℂ))) / (lam * Complex.exp (Complex.I * (s : ℂ)) + 1))
      = 2 * Complex.I * Complex.exp (Complex.I * ((μ + s : ℝ) : ℂ)) /
        (1 - Complex.exp (Complex.I * ((μ + s : ℝ) : ℂ))) by
      dsimp [lam]; rw [one_mul, mul_div_assoc', show Complex.I * Complex.exp (Complex.I * (μ : ℂ)) *
          (2 * Complex.exp (Complex.I * (s : ℂ))) =
        2 * Complex.I * (Complex.exp (Complex.I * (μ : ℂ)) * Complex.exp (Complex.I * (s : ℂ))) by
        ring, neg_mul, hexp_add, show -Complex.exp (Complex.I * ((μ + s : ℝ) : ℂ)) + 1 =
        1 - Complex.exp (Complex.I * ((μ + s : ℝ) : ℂ)) by ring],
    two_I_mul_exp_div_one_sub_exp hμs_notMem] at hgen
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (hgen.congr_fun fun k ↦ by
      rw [apostolCotCoeff_apply, mul_pow, pow_succ']; dsimp [lam]; push_cast; ring :
      HasSum (fun k : ℕ ↦ apostolCotCoeff k μ * ((s ^ k / (k.factorial : ℝ) : ℝ) : ℂ))
        (-(1 / Real.tan ((μ + s) / 2) : ℂ) - Complex.I))
  rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Complex.ofReal_one, mul_one, (apostolCotCoeff_zero hμ).1,
    show -(1 / Real.tan ((μ + s) / 2) : ℂ) - Complex.I - (-(1 / Real.tan (μ / 2) : ℂ) - Complex.I) =
      (((-1 / Real.tan ((μ + s) / 2) - (-1 / Real.tan (μ / 2)) : ℝ) : ℂ)) by
      simp only [neg_div, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_one]; ring] at hshift
  exact hshift

private lemma coeff_eq_iteratedDeriv_div_factorial {f : ℝ → ℝ} {c : ℕ → ℝ} {μ R : ℝ}
    (hR0 : 0 < R) (hs : ∀ {s : ℝ}, |s| < R → HasSum (fun n : ℕ ↦ c n * s ^ n) (f (μ + s)))
    (n : ℕ) : (n.factorial : ℝ) * c n = iteratedDeriv n f μ := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  let r : NNReal := ⟨R / 2, by positivity⟩
  have hr_pos : 0 < (r : ℝ) := by change 0 < R / 2; positivity
  have hr_lt : |(r : ℝ)| < R := by rw [abs_of_pos hr_pos]; change R / 2 < R; linarith
  have htend0 : Tendsto (fun k : ℕ ↦ ‖p k‖ * (r : ℝ) ^ k) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp (hs hr_lt).summable.tendsto_atTop_zero).congr fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
        Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg]
  have hf_ball : HasFPowerSeriesOnBall f p μ (r : ENNReal) :=
    ⟨p.le_radius_of_tendsto htend0, ENNReal.coe_pos.mpr (Subtype.mk_lt_mk.mpr hr_pos),
      fun {y} hy ↦ by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs] at hy
        have h1 : |y| < R / 2 := (ENNReal.ofReal_lt_coe_iff (abs_nonneg y)).mp hy
        exact (hs (by linarith)).congr_fun fun k ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]⟩
  have hfac := hf_ball.factorial_smul (y := (1 : ℝ)) n
  rwa [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac

/-- For $\mu \notin 2\pi\mathbb{Z}$ and $1 \le k$, `apostolCotCoeff k μ` is real and equals
`apostolCotFun k μ`. -/
theorem apostolCotCoeff_eq_ofReal {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    (apostolCotCoeff k μ).im = 0 ∧ apostolCotCoeff k μ = (apostolCotFun k μ : ℂ) := by
  let R : ℝ := Metric.infDist μ (Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi)
  have hR0 : 0 < R := infDist_two_pi_int_pos hμ
  let cIm : ℕ → ℝ := fun
    | 0 => 0
    | m + 1 => (apostolCotCoeff (m + 1) μ).im / ((m + 1).factorial : ℝ)
  have hIm_sum : ∀ {s : ℝ}, |s| < R → HasSum (fun n : ℕ ↦ cIm n * s ^ n) (0 : ℝ) := fun {s} hs ↦ by
    have him := Complex.imCLM.hasSum (hasSum_apostolCotCoeff_shift hμ hs)
    rw [Complex.imCLM_apply, Complex.ofReal_im] at him
    rw [← hasSum_nat_add_iff' 1]; simpa [cIm] using (him.congr_fun fun m ↦ by
      change (apostolCotCoeff (m + 1) μ).im / ((m + 1).factorial : ℝ) * s ^ (m + 1) =
        (apostolCotCoeff (m + 1) μ * ((s ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) : ℂ)).im
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]; ring :
      HasSum (fun m : ℕ ↦ cIm (m + 1) * s ^ (m + 1)) (0 : ℝ))
  let cRe : ℕ → ℝ := fun
    | 0 => -1 / Real.tan (μ / 2)
    | m + 1 => (apostolCotCoeff (m + 1) μ).re / ((m + 1).factorial : ℝ)
  have hRe_sum : ∀ {s : ℝ}, |s| < R →
      HasSum (fun n : ℕ ↦ cRe n * s ^ n) (-1 / Real.tan ((μ + s) / 2)) := fun {s} hs ↦ by
    have hre := Complex.reCLM.hasSum (hasSum_apostolCotCoeff_shift hμ hs)
    rw [Complex.reCLM_apply, Complex.ofReal_re] at hre
    exact (hasSum_nat_add_iff' 1).mp (by
      simpa [cRe] using (hre.congr_fun fun m ↦ by
        change (apostolCotCoeff (m + 1) μ).re / ((m + 1).factorial : ℝ) * s ^ (m + 1) =
          (apostolCotCoeff (m + 1) μ * ((s ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) : ℂ)).re
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring :
        HasSum (fun m : ℕ ↦ cRe (m + 1) * s ^ (m + 1))
          (-1 / Real.tan ((μ + s) / 2) - (-1 / Real.tan (μ / 2)))))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hfac_ne : ((m + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have him_zero : (apostolCotCoeff (m + 1) μ).im = 0 := by
    have h0 := coeff_eq_iteratedDeriv_div_factorial
      (f := fun _ : ℝ ↦ (0 : ℝ)) (μ := μ) hR0 hIm_sum (m + 1)
    rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)] at h0
    dsimp only [cIm] at h0; rwa [mul_div_cancel₀ _ hfac_ne] at h0
  have hre_eq : (apostolCotCoeff (m + 1) μ).re = apostolCotFun (m + 1) μ := by
    have h1 := coeff_eq_iteratedDeriv_div_factorial
      (f := fun u : ℝ ↦ -1 / Real.tan (u / 2)) hR0 hRe_sum (m + 1)
    dsimp [cRe] at h1
    rwa [mul_div_cancel₀ _ hfac_ne, show (fun u : ℝ ↦ -1 / Real.tan (u / 2)) =
        fun u : ℝ ↦ -(1 / Real.tan (u / 2)) by ext u; ring,
      iteratedDeriv_fun_neg, ← apostolCotFun_apply] at h1
  exact ⟨him_zero, Complex.ext (by rw [Complex.ofReal_re]; exact hre_eq)
    (by rw [Complex.ofReal_im]; exact him_zero)⟩

/-- Subtracted Taylor generating series for `apostolCotFun` on
$\lvert w - \mu \rvert < d(\mu, 2\pi\mathbb{Z})$. -/
theorem hasSum_apostolCotFun_sub {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) {w : ℝ}
    (hw : |w - μ| < Metric.infDist μ (Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi)) :
    HasSum (fun k : ℕ ↦ apostolCotFun (k + 1) μ * (w - μ) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (-1 / Real.tan (w / 2) - (-1 / Real.tan (μ / 2))) := by
  have hre := Complex.reCLM.hasSum (hasSum_apostolCotCoeff_shift hμ hw)
  rw [Complex.reCLM_apply, Complex.ofReal_re, show μ + (w - μ) = w by ring] at hre
  refine hre.congr_fun fun k ↦ ?_
  change apostolCotFun (k + 1) μ * (w - μ) ^ (k + 1) / ((k + 1).factorial : ℝ) =
    (apostolCotCoeff (k + 1) μ * (((w - μ) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ)).re
  rw [(apostolCotCoeff_eq_ofReal hμ (Nat.succ_pos k)).2, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_div_assoc]

/-- Full Taylor generating series for `apostolCotFun` on
$\lvert w - \mu \rvert < d(\mu, 2\pi\mathbb{Z})$. -/
theorem hasSum_apostolCotFun {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) {w : ℝ}
    (hw : |w - μ| < Metric.infDist μ (Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi)) :
    HasSum (fun k : ℕ ↦ apostolCotFun k μ * (w - μ) ^ k / (k.factorial : ℝ))
      (-1 / Real.tan (w / 2)) := by
  have h0 : apostolCotFun 0 μ * (w - μ) ^ 0 / (Nat.factorial 0 : ℝ) = -1 / Real.tan (μ / 2) := by
    rw [apostolCotFun_apply, iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, neg_div]
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0]; exact hasSum_apostolCotFun_sub hμ hw

/-- Combined real-valuedness, iterated-derivative formula, and Taylor generating series for
$\widetilde{\mathbf{E}}_k(\mu)$ when $\mu \notin 2\pi\mathbb{Z}$. -/
theorem lem_Ekmutilde {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    (apostolCotCoeff 0 μ = -(1 / Real.tan (μ / 2) : ℂ) - Complex.I ∧
        (apostolCotCoeff 0 μ).im ≠ 0) ∧
      (∀ {k : ℕ}, 1 ≤ k →
        (apostolCotCoeff k μ).im = 0 ∧ apostolCotCoeff k μ = (apostolCotFun k μ : ℂ)) ∧
      (∀ {w : ℝ},
        |w - μ| < Metric.infDist μ (Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) →
          HasSum (fun k : ℕ ↦
              apostolCotFun (k + 1) μ * (w - μ) ^ (k + 1) / ((k + 1).factorial : ℝ))
            (-1 / Real.tan (w / 2) - (-1 / Real.tan (μ / 2)))) :=
  ⟨⟨(apostolCotCoeff_zero hμ).1, by rw [(apostolCotCoeff_zero hμ).2]; norm_num⟩,
    fun hk ↦ apostolCotCoeff_eq_ofReal hμ hk, fun hw ↦ hasSum_apostolCotFun_sub hμ hw⟩

/-- Real cotangent-derivative formula $\widetilde{\mathcal{Z}}(k; \mu) =
\frac{\widetilde{\mathbf{E}}_k(\mu)}{2 \cdot k!}$ for $\mu \notin 2\pi\mathbb{Z}$ and $1 \le k$. -/
theorem cor_summusa {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    apostolPosZ k μ = apostolCotFun k μ / (2 * (k.factorial : ℝ)) := by
  have hC := teo_summusa hμ hk
  have h1 : (1 / (2 * (k.factorial : ℂ))) * Complex.I ^ (k + 1) * Complex.exp (Complex.I * (μ : ℂ))
      * (Polynomial.apostolEuler (-Complex.exp (Complex.I * (μ : ℂ))) k).eval 1 =
      (1 / (2 * (k.factorial : ℂ))) * apostolCotCoeff k μ := by rw [apostolCotCoeff_apply]; ring
  rw [h1, (apostolCotCoeff_eq_ofReal hμ hk).2] at hC
  exact Complex.ofReal_inj.mp (by push_cast; linear_combination hC)

/-- Real `HasSum` form of `cor_summusa` for $\mu \notin 2\pi\mathbb{Z}$ and $1 \le k$. -/
theorem cor_summusa_hasSum {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℤ ↦ 1 / ((2 * (m : ℝ) * Real.pi - μ) ^ (k + 1)))
      (apostolCotFun k μ / (2 * (k.factorial : ℝ))) :=
  cor_summusa hμ hk ▸ hasSum_apostolPosZ hk hμ

/-- Derivative recurrence $\widetilde{\mathcal{Z}}(k + 1; \mu) =
\frac{1}{k + 1} \frac{d}{d\mu} \widetilde{\mathcal{Z}}(k; \mu)$ for $\mu \notin 2\pi\mathbb{Z}$,
$1 \le k$. -/
theorem apostolPosZ_succ_eq_deriv_div {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    apostolPosZ (k + 1) μ = deriv (fun u ↦ apostolPosZ k u) μ / ((k + 1 : ℕ) : ℝ) := by
  have hev : (fun u : ℝ ↦ apostolPosZ k u) =ᶠ[𝓝 μ]
      fun u : ℝ ↦ (-(iteratedDeriv k fun t : ℝ ↦ 1 / Real.tan (t / 2))) u /
        (2 * (k.factorial : ℝ)) := by
    filter_upwards [isClosed_two_pi_int.isOpen_compl.mem_nhds hμ] with u hu
    rw [cor_summusa hu hk, apostolCotFun_apply]; rfl
  rw [hev.deriv_eq, deriv_div_const, deriv.neg, ← iteratedDeriv_succ, ← apostolCotFun_apply,
    cor_summusa hμ (by omega), Nat.factorial_succ]
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast; field_simp [hfac_ne, hk1_ne]

private lemma apostolPosZ_succ_of_hasDerivAt {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ} {d μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) (hd : HasDerivAt g d μ)
    (hg : ∀ {u : ℝ}, u ∉ Set.range (fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) → apostolPosZ k u = g u) :
    apostolPosZ (k + 1) μ = d / ((k + 1 : ℕ) : ℝ) := by
  have hev : (fun u : ℝ ↦ apostolPosZ k u) =ᶠ[𝓝 μ] g := by
    filter_upwards [isClosed_two_pi_int.isOpen_compl.mem_nhds hμ] with u hu using hg hu
  rw [apostolPosZ_succ_eq_deriv_div hμ hk, hev.deriv_eq, hd.deriv]

private lemma hasDerivAt_cos_linear (a u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-a * Real.sin (a * u)) u :=
  ((Real.hasDerivAt_cos (a * u)).comp u ((hasDerivAt_id u).const_mul a)).congr_deriv (by ring)

private lemma hasDerivAt_sin_pow_half (n : ℕ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * Real.sin (u / 2) ^ n * Real.cos (u / 2) / 2) u := by
  have h0 := (Real.hasDerivAt_sin (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (u / 2) / 2) u :=
    h0.congr_deriv (by ring)
  exact (hs.pow (n + 1)).congr_deriv (by push_cast; ring)

private lemma trig_half_expansions (μ : ℝ) :
    let s := Real.sin (μ / 2); let c := Real.cos (μ / 2); let c2 := c ^ 2 - s ^ 2
    Real.sin μ = 2 * s * c ∧ Real.cos μ = c2 ∧ Real.sin (3 * μ / 2) = 3 * s - 4 * s ^ 3 ∧
      Real.cos (3 * μ / 2) = 4 * c ^ 3 - 3 * c ∧ Real.sin (2 * μ) = 4 * s * c * c2 ∧
      Real.cos (2 * μ) = c2 ^ 2 - 4 * s ^ 2 * c ^ 2 ∧
      Real.sin (5 * μ / 2) = (3 * s - 4 * s ^ 3) * c2 + (4 * c ^ 3 - 3 * c) * (2 * s * c) ∧
      Real.cos (5 * μ / 2) = (4 * c ^ 3 - 3 * c) * c2 - (3 * s - 4 * s ^ 3) * (2 * s * c) ∧
      Real.cos (3 * μ) = 4 * c2 ^ 3 - 3 * c2 := by
  dsimp only
  have hs2 : Real.sin μ = 2 * Real.sin (μ / 2) * Real.cos (μ / 2) := by
    rw [show μ = 2 * (μ / 2) by ring, Real.sin_two_mul, show 2 * (μ / 2) / 2 = μ / 2 by ring]
  have hc2 : Real.cos μ = Real.cos (μ / 2) ^ 2 - Real.sin (μ / 2) ^ 2 := by
    rw [show μ = 2 * (μ / 2) by ring, Real.cos_two_mul', show 2 * (μ / 2) / 2 = μ / 2 by ring]
  have hs3 : Real.sin (3 * μ / 2) = 3 * Real.sin (μ / 2) - 4 * Real.sin (μ / 2) ^ 3 := by
    rw [show 3 * μ / 2 = 3 * (μ / 2) by ring, Real.sin_three_mul]
  have hc3 : Real.cos (3 * μ / 2) = 4 * Real.cos (μ / 2) ^ 3 - 3 * Real.cos (μ / 2) := by
    rw [show 3 * μ / 2 = 3 * (μ / 2) by ring, Real.cos_three_mul]
  exact ⟨hs2, hc2, hs3, hc3, by rw [Real.sin_two_mul, hs2, hc2]; ring,
    by rw [Real.cos_two_mul', hc2, hs2]; ring,
    by rw [show 5 * μ / 2 = 3 * μ / 2 + μ by ring, Real.sin_add, hs3, hc3, hc2, hs2],
    by rw [show 5 * μ / 2 = 3 * μ / 2 + μ by ring, Real.cos_add, hs3, hc3, hc2, hs2],
    by rw [Real.cos_three_mul, hc2]⟩

private lemma sin_pows (x : ℝ) :
    Real.sin x ^ 2 = 1 - Real.cos x ^ 2 ∧ Real.sin x ^ 4 = (1 - Real.cos x ^ 2) ^ 2 ∧
      Real.sin x ^ 6 = (1 - Real.cos x ^ 2) ^ 3 :=
  ⟨Real.sin_sq x, by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sin_sq],
    by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sin_sq]⟩

/-- Closed-form value $\widetilde{\mathcal{Z}}(2; \mu) = \frac{-\cos(\mu / 2)}{8 \sin^3(\mu / 2)}$
for $\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPosZ_two {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    apostolPosZ 2 μ = -Real.cos (μ / 2) / (8 * Real.sin (μ / 2) ^ 3) := by
  have hs := sin_half_ne_zero_of_notMem hμ
  have hd := (hasDerivAt_const μ (1 : ℝ)).div
    ((hasDerivAt_sin_pow_half 1 μ).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))
  rw [apostolPosZ_succ_of_hasDerivAt le_rfl hμ hd (fun hu ↦ by rw [apostolPosZ_one hu]; dsimp)]
  push_cast; field_simp [hs]; ring

/-- Closed-form value $\widetilde{\mathcal{Z}}(3; \mu) = \frac{2 + \cos \mu}{48 \sin^4(\mu / 2)}$
for $\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPosZ_three {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    apostolPosZ 3 μ = (2 + Real.cos μ) / (48 * Real.sin (μ / 2) ^ 4) := by
  have hs := sin_half_ne_zero_of_notMem hμ
  have hd := (hasDerivAt_cos_linear (1 / 2) μ).neg.div
    ((hasDerivAt_sin_pow_half 2 μ).const_mul 8) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs))
  rw [apostolPosZ_succ_of_hasDerivAt (by omega) hμ hd
    (fun hu ↦ by rw [apostolPosZ_two hu]; dsimp; ring_nf)]
  dsimp only [Pi.neg_apply]; obtain ⟨_, hc2, _⟩ := trig_half_expansions μ
  obtain ⟨p2, _⟩ := sin_pows (μ * (1 / 2)); rw [hc2, show (1 / 2 : ℝ) * μ = μ / 2 by ring]
  push_cast; field_simp [hs]; ring_nf; simp only [p2]; ring

/-- Closed-form value $\widetilde{\mathcal{Z}}(4; \mu) =
\frac{-11 \cos(\mu / 2) - \cos(3\mu / 2)}{384 \sin^5(\mu / 2)}$ for $\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPosZ_four {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    apostolPosZ 4 μ =
      (-11 * Real.cos (μ / 2) - Real.cos (3 * μ / 2)) / (384 * Real.sin (μ / 2) ^ 5) := by
  have hs := sin_half_ne_zero_of_notMem hμ
  have hd := ((hasDerivAt_const μ (2 : ℝ)).add (hasDerivAt_cos_linear 1 μ)).div
    ((hasDerivAt_sin_pow_half 3 μ).const_mul 48) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hs))
  rw [apostolPosZ_succ_of_hasDerivAt (by omega) hμ hd
    (fun hu ↦ by rw [apostolPosZ_three hu]; dsimp; ring_nf)]
  dsimp only [Pi.add_apply]; obtain ⟨hs2, hc2, _, hc3, _⟩ := trig_half_expansions μ
  rw [one_mul, hs2, hc2, hc3]; push_cast; field_simp [hs]; ring

/-- Closed-form value $\widetilde{\mathcal{Z}}(5; \mu) =
\frac{33 + 26 \cos \mu + \cos(2\mu)}{3840 \sin^6(\mu / 2)}$ for $\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPosZ_five {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    apostolPosZ 5 μ =
      (33 + 26 * Real.cos μ + Real.cos (2 * μ)) / (3840 * Real.sin (μ / 2) ^ 6) := by
  have hs := sin_half_ne_zero_of_notMem hμ
  have hd := (((hasDerivAt_cos_linear (1 / 2) μ).const_mul (-11)).sub
    (hasDerivAt_cos_linear (3 / 2) μ)).div ((hasDerivAt_sin_pow_half 4 μ).const_mul 384)
    (mul_ne_zero (by norm_num) (pow_ne_zero 5 hs))
  rw [apostolPosZ_succ_of_hasDerivAt (by omega) hμ hd
    (fun hu ↦ by rw [apostolPosZ_four hu]; dsimp; ring_nf)]
  dsimp only [Pi.sub_apply]; obtain ⟨_, hc2, hs3, hc3, _, hc4, _⟩ := trig_half_expansions μ
  obtain ⟨p2, p4, _⟩ := sin_pows (μ * (1 / 2))
  rw [show (1 / 2 : ℝ) * μ = μ / 2 by ring, show (3 / 2 : ℝ) * μ = 3 * μ / 2 by ring,
    hs3, hc3, hc2, hc4]; push_cast; field_simp [hs]; ring_nf; simp only [p2, p4]; ring

/-- Closed-form value $\widetilde{\mathcal{Z}}(6; \mu) =
\frac{-302 \cos(\mu / 2) - 57 \cos(3\mu / 2) - \cos(5\mu / 2)}{46080 \sin^7(\mu / 2)}$ for
$\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPosZ_six {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    apostolPosZ 6 μ = (-302 * Real.cos (μ / 2) - 57 * Real.cos (3 * μ / 2) -
      Real.cos (5 * μ / 2)) / (46080 * Real.sin (μ / 2) ^ 7) := by
  have hs := sin_half_ne_zero_of_notMem hμ
  have hd := ((((hasDerivAt_const μ (33 : ℝ)).add
    ((hasDerivAt_cos_linear 1 μ).const_mul 26)).add
    (hasDerivAt_cos_linear 2 μ))).div ((hasDerivAt_sin_pow_half 5 μ).const_mul 3840)
    (mul_ne_zero (by norm_num) (pow_ne_zero 6 hs))
  rw [apostolPosZ_succ_of_hasDerivAt (by omega) hμ hd
    (fun hu ↦ by rw [apostolPosZ_five hu]; dsimp; ring_nf)]
  dsimp only [Pi.add_apply]; obtain ⟨hs2, hc2, _, hc3, hs4, hc4, _, hc5, _⟩ :=
    trig_half_expansions μ
  obtain ⟨p2, p4, _⟩ := sin_pows (μ * (1 / 2)); rw [one_mul, hs2, hc2, hc3, hs4, hc4, hc5]
  push_cast; field_simp [hs]; ring_nf; simp only [p2, p4]; ring

/-- Closed-form value $\widetilde{\mathcal{Z}}(7; \mu) =
\frac{1208 + 1191 \cos \mu + 120 \cos(2\mu) + \cos(3\mu)}{645120 \sin^8(\mu / 2)}$ for
$\mu \notin 2\pi\mathbb{Z}$. -/
theorem apostolPosZ_seven {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ 2 * (m : ℝ) * Real.pi) :
    apostolPosZ 7 μ = (1208 + 1191 * Real.cos μ + 120 * Real.cos (2 * μ) + Real.cos (3 * μ)) /
      (645120 * Real.sin (μ / 2) ^ 8) := by
  have hs := sin_half_ne_zero_of_notMem hμ
  have hd := ((((hasDerivAt_cos_linear (1 / 2) μ).const_mul (-302)).sub
    ((hasDerivAt_cos_linear (3 / 2) μ).const_mul 57)).sub
    (hasDerivAt_cos_linear (5 / 2) μ)).div ((hasDerivAt_sin_pow_half 6 μ).const_mul 46080)
    (mul_ne_zero (by norm_num) (pow_ne_zero 7 hs))
  rw [apostolPosZ_succ_of_hasDerivAt (by omega) hμ hd
    (fun hu ↦ by rw [apostolPosZ_six hu]; dsimp; ring_nf)]
  dsimp only [Pi.sub_apply]; obtain ⟨_, hc2, hs3, hc3, _, hc4, hs5, hc5, hc6⟩ :=
    trig_half_expansions μ
  obtain ⟨p2, p4, p6⟩ := sin_pows (μ * (1 / 2))
  rw [show (1 / 2 : ℝ) * μ = μ / 2 by ring, show (3 / 2 : ℝ) * μ = 3 * μ / 2 by ring,
    show (5 / 2 : ℝ) * μ = 5 * μ / 2 by ring, hc2, hs3, hc3, hc4, hs5, hc5, hc6]
  push_cast; field_simp [hs]; ring_nf; simp only [p2, p4, p6]; ring

end Papers.arxiv_2307_08063
