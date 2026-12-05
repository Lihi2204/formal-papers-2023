module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.A2Framework
public import Papers.arxiv_2307_15822.ChebyshevPSD
public import Papers.arxiv_2307_15822.SmallABounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Polynomial

/-!
# Six-Point Magic Interpolant, Coefficient Positivity, and Outer Boundary Strips

Formalizes the six-point polynomial interpolant construction and Section 5.1 outer-strip dominance
of Hardin and Tenpas, *Universally Optimal Periodic Configurations in the Plane*
(`arXiv:2307.15822v4`), proved under standard Lean axioms:

* Scaling bridges `a00Large_eq_smul_a00Small`, `a01Large_eq_smul_a01Small`,
  `a10Large_eq_smul_a10Small`, `a02Large_eq_smul_a02Small`, and `g6Large_eq_smul_g6Small`
  connecting the Gaussian-sum and theta-series normalizations for all `0 < a`.
* Monomial expansion `g6Large_eq_monomial`, partial derivatives of `g6Large` and `tildeFL`, the
  five interpolation conditions at `(-1, -1)`, `(1, -1 / 2)`, and `(-1, 1 / 2)`, and the Hermite
  interpolant decomposition `g6Large_eq_hermiteInterp`.
* Left-boundary inequality `leftboundary`, strict horizontal-slice convexity
  `tangent_tildeFL_sub_g6Large_lt`, coefficient positivity `nonnegcoeff`, and Chebyshev-$T$
  positivity `g6Large_eq_chebyshev_T`.
* Necessary boundary derivative conditions `necConds` for all `0 < a`, horizontal-slice lemmas
  `horizslices_left` and `horizslices_right`, upper-strip dominance
  `tildeFL_ge_g6Large_upper_strip`, right-boundary inequality `rightboundary`, and lower-strip
  dominance `tildeFL_ge_g6Large_lower_strip`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 5 preamble (`\label{section6}`, `\eqref{tgH}`, `\eqref{derivative equality}`,
  `\eqref{omega6aForm}`, Lemma `\label{leftboundary}`, Proposition `\label{nonnegcoeff}`, lines
  1441–1525).
* Section 5.1 (Lemmas `\label{necConds}`, and `\label{t2<-1/2}`, lines 1532–1621).

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`):
* Line 1469 writes $H_{\{-1/2, -1/2\}}(\tilde{f}_2)(t_2) = \tilde{f}_2(-1/2) +
  \tilde{f}_2'(-1/2)(t_2 + 1/2)^2$ with $(t_2 + 1/2)^2$ in place of the linear factor
  $(t_2 + 1/2)$; `hermiteInterp_two_double_sq_typo_ne` refutes the squared exponent at $a = 1$,
  $t_2 = 0$.
* Line 1490 of `\eqref{omega6aForm}` writes $a_{0,1} = \tilde{f}_1(-1)\tilde{f}_2'(-1/2)$ where
  $a_{0,1} = \tilde{f}_1(-1)\tilde{f}_2'(1/2) = \tilde{f}_1(1)\tilde{f}_2'(-1/2)$ holds;
  `a01Large_ne_neg_one_neg_half` proves strict inequality for every $a > 0$.
-/

public section

namespace Papers.arxiv_2307_15822

noncomputable section

open Filter Polynomial Real Set Topology
open scoped ContDiff Polynomial

/-! ### 1. Normalization Bridges, Monomial Expansion, and Partial Derivatives -/

private lemma sqrt_pi_div_mul_eq {a : ℝ} (ha : 0 < a) :
    Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (3 * a)) =
      Real.pi / (Real.sqrt 3 * a) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← Real.sqrt_mul (by positivity),
    show Real.pi / a * (Real.pi / (3 * a)) = (Real.pi / (Real.sqrt 3 * a)) ^ 2 by
      rw [div_pow, mul_pow, hsq3]; ring,
    Real.sqrt_sq (by positivity)]

private lemma deriv_f2Large_eq_f2Small (a t₂ : ℝ) :
    deriv (f2Large a) t₂ = Real.sqrt (Real.pi / (3 * a)) * deriv (f2Small a) t₂ := by
  rw [f2Large_eq_f1Large_fun, deriv_f1Large, funext (f2Small_def a)]

private lemma iteratedDeriv_f2Large_pos_on_Icc {a : ℝ} (ha : 0 < a) (n : ℕ) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) : 0 < iteratedDeriv n (f2Large a) t₂ := by
  rw [f2Large_eq_f1Large_fun]
  exact iteratedDeriv_f1Large_pos (by positivity) n ht₂

private lemma deriv_f2Large_pos_on_Icc {a : ℝ} (ha : 0 < a) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) : 0 < deriv (f2Large a) t₂ := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_f2Large_pos_on_Icc ha 1 ht₂

private lemma differentiable_iteratedDeriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (n : ℕ) : Differentiable ℝ (iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_iterate]
  exact ((hf.of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)).iterate_deriv n).differentiable (by simp)

private lemma differentiable_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    Differentiable ℝ (deriv f) := by
  simpa only [iteratedDeriv_one] using differentiable_iteratedDeriv_of_contDiff hf 1

/-- Scaling identity relating `a00Large a` and `a00Small a` for `0 < a`. -/
theorem a00Large_eq_smul_a00Small {a : ℝ} (ha : 0 < a) :
    a00Large a = (Real.pi / (Real.sqrt 3 * a)) * a00Small a := by
  rw [a00Large_def, a00Small_def, f1Large_mul_f2Large_eq ha, f1Large_mul_f2Large_eq ha,
    ← f1Small_def, ← f2Small_def, ← f1Small_def, ← f2Small_def]
  ring

/-- Scaling identity relating `a01Large a` and `a01Small a` for `0 < a`. -/
theorem a01Large_eq_smul_a01Small {a : ℝ} (ha : 0 < a) :
    a01Large a = (Real.pi / (Real.sqrt 3 * a)) * a01Small a := by
  rw [a01Large_eq ha, a01Small_def, f1Large_def, ← f1Small_def, deriv_f2Large_eq_f2Small]
  calc (Real.sqrt (Real.pi / a) * f1Small a (-1)) *
        (Real.sqrt (Real.pi / (3 * a)) * deriv (f2Small a) (1 / 2))
      = (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (3 * a))) *
          (f1Small a (-1) * deriv (f2Small a) (1 / 2)) := by ring
    _ = (Real.pi / (Real.sqrt 3 * a)) * (f1Small a (-1) * deriv (f2Small a) (1 / 2)) := by
        rw [sqrt_pi_div_mul_eq ha]

/-- Scaling identity relating `a10Large a` and `a10Small a` for `0 < a`. -/
theorem a10Large_eq_smul_a10Small {a : ℝ} (ha : 0 < a) :
    a10Large a = (Real.pi / (Real.sqrt 3 * a)) * a10Small a := by
  rw [a10Large_def, a10Small_def, a01Large_eq_smul_a01Small ha, f1Large_mul_f2Large_eq ha,
    f1Large_mul_f2Large_eq ha, ← f1Small_def, ← f2Small_def, ← f1Small_def, ← f2Small_def]
  ring

/-- Scaling identity relating `a02Large a` and `a02Small a` for `0 < a`. -/
theorem a02Large_eq_smul_a02Small {a : ℝ} (ha : 0 < a) :
    a02Large a = (Real.pi / (Real.sqrt 3 * a)) * a02Small a := by
  rw [a02Large_def, a02Small_def, f1Large_def, ← f1Small_def, f2Large_def, f2Large_def,
    ← f2Small_def, ← f2Small_def, deriv_f2Large_eq_f2Small]
  calc (4 / 9 : ℝ) * (Real.sqrt (Real.pi / a) * f1Small a (-1)) *
        (Real.sqrt (Real.pi / (3 * a)) * f2Small a (-1) -
          Real.sqrt (Real.pi / (3 * a)) * f2Small a (1 / 2) +
          (3 / 2 : ℝ) * (Real.sqrt (Real.pi / (3 * a)) * deriv (f2Small a) (1 / 2)))
      = (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (3 * a))) *
          ((4 / 9 : ℝ) * f1Small a (-1) *
            (f2Small a (-1) - f2Small a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Small a) (1 / 2))) := by
        ring
    _ = _ := by rw [sqrt_pi_div_mul_eq ha]

/-- Scaling identity relating `g6Large a` and `g6Small a` for `0 < a`. -/
theorem g6Large_eq_smul_g6Small {a : ℝ} (ha : 0 < a) (t : ℝ × ℝ) :
    g6Large a t = (Real.pi / (Real.sqrt 3 * a)) * g6Small a t := by
  rw [g6Large_def, g6Small_def, a00Large_eq_smul_a00Small ha, a10Large_eq_smul_a10Small ha,
    a01Large_eq_smul_a01Small ha, a02Large_eq_smul_a02Small ha]
  ring

/-- Monomial expansion of `g6Large a p` in terms of `b00Large`, `a10Large`, `a01Large`, and
`a02Large`. -/
theorem g6Large_eq_monomial (a : ℝ) (p : ℝ × ℝ) :
    g6Large a p =
      b00Large a + a10Large a * p.1 + a01Large a * p.2 +
        a02Large a * p.1 * p.2 + a02Large a * p.2 ^ 2 := by
  rw [g6Large_def, b00Large_def]
  ring

private lemma hasDerivAt_g6Large_fst (a : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun s₁ ↦ g6Large a (s₁, p.2)) (a10Large a + a02Large a * p.2) p.1 := by
  rw [funext fun s₁ ↦ g6Large_def a (s₁, p.2)]
  have h1 : HasDerivAt (fun s₁ : ℝ ↦ a00Large a + a10Large a * s₁ + a01Large a * p.2)
      (a10Large a) p.1 :=
    (((hasDerivAt_const p.1 (a00Large a)).add
      ((hasDerivAt_id p.1).const_mul (a10Large a))).add
      (hasDerivAt_const p.1 (a01Large a * p.2))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s₁ : ℝ ↦ a02Large a * (s₁ * p.2 + p.2 ^ 2 + 1 / 4))
      (a02Large a * p.2) p.1 :=
    ((((hasDerivAt_id p.1).mul_const p.2).add (hasDerivAt_const p.1 (p.2 ^ 2))).add
      (hasDerivAt_const p.1 (1 / 4 : ℝ))).const_mul (a02Large a) |>.congr_deriv (by ring)
  exact h1.add h2

private lemma hasDerivAt_g6Large_snd (a : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun s₂ ↦ g6Large a (p.1, s₂))
      (a01Large a + a02Large a * (p.1 + 2 * p.2)) p.2 := by
  rw [funext fun s₂ ↦ g6Large_def a (p.1, s₂)]
  dsimp only
  have h1 : HasDerivAt (fun s₂ : ℝ ↦ a00Large a + a10Large a * p.1 + a01Large a * s₂)
      (a01Large a) p.2 :=
    ((hasDerivAt_const p.2 (a00Large a + a10Large a * p.1)).add
      ((hasDerivAt_id p.2).const_mul (a01Large a))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s₂ : ℝ ↦ a02Large a * (p.1 * s₂ + s₂ ^ 2 + 1 / 4))
      (a02Large a * (p.1 + 2 * p.2)) p.2 :=
    ((((hasDerivAt_id p.2).const_mul p.1).add (hasDerivAt_pow 2 p.2)).add
      (hasDerivAt_const p.2 (1 / 4 : ℝ))).const_mul (a02Large a) |>.congr_deriv
      (by push_cast; ring)
  exact h1.add h2

/-- First partial derivative of `g6Large a` with respect to the first coordinate. -/
theorem deriv_g6Large_fst_eq (a : ℝ) (p : ℝ × ℝ) :
    deriv (fun s₁ ↦ g6Large a (s₁, p.2)) p.1 = a10Large a + a02Large a * p.2 :=
  (hasDerivAt_g6Large_fst a p).deriv

/-- First partial derivative of `g6Large a` with respect to the second coordinate. -/
theorem deriv_g6Large_snd_eq (a : ℝ) (p : ℝ × ℝ) :
    deriv (fun s₂ ↦ g6Large a (p.1, s₂)) p.2 =
      a01Large a + a02Large a * (p.1 + 2 * p.2) :=
  (hasDerivAt_g6Large_snd a p).deriv

private lemma hasDerivAt_tildeFL_fst {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    HasDerivAt (fun s₁ ↦ tildeFL a (s₁, p.2)) (deriv (f1Large a) p.1 * f2Large a p.2) p.1 := by
  rw [funext fun s₁ ↦ tildeFL_eq_f1Large_mul_f2Large ha (s₁, p.2)]
  exact (((contDiff_f1Large ha).differentiable (by simp) p.1).hasDerivAt).mul_const
    (f2Large a p.2)

private lemma hasDerivAt_tildeFL_snd {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    HasDerivAt (fun s₂ ↦ tildeFL a (p.1, s₂)) (f1Large a p.1 * deriv (f2Large a) p.2) p.2 := by
  rw [funext fun s₂ ↦ tildeFL_eq_f1Large_mul_f2Large ha (p.1, s₂)]
  exact (((contDiff_f2Large ha).differentiable (by simp) p.2).hasDerivAt).const_mul
    (f1Large a p.1)

/-- First partial derivative of `tildeFL a` with respect to the first coordinate for `0 < a`. -/
theorem deriv_tildeFL_fst_eq {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    deriv (fun s₁ ↦ tildeFL a (s₁, p.2)) p.1 = deriv (f1Large a) p.1 * f2Large a p.2 :=
  (hasDerivAt_tildeFL_fst ha p).deriv

/-- First partial derivative of `tildeFL a` with respect to the second coordinate for `0 < a`. -/
theorem deriv_tildeFL_snd_eq {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    deriv (fun s₂ ↦ tildeFL a (p.1, s₂)) p.2 = f1Large a p.1 * deriv (f2Large a) p.2 :=
  (hasDerivAt_tildeFL_snd ha p).deriv

/-- First partial derivative of `tildeFL a - g6Large a` with respect to the first coordinate. -/
theorem deriv_tildeFL_sub_g6Large_fst_eq {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    deriv (fun s₁ ↦ tildeFL a (s₁, p.2) - g6Large a (s₁, p.2)) p.1 =
      deriv (f1Large a) p.1 * f2Large a p.2 - (a10Large a + a02Large a * p.2) :=
  ((hasDerivAt_tildeFL_fst ha p).sub (hasDerivAt_g6Large_fst a p)).deriv

/-- First partial derivative of `tildeFL a - g6Large a` with respect to the second coordinate. -/
theorem deriv_tildeFL_sub_g6Large_snd_eq {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    deriv (fun s₂ ↦ tildeFL a (p.1, s₂) - g6Large a (p.1, s₂)) p.2 =
      f1Large a p.1 * deriv (f2Large a) p.2 -
        (a01Large a + a02Large a * (p.1 + 2 * p.2)) :=
  ((hasDerivAt_tildeFL_snd ha p).sub (hasDerivAt_g6Large_snd a p)).deriv

/-! ### 2. Five Interpolation Conditions, Hermite Decomposition, and Errata Witnesses -/

/-- Exact value interpolation of `g6Large a` and `tildeFL a` at `(-1, -1)` for `0 < a`. -/
theorem g6Large_eval_neg_one_neg_one {a : ℝ} (ha : 0 < a) :
    g6Large a (-1, -1) = tildeFL a (-1, -1) := by
  rw [g6Large_def, tildeFL_eq_f1Large_mul_f2Large ha, a00Large_def, a10Large_def, a02Large_def,
    a01Large_eq ha]
  dsimp only
  ring

/-- Exact value interpolation of `g6Large a` and `tildeFL a` at `(1, -1 / 2)` for `0 < a`. -/
theorem g6Large_eval_one_neg_half {a : ℝ} (ha : 0 < a) :
    g6Large a (1, -1 / 2) = tildeFL a (1, -1 / 2) := by
  rw [g6Large_def, tildeFL_eq_f1Large_mul_f2Large ha, a00Large_def, a10Large_def]
  dsimp only
  ring

/-- Exact value interpolation of `g6Large a` and `tildeFL a` at `(-1, 1 / 2)` for `0 < a`. -/
theorem g6Large_eval_neg_one_half {a : ℝ} (ha : 0 < a) :
    g6Large a (-1, 1 / 2) = tildeFL a (-1, 1 / 2) := by
  rw [g6Large_def, tildeFL_eq_f1Large_mul_f2Large ha, a00Large_def, a10Large_def]
  dsimp only
  ring

/-- Exact vertical-derivative interpolation of `g6Large a` and `tildeFL a` at `(-1, 1 / 2)` for
`0 < a`. -/
theorem deriv_g6Large_snd_neg_one_half {a : ℝ} (ha : 0 < a) :
    deriv (fun s₂ ↦ g6Large a (-1, s₂)) (1 / 2) =
      deriv (fun s₂ ↦ tildeFL a (-1, s₂)) (1 / 2) := by
  rw [deriv_g6Large_snd_eq a (-1, 1 / 2), deriv_tildeFL_snd_eq ha (-1, 1 / 2), a01Large_eq ha]
  dsimp only
  ring

/-- Exact vertical-derivative interpolation of `g6Large a` and `tildeFL a` at `(1, -1 / 2)` for
`0 < a`. -/
theorem deriv_g6Large_snd_one_neg_half {a : ℝ} (ha : 0 < a) :
    deriv (fun s₂ ↦ g6Large a (1, s₂)) (-1 / 2) =
      deriv (fun s₂ ↦ tildeFL a (1, s₂)) (-1 / 2) := by
  rw [deriv_g6Large_snd_eq a (1, -1 / 2), deriv_tildeFL_snd_eq ha (1, -1 / 2), a01Large_def]
  dsimp only
  ring

/-- Divided-difference representation `a02Large a = f̃₁(-1) f̃₂[-1, 1/2, 1/2]` for `0 < a`. -/
theorem a02Large_eq_hermiteDivDiff {a : ℝ} (ha : 0 < a) :
    a02Large a = f1Large a (-1) * hermiteDivDiff (f2Large a) ![-1, 1 / 2, 1 / 2] := by
  have hcd2 : ContDiff ℝ (2 : ℕ) (f2Large a) := (contDiff_f2Large ha).of_le (by simp)
  rw [hermiteDivDiff_three_double_right hcd2 (by norm_num : (-1 : ℝ) ≠ 1 / 2), a02Large_def]
  ring

/-- Linear relation expressing `a02Large a` via `tildeFL a (-1, -1)`, `a01Large a`, `a10Large a`,
and `a00Large a` for `0 < a`. -/
theorem a02Large_eq_linear_comb {a : ℝ} (ha : 0 < a) :
    a02Large a =
      (4 / 9 : ℝ) * (tildeFL a (-1, -1) + a01Large a + a10Large a - a00Large a) := by
  rw [a02Large_def, tildeFL_eq_f1Large_mul_f2Large ha, a00Large_def, a10Large_def,
    a01Large_eq ha]
  dsimp only
  ring

/-- Hermite interpolant decomposition of `g6Large a` as a convex combination of vertical Hermite
interpolants at `t₁ = ±1` plus the nonnegative correction term `c (1 + t₁)(t₂ + 1 / 2)²`. -/
theorem g6Large_eq_hermiteInterp {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    g6Large a p =
      ((1 - p.1) / 2) * f1Large a (-1) *
          (hermiteInterp (f2Large a) ![-1, 1 / 2, 1 / 2]).eval p.2 +
        ((1 + p.1) / 2) * f1Large a 1 *
          (hermiteInterp (f2Large a) ![-1 / 2, -1 / 2]).eval p.2 +
        ((1 / 2 : ℝ) * f1Large a (-1) *
          hermiteDivDiff (f2Large a) ![-1, 1 / 2, 1 / 2]) *
          ((1 + p.1) * (p.2 + 1 / 2) ^ 2) := by
  have hcd1 : ContDiff ℝ (1 : ℕ) (f2Large a) := (contDiff_f2Large ha).of_le (by simp)
  have hcd2 : ContDiff ℝ (2 : ℕ) (f2Large a) := (contDiff_f2Large ha).of_le (by simp)
  have hne : (-1 : ℝ) ≠ 1 / 2 := by norm_num
  rw [hermiteInterp_three_double_right, hermiteInterp_two_double]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  rw [hermiteDivDiff_pair hcd1 hne, hermiteDivDiff_three_double_right hcd2 hne, g6Large_def,
    a00Large_def, a10Large_def, a02Large_def, a01Large_eq ha]
  have ha01_eq : f1Large a 1 * deriv (f2Large a) (-1 / 2) =
      f1Large a (-1) * deriv (f2Large a) (1 / 2) :=
    (a01Large_def a).symm.trans (a01Large_eq ha)
  linear_combination -((1 + p.1) / 2 * (p.2 - -1 / 2)) * ha01_eq

/-- Counterexample showing that the doubled-node Hermite interpolant `H_{-1/2, -1/2}(f̃₂)` has a
linear factor `(t₂ + 1 / 2)` rather than `(t₂ + 1 / 2)²` at `a = 1`, `t₂ = 0`. -/
theorem hermiteInterp_two_double_sq_typo_ne :
    (hermiteInterp (f2Large 1) ![-1 / 2, -1 / 2]).eval 0 ≠
      f2Large 1 (-1 / 2) + deriv (f2Large 1) (-1 / 2) * (0 + 1 / 2) ^ 2 := by
  rw [hermiteInterp_two_double]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  have hd_pos : 0 < deriv (f2Large 1) (-1 / 2) :=
    deriv_f2Large_pos_on_Icc zero_lt_one ⟨by norm_num, by norm_num⟩
  intro heq
  linarith

/-- Strict inequality `f̃₁(-1) f̃₂'(-1 / 2) < a01Large a` (and hence `≠`) for every `0 < a`. -/
theorem a01Large_ne_neg_one_neg_half {a : ℝ} (ha : 0 < a) :
    a01Large a ≠ f1Large a (-1) * deriv (f2Large a) (-1 / 2) := by
  have hmono : StrictMonoOn (f1Large a) (Set.Icc (-1 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((contDiff_f1Large ha).continuous.continuousOn) fun x hx ↦
      deriv_f1Large_pos ha (interior_subset hx)
  have hf1_lt : f1Large a (-1) < f1Large a 1 :=
    hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hd_pos : 0 < deriv (f2Large a) (-1 / 2) :=
    deriv_f2Large_pos_on_Icc ha ⟨by norm_num, by norm_num⟩
  rw [a01Large_def]
  exact (mul_lt_mul_of_pos_right hf1_lt hd_pos).ne'

/-! ### 3. Left Boundary, Horizontal Convexity, and Coefficient Positivity -/

/-- Left-boundary dominance: `g6Large a (-1, t₂) ≤ tildeFL a (-1, t₂)` for all `t₂ ∈ [-1, 1]`,
with equality if and only if `t₂ = -1` or `t₂ = 1 / 2`. -/
theorem leftboundary {a : ℝ} (ha : 0 < a) {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    g6Large a (-1, t₂) ≤ tildeFL a (-1, t₂) ∧
      (g6Large a (-1, t₂) = tildeFL a (-1, t₂) ↔ t₂ = -1 ∨ t₂ = 1 / 2) := by
  have hg_left : g6Large a (-1, t₂) =
      f1Large a (-1) * (hermiteInterp (f2Large a) ![-1, 1 / 2, 1 / 2]).eval t₂ := by
    rw [g6Large_eq_hermiteInterp ha (-1, t₂)]; ring
  have hF_left : tildeFL a (-1, t₂) = f1Large a (-1) * f2Large a t₂ :=
    tildeFL_eq_f1Large_mul_f2Large ha (-1, t₂)
  have hf1_pos : 0 < f1Large a (-1) := f1Large_pos ha le_rfl
  have hcd3 : ContDiff ℝ (3 : ℕ) (f2Large a) := (contDiff_f2Large ha).of_le (by simp)
  have hnodes : ∀ i : Fin 3, (![-1, 1 / 2, 1 / 2] : Fin 3 → ℝ) i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun i ↦ by fin_cases i <;> simp <;> norm_num
  have hderiv : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 0 < iteratedDeriv 3 (f2Large a) ξ :=
    fun ξ hξ ↦ iteratedDeriv_f2Large_pos_on_Icc ha 3 hξ
  have hprod_eq : (∏ i : Fin 3, (t₂ - (![-1, 1 / 2, 1 / 2] : Fin 3 → ℝ) i)) =
      (t₂ + 1) * (t₂ - 1 / 2) ^ 2 := by
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hprod_nn : 0 ≤ (t₂ + 1) * (t₂ - 1 / 2) ^ 2 :=
    mul_nonneg (by linarith [ht₂.1]) (sq_nonneg _)
  have hsub_nn : 0 ≤ f2Large a t₂ - (hermiteInterp (f2Large a) ![-1, 1 / 2, 1 / 2]).eval t₂ :=
    hermiteInterp_sub_nonneg_of_deriv_pos hcd3 hnodes hderiv ht₂ (hprod_eq ▸ hprod_nn)
  have hpos_iff := hermiteInterp_sub_pos_iff_of_deriv_pos hcd3 hnodes hderiv ht₂
  rw [hprod_eq] at hpos_iff
  refine ⟨by rw [hg_left, hF_left]; nlinarith, ?_⟩
  rw [hg_left, hF_left]
  constructor
  · intro heq
    have hzero : f2Large a t₂ - (hermiteInterp (f2Large a) ![-1, 1 / 2, 1 / 2]).eval t₂ = 0 := by
      have hm : f1Large a (-1) *
          (f2Large a t₂ - (hermiteInterp (f2Large a) ![-1, 1 / 2, 1 / 2]).eval t₂) = 0 := by
        linarith
      exact (mul_eq_zero.mp hm).resolve_left hf1_pos.ne'
    have hnot_pos : ¬(0 < (t₂ + 1) * (t₂ - 1 / 2) ^ 2) := by
      rw [← hpos_iff, hzero]; exact lt_irrefl 0
    have hp0 : (t₂ + 1) * (t₂ - 1 / 2) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hnot_pos) hprod_nn
    rcases mul_eq_zero.mp hp0 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith [sq_eq_zero_iff.mp h2])
  · rintro (rfl | rfl)
    · have h0 := eval_hermiteInterp_at_node (hcd3.of_le (by norm_num)) ![-1, 1 / 2, 1 / 2] 0
      simpa using congrArg (f1Large a (-1) * ·) h0
    · have h1 := eval_hermiteInterp_at_node (hcd3.of_le (by norm_num)) ![-1, 1 / 2, 1 / 2] 1
      simpa using congrArg (f1Large a (-1) * ·) h1

/-- Strict tangent-line lower bound along horizontal slices of `tildeFL a - g6Large a` on
`[-1, 1]` for `0 < a` and `t₂ ∈ [-1, 1]`. -/
theorem tangent_tildeFL_sub_g6Large_lt {a : ℝ} (ha : 0 < a) {t₂ s x : ℝ}
    (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hxs : x ≠ s) :
    (tildeFL a (s, t₂) - g6Large a (s, t₂)) +
        (x - s) * deriv (fun u₁ ↦ tildeFL a (u₁, t₂) - g6Large a (u₁, t₂)) s <
      tildeFL a (x, t₂) - g6Large a (x, t₂) := by
  let φ : ℝ → ℝ := fun u₁ ↦ tildeFL a (u₁, t₂) - g6Large a (u₁, t₂)
  let φ' : ℝ → ℝ :=
    fun u₁ ↦ deriv (f1Large a) u₁ * f2Large a t₂ - (a10Large a + a02Large a * t₂)
  have hφ_deriv : ∀ u₁, HasDerivAt φ (φ' u₁) u₁ := fun u₁ ↦
    (hasDerivAt_tildeFL_fst ha (u₁, t₂)).sub (hasDerivAt_g6Large_fst a (u₁, t₂))
  have hφ'_deriv : ∀ u₁, HasDerivAt φ' (iteratedDeriv 2 (f1Large a) u₁ * f2Large a t₂) u₁ :=
    fun u₁ ↦ by
      dsimp only [φ']
      have hdf1 := (differentiable_deriv_of_contDiff (contDiff_f1Large ha) u₁).hasDerivAt
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hdf1.mul_const (f2Large a t₂)).sub
        (hasDerivAt_const u₁ (a10Large a + a02Large a * t₂))).congr_deriv (by ring)
  have hmono : StrictMonoOn φ' (Set.Icc (-1 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun u _ ↦ (hφ'_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hφ'_deriv u).hasDerivWithinAt) fun u hu ↦
      mul_pos (iteratedDeriv_f1Large_pos ha 2 (interior_subset hu)) (f2Large_pos ha ht₂.1)
  rw [(hφ_deriv s).deriv]
  rcases lt_or_gt_of_ne hxs with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
      (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hφ_deriv u)
    have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans hx.1 hc.1.le, le_trans hc.2.le hs.2⟩
    have hlt_d : φ' c < φ' s := hmono hc_mem hs hc.2
    have hmul := mul_lt_mul_of_pos_right hlt_d (sub_pos.mpr hlt)
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    dsimp only [φ] at hmul
    linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hgt
      (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hφ_deriv u)
    have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans hs.1 hc.1.le, le_trans hc.2.le hx.2⟩
    have hlt_d : φ' s < φ' c := hmono hs hc_mem hc.1
    have hmul := mul_lt_mul_of_pos_right hlt_d (sub_pos.mpr hgt)
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
    dsimp only [φ] at hmul
    linarith

/-- Strict positivity of the six-point interpolant coefficients `a00Large a`, `a01Large a`,
`a10Large a`, `a02Large a`, and `a10Large a - (1 / 2) * a02Large a` for all `0 < a`. -/
theorem nonnegcoeff {a : ℝ} (ha : 0 < a) :
    0 < a00Large a ∧ 0 < a01Large a ∧ 0 < a10Large a ∧ 0 < a02Large a ∧
      0 < a10Large a - (1 / 2 : ℝ) * a02Large a := by
  have ha00 : 0 < a00Large a := by
    rw [a00Large_def]
    exact div_pos (add_pos
      (mul_pos (f1Large_pos ha (by norm_num)) (f2Large_pos ha (by norm_num)))
      (mul_pos (f1Large_pos ha le_rfl) (f2Large_pos ha (by norm_num)))) (by norm_num)
  have ha01 : 0 < a01Large a := by
    rw [a01Large_def]
    exact mul_pos (f1Large_pos ha (by norm_num))
      (deriv_f2Large_pos_on_Icc ha ⟨by norm_num, by norm_num⟩)
  have ha02 : 0 < a02Large a := by
    have hcd2 : ContDiff ℝ (2 : ℕ) (f2Large a) := (contDiff_f2Large ha).of_le (by simp)
    have hnodes : ∀ i : Fin 3, (![-1, 1 / 2, 1 / 2] : Fin 3 → ℝ) i ∈ Set.Icc (-1 : ℝ) 1 :=
      fun i ↦ by fin_cases i <;> simp <;> norm_num
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_iteratedDeriv_eq_factorial_mul_hermiteDivDiff hcd2 hnodes
    rw [a02Large_eq_hermiteDivDiff ha, ← hξ_eq]
    exact mul_pos (f1Large_pos ha le_rfl)
      (div_pos (iteratedDeriv_f2Large_pos_on_Icc ha 2 hξ) (by norm_num))
  have hdiff : 0 < a10Large a - (1 / 2 : ℝ) * a02Large a := by
    have htan := tangent_tildeFL_sub_g6Large_lt ha (t₂ := -1 / 2) (s := -1) (x := 1)
      ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hlb := leftboundary ha (t₂ := -1 / 2) ⟨by norm_num, by norm_num⟩
    have hval_pos : 0 < tildeFL a (-1, -1 / 2) - g6Large a (-1, -1 / 2) :=
      sub_pos.mpr (lt_of_le_of_ne hlb.1 fun h ↦ by
        rcases hlb.2.mp h with h1 | h2
        · norm_num at h1
        · norm_num at h2)
    rw [g6Large_eval_one_neg_half ha, sub_self,
      deriv_tildeFL_sub_g6Large_fst_eq ha (-1, -1 / 2)] at htan
    dsimp only at htan
    have hdf_pos : 0 < deriv (f1Large a) (-1) * f2Large a (-1 / 2) :=
      mul_pos (deriv_f1Large_pos ha ⟨le_rfl, by norm_num⟩) (f2Large_pos ha (by norm_num))
    linarith
  exact ⟨ha00, ha01, by linarith, ha02, hdiff⟩

/-- Explicit bivariate Chebyshev-$T$ expansion of `g6Large a` with strictly positive coefficients
for `0 < a`. -/
theorem g6Large_eq_chebyshev_T (a : ℝ) (p : ℝ × ℝ) :
    g6Large a p =
      (a00Large a + (3 / 4 : ℝ) * a02Large a) *
          ((Polynomial.Chebyshev.T ℝ 0).eval p.1 * (Polynomial.Chebyshev.T ℝ 0).eval p.2) +
        a10Large a *
          ((Polynomial.Chebyshev.T ℝ 1).eval p.1 * (Polynomial.Chebyshev.T ℝ 0).eval p.2) +
        a01Large a *
          ((Polynomial.Chebyshev.T ℝ 0).eval p.1 * (Polynomial.Chebyshev.T ℝ 1).eval p.2) +
        a02Large a *
          ((Polynomial.Chebyshev.T ℝ 1).eval p.1 * (Polynomial.Chebyshev.T ℝ 1).eval p.2) +
        ((1 / 2 : ℝ) * a02Large a) *
          ((Polynomial.Chebyshev.T ℝ 0).eval p.1 * (Polynomial.Chebyshev.T ℝ 2).eval p.2) := by
  rw [g6Large_eq_monomial, b00Large_def]
  simp only [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one,
    eval_one, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  ring

/-- Every vertical slice `s₂ ↦ g6Large a (t₁, s₂)` at `0 ≤ t₁` is represented by a univariate
`IsChebyshevPSD` polynomial for `0 < a`. -/
theorem isChebyshevPSD_g6Large_snd_of_nonneg {a t₁ : ℝ} (ha : 0 < a) (ht₁ : 0 ≤ t₁) :
    ∃ P : Polynomial ℝ, IsChebyshevPSD P ∧ ∀ t₂, P.eval t₂ = g6Large a (t₁, t₂) := by
  obtain ⟨ha00, ha01, ha10, ha02, _⟩ := nonnegcoeff ha
  refine ⟨Polynomial.C (a00Large a + (3 / 4 : ℝ) * a02Large a + a10Large a * t₁) +
      (a01Large a + a02Large a * t₁) • Polynomial.Chebyshev.T ℝ 1 +
      ((1 / 2 : ℝ) * a02Large a) • Polynomial.Chebyshev.T ℝ 2, ?_, fun t₂ ↦ ?_⟩
  · exact isChebyshevPSD_add
      (isChebyshevPSD_add (isChebyshevPSD_C (by positivity))
        (isChebyshevPSD_smul (by positivity) (isChebyshevPSD_T 1)))
      (isChebyshevPSD_smul (by positivity) (isChebyshevPSD_T 2))
  · rw [g6Large_eq_monomial, b00Large_def]
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.Chebyshev.T_one,
      Polynomial.Chebyshev.T_two, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X,
      eval_one, eval_ofNat]
    ring

/-! ### 4. Necessary Conditions, Horizontal Slices, and Outer Strips (`|t₂| ≥ 1 / 2`) -/

/-- Necessary boundary derivative sign conditions for `tildeFL a - g6Large a` for every `0 < a`. -/
theorem necConds {a : ℝ} (ha : 0 < a) :
    0 < deriv (fun s₁ ↦ tildeFL a (s₁, -1) - g6Large a (s₁, -1)) (-1) ∧
      0 < deriv (fun s₁ ↦ tildeFL a (s₁, 1 / 2) - g6Large a (s₁, 1 / 2)) (-1) ∧
      deriv (fun s₁ ↦ tildeFL a (s₁, -1 / 2) - g6Large a (s₁, -1 / 2)) 1 < 0 := by
  by_cases ha_hi : 96 / 10 ≤ a
  · have hrew : ∀ t₂, (fun s₁ ↦ tildeFL a (s₁, t₂) - g6Large a (s₁, t₂)) =
        fun s₁ ↦ f1Large a s₁ * f2Large a t₂ - g6Large a (s₁, t₂) :=
      fun t₂ ↦ funext fun s₁ ↦ by rw [tildeFL_eq_f1Large_mul_f2Large ha]
    rw [hrew (-1), hrew (1 / 2), hrew (-1 / 2)]
    exact necConds_large_a ha_hi
  · have ha_pi : a ≤ Real.pi ^ 2 := by
      have hpi := Real.pi_gt_d2
      nlinarith
    have hc_pos : 0 < Real.pi / (Real.sqrt 3 * a) := by positivity
    have hrew : ∀ t₂, (fun s₁ ↦ tildeFL a (s₁, t₂) - g6Large a (s₁, t₂)) =
        fun s₁ ↦ (Real.pi / (Real.sqrt 3 * a)) *
          (f1Small a s₁ * f2Small a t₂ - g6Small a (s₁, t₂)) :=
      fun t₂ ↦ funext fun s₁ ↦ by
        rw [tildeFL_eq_f1Small_mul_f2Small, g6Large_eq_smul_g6Small ha]; ring
    obtain ⟨h1, h2, h3⟩ := necConds_small_a ha ha_pi
    rw [hrew (-1), hrew (1 / 2), hrew (-1 / 2), deriv_const_mul_field, deriv_const_mul_field,
      deriv_const_mul_field]
    exact ⟨mul_pos hc_pos h1, mul_pos hc_pos h2, mul_neg_of_pos_of_neg hc_pos h3⟩

/-- Horizontal-slice dominance from left-endpoint value and derivative nonnegativity on
`[-1, 1]`. -/
theorem horizslices_left {a : ℝ} (ha : 0 < a) {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1)
    (hval : g6Large a (-1, t₂) ≤ tildeFL a (-1, t₂))
    (hderiv : 0 ≤ deriv (fun s₁ ↦ tildeFL a (s₁, t₂) - g6Large a (s₁, t₂)) (-1))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) :
    g6Large a (t₁, t₂) ≤ tildeFL a (t₁, t₂) ∧
      (t₁ ≠ -1 → g6Large a (t₁, t₂) < tildeFL a (t₁, t₂)) := by
  have hstrict : t₁ ≠ -1 → g6Large a (t₁, t₂) < tildeFL a (t₁, t₂) := fun hne ↦ by
    have htan := tangent_tildeFL_sub_g6Large_lt ha ht₂ ⟨le_rfl, by norm_num⟩ ht₁ hne
    have hmul : 0 ≤ (t₁ - -1) * deriv (fun u₁ ↦ tildeFL a (u₁, t₂) - g6Large a (u₁, t₂)) (-1) :=
      mul_nonneg (by linarith [ht₁.1]) hderiv
    linarith
  rcases eq_or_ne t₁ (-1) with rfl | hne
  · exact ⟨hval, fun h ↦ (h rfl).elim⟩
  · exact ⟨(hstrict hne).le, fun _ ↦ hstrict hne⟩

/-- Horizontal-slice dominance from right-endpoint value nonnegativity and derivative
nonpositivity on `[-1, 1]`. -/
theorem horizslices_right {a : ℝ} (ha : 0 < a) {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1)
    (hval : g6Large a (1, t₂) ≤ tildeFL a (1, t₂))
    (hderiv : deriv (fun s₁ ↦ tildeFL a (s₁, t₂) - g6Large a (s₁, t₂)) 1 ≤ 0)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) :
    g6Large a (t₁, t₂) ≤ tildeFL a (t₁, t₂) ∧
      (t₁ ≠ 1 → g6Large a (t₁, t₂) < tildeFL a (t₁, t₂)) := by
  have hstrict : t₁ ≠ 1 → g6Large a (t₁, t₂) < tildeFL a (t₁, t₂) := fun hne ↦ by
    have htan := tangent_tildeFL_sub_g6Large_lt ha ht₂ ⟨by norm_num, le_rfl⟩ ht₁ hne
    have hmul : 0 ≤ (t₁ - 1) * deriv (fun u₁ ↦ tildeFL a (u₁, t₂) - g6Large a (u₁, t₂)) 1 :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith [ht₁.2]) hderiv
    linarith
  rcases eq_or_ne t₁ 1 with rfl | hne
  · exact ⟨hval, fun h ↦ (h rfl).elim⟩
  · exact ⟨(hstrict hne).le, fun _ ↦ hstrict hne⟩

/-- Upper-strip dominance: on `[-1, 1] × [1 / 2, 1]`, `g6Large a p ≤ tildeFL a p` with equality
if and only if `p = (-1, 1 / 2)`. -/
theorem tildeFL_ge_g6Large_upper_strip {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1) :
    g6Large a p ≤ tildeFL a p ∧ (g6Large a p = tildeFL a p ↔ p = (-1, 1 / 2)) := by
  rcases p with ⟨t₁, t₂⟩
  obtain ⟨ht₁, ht₂_hi⟩ := hp
  have ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht₂_hi.1], ht₂_hi.2⟩
  obtain ⟨_, hnec2, hnec3⟩ := necConds ha
  let h : ℝ → ℝ := fun s₂ ↦ deriv (fun s₁ ↦ tildeFL a (s₁, s₂) - g6Large a (s₁, s₂)) (-1)
  let h' : ℝ → ℝ := fun s₂ ↦ deriv (f1Large a) (-1) * deriv (f2Large a) s₂ - a02Large a
  have hh_eq : ∀ s₂, h s₂ =
      deriv (f1Large a) (-1) * f2Large a s₂ - (a10Large a + a02Large a * s₂) :=
    fun s₂ ↦ deriv_tildeFL_sub_g6Large_fst_eq ha (-1, s₂)
  have hh_deriv : ∀ s₂, HasDerivAt h (h' s₂) s₂ := fun s₂ ↦ by
    rw [funext hh_eq]
    have hdf2 := ((contDiff_f2Large ha).differentiable (by simp) s₂).hasDerivAt.const_mul
      (deriv (f1Large a) (-1))
    have hlin := ((hasDerivAt_const s₂ (a10Large a)).add
      ((hasDerivAt_id s₂).const_mul (a02Large a))).congr_deriv (by ring)
    exact hdf2.sub hlin
  have hh'_deriv : ∀ s₂, HasDerivAt h'
      (deriv (f1Large a) (-1) * iteratedDeriv 2 (f2Large a) s₂) s₂ := fun s₂ ↦ by
    dsimp only [h']
    have hdf2 := (differentiable_iteratedDeriv_of_contDiff (contDiff_f2Large ha) 1 s₂).hasDerivAt
    rw [← iteratedDeriv_succ, iteratedDeriv_one] at hdf2
    exact ((hdf2.const_mul (deriv (f1Large a) (-1))).sub
      (hasDerivAt_const s₂ (a02Large a))).congr_deriv (by ring)
  have hh'_mono : StrictMonoOn h' (Set.Icc (-1 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun u _ ↦ (hh'_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hh'_deriv u).hasDerivWithinAt) fun u hu ↦
      mul_pos (deriv_f1Large_pos ha ⟨le_rfl, by norm_num⟩)
        (iteratedDeriv_f2Large_pos_on_Icc ha 2 (interior_subset hu))
  have hh_nhalf_neg : h (-1 / 2) < 0 := by
    have hdf1_mono : StrictMonoOn (deriv (f1Large a)) (Set.Icc (-1 : ℝ) 1) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (differentiable_deriv_of_contDiff (contDiff_f1Large ha)).continuous.continuousOn
        (fun u _ ↦ by
          have hd := (differentiable_deriv_of_contDiff (contDiff_f1Large ha) u).hasDerivAt
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact hd.hasDerivWithinAt)
        fun u hu ↦ iteratedDeriv_f1Large_pos ha 2 (interior_subset hu)
    have hlt1 := mul_lt_mul_of_pos_right
      (hdf1_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))
      (f2Large_pos ha (by norm_num : (-1 : ℝ) ≤ -1 / 2))
    rw [deriv_tildeFL_sub_g6Large_fst_eq ha (1, -1 / 2)] at hnec3
    dsimp only at hnec3
    rw [hh_eq (-1 / 2)]
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' (by norm_num : (-1 / 2 : ℝ) < 1 / 2)
    (fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hh_deriv u)
  have hc_pos : 0 < h' c := by
    rw [hslope]
    have h2 : 0 < h (1 / 2) := hnec2
    exact div_pos (by linarith) (by norm_num)
  have hh_mono : MonotoneOn h (Set.Icc (1 / 2 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hh_deriv u).hasDerivWithinAt) fun u hu ↦ by
      have hu_mem := interior_subset hu
      have hlt := hh'_mono ⟨by linarith [hc.1], by linarith [hc.2]⟩
        ⟨by linarith [hu_mem.1], hu_mem.2⟩ (lt_of_lt_of_le hc.2 hu_mem.1)
      linarith
  have hht₂_pos : 0 < h t₂ :=
    lt_of_lt_of_le hnec2 (hh_mono ⟨le_rfl, by norm_num⟩ ht₂_hi ht₂_hi.1)
  have hlb := leftboundary ha ht₂
  have hslice := horizslices_left ha ht₂ hlb.1 hht₂_pos.le ht₁
  refine ⟨hslice.1, ⟨fun heq ↦ ?_, fun hp_eq ↦ ?_⟩⟩
  · have ht₁_eq : t₁ = -1 := by
      by_contra hne
      exact (hslice.2 hne).ne heq
    subst ht₁_eq
    rcases hlb.2.mp heq with rfl | rfl
    · norm_num at ht₂_hi
    · rfl
  · rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
    exact g6Large_eval_neg_one_half ha

/-- Right-boundary dominance: `g6Large a (1, t₂) ≤ tildeFL a (1, t₂)` for all `t₂ ∈ [-1, 1]`,
with equality if and only if `t₂ = -1 / 2`. -/
theorem rightboundary {a : ℝ} (ha : 0 < a) {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    g6Large a (1, t₂) ≤ tildeFL a (1, t₂) ∧
      (g6Large a (1, t₂) = tildeFL a (1, t₂) ↔ t₂ = -1 / 2) := by
  have hstrict : t₂ ≠ -1 / 2 → g6Large a (1, t₂) < tildeFL a (1, t₂) := by
    intro hne
    by_contra! hle
    let F₁ : ℝ → ℝ := fun s₂ ↦ tildeFL a (1, s₂)
    let Q : Polynomial ℝ :=
      Polynomial.C (b00Large a + a10Large a) +
        Polynomial.C (a01Large a + a02Large a) * Polynomial.X +
        Polynomial.C (a02Large a) * Polynomial.X ^ 2
    have hQ_eval : ∀ s₂, Q.eval s₂ = g6Large a (1, s₂) := fun s₂ ↦ by
      dsimp only [Q]
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      rw [g6Large_eq_monomial]
      ring
    have hQ_deg : Q.natDegree ≤ 2 := by
      dsimp only [Q]
      refine le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_add_le _ _) ?_) ?_)
      · exact max_le (by rw [natDegree_C]; exact Nat.zero_le 2)
          (le_trans (natDegree_C_mul_le _ _) (by simp))
      · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    let φ : ℝ → ℝ := fun s₂ ↦ F₁ s₂ - Q.eval s₂
    have hφ_cont : Continuous φ := by
      have hF₁_eq : F₁ = fun s₂ ↦ f1Large a 1 * f2Large a s₂ :=
        funext fun s₂ ↦ tildeFL_eq_f1Large_mul_f2Large ha (1, s₂)
      dsimp only [φ]
      rw [hF₁_eq]
      exact (continuous_const.mul (contDiff_f2Large ha).continuous).sub Q.continuous
    have hφ_m1 : 0 < φ (-1) := by
      dsimp only [φ, F₁]
      rw [hQ_eval]
      have hlb := (leftboundary ha (t₂ := -1) ⟨le_rfl, by norm_num⟩).1
      have h1 := (horizslices_left ha ⟨le_rfl, by norm_num⟩ hlb (necConds ha).1.le
        ⟨by norm_num, le_rfl⟩).2 (by norm_num)
      linarith
    have hφ_1 : 0 < φ 1 := by
      dsimp only [φ, F₁]
      rw [hQ_eval]
      have hup := tildeFL_ge_g6Large_upper_strip ha (p := (1, 1))
        ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
      exact sub_pos.mpr (lt_of_le_of_ne hup.1 fun h ↦ by
        have hp := hup.2.mp h; norm_num at hp)
    have hφ_t₂ : φ t₂ ≤ 0 := by dsimp only [φ, F₁]; rw [hQ_eval]; linarith
    have hex_p : ∃ p ∈ Set.Icc (-1 : ℝ) 1, -1 < p ∧ p ≠ -1 / 2 ∧ φ p = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨p, hp_mem, hp0⟩ := intermediate_value_Icc' ht₂.1 hφ_cont.continuousOn
          ⟨hφ_t₂, hφ_m1.le⟩
        have hp_gt : -1 < p := lt_of_le_of_ne hp_mem.1 fun h ↦ by
          subst h; linarith
        exact ⟨p, ⟨hp_mem.1, le_trans hp_mem.2 ht₂.2⟩, hp_gt, by linarith [hp_mem.2], hp0⟩
      · obtain ⟨p, hp_mem, hp0⟩ := intermediate_value_Icc ht₂.2 hφ_cont.continuousOn
          ⟨hφ_t₂, hφ_1.le⟩
        exact ⟨p, ⟨by linarith [hp_mem.1], hp_mem.2⟩, by linarith [hp_mem.1],
          by linarith [hp_mem.1], hp0⟩
    obtain ⟨p, hp_mem, hp_gt, hp_ne, hp0⟩ := hex_p
    have hF₁_cd : ContDiff ℝ ⊤ F₁ := by
      rw [show F₁ = fun s₂ ↦ f1Large a 1 * f2Large a s₂ from
        funext fun s₂ ↦ tildeFL_eq_f1Large_mul_f2Large ha (1, s₂)]
      exact contDiff_const.mul (contDiff_f2Large ha)
    have hQ_eq := hermiteInterp_three_double_right_unique (hF₁_cd.of_le (by simp)) hp_ne hQ_deg
      (by dsimp only [φ] at hp0; linarith)
      (by rw [hQ_eval]; exact g6Large_eval_one_neg_half ha)
      (by simp_rw [hQ_eval]; exact deriv_g6Large_snd_one_neg_half ha)
    have hnodes : ∀ i : Fin 3, (![p, -1 / 2, -1 / 2] : Fin 3 → ℝ) i ∈ Set.Icc (-1 : ℝ) 1 :=
      fun i ↦ by fin_cases i <;> simp [hp_mem.1, hp_mem.2] <;> norm_num
    have hderiv3 : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 0 < iteratedDeriv 3 F₁ ξ := fun ξ hξ ↦ by
      have hF₁_eq : F₁ = fun s₂ ↦ f1Large a 1 * f2Large a s₂ :=
        funext fun s₂ ↦ tildeFL_eq_f1Large_mul_f2Large ha (1, s₂)
      rw [hF₁_eq, iteratedDeriv_const_mul_field]
      exact mul_pos (f1Large_pos ha (by norm_num)) (iteratedDeriv_f2Large_pos_on_Icc ha 3 hξ)
    have hneg := (hermiteInterp_sub_neg_iff_of_deriv_pos (hF₁_cd.of_le (by simp)) hnodes hderiv3
      (t := -1) ⟨le_rfl, by norm_num⟩).mpr (by
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith)
    rw [← hQ_eq] at hneg
    linarith [hφ_m1, hneg]
  rcases eq_or_ne t₂ (-1 / 2) with rfl | hne
  · exact ⟨(g6Large_eval_one_neg_half ha).le, ⟨fun _ ↦ rfl, fun _ ↦ g6Large_eval_one_neg_half ha⟩⟩
  · exact ⟨(hstrict hne).le, ⟨fun h ↦ absurd h (hstrict hne).ne, fun h ↦ (hne h).elim⟩⟩

private lemma deriv_left_boundary_corner_nonneg {a : ℝ} (ha : 0 < a) :
    0 ≤ deriv (fun s₂ ↦ tildeFL a (-1, s₂) - g6Large a (-1, s₂)) (-1) := by
  by_contra! hneg
  let ψ : ℝ → ℝ := fun s₂ ↦ tildeFL a (-1, s₂) - g6Large a (-1, s₂)
  let ψ' : ℝ → ℝ := fun s₂ ↦
    f1Large a (-1) * deriv (f2Large a) s₂ - (a01Large a + a02Large a * (-1 + 2 * s₂))
  have hψ_deriv : ∀ s₂, HasDerivAt ψ (ψ' s₂) s₂ := fun s₂ ↦
    (hasDerivAt_tildeFL_snd ha (-1, s₂)).sub (hasDerivAt_g6Large_snd a (-1, s₂))
  have hψ'_m1 : ψ' (-1) < 0 := by
    rwa [← (hψ_deriv (-1)).deriv]
  have hψ'_cont : Continuous ψ' := by
    have hdf : Continuous (deriv (f2Large a)) :=
      (differentiable_deriv_of_contDiff (contDiff_f2Large ha)).continuous
    dsimp only [ψ']
    fun_prop
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hψ'_cont.continuousAt (-ψ' (-1) / 2)
    (by linarith)
  let s₂ := -1 + min (δ / 2) 1
  have hs₂_gt : -1 < s₂ := lt_add_of_pos_right (-1) (lt_min (half_pos hδ_pos) zero_lt_one)
  have hs₂_mem : s₂ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨hs₂_gt.le, by dsimp only [s₂]; linarith [min_le_right (δ / 2) 1]⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hs₂_gt
    (fun u _ ↦ (hψ_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hψ_deriv u)
  have hc_dist : dist c (-1) < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
    have hle : min (δ / 2) 1 ≤ δ / 2 := min_le_left _ _
    dsimp only [s₂] at hc
    linarith [hc.2]
  have hc_neg : ψ' c < 0 := by
    have hd := hδ_lt hc_dist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hψ_m1 : ψ (-1) = 0 := by dsimp only [ψ]; rw [g6Large_eval_neg_one_neg_one ha, sub_self]
  have hmul := mul_neg_of_neg_of_pos hc_neg (sub_pos.mpr hs₂_gt)
  rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hs₂_gt).ne', hψ_m1, sub_zero] at hmul
  have hlb := (leftboundary ha hs₂_mem).1
  dsimp only [ψ] at hmul
  linarith

private lemma iteratedDeriv_three_ray_pos {a b₁ b₂ v₁ v₂ : ℝ} (ha : 0 < a)
    (hb₁ : b₁ ∈ Set.Icc (-1 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (-1 : ℝ) (-1 / 2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hq₁ : b₁ + v₁ = 1) (hq₂ : b₂ + v₂ = -1 / 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < iteratedDeriv 3 (fun u ↦ tildeFL a (b₁ + u * v₁, b₂ + u * v₂)) s := by
  let x₁ : ℝ → ℝ := fun u ↦ b₁ + u * v₁
  let x₂ : ℝ → ℝ := fun u ↦ b₂ + u * v₂
  let d₀ : ℝ → ℝ := fun u ↦ f1Large a (x₁ u) * f2Large a (x₂ u)
  let d₁ : ℝ → ℝ := fun u ↦
    v₁ * deriv (f1Large a) (x₁ u) * f2Large a (x₂ u) +
      v₂ * f1Large a (x₁ u) * deriv (f2Large a) (x₂ u)
  let d₂ : ℝ → ℝ := fun u ↦
    v₁ ^ 2 * iteratedDeriv 2 (f1Large a) (x₁ u) * f2Large a (x₂ u) +
      2 * v₁ * v₂ * deriv (f1Large a) (x₁ u) * deriv (f2Large a) (x₂ u) +
      v₂ ^ 2 * f1Large a (x₁ u) * iteratedDeriv 2 (f2Large a) (x₂ u)
  let d₃ : ℝ → ℝ := fun u ↦
    v₁ ^ 3 * iteratedDeriv 3 (f1Large a) (x₁ u) * f2Large a (x₂ u) +
      3 * v₁ ^ 2 * v₂ * iteratedDeriv 2 (f1Large a) (x₁ u) * deriv (f2Large a) (x₂ u) +
      3 * v₁ * v₂ ^ 2 * deriv (f1Large a) (x₁ u) * iteratedDeriv 2 (f2Large a) (x₂ u) +
      v₂ ^ 3 * f1Large a (x₁ u) * iteratedDeriv 3 (f2Large a) (x₂ u)
  have hx₁ : ∀ u, HasDerivAt x₁ v₁ u := fun u ↦
    ((hasDerivAt_const u b₁).add ((hasDerivAt_id u).mul_const v₁)).congr_deriv (by ring)
  have hx₂ : ∀ u, HasDerivAt x₂ v₂ u := fun u ↦
    ((hasDerivAt_const u b₂).add ((hasDerivAt_id u).mul_const v₂)).congr_deriv (by ring)
  have hf1_d : ∀ k u, HasDerivAt (fun w ↦ iteratedDeriv k (f1Large a) (x₁ w))
      (iteratedDeriv (k + 1) (f1Large a) (x₁ u) * v₁) u := fun k u ↦ by
    have hd := (differentiable_iteratedDeriv_of_contDiff
      (contDiff_f1Large ha) k (x₁ u)).hasDerivAt.comp u (hx₁ u)
    rwa [← iteratedDeriv_succ] at hd
  have hf2_d : ∀ k u, HasDerivAt (fun w ↦ iteratedDeriv k (f2Large a) (x₂ w))
      (iteratedDeriv (k + 1) (f2Large a) (x₂ u) * v₂) u := fun k u ↦ by
    have hd := (differentiable_iteratedDeriv_of_contDiff
      (contDiff_f2Large ha) k (x₂ u)).hasDerivAt.comp u (hx₂ u)
    rwa [← iteratedDeriv_succ] at hd
  have hd₀ : ∀ u, HasDerivAt d₀ (d₁ u) u := fun u ↦ by
    have h1 := hf1_d 0 u; have h2 := hf2_d 0 u
    simp only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one] at h1 h2
    exact (h1.mul h2).congr_deriv (by dsimp only [d₁]; ring)
  have hd₁ : ∀ u, HasDerivAt d₁ (d₂ u) u := fun u ↦ by
    have h10 := hf1_d 0 u; have h11 := hf1_d 1 u
    have h20 := hf2_d 0 u; have h21 := hf2_d 1 u
    simp only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one] at h10 h11 h20 h21
    exact (((h11.const_mul v₁).mul h20).add ((h10.const_mul v₂).mul h21)).congr_deriv
      (by dsimp only [d₂]; ring)
  have hd₂ : ∀ u, HasDerivAt d₂ (d₃ u) u := fun u ↦ by
    have h10 := hf1_d 0 u; have h11 := hf1_d 1 u; have h12 := hf1_d 2 u
    have h20 := hf2_d 0 u; have h21 := hf2_d 1 u; have h22 := hf2_d 2 u
    simp only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one] at h10 h11 h20 h21
    exact ((((h12.const_mul (v₁ ^ 2)).mul h20).add
      (((h11.const_mul (2 * v₁ * v₂)).mul h21))).add
      ((h10.const_mul (v₂ ^ 2)).mul h22)).congr_deriv (by dsimp only [d₃]; ring)
  have heq0 : (fun u ↦ tildeFL a (b₁ + u * v₁, b₂ + u * v₂)) = d₀ :=
    funext fun u ↦ tildeFL_eq_f1Large_mul_f2Large ha (b₁ + u * v₁, b₂ + u * v₂)
  have heq1 : deriv d₀ = d₁ := funext fun u ↦ (hd₀ u).deriv
  have heq2 : iteratedDeriv 2 d₀ = d₂ := by
    ext u; rw [iteratedDeriv_succ, iteratedDeriv_one, heq1, (hd₁ u).deriv]
  have heq3 : iteratedDeriv 3 d₀ s = d₃ s := by
    rw [iteratedDeriv_succ, heq2, (hd₂ s).deriv]
  rw [heq0, heq3]
  have hx₁_mem : x₁ s ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by dsimp only [x₁]; nlinarith [hb₁.1, hs.1], by dsimp only [x₁]; nlinarith [hs.2, hq₁]⟩
  have hx₂_mem : x₂ s ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by dsimp only [x₂]; nlinarith [hb₂.1, hs.1], by dsimp only [x₂]; nlinarith [hs.2, hq₂]⟩
  have hp10 := f1Large_pos ha hx₁_mem.1
  have hp11 := deriv_f1Large_pos ha hx₁_mem
  have hp12 := iteratedDeriv_f1Large_pos ha 2 hx₁_mem
  have hp13 := iteratedDeriv_f1Large_pos ha 3 hx₁_mem
  have hp20 := f2Large_pos ha hx₂_mem.1
  have hp21 := deriv_f2Large_pos_on_Icc ha hx₂_mem
  have hp22 := iteratedDeriv_f2Large_pos_on_Icc ha 2 hx₂_mem
  have hp23 := iteratedDeriv_f2Large_pos_on_Icc ha 3 hx₂_mem
  dsimp only [d₃]
  positivity

private lemma exists_pos_right_of_zero_deriv_pos {D D' : ℝ → ℝ} (hD : ∀ s, HasDerivAt D (D' s) s)
    (hD'_cont : Continuous D') (h0 : D 0 = 0) (h0' : 0 < D' 0) {r : ℝ} (hr : 0 < r) :
    ∃ s ∈ Set.Ioo (0 : ℝ) r, 0 < D s := by
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hD'_cont.continuousAt (D' 0 / 2)
    (half_pos h0')
  let s := min (δ / 2) (r / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ_pos) (half_pos hr)
  have hs_lt : s < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope D D' hs_pos
    (fun u _ ↦ (hD u).continuousAt.continuousWithinAt) (fun u _ ↦ hD u)
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact lt_of_lt_of_le hc.2 (le_trans (min_le_left _ _) (half_lt_self hδ_pos).le)
  have hc_pos : 0 < D' c := by
    have hd := hδ_lt hc_dist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hmul := mul_pos hc_pos hs_pos
  rw [hslope, sub_zero, h0, sub_zero, div_mul_cancel₀ _ hs_pos.ne'] at hmul
  exact ⟨s, ⟨hs_pos, hs_lt⟩, hmul⟩

private lemma exists_pos_left_of_one_deriv_neg {D D' : ℝ → ℝ} (hD : ∀ s, HasDerivAt D (D' s) s)
    (hD'_cont : Continuous D') (h1 : D 1 = 0) (h1' : D' 1 < 0) {r : ℝ} (hr : r < 1) :
    ∃ s ∈ Set.Ioo r (1 : ℝ), 0 < D s := by
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hD'_cont.continuousAt (-D' 1 / 2)
    (by linarith)
  let ε := min (δ / 2) ((1 - r) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by linarith)
  let s := 1 - ε
  have hs_lt1 : s < 1 := by dsimp only [s]; linarith
  have hs_gt : r < s := by
    have hle : ε ≤ (1 - r) / 2 := min_le_right _ _
    dsimp only [s]; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope D D' hs_lt1
    (fun u _ ↦ (hD u).continuousAt.continuousWithinAt) (fun u _ ↦ hD u)
  have hc_dist : dist c 1 < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hc.2)]
    have hle : ε ≤ δ / 2 := min_le_left _ _
    dsimp only [s] at hc; linarith [hc.1]
  have hc_neg : D' c < 0 := by
    have hd := hδ_lt hc_dist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hmul := mul_neg_of_neg_of_pos hc_neg (sub_pos.mpr hs_lt1)
  rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hs_lt1).ne', h1, zero_sub] at hmul
  exact ⟨s, ⟨hs_gt, hs_lt1⟩, neg_lt_zero.mp hmul⟩

private lemma lower_strip_interior_pos {a p₁ p₂ : ℝ} (ha : 0 < a)
    (hp₁ : p₁ ∈ Set.Ioo (-1 : ℝ) 1) (hp₂ : p₂ ∈ Set.Ioo (-1 : ℝ) (-1 / 2)) :
    g6Large a (p₁, p₂) < tildeFL a (p₁, p₂) := by
  let u₁ := 1 - p₁
  let u₂ := -1 / 2 - p₂
  have hu₁_pos : 0 < u₁ := by dsimp only [u₁]; linarith [hp₁.2]
  have hu₂_pos : 0 < u₂ := by dsimp only [u₂]; linarith [hp₂.2]
  let Λ := min (2 / u₁) (1 / (2 * u₂))
  have hΛ_gt1 : 1 < Λ := lt_min
    ((one_lt_div hu₁_pos).mpr (by dsimp only [u₁]; linarith [hp₁.1]))
    ((one_lt_div (by positivity)).mpr (by dsimp only [u₂]; linarith [hp₂.1]))
  have hΛ_pos : 0 < Λ := lt_trans zero_lt_one hΛ_gt1
  let b₁ := 1 - Λ * u₁
  let b₂ := -1 / 2 - Λ * u₂
  let v₁ := Λ * u₁
  let v₂ := Λ * u₂
  let r' := 1 - 1 / Λ
  have hv₁_pos : 0 < v₁ := mul_pos hΛ_pos hu₁_pos
  have hv₂_pos : 0 < v₂ := mul_pos hΛ_pos hu₂_pos
  have hb₁_mem : b₁ ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, by dsimp only [b₁]; linarith⟩
    have hle : Λ * u₁ ≤ 2 := (le_div_iff₀ hu₁_pos).mp (min_le_left _ _)
    dsimp only [b₁]; linarith
  have hb₂_mem : b₂ ∈ Set.Icc (-1 : ℝ) (-1 / 2) := by
    refine ⟨?_, by dsimp only [b₂]; linarith⟩
    have hle : Λ * (2 * u₂) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    dsimp only [b₂]; linarith
  have hb_edge : b₁ = -1 ∨ b₂ = -1 := by
    rcases min_cases (2 / u₁) (1 / (2 * u₂)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · left; dsimp only [b₁, Λ]; rw [hmin, div_mul_cancel₀ _ hu₁_pos.ne']; norm_num
    · right; dsimp only [b₂, Λ]; rw [hmin]; field_simp [hu₂_pos.ne']; norm_num
  have hr'_mem : r' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [r']; rw [one_div]; linarith [inv_lt_one_of_one_lt₀ hΛ_gt1],
      by dsimp only [r']; rw [one_div]; linarith [inv_pos.mpr hΛ_pos]⟩
  have hp_hit : (b₁ + r' * v₁, b₂ + r' * v₂) = (p₁, p₂) := by
    ext <;> dsimp only [b₁, b₂, v₁, v₂, r', u₁, u₂] <;> field_simp [hΛ_pos.ne'] <;> ring
  let F_l : ℝ → ℝ := fun s ↦ tildeFL a (b₁ + s * v₁, b₂ + s * v₂)
  let G_l : Polynomial ℝ :=
    Polynomial.C (g6Large a (b₁, b₂)) +
      Polynomial.C (v₁ * (a10Large a + a02Large a * b₂) +
        v₂ * (a01Large a + a02Large a * (b₁ + 2 * b₂))) * Polynomial.X +
      Polynomial.C (a02Large a * (v₁ * v₂ + v₂ ^ 2)) * Polynomial.X ^ 2
  have hG_eval : ∀ s, G_l.eval s = g6Large a (b₁ + s * v₁, b₂ + s * v₂) := fun s ↦ by
    dsimp only [G_l]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    rw [g6Large_def, g6Large_def]
    dsimp only
    ring
  have hG_deg : G_l.natDegree ≤ 2 := by
    dsimp only [G_l]
    refine le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_add_le _ _) ?_) ?_)
    · exact max_le (by rw [natDegree_C]; exact Nat.zero_le 2)
        (le_trans (natDegree_C_mul_le _ _) (by simp))
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
  have hF_cd : ContDiff ℝ ⊤ F_l := by
    have hF_eq : F_l = fun s ↦ f1Large a (b₁ + s * v₁) * f2Large a (b₂ + s * v₂) :=
      funext fun s ↦ tildeFL_eq_f1Large_mul_f2Large ha _
    rw [hF_eq]
    exact ((contDiff_f1Large ha).comp (contDiff_const.add (contDiff_id.mul contDiff_const))).mul
      ((contDiff_f2Large ha).comp (contDiff_const.add (contDiff_id.mul contDiff_const)))
  have hderiv3_pos : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 < iteratedDeriv 3 F_l ξ := fun ξ hξ ↦
    iteratedDeriv_three_ray_pos ha hb₁_mem hb₂_mem hv₁_pos hv₂_pos
      (by dsimp only [b₁, v₁]; ring) (by dsimp only [b₂, v₂]; ring) hξ
  let D_l : ℝ → ℝ := fun s ↦ F_l s - G_l.eval s
  let D_l' : ℝ → ℝ := fun s ↦
    let x₁ := b₁ + s * v₁; let x₂ := b₂ + s * v₂
    v₁ * (deriv (f1Large a) x₁ * f2Large a x₂ - (a10Large a + a02Large a * x₂)) +
      v₂ * (f1Large a x₁ * deriv (f2Large a) x₂ - (a01Large a + a02Large a * (x₁ + 2 * x₂)))
  have hD_deriv : ∀ s, HasDerivAt D_l (D_l' s) s := fun s ↦ by
    have hx₁ : HasDerivAt (fun u ↦ b₁ + u * v₁) v₁ s :=
      ((hasDerivAt_const s b₁).add ((hasDerivAt_id s).mul_const v₁)).congr_deriv (by ring)
    have hx₂ : HasDerivAt (fun u ↦ b₂ + u * v₂) v₂ s :=
      ((hasDerivAt_const s b₂).add ((hasDerivAt_id s).mul_const v₂)).congr_deriv (by ring)
    have hF_d : HasDerivAt F_l
        (v₁ * deriv (f1Large a) (b₁ + s * v₁) * f2Large a (b₂ + s * v₂) +
          v₂ * f1Large a (b₁ + s * v₁) * deriv (f2Large a) (b₂ + s * v₂)) s := by
      have hF_eq : F_l = fun u ↦ f1Large a (b₁ + u * v₁) * f2Large a (b₂ + u * v₂) :=
        funext fun u ↦ tildeFL_eq_f1Large_mul_f2Large ha _
      rw [hF_eq]
      exact ((((contDiff_f1Large ha).differentiable (by simp) _).hasDerivAt.comp s hx₁).mul
        (((contDiff_f2Large ha).differentiable (by simp) _).hasDerivAt.comp s hx₂)).congr_deriv
        (by dsimp only [Function.comp_apply]; ring)
    have hG_d : HasDerivAt (fun u ↦ G_l.eval u)
        (v₁ * (a10Large a + a02Large a * b₂) + v₂ * (a01Large a + a02Large a * (b₁ + 2 * b₂)) +
          2 * s * (a02Large a * (v₁ * v₂ + v₂ ^ 2))) s := by
      dsimp only [G_l]
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      exact (((hasDerivAt_const s _).add
        ((hasDerivAt_id s).const_mul _)).add
        ((hasDerivAt_pow 2 s).const_mul _)).congr_deriv (by push_cast; ring)
    exact (hF_d.sub hG_d).congr_deriv (by dsimp only [D_l']; ring)
  have hD'_cont : Continuous D_l' := by
    have hdf1 : Continuous (deriv (f1Large a)) :=
      (differentiable_deriv_of_contDiff (contDiff_f1Large ha)).continuous
    have hdf2 : Continuous (deriv (f2Large a)) :=
      (differentiable_deriv_of_contDiff (contDiff_f2Large ha)).continuous
    have hf1c : Continuous (f1Large a) := (contDiff_f1Large ha).continuous
    have hf2c : Continuous (f2Large a) := (contDiff_f2Large ha).continuous
    dsimp only [D_l']
    fun_prop
  have hD1 : D_l 1 = 0 := by
    dsimp only [D_l, F_l]
    rw [hG_eval, show b₁ + 1 * v₁ = 1 by dsimp only [b₁, v₁]; ring,
      show b₂ + 1 * v₂ = -1 / 2 by dsimp only [b₂, v₂]; ring,
      g6Large_eval_one_neg_half ha, sub_self]
  have hD1' : D_l' 1 < 0 := by
    dsimp only [D_l']
    rw [show b₁ + 1 * v₁ = 1 by dsimp only [b₁, v₁]; ring,
      show b₂ + 1 * v₂ = -1 / 2 by dsimp only [b₂, v₂]; ring]
    have hnec3 := (necConds ha).2.2
    rw [deriv_tildeFL_sub_g6Large_fst_eq ha (1, -1 / 2)] at hnec3
    dsimp only at hnec3
    have hsnd0 : f1Large a 1 * deriv (f2Large a) (-1 / 2) -
        (a01Large a + a02Large a * (1 + 2 * (-1 / 2))) = 0 := by
      rw [a01Large_def]; ring
    rw [hsnd0, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg hv₁_pos hnec3
  have hex_lo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∃ s_lo ∈ Set.Ico (0 : ℝ) s, 0 < D_l s_lo := by
    intro s hs
    by_cases hbb : (b₁, b₂) = (-1, -1)
    · rcases Prod.mk.inj hbb with ⟨hb₁_eq, hb₂_eq⟩
      have hD0 : D_l 0 = 0 := by
        dsimp only [D_l, F_l]
        rw [hG_eval, zero_mul, add_zero, zero_mul, add_zero, hb₁_eq, hb₂_eq,
          g6Large_eval_neg_one_neg_one ha, sub_self]
      have hD0' : 0 < D_l' 0 := by
        dsimp only [D_l']
        rw [zero_mul, add_zero, zero_mul, add_zero, hb₁_eq, hb₂_eq]
        have hnec1 := (necConds ha).1
        rw [deriv_tildeFL_sub_g6Large_fst_eq ha (-1, -1)] at hnec1
        dsimp only at hnec1
        have hcorner := deriv_left_boundary_corner_nonneg ha
        rw [deriv_tildeFL_sub_g6Large_snd_eq ha (-1, -1)] at hcorner
        dsimp only at hcorner
        exact add_pos_of_pos_of_nonneg (mul_pos hv₁_pos hnec1) (mul_nonneg hv₂_pos.le hcorner)
      obtain ⟨s_lo, hs_lo, hpos⟩ :=
        exists_pos_right_of_zero_deriv_pos hD_deriv hD'_cont hD0 hD0' hs.1
      exact ⟨s_lo, ⟨hs_lo.1.le, hs_lo.2⟩, hpos⟩
    · refine ⟨0, ⟨le_rfl, hs.1⟩, ?_⟩
      dsimp only [D_l, F_l]
      rw [hG_eval, zero_mul, add_zero, zero_mul, add_zero]
      rcases hb_edge with hb₁_eq | hb₂_eq
      · have hb₂_ne : b₂ ≠ -1 := fun h2 ↦ hbb (Prod.ext hb₁_eq h2)
        have hlb := leftboundary ha (t₂ := b₂) ⟨hb₂_mem.1, by linarith [hb₂_mem.2]⟩
        rw [hb₁_eq]
        exact sub_pos.mpr (lt_of_le_of_ne hlb.1 fun h ↦ by
          rcases hlb.2.mp h with h1 | h2
          · exact hb₂_ne h1
          · linarith [hb₂_mem.2])
      · have hb₁_ne : b₁ ≠ -1 := fun h1 ↦ hbb (Prod.ext h1 hb₂_eq)
        have hlb := (leftboundary ha (t₂ := -1) ⟨le_rfl, by norm_num⟩).1
        have hsl := (horizslices_left ha ⟨le_rfl, by norm_num⟩ hlb (necConds ha).1.le
          hb₁_mem).2 hb₁_ne
        rw [hb₂_eq]
        exact sub_pos.mpr hsl
  have hD_cont : Continuous D_l := hF_cd.continuous.sub G_l.continuous
  have hD_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ D_l s := by
    intro s hs
    by_contra! hneg
    obtain ⟨s_lo, hs_lo, hpos_lo⟩ := hex_lo s hs
    obtain ⟨s_hi, hs_hi, hpos_hi⟩ :=
      exists_pos_left_of_one_deriv_neg hD_deriv hD'_cont hD1 hD1' hs.2
    obtain ⟨r₁, hr₁_mem, hr₁0⟩ := intermediate_value_Icc' hs_lo.2.le hD_cont.continuousOn
      ⟨hneg.le, hpos_lo.le⟩
    obtain ⟨r₂, hr₂_mem, hr₂0⟩ := intermediate_value_Icc hs_hi.1.le hD_cont.continuousOn
      ⟨hneg.le, hpos_hi.le⟩
    have hr₁_lt : r₁ < s := lt_of_le_of_ne hr₁_mem.2 fun h ↦ by subst h; linarith
    have hs_lt_r₂ : s < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by subst h; linarith
    have hr₂_lt1 : r₂ < 1 := lt_of_le_of_lt hr₂_mem.2 hs_hi.2
    have hG_eq := hermiteInterp_three_distinct_unique (hF_cd.of_le (by simp))
      (lt_trans hr₁_lt hs_lt_r₂).ne (lt_trans (lt_trans hr₁_lt hs_lt_r₂) hr₂_lt1).ne hr₂_lt1.ne
      hG_deg (by dsimp only [D_l] at hr₁0; linarith) (by dsimp only [D_l] at hr₂0; linarith)
      (by dsimp only [D_l] at hD1; linarith)
    have hnodes : ∀ i : Fin 3, (![r₁, r₂, 1] : Fin 3 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      fin_cases i
      · exact ⟨le_trans hs_lo.1 hr₁_mem.1, (lt_trans (lt_trans hr₁_lt hs_lt_r₂) hr₂_lt1).le⟩
      · exact ⟨(lt_trans hs.1 hs_lt_r₂).le, hr₂_lt1.le⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hpos := hermiteInterp_sub_pos_of_deriv_pos (hF_cd.of_le (by simp)) hnodes hderiv3_pos
      ⟨hs.1.le, hs.2.le⟩ (by
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg (sub_pos.mpr hr₁_lt) (sub_neg.mpr hs_lt_r₂))
          (sub_neg.mpr hs.2))
    rw [← hG_eq] at hpos
    linarith [hneg, hpos]
  have hD_r'_pos : 0 < D_l r' := by
    refine lt_of_le_of_ne (hD_nonneg r' hr'_mem) fun hzero ↦ ?_
    have hzero' : D_l r' = 0 := hzero.symm
    have hloc : IsLocalMin D_l r' := by
      rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
      exact ⟨Set.Ioo 0 1, Ioo_mem_nhds hr'_mem.1 hr'_mem.2, fun u hu ↦ hzero' ▸ hD_nonneg u hu⟩
    have hd_r' : deriv D_l r' = 0 := hloc.deriv_eq_zero
    have hd_FG : deriv (fun s ↦ G_l.eval s) r' = deriv F_l r' := by
      have hf_diff : DifferentiableAt ℝ F_l r' := hF_cd.differentiable (by simp) r'
      have hg_diff : DifferentiableAt ℝ (fun s ↦ G_l.eval s) r' := G_l.differentiable r'
      have hsub := deriv_sub hf_diff hg_diff
      change deriv D_l r' = deriv F_l r' - deriv (fun s ↦ G_l.eval s) r' at hsub
      linarith
    have hG_eq := hermiteInterp_three_double_left_unique (hF_cd.of_le (by simp)) hr'_mem.2.ne
      hG_deg (by dsimp only [D_l] at hzero'; linarith) hd_FG (by dsimp only [D_l] at hD1; linarith)
    have hnodes : ∀ i : Fin 3, (![r', r', 1] : Fin 3 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      fin_cases i <;> simp [hr'_mem.1.le, hr'_mem.2.le]
    let smid := r' / 2
    have hsmid_mem : smid ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨half_pos hr'_mem.1, lt_trans (half_lt_self hr'_mem.1) hr'_mem.2⟩
    have hneg := (hermiteInterp_sub_neg_iff_of_deriv_pos (hF_cd.of_le (by simp)) hnodes hderiv3_pos
      ⟨hsmid_mem.1.le, hsmid_mem.2.le⟩).mpr (by
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 : 0 < (smid - r') ^ 2 :=
          sq_pos_of_ne_zero (by dsimp only [smid]; linarith [hr'_mem.1])
        have h2 : smid - 1 < 0 := sub_neg.mpr hsmid_mem.2
        nlinarith)
    rw [← hG_eq] at hneg
    linarith [hD_nonneg smid hsmid_mem, hneg]
  dsimp only [D_l, F_l] at hD_r'_pos
  rw [hG_eval, hp_hit] at hD_r'_pos
  linarith

/-- Lower-strip dominance: on `[-1, 1] × [-1, -1 / 2]`, `g6Large a p ≤ tildeFL a p` with equality
if and only if `p = (-1, -1)` or `p = (1, -1 / 2)`. -/
theorem tildeFL_ge_g6Large_lower_strip {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) (-1 / 2)) :
    g6Large a p ≤ tildeFL a p ∧
      (g6Large a p = tildeFL a p ↔ p = (-1, -1) ∨ p = (1, -1 / 2)) := by
  rcases p with ⟨t₁, t₂⟩
  obtain ⟨ht₁, ht₂⟩ := hp
  have ht₂_full : t₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨ht₂.1, by linarith [ht₂.2]⟩
  rcases eq_or_lt_of_le ht₁.1 with ht₁_m1 | ht₁_gt
  · subst ht₁_m1
    have hlb := leftboundary ha ht₂_full
    refine ⟨hlb.1, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
    · rcases hlb.2.mp heq with rfl | rfl
      · exact Or.inl rfl
      · norm_num at ht₂
    · rcases h with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨_, rfl⟩; exact g6Large_eval_neg_one_neg_one ha
      · rcases Prod.mk.inj h2 with ⟨hbad, _⟩; norm_num at hbad
  rcases eq_or_lt_of_le ht₁.2 with rfl | ht₁_lt
  · have hrb := rightboundary ha ht₂_full
    refine ⟨hrb.1, ⟨fun heq ↦ Or.inr (Prod.ext rfl (hrb.2.mp heq)), fun h ↦ ?_⟩⟩
    rcases h with h1 | h2
    · rcases Prod.mk.inj h1 with ⟨hbad, _⟩; norm_num at hbad
    · rcases Prod.mk.inj h2 with ⟨_, rfl⟩; exact g6Large_eval_one_neg_half ha
  rcases eq_or_lt_of_le ht₂.1 with ht₂_m1 | ht₂_gt
  · subst ht₂_m1
    have hlb := (leftboundary ha (t₂ := -1) ⟨le_rfl, by norm_num⟩).1
    have hsl := (horizslices_left ha ⟨le_rfl, by norm_num⟩ hlb (necConds ha).1.le ht₁).2
      ht₁_gt.ne'
    exact ⟨hsl.le, ⟨fun heq ↦ absurd heq hsl.ne, fun h ↦ by
      rcases h with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, _⟩; linarith
      · rcases Prod.mk.inj h2 with ⟨_, hbad⟩; norm_num at hbad⟩⟩
  rcases eq_or_lt_of_le ht₂.2 with rfl | ht₂_lt
  · have hsl := (horizslices_right ha ⟨by norm_num, by norm_num⟩
      (g6Large_eval_one_neg_half ha).le (necConds ha).2.2.le ht₁).2 ht₁_lt.ne
    exact ⟨hsl.le, ⟨fun heq ↦ absurd heq hsl.ne, fun h ↦ by
      rcases h with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨_, hbad⟩; norm_num at hbad
      · rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact absurd rfl ht₁_lt.ne⟩⟩
  have hint := lower_strip_interior_pos ha ⟨ht₁_gt, ht₁_lt⟩ ⟨ht₂_gt, ht₂_lt⟩
  exact ⟨hint.le, ⟨fun heq ↦ absurd heq hint.ne, fun h ↦ by
    rcases h with h1 | h2
    · rcases Prod.mk.inj h1 with ⟨rfl, _⟩; exact absurd rfl ht₁_gt.ne'
    · rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact absurd rfl ht₁_lt.ne⟩⟩

end

end Papers.arxiv_2307_15822
