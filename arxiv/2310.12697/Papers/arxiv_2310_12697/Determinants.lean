module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yan-Fang Li, Dongkyu Lim, and Feng Qi, "Closed-form formulas, determinantal expressions, recursive
relations, power series, and special values of several functions used in Clark--Ismail's two
conjectures", arXiv:2310.12697 (v1), https://arxiv.org/abs/2310.12697 (DOI:
10.30546/1683-6154.22.4.2023.443). Original paper copyright (c) 2023 Yan-Fang Li, Dongkyu Lim,
and Feng Qi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Determinant.LowerHessenberg
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2310_12697.Defs

import PaperLib.Combinatorics.Enumerative.FaaDiBruno
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Determinantal Expressions, Recursive Relations, and Hessenberg Determinants

This module formalizes the determinantal expressions, recursive relations, and Hessenberg
determinant evaluations in `main.tex` (`arXiv:2310.12697v1`,
Sections 5–7 and Remarks 3, 5, and 6).

## Main declarations

- `Papers.arxiv_2310_12697.GDerivMatrix`: the $(k + 1) \times (k + 1)$ lower-Hessenberg
  matrix representing $G_j^{(k)}(v)$ via the Bourbaki--Sitnik quotient-derivative formula, with
  `GDerivMatrix_eq_quotientDerivMatrix`, `iteratedDeriv_G_eq_det`, `f_eq_det`,
  `GDerivMatrix_last_zero`, `GDerivMatrix_pred_zero`, and `iteratedDeriv_G_zero_of_lt_pred`
- `Papers.arxiv_2310_12697.iteratedDeriv_G_rec` and `Papers.arxiv_2310_12697.f_rec`:
  Cahill--Leibniz recursive relations for $G_j^{(k)}(v)$ and $f_j(v)$
- `Papers.arxiv_2310_12697.bernoulliHessenbergMatrix`: the $(j + 1) \times (j + 1)$
  inverse-factorial Toeplitz--Hessenberg matrix over any $\mathbb{Q}$-algebra `R`, together with
  `det_bernoulliHessenbergMatrix` (via Wronski's power-series reciprocal formula),
  `det_altBernoulliHessenbergMatrix`, `det_altBernoulliHessenbergMatrix_eq_sum_stirlingSecond`,
  and the block-reduction formulas `det_GDerivMatrix_pred_zero` and `det_GDerivMatrix_zero_add`
- `Papers.arxiv_2310_12697.bernoulliBorderedMatrix` and
  `Papers.arxiv_2310_12697.bernoulli_eq_factorial_mul_det_bordered`: the bordered
  $(j + 1) \times (j + 1)$ determinantal expression for $B_j$
- `Papers.arxiv_2310_12697.det_unitLowerToeplitzHessenberg_choose_eq_multichoose`,
  `Papers.arxiv_2310_12697.det_unitLowerToeplitzHessenberg_choose_eq_ascPochhammer_div_factorial`,
  and `Papers.arxiv_2310_12697.det_unitLowerToeplitzHessenberg_choose_eq_prod_div_factorial`:
  the Qi--Kouba--Kaddoura binomial Hessenberg determinant evaluating to $\frac{(\theta)_j}{j!}$

## Source correspondence

- `main.tex` (`arXiv:2310.12697v1`), Section 5, Theorem, Equations: `GDerivMatrix`,
  `Papers.arxiv_2310_12697.GDerivMatrix_def`,
  `Papers.arxiv_2310_12697.GDerivMatrix_apply`,
  `Papers.arxiv_2310_12697.isLowerHessenberg_GDerivMatrix`,
  `Papers.arxiv_2310_12697.GDerivMatrix_eq_quotientDerivMatrix`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_eq_det`,
  `Papers.arxiv_2310_12697.f_eq_det`,
  `Papers.arxiv_2310_12697.GDerivMatrix_last_zero`,
  `Papers.arxiv_2310_12697.GDerivMatrix_pred_zero`,
  `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_of_lt_pred`
- `main.tex` (`arXiv:2310.12697v1`), Section 6, Theorem, Equations: `iteratedDeriv_G_rec`,
  `Papers.arxiv_2310_12697.f_rec`
- `main.tex` (`arXiv:2310.12697v1`), Section 7, Theorem, Equations: `bernoulliHessenbergMatrix`,
  `Papers.arxiv_2310_12697.bernoulliHessenbergMatrix_def`,
  `Papers.arxiv_2310_12697.bernoulliHessenbergMatrix_apply`,
  `Papers.arxiv_2310_12697.isLowerHessenberg_bernoulliHessenbergMatrix`,
  `Papers.arxiv_2310_12697.map_bernoulliHessenbergMatrix`,
  `Papers.arxiv_2310_12697.det_bernoulliHessenbergMatrix`,
  `Papers.arxiv_2310_12697.det_altBernoulliHessenbergMatrix`,
  `Papers.arxiv_2310_12697.det_altBernoulliHessenbergMatrix_eq_sum_stirlingSecond`,
  `Papers.arxiv_2310_12697.det_GDerivMatrix_zero_add`
- `main.tex` (`arXiv:2310.12697v1`), Section 9, Remark 3, Remark 5,
  and Remark 6: `Papers.arxiv_2310_12697.det_GDerivMatrix_pred_zero`,
  `Papers.arxiv_2310_12697.bernoulliBorderedMatrix`,
  `Papers.arxiv_2310_12697.bernoulliBorderedMatrix_def`,
  `Papers.arxiv_2310_12697.bernoulliBorderedMatrix_apply`,
  `Papers.arxiv_2310_12697.map_bernoulliBorderedMatrix`,
  `Papers.arxiv_2310_12697.bernoulli_eq_factorial_mul_det_bordered`,
  `Papers.arxiv_2310_12697.det_unitLowerToeplitzHessenberg_choose_eq_multichoose`,
  `Papers.arxiv_2310_12697.det_unitLowerToeplitzHessenberg_choose_eq_ascPochhammer_div_factorial`,
  `Papers.arxiv_2310_12697.det_unitLowerToeplitzHessenberg_choose_eq_prod_div_factorial`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_12697

section GDerivMatrixSection

/-- The $(k + 1) \times (k + 1)$ lower-Hessenberg matrix used to express $G_j^{(k)}(v)$ as a
determinant: column $0$ has entries $\langle j - 1 \rangle_i v^{j - 1 - i}$ for $i \le j - 1$
and $0$ thereafter, while column $l \ge 1$ has entries $\binom{i}{l - 1} F_1^{(i - (l - 1))}(v)$
for $l - 1 \le i$ and $0$ above the superdiagonal. -/
noncomputable def GDerivMatrix (j k : ℕ) (v : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i l : Fin (k + 1) ↦
    if (l : ℕ) = 0 then
      if (i : ℕ) ≤ j - 1 then
        ((j - 1).descFactorial (i : ℕ) : ℝ) * v ^ (j - 1 - (i : ℕ))
      else 0
    else
      if (l : ℕ) - 1 ≤ (i : ℕ) then
        ((i : ℕ).choose ((l : ℕ) - 1) : ℝ) * iteratedDeriv ((i : ℕ) - ((l : ℕ) - 1)) F1 v
      else 0

/-- Definitional formula for `Papers.arxiv_2310_12697.GDerivMatrix`. -/
theorem GDerivMatrix_def (j k : ℕ) (v : ℝ) :
    GDerivMatrix j k v =
      Matrix.of fun i l : Fin (k + 1) ↦
        if (l : ℕ) = 0 then
          if (i : ℕ) ≤ j - 1 then
            ((j - 1).descFactorial (i : ℕ) : ℝ) * v ^ (j - 1 - (i : ℕ))
          else 0
        else
          if (l : ℕ) - 1 ≤ (i : ℕ) then
            ((i : ℕ).choose ((l : ℕ) - 1) : ℝ) * iteratedDeriv ((i : ℕ) - ((l : ℕ) - 1)) F1 v
          else 0 :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2310_12697.GDerivMatrix`. -/
@[simp, grind =]
theorem GDerivMatrix_apply (j k : ℕ) (v : ℝ) (i l : Fin (k + 1)) :
    GDerivMatrix j k v i l =
      if (l : ℕ) = 0 then
        if (i : ℕ) ≤ j - 1 then
          ((j - 1).descFactorial (i : ℕ) : ℝ) * v ^ (j - 1 - (i : ℕ))
        else 0
      else
        if (l : ℕ) - 1 ≤ (i : ℕ) then
          ((i : ℕ).choose ((l : ℕ) - 1) : ℝ) * iteratedDeriv ((i : ℕ) - ((l : ℕ) - 1)) F1 v
        else 0 :=
  rfl

/-- Every `Papers.arxiv_2310_12697.GDerivMatrix` is lower Hessenberg. -/
@[simp]
theorem isLowerHessenberg_GDerivMatrix (j k : ℕ) (v : ℝ) :
    (GDerivMatrix j k v).IsLowerHessenberg := by
  rw [Matrix.isLowerHessenberg_iff]
  intro i l hil
  rw [GDerivMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Identification of `Papers.arxiv_2310_12697.GDerivMatrix` with
`Matrix.quotientDerivMatrix` applied to $t \mapsto t^{j - 1}$ and $F_1$. -/
theorem GDerivMatrix_eq_quotientDerivMatrix {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (v : ℝ) :
    GDerivMatrix j k v = Matrix.quotientDerivMatrix (fun t : ℝ ↦ t ^ (j - 1)) F1 v k := by
  have _ := hj
  ext i l
  rw [GDerivMatrix_apply, Matrix.quotientDerivMatrix_apply]
  split_ifs with hl0 hle hli
  · rw [iteratedDeriv_pow]
  · rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero,
      zero_mul]
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- Determinantal expression for the $k$-th derivative of $G_j$ ($j \ge 1$) at $v \in \mathbb{R}$:
$G_j^{(k)}(v) = \frac{(-1)^k}{F_1(v)^{k + 1}} \det(\mathrm{GDerivMatrix}\, j\, k\, v)$. -/
theorem iteratedDeriv_G_eq_det {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (v : ℝ) :
    iteratedDeriv k (G j) v =
      (-1 : ℝ) ^ k / F1 v ^ (k + 1) * (GDerivMatrix j k v).det := by
  have hG : G j = fun t : ℝ ↦ t ^ (j - 1) / F1 t := funext (G_eq_div_F1 hj)
  have hpow : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ (j - 1)) v := by fun_prop
  have hF1 : ContDiffAt ℝ k F1 v := contDiff_F1.contDiffAt.of_le (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  rw [hG, Matrix.iteratedDeriv_div_eq_det_quotientDerivMatrix hpow hF1 (F1_ne_zero v),
    GDerivMatrix_eq_quotientDerivMatrix hj k v]

/-- Determinantal expression for $f_j(v) = G_j^{(j)}(v)$ ($j \ge 1$) at $v \in \mathbb{R}$. -/
theorem f_eq_det {j : ℕ} (hj : 1 ≤ j) (v : ℝ) :
    f j v = (-1 : ℝ) ^ j / F1 v ^ (j + 1) * (GDerivMatrix j j v).det := by
  rw [f_def, iteratedDeriv_G_eq_det hj j v]

/-- For $j \ge 1$, the bottom-left entry $(j, 0)$ of `GDerivMatrix j j v` is $0$. -/
theorem GDerivMatrix_last_zero {j : ℕ} (hj : 1 ≤ j) (v : ℝ) :
    GDerivMatrix j j v (Fin.last j) 0 = 0 := by
  rw [GDerivMatrix_apply]
  have hjnot : ¬ (j ≤ j - 1) := by omega
  simp [hjnot]

/-- For $j \ge 1$, the entry $(j - 1, 0)$ of `GDerivMatrix j j v` equals $(j - 1)!$. -/
theorem GDerivMatrix_pred_zero {j : ℕ} (hj : 1 ≤ j) (v : ℝ) :
    GDerivMatrix j j v ⟨j - 1, by omega⟩ 0 = ((j - 1).factorial : ℝ) := by
  rw [GDerivMatrix_apply]
  simp [Nat.descFactorial_self]

/-- For $j \ge 1$ and $0 \le k < j - 1$, $G_j^{(k)}(0) = 0$. -/
theorem iteratedDeriv_G_zero_of_lt_pred {j k : ℕ} (hj : 1 ≤ j) (hk : k < j - 1) :
    iteratedDeriv k (G j) 0 = 0 := by
  rw [iteratedDeriv_G_eq_det hj k 0]
  have hcol : ∀ i : Fin (k + 1), GDerivMatrix j k 0 i 0 = 0 := fun i ↦ by
    rw [GDerivMatrix_apply]
    have hle : (i : ℕ) ≤ j - 1 := by omega
    have hpos : j - 1 - (i : ℕ) ≠ 0 := by omega
    simp [hle, hpos]
  rw [Matrix.det_eq_zero_of_column_eq_zero 0 hcol, mul_zero]

end GDerivMatrixSection

section RecurrenceSection

/-- Recursive relation expressing $G_j^{(k)}(v)$ ($j \ge 1$) in terms of lower-order derivatives
$G_j^{(r)}(v)$ ($0 \le r < k$) and derivatives of $F_1$. -/
theorem iteratedDeriv_G_rec {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (v : ℝ) :
    iteratedDeriv k (G j) v =
      (F1 v)⁻¹ *
        (((j - 1).descFactorial k : ℝ) * v ^ (j - 1 - k) -
          ∑ r ∈ Finset.range k,
            (k.choose r : ℝ) * iteratedDeriv (k - r) F1 v * iteratedDeriv r (G j) v) := by
  have hG : G j = fun t : ℝ ↦ t ^ (j - 1) / F1 t := funext (G_eq_div_F1 hj)
  have hpow : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ (j - 1)) v := by fun_prop
  have hF1 : ContDiffAt ℝ k F1 v := contDiff_F1.contDiffAt.of_le (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  rw [hG, Matrix.iteratedDeriv_div_eq_sub_sum hpow hF1 (F1_ne_zero v), iteratedDeriv_pow]

/-- Recursive relation expressing $f_j(v) = G_j^{(j)}(v)$ ($j \ge 1$) in terms of $G_j^{(r)}(v)$
for $0 \le r < j$ and derivatives of $F_1$. -/
theorem f_rec {j : ℕ} (hj : 1 ≤ j) (v : ℝ) :
    f j v =
      -(F1 v)⁻¹ *
        ∑ r ∈ Finset.range j,
          (j.choose r : ℝ) * iteratedDeriv (j - r) F1 v * iteratedDeriv r (G j) v := by
  rw [f_def, iteratedDeriv_G_rec hj j v, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
  simp [neg_mul]

end RecurrenceSection

section BernoulliHessenbergSection

/-- The $(j + 1) \times (j + 1)$ inverse-factorial Toeplitz--Hessenberg matrix over a
$\mathbb{Q}$-algebra `R`, whose $(i, c)$ entry is $\frac{1}{(i - c + 2)!}$ for $c \le i$,
$1$ for $c = i + 1$, and $0$ for $c > i + 1$. -/
def bernoulliHessenbergMatrix (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) :
    Matrix (Fin (j + 1)) (Fin (j + 1)) R :=
  Matrix.unitLowerToeplitzHessenberg
    (fun k ↦ algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) (j + 1)

/-- Definitional formula for `Papers.arxiv_2310_12697.bernoulliHessenbergMatrix`. -/
theorem bernoulliHessenbergMatrix_def (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) :
    bernoulliHessenbergMatrix R j =
      Matrix.unitLowerToeplitzHessenberg
        (fun k ↦ algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) (j + 1) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2310_12697.bernoulliHessenbergMatrix`. -/
@[simp, grind =]
theorem bernoulliHessenbergMatrix_apply (R : Type*) [CommRing R] [Algebra ℚ R] {j : ℕ}
    (i c : Fin (j + 1)) :
    bernoulliHessenbergMatrix R j i c =
      if (c : ℕ) ≤ i then algebraMap ℚ R (1 / (((i : ℕ) - c + 2).factorial : ℚ))
      else if (c : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
  rw [bernoulliHessenbergMatrix_def, Matrix.unitLowerToeplitzHessenberg_apply]

/-- Every `Papers.arxiv_2310_12697.bernoulliHessenbergMatrix` is lower Hessenberg. -/
@[simp]
theorem isLowerHessenberg_bernoulliHessenbergMatrix (R : Type*) [CommRing R] [Algebra ℚ R]
    (j : ℕ) : (bernoulliHessenbergMatrix R j).IsLowerHessenberg :=
  Matrix.isLowerHessenberg_unitLowerToeplitzHessenberg _ (j + 1)

/-- Ring-homomorphism naturality of
`Papers.arxiv_2310_12697.bernoulliHessenbergMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_bernoulliHessenbergMatrix {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R →+* S) (j : ℕ) :
    (bernoulliHessenbergMatrix R j).map φ = bernoulliHessenbergMatrix S j := by
  rw [bernoulliHessenbergMatrix_def, Matrix.map_unitLowerToeplitzHessenberg,
    bernoulliHessenbergMatrix_def]
  congr 1
  ext k
  exact RingHom.map_rat_algebraMap φ _

private lemma det_bernoulliHessenbergMatrix_rat (j : ℕ) :
    (bernoulliHessenbergMatrix ℚ j).det =
      (-1 : ℚ) ^ (j + 1) * bernoulli (j + 1) / ((j + 1).factorial : ℚ) := by
  let f : PowerSeries ℚ := PowerSeries.mk fun k ↦ 1 / ((k + 1).factorial : ℚ)
  let g : PowerSeries ℚ := bernoulliPowerSeries ℚ
  have hf0 : PowerSeries.constantCoeff f = 1 := by simp [f]
  have hexp : PowerSeries.exp ℚ - 1 = PowerSeries.X * f := by
    ext n
    rw [map_sub]
    cases n with
    | zero => simp [f]
    | succ k => simp [f]
  have hfg : f * g = 1 := by
    have hmul : PowerSeries.X * (f * g) = PowerSeries.X := by
      calc
        PowerSeries.X * (f * g) = g * (PowerSeries.X * f) := by ring
        _ = g * (PowerSeries.exp ℚ - 1) := by rw [hexp]
        _ = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
    ext n
    have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hmul
    simpa [PowerSeries.coeff_X, PowerSeries.coeff_one] using hcoeff
  have hw :=
    PowerSeries.coeff_eq_neg_one_pow_mul_det_unitLowerToeplitzHessenberg hf0 hfg (j + 1)
  have hfcoeff : (fun k ↦ PowerSeries.coeff k f) =
      fun k ↦ algebraMap ℚ ℚ (1 / ((k + 1).factorial : ℚ)) := by
    ext k
    simp [f]
  have hgcoeff : PowerSeries.coeff (j + 1) g = bernoulli (j + 1) / ((j + 1).factorial : ℚ) := by
    simp [g, bernoulliPowerSeries]
  rw [hfcoeff, hgcoeff] at hw
  have hsq : (-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (j + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [bernoulliHessenbergMatrix_def]
  calc
    (Matrix.unitLowerToeplitzHessenberg
        (fun k ↦ algebraMap ℚ ℚ (1 / ((k + 1).factorial : ℚ))) (j + 1)).det
        = ((-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (j + 1)) *
            (Matrix.unitLowerToeplitzHessenberg
              (fun k ↦ algebraMap ℚ ℚ (1 / ((k + 1).factorial : ℚ))) (j + 1)).det := by
          rw [hsq, one_mul]
    _ = (-1 : ℚ) ^ (j + 1) * (bernoulli (j + 1) / ((j + 1).factorial : ℚ)) := by
        rw [mul_assoc, ← hw]
    _ = (-1 : ℚ) ^ (j + 1) * bernoulli (j + 1) / ((j + 1).factorial : ℚ) := by ring

/-- Explicit evaluation of the $(j + 1) \times (j + 1)$ inverse-factorial Hessenberg determinant
in terms of the Bernoulli number $B_{j + 1}$ over any $\mathbb{Q}$-algebra `R`:
$\det(\mathrm{bernoulliHessenbergMatrix}\, R\, j) = (-1)^{j + 1} \frac{B_{j + 1}}{(j + 1)!}$. -/
theorem det_bernoulliHessenbergMatrix {R : Type*} [CommRing R] [Algebra ℚ R] (j : ℕ) :
    (bernoulliHessenbergMatrix R j).det =
      algebraMap ℚ R ((-1 : ℚ) ^ (j + 1) * bernoulli (j + 1) / ((j + 1).factorial : ℚ)) := by
  rw [← map_bernoulliHessenbergMatrix (algebraMap ℚ R) j]
  change ((algebraMap ℚ R).mapMatrix (bernoulliHessenbergMatrix ℚ j)).det = _
  rw [← RingHom.map_det, det_bernoulliHessenbergMatrix_rat]

private lemma det_unitLowerToeplitzHessenberg_neg_one_pow_mul {R : Type*} [CommRing R]
    (a : ℕ → R) (n : ℕ) :
    (Matrix.unitLowerToeplitzHessenberg (fun k ↦ (-1 : R) ^ k * a k) n).det =
      (-1 : R) ^ n * (Matrix.unitLowerToeplitzHessenberg a n).det := by
  let d₁ : Fin n → R := fun i ↦ (-1 : R) ^ ((i : ℕ) + 1)
  let d₂ : Fin n → R := fun c ↦ (-1 : R) ^ (c : ℕ)
  have hmat :
      Matrix.unitLowerToeplitzHessenberg (fun k ↦ (-1 : R) ^ k * a k) n =
        Matrix.diagonal d₁ * Matrix.unitLowerToeplitzHessenberg a n * Matrix.diagonal d₂ := by
    ext i c
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, d₁, d₂,
      Matrix.unitLowerToeplitzHessenberg_apply]
    split_ifs with hle hsup
    · have hpow : (-1 : R) ^ ((i : ℕ) + 1) * (-1 : R) ^ (c : ℕ) =
          (-1 : R) ^ ((i : ℕ) - c + 1) := by
        rw [← pow_add]
        have hexp : (i : ℕ) + 1 + c = (i : ℕ) - c + 1 + 2 * c := by omega
        rw [hexp, pow_add, pow_mul]
        simp
      calc
        (-1 : R) ^ ((i : ℕ) - c + 1) * a ((i : ℕ) - c + 1)
            = ((-1 : R) ^ ((i : ℕ) + 1) * (-1 : R) ^ (c : ℕ)) * a ((i : ℕ) - c + 1) := by
              rw [hpow]
        _ = (-1 : R) ^ ((i : ℕ) + 1) * a ((i : ℕ) - c + 1) * (-1 : R) ^ (c : ℕ) := by ring
    · rw [hsup]
      have hpow : (-1 : R) ^ ((i : ℕ) + 1) * 1 * (-1 : R) ^ ((i : ℕ) + 1) = 1 := by
        rw [mul_one, ← pow_add, ← two_mul, pow_mul]
        simp
      exact hpow.symm
    · ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod :
      (∏ i : Fin n, d₁ i) * (Matrix.unitLowerToeplitzHessenberg a n).det *
        (∏ c : Fin n, d₂ c) =
        (∏ i : Fin n, d₁ i * d₂ i) * (Matrix.unitLowerToeplitzHessenberg a n).det := by
    rw [mul_right_comm, ← Finset.prod_mul_distrib]
  have hdiag : (∏ i : Fin n, d₁ i * d₂ i) = (-1 : R) ^ n := by
    have hpt : ∀ i : Fin n, d₁ i * d₂ i = (-1 : R) := fun i ↦ by
      dsimp only [d₁, d₂]
      rw [pow_succ, mul_assoc, mul_comm (-1 : R), ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
    simp [hpt]
  rw [hprod, hdiag]

/-- Alternating-sign evaluation of the $(l + 1) \times (l + 1)$ inverse-factorial
Toeplitz--Hessenberg determinant over any $\mathbb{Q}$-algebra `R`:
multiplying the $k$-th subdiagonal parameter by $(-1)^k$ multiplies the determinant by
$(-1)^{l + 1}$, yielding $\frac{B_{l + 1}}{(l + 1)!}$. -/
theorem det_altBernoulliHessenbergMatrix {R : Type*} [CommRing R] [Algebra ℚ R] (l : ℕ) :
    (Matrix.unitLowerToeplitzHessenberg
      (fun k ↦ algebraMap ℚ R ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ))) (l + 1)).det =
      (-1 : R) ^ (l + 1) * (bernoulliHessenbergMatrix R l).det := by
  have hfun :
      (fun k ↦ algebraMap ℚ R ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ))) =
        fun k ↦ (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) := by
    ext k
    rw [← mul_one_div ((-1 : ℚ) ^ k), map_mul]
    simp
  rw [hfun, det_unitLowerToeplitzHessenberg_neg_one_pow_mul, bernoulliHessenbergMatrix_def]

/-- Stirling-number closed-form evaluation of the alternating-sign $(l + 1) \times (l + 1)$
inverse-factorial Toeplitz--Hessenberg determinant over any $\mathbb{Q}$-algebra `R`. -/
theorem det_altBernoulliHessenbergMatrix_eq_sum_stirlingSecond
    {R : Type*} [CommRing R] [Algebra ℚ R] (l : ℕ) :
    (Matrix.unitLowerToeplitzHessenberg
      (fun k ↦ algebraMap ℚ R ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ))) (l + 1)).det =
      algebraMap ℚ R
        (((l + 2).factorial : ℚ) *
          ∑ q ∈ Finset.range (l + 2),
            (-1 : ℚ) ^ q / ((q : ℚ) + 1) *
              (Nat.stirlingSecond (l + q + 1) q : ℚ) /
                (((l + 1 - q).factorial : ℚ) * ((l + q + 1).factorial : ℚ))) := by
  rw [det_altBernoulliHessenbergMatrix, det_bernoulliHessenbergMatrix]
  have hsq : (-1 : ℚ) ^ (l + 1) * (-1 : ℚ) ^ (l + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hcast :
      (-1 : R) ^ (l + 1) *
          algebraMap ℚ R ((-1 : ℚ) ^ (l + 1) * bernoulli (l + 1) / ((l + 1).factorial : ℚ)) =
        algebraMap ℚ R (bernoulli (l + 1) / ((l + 1).factorial : ℚ)) := by
    rw [show (-1 : R) ^ (l + 1) = algebraMap ℚ R ((-1 : ℚ) ^ (l + 1)) by simp, ← map_mul]
    congr 1
    rw [mul_div_assoc', ← mul_assoc, hsq, one_mul]
  rw [hcast, Combinatorics.bernoulli_succ_eq_factorial_mul_sum_stirlingSecond l]
  congr 1
  have hfac : ((l + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + 1))
  field_simp [hfac]

private lemma det_GDerivMatrix_zero_block_split {j m : ℕ} (hj : 1 ≤ j) :
    (GDerivMatrix j (j - 1 + m) 0).det =
      (-1 : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) *
        (Matrix.of fun r c : Fin m ↦
          GDerivMatrix j (j - 1 + m) 0 ⟨j + r, by omega⟩ ⟨j + c, by omega⟩).det := by
  let k : ℕ := j - 1 + m
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := GDerivMatrix j k 0
  let i₀ : Fin (k + 1) := ⟨j - 1, by omega⟩
  have hcol0 : ∀ i : Fin (k + 1),
      M i 0 = if i = i₀ then ((j - 1).factorial : ℝ) else 0 := fun i ↦ by
    dsimp only [M]
    rw [GDerivMatrix_apply]
    simp only [Fin.val_zero, ↓reduceIte]
    by_cases hi : i = i₀
    · subst hi
      simp [i₀, Nat.descFactorial_self]
    · have hne : (i : ℕ) ≠ j - 1 := fun heq ↦ hi (Fin.ext heq)
      split_ifs with hle
      · have hpos : j - 1 - (i : ℕ) ≠ 0 := by omega
        simp [zero_pow hpos]
      · rfl
  have hexp : M.det = (-1 : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) *
      (M.submatrix i₀.succAbove Fin.succ).det := by
    rw [Matrix.det_succ_column_zero M, Finset.sum_eq_single i₀]
    · simp [hcol0, i₀]
    · intro i _ hi
      simp [hcol0, hi]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  let N : Matrix (Fin k) (Fin k) ℝ := M.submatrix i₀.succAbove Fin.succ
  let Rblk : Matrix (Fin (j - 1) ⊕ Fin m) (Fin (j - 1) ⊕ Fin m) ℝ :=
    N.reindex finSumFinEquiv.symm finSumFinEquiv.symm
  let A : Matrix (Fin (j - 1)) (Fin (j - 1)) ℝ :=
    Matrix.of fun r c ↦ Rblk (Sum.inl r) (Sum.inl c)
  let B : Matrix (Fin (j - 1)) (Fin m) ℝ :=
    Matrix.of fun r c ↦ Rblk (Sum.inl r) (Sum.inr c)
  let C : Matrix (Fin m) (Fin (j - 1)) ℝ :=
    Matrix.of fun r c ↦ Rblk (Sum.inr r) (Sum.inl c)
  let D : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r c ↦ Rblk (Sum.inr r) (Sum.inr c)
  have hRblk : Rblk = Matrix.fromBlocks A B C D := by
    ext x y
    rcases x with r | r <;> rcases y with c | c <;> simp [A, B, C, D]
  have hsucc_inl : ∀ r : Fin (j - 1),
      (i₀.succAbove (finSumFinEquiv (Sum.inl r)) : ℕ) = r := fun r ↦ by
    have hlt : (finSumFinEquiv (Sum.inl r)).castSucc < i₀ := by
      simp [Fin.lt_def, i₀, k]
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    simp
  have hsucc_inr : ∀ r : Fin m,
      (i₀.succAbove (finSumFinEquiv (Sum.inr r)) : ℕ) = j + r := fun r ↦ by
    have hle : i₀ ≤ (finSumFinEquiv (Sum.inr r)).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, finSumFinEquiv_apply_right, Fin.val_natAdd, i₀]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    simp only [Fin.val_succ, finSumFinEquiv_apply_right, Fin.val_natAdd]
    omega
  have hcol_inl : ∀ c : Fin (j - 1),
      (Fin.succ (finSumFinEquiv (Sum.inl c : Fin (j - 1) ⊕ Fin m)) : ℕ) = (c : ℕ) + 1 := fun c ↦ by
    simp
  have hcol_inr : ∀ c : Fin m,
      (Fin.succ (finSumFinEquiv (Sum.inr c : Fin (j - 1) ⊕ Fin m)) : ℕ) = j + (c : ℕ) := fun c ↦ by
    simp only [Fin.val_succ, finSumFinEquiv_apply_right, Fin.val_natAdd]
    omega
  have hB : B = 0 := by
    ext r c
    simp only [B, Matrix.of_apply, Rblk, Matrix.reindex_apply, Equiv.symm_symm, N,
      Matrix.submatrix_apply, Matrix.zero_apply]
    refine (isLowerHessenberg_GDerivMatrix j k 0) _ _ ?_
    rw [hsucc_inl r, hcol_inr c]
    omega
  have hA_tri : A.IsLowerTriangular := fun r c hrc ↦ by
    have hlt : (r : ℕ) < c := OrderDual.toDual_lt_toDual.mp hrc
    simp only [A, Matrix.of_apply, Rblk, Matrix.reindex_apply, Equiv.symm_symm, N,
      Matrix.submatrix_apply]
    refine (isLowerHessenberg_GDerivMatrix j k 0) _ _ ?_
    rw [hsucc_inl r, hcol_inl c]
    omega
  have hA_diag : ∀ r : Fin (j - 1), A r r = 1 := fun r ↦ by
    have h1 : (Fin.succ (Fin.castAdd m r) : ℕ) = (r : ℕ) + 1 := by simp
    have h2 : (i₀.succAbove (Fin.castAdd m r) : ℕ) = r := by simpa using hsucc_inl r
    simp only [A, Matrix.of_apply, Rblk, Matrix.reindex_apply, Equiv.symm_symm, N,
      Matrix.submatrix_apply, M, GDerivMatrix_apply, finSumFinEquiv_apply_left]
    rw [h1, h2]
    simp
  have hA_det : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A hA_tri]
    simp [hA_diag]
  have hD_eq : D = Matrix.of fun r c : Fin m ↦
      GDerivMatrix j k 0 ⟨j + r, by omega⟩ ⟨j + c, by omega⟩ := by
    ext r c
    simp only [D, Matrix.of_apply, Rblk, Matrix.reindex_apply, Equiv.symm_symm, N,
      Matrix.submatrix_apply, M]
    congr 1 <;> apply Fin.ext
    · exact hsucc_inr r
    · exact hcol_inr c
  have hN_det : N.det = D.det := by
    rw [← Matrix.det_reindex_self finSumFinEquiv.symm N]
    change Rblk.det = D.det
    rw [hRblk, hB, Matrix.det_fromBlocks_zero₁₂, hA_det, one_mul]
  rw [hexp, hN_det, hD_eq]

/-- Determinant evaluation of `GDerivMatrix j (j - 1) 0` for $j \ge 1$, recovering
$G_j^{(j - 1)}(0) = (j - 1)!$. -/
theorem det_GDerivMatrix_pred_zero {j : ℕ} (hj : 1 ≤ j) :
    (GDerivMatrix j (j - 1) 0).det = (-1 : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) := by
  have hsplit := det_GDerivMatrix_zero_block_split (j := j) (m := 0) hj
  change (GDerivMatrix j (j - 1 + 0) 0).det = _
  rw [hsplit]
  simp

/-- Block-reduction identity relating `(GDerivMatrix j (j + l) 0).det` for $j \ge 1$ to the
alternating-sign $(l + 1) \times (l + 1)$ inverse-factorial Toeplitz--Hessenberg determinant. -/
theorem det_GDerivMatrix_zero_add {j : ℕ} (hj : 1 ≤ j) (l : ℕ) :
    (GDerivMatrix j (j + l) 0).det =
      (-1 : ℝ) ^ (j - 1) * ((j + l).factorial : ℝ) *
        (Matrix.unitLowerToeplitzHessenberg
          (fun k ↦ algebraMap ℚ ℝ ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ))) (l + 1)).det := by
  have hadd : j - 1 + (l + 1) = j + l := by omega
  have hsplit := det_GDerivMatrix_zero_block_split (m := l + 1) hj
  let D : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
    Matrix.of fun r c : Fin (l + 1) ↦
      GDerivMatrix j (j - 1 + (l + 1)) 0 ⟨j + r, by omega⟩ ⟨j + c, by omega⟩
  let H' : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
    Matrix.unitLowerToeplitzHessenberg
      (fun k ↦ algebraMap ℚ ℝ ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ))) (l + 1)
  let d₁ : Fin (l + 1) → ℝ := fun r ↦ ((j + (r : ℕ)).factorial : ℝ)
  let d₂ : Fin (l + 1) → ℝ := fun c ↦ (((j + (c : ℕ) - 1).factorial : ℝ))⁻¹
  have hD : D = Matrix.diagonal d₁ * H' * Matrix.diagonal d₂ := by
    ext r c
    simp only [D, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, d₁, d₂, H',
      Matrix.unitLowerToeplitzHessenberg_apply, GDerivMatrix_apply]
    have hjc_ne : j + (c : ℕ) ≠ 0 := by omega
    simp only [hjc_ne, ↓reduceIte]
    split_ifs with hle1 hle2 hsup
    · have hsub : j + (r : ℕ) - (j + (c : ℕ) - 1) = (r : ℕ) - (c : ℕ) + 1 := by omega
      have hcr : (c : ℕ) ≤ (r : ℕ) := by omega
      rw [hsub, iteratedDeriv_F1_zero]
      have hch :
          ((j + (r : ℕ)).choose (j + (c : ℕ) - 1) : ℝ) =
            ((j + (r : ℕ)).factorial : ℝ) /
              (((j + (c : ℕ) - 1).factorial : ℝ) * (((r : ℕ) - (c : ℕ) + 1).factorial : ℝ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show j + (c : ℕ) - 1 ≤ j + (r : ℕ) by
          omega)
        rw [hsub] at hnat
        have hcast :
            ((j + (r : ℕ)).choose (j + (c : ℕ) - 1) : ℝ) *
                (((j + (c : ℕ) - 1).factorial : ℝ) * (((r : ℕ) - (c : ℕ) + 1).factorial : ℝ)) =
              ((j + (r : ℕ)).factorial : ℝ) := by
          rw [← mul_assoc]
          exact_mod_cast hnat
        have hne1 : ((j + (c : ℕ) - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : (((r : ℕ) - (c : ℕ) + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        exact eq_div_of_mul_eq (mul_ne_zero hne1 hne2) hcast
      have hfac2 :
          (((r : ℕ) - (c : ℕ) + 2).factorial : ℝ) =
            (((((r : ℕ) - (c : ℕ) + 1 : ℕ) : ℝ) + 1) *
              (((r : ℕ) - (c : ℕ) + 1).factorial : ℝ)) := by
        rw [show (r : ℕ) - (c : ℕ) + 2 = ((r : ℕ) - (c : ℕ) + 1) + 1 by omega,
          Nat.factorial_succ]
        push_cast
        ring
      have hne_c : ((j + (c : ℕ) - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_rc : (((r : ℕ) - (c : ℕ) + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_rc1 : ((((r : ℕ) - (c : ℕ) + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
        Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
      rw [hch, hfac2]
      push_cast
      field_simp [hne_c, hne_rc, hne_rc1]
    · have hrc : (c : ℕ) = (r : ℕ) + 1 := by omega
      have hsub : j + (r : ℕ) - (j + (c : ℕ) - 1) = 0 := by omega
      have hchoose : (j + (r : ℕ)).choose (j + (c : ℕ) - 1) = 1 := by
        rw [show j + (c : ℕ) - 1 = j + (r : ℕ) by omega, Nat.choose_self]
      have hjc_fac : j + (c : ℕ) - 1 = j + (r : ℕ) := by omega
      have hne : ((j + (r : ℕ)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hsub, hchoose, hjc_fac]
      simp [hne]
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · ring
  have hD_det :
      D.det = ((j + l).factorial : ℝ) / ((j - 1).factorial : ℝ) * H'.det := by
    rw [hD, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    let u : ℕ → ℝ := fun t ↦ ((j + t - 1).factorial : ℝ)
    have hprod₁ : (∏ r : Fin (l + 1), d₁ r) = ∏ r : Fin (l + 1), u ((r : ℕ) + 1) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [d₁, u, show j + ((r : ℕ) + 1) - 1 = j + (r : ℕ) by omega]
    have hprod₂ : (∏ c : Fin (l + 1), d₂ c) = ∏ c : Fin (l + 1), (u (c : ℕ))⁻¹ := by
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      simp [d₂, u]
    have hne_u : ∀ t : ℕ, u t ≠ 0 := fun t ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have htele :
        (∏ r : Fin (l + 1), u ((r : ℕ) + 1)) * (∏ c : Fin (l + 1), (u (c : ℕ))⁻¹) =
          u (l + 1) / u 0 := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ]
      have hmid :
          (∏ i : Fin l, u ((i : ℕ) + 1)) * (∏ i : Fin l, (u ((i : ℕ) + 1))⁻¹) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hne_u _)
      calc
        ((∏ i : Fin l, u ((i : ℕ) + 1)) * u (l + 1)) *
            ((u 0)⁻¹ * (∏ i : Fin l, (u ((i : ℕ) + 1))⁻¹))
            = u (l + 1) * (u 0)⁻¹ *
                ((∏ i : Fin l, u ((i : ℕ) + 1)) * (∏ i : Fin l, (u ((i : ℕ) + 1))⁻¹)) := by
              ring
        _ = u (l + 1) / u 0 := by rw [hmid, mul_one, div_eq_mul_inv]
    rw [hprod₁, hprod₂, mul_right_comm, htele]
    have hu_last : u (l + 1) = ((j + l).factorial : ℝ) := by
      simp [u, show j + (l + 1) - 1 = j + l by omega]
    have hu0 : u 0 = ((j - 1).factorial : ℝ) := by simp [u]
    rw [hu_last, hu0]
  have hcast :
      (GDerivMatrix j (j + l) 0).det = (GDerivMatrix j (j - 1 + (l + 1)) 0).det := by
    rw [hadd]
  rw [hcast, hsplit]
  change (-1 : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) * D.det = _
  rw [hD_det]
  have hfac_ne : ((j - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change (-1 : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) *
      (((j + l).factorial : ℝ) / ((j - 1).factorial : ℝ) * H'.det) =
    (-1 : ℝ) ^ (j - 1) * ((j + l).factorial : ℝ) * H'.det
  field_simp [hfac_ne]

end BernoulliHessenbergSection

section BorderedAndRisingFactorialSection

/-- The $(j + 1) \times (j + 1)$ bordered matrix over a $\mathbb{Q}$-algebra `R` whose
determinant multiplied by $j!$ equals $B_j$: its last column has $1$ in row $0$ and $0$
elsewhere, and its first $j$ columns form the lower-triangular reciprocal-factorial matrix
with entry $\frac{1}{(r - c + 1)!}$ for $c \le r$. -/
def bernoulliBorderedMatrix (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) :
    Matrix (Fin (j + 1)) (Fin (j + 1)) R :=
  Matrix.of fun r c : Fin (j + 1) ↦
    if (c : ℕ) = j then
      if (r : ℕ) = 0 then 1 else 0
    else if (c : ℕ) ≤ r then
      algebraMap ℚ R (1 / (((r : ℕ) - c + 1).factorial : ℚ))
    else 0

/-- Definitional formula for `Papers.arxiv_2310_12697.bernoulliBorderedMatrix`. -/
theorem bernoulliBorderedMatrix_def (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) :
    bernoulliBorderedMatrix R j =
      Matrix.of fun r c : Fin (j + 1) ↦
        if (c : ℕ) = j then
          if (r : ℕ) = 0 then 1 else 0
        else if (c : ℕ) ≤ r then
          algebraMap ℚ R (1 / (((r : ℕ) - c + 1).factorial : ℚ))
        else 0 :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2310_12697.bernoulliBorderedMatrix`. -/
@[simp, grind =]
theorem bernoulliBorderedMatrix_apply (R : Type*) [CommRing R] [Algebra ℚ R] {j : ℕ}
    (r c : Fin (j + 1)) :
    bernoulliBorderedMatrix R j r c =
      if (c : ℕ) = j then
        if (r : ℕ) = 0 then 1 else 0
      else if (c : ℕ) ≤ r then
        algebraMap ℚ R (1 / (((r : ℕ) - c + 1).factorial : ℚ))
      else 0 :=
  rfl

/-- Ring-homomorphism naturality of
`Papers.arxiv_2310_12697.bernoulliBorderedMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_bernoulliBorderedMatrix {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R →+* S) (j : ℕ) :
    (bernoulliBorderedMatrix R j).map φ = bernoulliBorderedMatrix S j := by
  ext r c
  rw [Matrix.map_apply, bernoulliBorderedMatrix_apply, bernoulliBorderedMatrix_apply]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

/-- Bordered determinantal formula for the Bernoulli numbers over any $\mathbb{Q}$-algebra `R`:
for every $j \in \mathbb{N}$, $B_j = j! \det(\mathrm{bernoulliBorderedMatrix}\, R\, j)$. -/
theorem bernoulli_eq_factorial_mul_det_bordered {R : Type*} [CommRing R] [Algebra ℚ R] (j : ℕ) :
    algebraMap ℚ R (bernoulli j) = (j.factorial : R) * (bernoulliBorderedMatrix R j).det := by
  cases j with
  | zero =>
    rw [bernoulli_zero, map_one, Nat.factorial_zero, Nat.cast_one, one_mul, Matrix.det_fin_one,
      bernoulliBorderedMatrix_apply]
    simp
  | succ m =>
    have hexp :
        (bernoulliBorderedMatrix R (m + 1)).det =
          (-1 : R) ^ (m + 1) * (bernoulliHessenbergMatrix R m).det := by
      rw [Matrix.det_succ_column _ (Fin.last (m + 1)), Finset.sum_eq_single (0 : Fin (m + 2))]
      · have hsub :
            (bernoulliBorderedMatrix R (m + 1)).submatrix Fin.succ Fin.castSucc =
              bernoulliHessenbergMatrix R m := by
          ext r c
          simp only [Matrix.submatrix_apply, bernoulliBorderedMatrix_apply,
            bernoulliHessenbergMatrix_apply, Fin.val_succ, Fin.val_castSucc]
          have hc_ne : (c : ℕ) ≠ m + 1 := by omega
          simp only [hc_ne, ↓reduceIte]
          split_ifs with h1 h2 h3
          · rw [show (r : ℕ) + 1 - (c : ℕ) + 1 = (r : ℕ) - (c : ℕ) + 2 by omega]
          · have hcr : (c : ℕ) = (r : ℕ) + 1 := by omega
            simp [hcr]
          · exfalso; omega
          · exfalso; omega
          · exfalso; omega
          · rfl
        simp [hsub]
      · intro i _ hi
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [bernoulliBorderedMatrix_apply, hi0]
      · intro hmem
        exact absurd (Finset.mem_univ (0 : Fin (m + 2))) hmem
    rw [hexp, det_bernoulliHessenbergMatrix]
    have hsq : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hfac_ne : ((m + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    rw [show (((m + 1).factorial : ℕ) : R) = algebraMap ℚ R ((m + 1).factorial : ℚ) by simp,
      show (-1 : R) ^ (m + 1) = algebraMap ℚ R ((-1 : ℚ) ^ (m + 1)) by simp,
      ← map_mul, ← map_mul]
    congr 1
    field_simp [hfac_ne]
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    norm_num

/-- Qi--Kouba--Kaddoura binomial Hessenberg determinant identity in an arbitrary commutative
binomial ring `R`: $\det H_j(\theta) = \mathrm{multichoose}\, \theta\, j$. -/
theorem det_unitLowerToeplitzHessenberg_choose_eq_multichoose {R : Type*} [CommRing R]
    [BinomialRing R] (θ : R) (j : ℕ) :
    (Matrix.unitLowerToeplitzHessenberg (fun k ↦ Ring.choose θ k) j).det =
      Ring.multichoose θ j := by
  let f : PowerSeries R := PowerSeries.binomialSeries R θ
  let g : PowerSeries R := PowerSeries.binomialSeries R (-θ)
  have hf0 : PowerSeries.constantCoeff f = 1 := PowerSeries.binomialSeries_constantCoeff θ
  have hfg : f * g = 1 := by
    dsimp only [f, g]
    rw [← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero]
  have hw := PowerSeries.coeff_eq_neg_one_pow_mul_det_unitLowerToeplitzHessenberg hf0 hfg j
  have hfcoeff : (fun k ↦ PowerSeries.coeff k f) = fun k ↦ Ring.choose θ k := by
    ext k
    simp [f]
  have hgcoeff : PowerSeries.coeff j g = (-1 : R) ^ j * Ring.multichoose θ j := by
    simp [g, Ring.choose_neg', Units.smul_def, zsmul_eq_mul]
  rw [hfcoeff, hgcoeff] at hw
  have hsq : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  calc
    (Matrix.unitLowerToeplitzHessenberg (fun k ↦ Ring.choose θ k) j).det
        = ((-1 : R) ^ j * (-1 : R) ^ j) *
            (Matrix.unitLowerToeplitzHessenberg (fun k ↦ Ring.choose θ k) j).det := by
          rw [hsq, one_mul]
    _ = (-1 : R) ^ j * ((-1 : R) ^ j * Ring.multichoose θ j) := by rw [mul_assoc, ← hw]
    _ = ((-1 : R) ^ j * (-1 : R) ^ j) * Ring.multichoose θ j := by ring
    _ = Ring.multichoose θ j := by rw [hsq, one_mul]

/-- Qi--Kouba--Kaddoura binomial Hessenberg determinant identity over any field of characteristic
zero `K` (including $\mathbb{C}$), expressed via `ascPochhammer`. -/
theorem det_unitLowerToeplitzHessenberg_choose_eq_ascPochhammer_div_factorial {K : Type*}
    [Field K] [CharZero K] (θ : K) (j : ℕ) :
    (Matrix.unitLowerToeplitzHessenberg (fun k ↦ Ring.choose θ k) j).det =
      (ascPochhammer K j).eval θ / (j.factorial : K) := by
  rw [det_unitLowerToeplitzHessenberg_choose_eq_multichoose]
  have hfac : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hmul : (j.factorial : K) * Ring.multichoose θ j = (ascPochhammer K j).eval θ := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  exact eq_div_of_mul_eq hfac (by rw [mul_comm, hmul])

/-- Explicit rising-factorial product form of the Qi--Kouba--Kaddoura binomial Hessenberg
determinant over any field of characteristic zero `K`:
$\det H_j(\theta) = \frac{1}{j!} \prod_{\ell = 0}^{j - 1} (\theta + \ell)$. -/
theorem det_unitLowerToeplitzHessenberg_choose_eq_prod_div_factorial {K : Type*} [Field K]
    [CharZero K] (θ : K) (j : ℕ) :
    (Matrix.unitLowerToeplitzHessenberg (fun k ↦ Ring.choose θ k) j).det =
      (∏ l ∈ Finset.range j, (θ + (l : K))) / (j.factorial : K) := by
  rw [det_unitLowerToeplitzHessenberg_choose_eq_ascPochhammer_div_factorial]
  congr 1
  induction j with
  | zero => simp
  | succ j ih => rw [_root_.ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

end BorderedAndRisingFactorialSection

end Papers.arxiv_2310_12697
