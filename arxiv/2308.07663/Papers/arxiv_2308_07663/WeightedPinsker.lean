module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai,
"Coherent set identification via direct low rank maximum likelihood estimation",
arXiv:2308.07663 (v1), https://arxiv.org/abs/2308.07663.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07663.WeightedInner
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Vector Balancedness and Weighted $\ell^2$ Pinsker Inequalities

This module formalizes the vector balancedness theory from Section 6 and the classical and
weighted $\ell^2$ Pinsker inequalities from Appendix C of `arXiv:2308.07663v1` (*Coherent set
identification via direct low rank maximum likelihood estimation* by Robert M. Polzin, Ilja
Klebanov, Nikolas Nüsken, and Péter Koltai) under standard Lean axioms:

1. Discrete $\ell^1$, $\ell^\infty$, and $q$-weighted $\ell^\infty$ vector norms (`l1Norm`,
   `linfNorm`, `qLinfNorm`) with canonical bridges to `WithLp.toLp 1` and the `Pi` supremum norm,
   together with vector balancedness $\mathfrak{B}(x)$ (`vecBalancedness`) and $q$-balancedness
   $\mathfrak{B}_q(x)$ (`qBalancedness`), their sharp interval bounds $[1/m, 1]$ and
   $[\min_i q_i, 1]$, uniformity reduction, and weighted-vs-unweighted comparison.
2. The extended relative perturbation parameter
   $\alpha(u, v) = \frac{2}{3} \max_i \frac{|u_i - v_i|}{u_i} \in [0, \infty]$ (`pinskerAlpha`),
   preserving the paper's convention $0 / 0 = 0$ while $c / 0 = \infty$ for $c > 0$.
3. The third-order logarithmic upper bound $\log(1 + x) \le x - x^2 / 2 + x^3 / 3$ for $x > -1$
   (`log_one_add_le_cubic`), proved via derivative sign analysis on $(-1, 0]$ and $[0, \infty)$.
4. Classical $\ell^1$ Pinsker's inequality $\|u - v\|_1^2 \le 2\,\mathrm{D_{KL}}(u \| v)$ in both
   `ℝ≥0∞` (`ofReal_l1Norm_sub_sq_le_two_mul_discreteKLDivENNReal`) and `ℝ`
   (`l1Norm_sub_sq_le_two_mul_discreteKLDiv`).
5. All four unweighted and $q$-weighted $\ell^2$ Pinsker inequalities (Hölder and Taylor regimes)
   in both `ℝ≥0∞` and `ℝ`.

## Main declarations

- `Papers.arxiv_2308_07663.l1Norm`, `Papers.arxiv_2308_07663.linfNorm`,
  `Papers.arxiv_2308_07663.qLinfNorm`
- `Papers.arxiv_2308_07663.vecBalancedness`, `Papers.arxiv_2308_07663.qBalancedness`,
  `Papers.arxiv_2308_07663.qBalancedness_uniform_eq_vecBalancedness`,
  `Papers.arxiv_2308_07663.card_mul_inf_mul_vecBalancedness_le_qBalancedness`
- `Papers.arxiv_2308_07663.pinskerAlpha`,
  `Papers.arxiv_2308_07663.log_one_add_le_cubic`
- `Papers.arxiv_2308_07663.ofReal_l1Norm_sub_sq_le_two_mul_discreteKLDivENNReal`,
  `Papers.arxiv_2308_07663.l1Norm_sub_sq_le_two_mul_discreteKLDiv`
- `Papers.arxiv_2308_07663.ofReal_norm_sub_sq_le_l2_pinsker_hoelder`,
  `Papers.arxiv_2308_07663.norm_sub_sq_le_l2_pinsker_hoelder`
- `Papers.arxiv_2308_07663.ofReal_sum_sub_sq_div_le_weighted_l2_pinsker_hoelder`,
  `Papers.arxiv_2308_07663.sum_sub_sq_div_le_weighted_l2_pinsker_hoelder`
- `Papers.arxiv_2308_07663.ofReal_norm_sub_sq_le_l2_pinsker_taylor`,
  `Papers.arxiv_2308_07663.norm_sub_sq_le_l2_pinsker_taylor`
- `Papers.arxiv_2308_07663.ofReal_sum_sub_sq_div_le_weighted_l2_pinsker_taylor`,
  `Papers.arxiv_2308_07663.sum_sub_sq_div_le_weighted_l2_pinsker_taylor`

## Source correspondence

- Definition 15 (`\label{def:balancedness}`, `bibliography.tex`, lines 1040–1060):
  `vecBalancedness`, `qBalancedness`, `one_div_card_le_vecBalancedness`, `vecBalancedness_le_one`,
  `inf_le_qBalancedness`, `qBalancedness_le_one`.
- Remark 16 (`bibliography.tex`, lines 1062–1064): `qBalancedness_uniform_eq_vecBalancedness`.
- Remark 18(b) (`\label{rem:Frob_DBMR_bound}`, `bibliography.tex`, lines 1176–1204):
  `card_mul_inf_mul_vecBalancedness_le_qBalancedness`.
- Equation (40) (`\label{equ:ell_1_Pinsker}`, `bibliography.tex`, line 1990):
  `ofReal_l1Norm_sub_sq_le_two_mul_discreteKLDivENNReal`,
  `l1Norm_sub_sq_le_two_mul_discreteKLDiv`.
- Lemma 25 (`\label{lemma:technical_inequality_log_Taylor}`, `bibliography.tex`, lines 2003–2025):
  `log_one_add_le_cubic`.
- Proposition 26 (`\label{prop:l2_Pinsker}`, `bibliography.tex`, lines 2029–2122):
  `pinskerAlpha` and the eight $\ell^2$ / weighted $\ell^2$ Pinsker theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_07663

open Function MeasureTheory ProbabilityTheory InformationTheory Real BigOperators
open NNReal ENNReal

/-! ### 1. Discrete vector norms and balancedness -/

section Balancedness

variable {m : Type*}

/-- The discrete $\ell^1$ norm $\|x\|_1 = \sum_i |x_i|$ of a vector $x \in \mathbb{R}^m$. -/
def l1Norm [Fintype m] (x : m → ℝ) : ℝ := ∑ i, |x i|

theorem l1Norm_def [Fintype m] (x : m → ℝ) : l1Norm x = ∑ i, |x i| := by unfold l1Norm; rfl

@[simp, grind =]
theorem l1Norm_zero [Fintype m] : l1Norm (0 : m → ℝ) = 0 := by simp [l1Norm_def]

@[simp]
theorem l1Norm_neg [Fintype m] (x : m → ℝ) : l1Norm (-x) = l1Norm x := by simp [l1Norm_def]

theorem l1Norm_sub_comm [Fintype m] (u v : m → ℝ) : l1Norm (u - v) = l1Norm (v - u) := by
  simp only [l1Norm_def, Pi.sub_apply, abs_sub_comm]

theorem l1Norm_nonneg [Fintype m] (x : m → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

@[simp]
theorem l1Norm_eq_zero_iff [Fintype m] {x : m → ℝ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (x i)]; simp [funext_iff]

theorem l1Norm_pos_of_ne_zero [Fintype m] {x : m → ℝ} (hx : x ≠ 0) : 0 < l1Norm x :=
  lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm (l1Norm_eq_zero_iff.not.mpr hx))

/-- Bridge from `l1Norm` to the canonical `WithLp.toLp 1` norm. -/
theorem l1Norm_eq_norm_toLp_one [Fintype m] (x : m → ℝ) : l1Norm x = ‖WithLp.toLp 1 x‖ := by
  rw [PiLp.norm_eq_sum (p := 1) (by norm_num)]; simp [l1Norm_def, Real.norm_eq_abs]

/-- Any probability distribution has unit $\ell^1$ norm. -/
theorem l1Norm_of_isProbDist [Fintype m] {u : m → ℝ} (hu : IsProbDist u) : l1Norm u = 1 := by
  rw [l1Norm_def, ← hu.sum_eq_one]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hu.nonneg i)

/-- A probability distribution is nonzero. -/
theorem ne_zero_of_isProbDist [Fintype m] {u : m → ℝ} (hu : IsProbDist u) : u ≠ 0 := by
  intro h; have h1 := hu.sum_eq_one; simp [h] at h1

/-- The discrete $\ell^\infty$ norm $\|x\|_\infty = \max_i |x_i|$ on a nonempty finite type. -/
def linfNorm [Fintype m] [Nonempty m] (x : m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)

theorem linfNorm_def [Fintype m] [Nonempty m] (x : m → ℝ) :
    linfNorm x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) := by unfold linfNorm; rfl

/-- Every coordinate modulus is bounded above by `linfNorm x`. -/
theorem abs_le_linfNorm [Fintype m] [Nonempty m] (x : m → ℝ) (i : m) : |x i| ≤ linfNorm x := by
  rw [linfNorm_def]; exact Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)

theorem linfNorm_nonneg [Fintype m] [Nonempty m] (x : m → ℝ) : 0 ≤ linfNorm x := by
  obtain ⟨i⟩ := ‹Nonempty m›; exact (abs_nonneg (x i)).trans (abs_le_linfNorm x i)

@[simp, grind =]
theorem linfNorm_zero [Fintype m] [Nonempty m] : linfNorm (0 : m → ℝ) = 0 := by simp [linfNorm_def]

@[simp]
theorem linfNorm_neg [Fintype m] [Nonempty m] (x : m → ℝ) : linfNorm (-x) = linfNorm x := by
  simp [linfNorm_def]

theorem linfNorm_sub_comm [Fintype m] [Nonempty m] (u v : m → ℝ) :
    linfNorm (u - v) = linfNorm (v - u) := by simp only [linfNorm_def, Pi.sub_apply, abs_sub_comm]

/-- A nonzero vector has strictly positive $\ell^\infty$ norm. -/
theorem linfNorm_pos_of_ne_zero [Fintype m] [Nonempty m] {x : m → ℝ} (hx : x ≠ 0) :
    0 < linfNorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_linfNorm x i)

/-- For every vector $x \in \mathbb{R}^m$, $\|x\|_\infty \le \|x\|_1$. -/
theorem linfNorm_le_l1Norm [Fintype m] [Nonempty m] (x : m → ℝ) : linfNorm x ≤ l1Norm x := by
  rw [linfNorm_def, l1Norm_def]
  exact Finset.sup'_le _ _ fun i _ ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

/-- For every vector $x \in \mathbb{R}^m$, $\|x\|_1 \le m \|x\|_\infty$. -/
theorem l1Norm_le_card_mul_linfNorm [Fintype m] [Nonempty m] (x : m → ℝ) :
    l1Norm x ≤ (Fintype.card m : ℝ) * linfNorm x := by
  rw [l1Norm_def]
  exact (Finset.sum_le_sum fun i _ ↦ abs_le_linfNorm x i).trans_eq (by simp)

/-- Bridge from `linfNorm` to the canonical `Pi` supremum norm `‖x‖`. -/
theorem linfNorm_eq_norm [Fintype m] [Nonempty m] (x : m → ℝ) : linfNorm x = ‖x‖ := by
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (linfNorm_nonneg x)).mpr fun i ↦ by
    simpa [Real.norm_eq_abs] using abs_le_linfNorm x i)
  rw [linfNorm_def]
  exact Finset.sup'_le _ _ fun i _ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

/-- The $q$-weighted $\ell^\infty$ norm $\max_i (|x_i| / q_i)$ on a nonempty finite type. -/
noncomputable def qLinfNorm [Fintype m] [Nonempty m] (q x : m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i| / q i)

theorem qLinfNorm_def [Fintype m] [Nonempty m] (q x : m → ℝ) :
    qLinfNorm q x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i| / q i) := by
  unfold qLinfNorm; rfl

/-- Every coordinate ratio $|x_i| / q_i$ is bounded above by `qLinfNorm q x`. -/
theorem abs_div_le_qLinfNorm [Fintype m] [Nonempty m] (q x : m → ℝ) (i : m) :
    |x i| / q i ≤ qLinfNorm q x := by
  rw [qLinfNorm_def]; exact Finset.le_sup' (fun j ↦ |x j| / q j) (Finset.mem_univ i)

@[simp, grind =]
theorem qLinfNorm_zero [Fintype m] [Nonempty m] (q : m → ℝ) : qLinfNorm q 0 = 0 := by
  simp [qLinfNorm_def]

@[simp]
theorem qLinfNorm_neg [Fintype m] [Nonempty m] (q x : m → ℝ) :
    qLinfNorm q (-x) = qLinfNorm q x := by simp [qLinfNorm_def]

theorem qLinfNorm_sub_comm [Fintype m] [Nonempty m] (q u v : m → ℝ) :
    qLinfNorm q (u - v) = qLinfNorm q (v - u) := by
  simp only [qLinfNorm_def, Pi.sub_apply, abs_sub_comm]

/-- For strictly positive weights $q > 0$, a nonzero vector has strictly positive `qLinfNorm`. -/
theorem qLinfNorm_pos_of_ne_zero [Fintype m] [Nonempty m] {q x : m → ℝ} (hq : ∀ i, 0 < q i)
    (hx : x ≠ 0) : 0 < qLinfNorm q x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (div_pos (abs_pos.mpr hi) (hq i)) (abs_div_le_qLinfNorm q x i)

/-- For strictly positive weights $q > 0$, $\max_i (|x_i| / q_i) \le \|x\|_\infty / \min_i q_i$. -/
theorem qLinfNorm_le_linfNorm_div_inf [Fintype m] [Nonempty m] {q : m → ℝ} (hq : ∀ i, 0 < q i)
    (x : m → ℝ) :
    qLinfNorm q x ≤ linfNorm x / Finset.univ.inf' Finset.univ_nonempty q := by
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty q :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hq i
  rw [qLinfNorm_def]
  refine Finset.sup'_le _ _ fun i _ ↦
    (div_le_div_of_nonneg_left (abs_nonneg _) hmin_pos
      (Finset.inf'_le _ (Finset.mem_univ i))).trans
      (div_le_div_of_nonneg_right (abs_le_linfNorm x i) hmin_pos.le)

/-- Balancedness $\mathfrak{B}(x)$ of a vector $x \in \mathbb{R}^m$, equal to
$\|x\|_1 / (m \|x\|_\infty)$ for $x \ne 0$ and $1$ for $x = 0$. -/
noncomputable def vecBalancedness [Fintype m] [Nonempty m] (x : m → ℝ) : ℝ := by
  classical exact if x = 0 then 1 else l1Norm x / ((Fintype.card m : ℝ) * linfNorm x)

theorem vecBalancedness_def [Fintype m] [Nonempty m] (x : m → ℝ) :
    vecBalancedness x = by
      classical exact if x = 0 then 1 else l1Norm x / ((Fintype.card m : ℝ) * linfNorm x) := by
  unfold vecBalancedness; rfl

@[simp, grind =]
theorem vecBalancedness_zero [Fintype m] [Nonempty m] : vecBalancedness (0 : m → ℝ) = 1 := by
  simp [vecBalancedness_def]

theorem vecBalancedness_of_ne_zero [Fintype m] [Nonempty m] {x : m → ℝ} (hx : x ≠ 0) :
    vecBalancedness x = l1Norm x / ((Fintype.card m : ℝ) * linfNorm x) := by
  simp [vecBalancedness_def, hx]

@[simp]
theorem vecBalancedness_neg [Fintype m] [Nonempty m] (x : m → ℝ) :
    vecBalancedness (-x) = vecBalancedness x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [vecBalancedness_of_ne_zero (neg_ne_zero.mpr hx), vecBalancedness_of_ne_zero hx,
      l1Norm_neg, linfNorm_neg]

theorem vecBalancedness_sub_comm [Fintype m] [Nonempty m] (u v : m → ℝ) :
    vecBalancedness (u - v) = vecBalancedness (v - u) := by rw [← neg_sub, vecBalancedness_neg]

/-- For a probability distribution $u$, $\mathfrak{B}(u) = 1 / (m \|u\|_\infty)$. -/
theorem vecBalancedness_of_isProbDist [Fintype m] [Nonempty m] {u : m → ℝ} (hu : IsProbDist u) :
    vecBalancedness u = 1 / ((Fintype.card m : ℝ) * linfNorm u) := by
  rw [vecBalancedness_of_ne_zero (ne_zero_of_isProbDist hu), l1Norm_of_isProbDist hu]

/-- Sharp lower bound $1 / m \le \mathfrak{B}(x)$ for every $x \in \mathbb{R}^m$. -/
theorem one_div_card_le_vecBalancedness [Fintype m] [Nonempty m] (x : m → ℝ) :
    1 / (Fintype.card m : ℝ) ≤ vecBalancedness x := by
  have hcard_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hx : x = 0
  · rw [hx, vecBalancedness_zero]
    exact div_le_one_of_le₀ (Nat.one_le_cast.mpr Fintype.card_pos) hcard_pos.le
  · rw [vecBalancedness_of_ne_zero hx]
    have hlinf : 0 < linfNorm x := linfNorm_pos_of_ne_zero hx
    calc
      1 / (Fintype.card m : ℝ) = linfNorm x / ((Fintype.card m : ℝ) * linfNorm x) := by field_simp
      _ ≤ l1Norm x / ((Fintype.card m : ℝ) * linfNorm x) :=
        div_le_div_of_nonneg_right (linfNorm_le_l1Norm x) (mul_pos hcard_pos hlinf).le

/-- Sharp upper bound $\mathfrak{B}(x) \le 1$ for every $x \in \mathbb{R}^m$. -/
theorem vecBalancedness_le_one [Fintype m] [Nonempty m] (x : m → ℝ) : vecBalancedness x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [vecBalancedness_of_ne_zero hx]
    exact div_le_one_of_le₀ (l1Norm_le_card_mul_linfNorm x)
      (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (linfNorm_pos_of_ne_zero hx)).le

/-- Balancedness $\mathfrak{B}(x)$ is strictly positive for every $x \in \mathbb{R}^m$. -/
theorem vecBalancedness_pos [Fintype m] [Nonempty m] (x : m → ℝ) : 0 < vecBalancedness x :=
  lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (one_div_card_le_vecBalancedness x)

/-- Weighted balancedness $\mathfrak{B}_q(x)$ of a vector $x \in \mathbb{R}^m$, equal to
$\|x\|_1 / \max_i (|x_i| / q_i)$ for $x \ne 0$ and $1$ for $x = 0$. -/
noncomputable def qBalancedness [Fintype m] [Nonempty m] (q x : m → ℝ) : ℝ := by
  classical exact if x = 0 then 1 else l1Norm x / qLinfNorm q x

theorem qBalancedness_def [Fintype m] [Nonempty m] (q x : m → ℝ) :
    qBalancedness q x = by classical exact if x = 0 then 1 else l1Norm x / qLinfNorm q x := by
  unfold qBalancedness; rfl

@[simp, grind =]
theorem qBalancedness_zero [Fintype m] [Nonempty m] (q : m → ℝ) : qBalancedness q 0 = 1 := by
  simp [qBalancedness_def]

theorem qBalancedness_of_ne_zero [Fintype m] [Nonempty m] (q : m → ℝ) {x : m → ℝ} (hx : x ≠ 0) :
    qBalancedness q x = l1Norm x / qLinfNorm q x := by simp [qBalancedness_def, hx]

@[simp]
theorem qBalancedness_neg [Fintype m] [Nonempty m] (q x : m → ℝ) :
    qBalancedness q (-x) = qBalancedness q x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [qBalancedness_of_ne_zero q (neg_ne_zero.mpr hx), qBalancedness_of_ne_zero q hx,
      l1Norm_neg, qLinfNorm_neg]

theorem qBalancedness_sub_comm [Fintype m] [Nonempty m] (q u v : m → ℝ) :
    qBalancedness q (u - v) = qBalancedness q (v - u) := by rw [← neg_sub, qBalancedness_neg]

/-- For a probability distribution $u$, $\mathfrak{B}_q(u) = 1 / \max_i (|u_i| / q_i)$. -/
theorem qBalancedness_of_isProbDist [Fintype m] [Nonempty m] (q : m → ℝ) {u : m → ℝ}
    (hu : IsProbDist u) : qBalancedness q u = 1 / qLinfNorm q u := by
  rw [qBalancedness_of_ne_zero q (ne_zero_of_isProbDist hu), l1Norm_of_isProbDist hu]

/-- For any probability distribution $q$, $m \min_i q_i \le 1$. -/
theorem card_mul_inf_le_one [Fintype m] [Nonempty m] {q : m → ℝ} (hq : IsProbDist q) :
    (Fintype.card m : ℝ) * Finset.univ.inf' Finset.univ_nonempty q ≤ 1 := by
  have hle : ∑ _i : m, Finset.univ.inf' Finset.univ_nonempty q ≤ ∑ i : m, q i :=
    Finset.sum_le_sum fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ i)
  simpa [hq.sum_eq_one] using hle

/-- Sharp lower bound $\min_i q_i \le \mathfrak{B}_q(x)$ for a strictly positive probability
distribution $q$. -/
theorem inf_le_qBalancedness [Fintype m] [Nonempty m] {q : m → ℝ} (hq : IsPosProbDist q)
    (x : m → ℝ) : Finset.univ.inf' Finset.univ_nonempty q ≤ qBalancedness q x := by
  let qmin := Finset.univ.inf' Finset.univ_nonempty q
  have hqmin_pos : 0 < qmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hq.pos i
  by_cases hx : x = 0
  · rw [hx, qBalancedness_zero]; obtain ⟨i₀⟩ := ‹Nonempty m›
    exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (hq.isProbDist.le_one i₀)
  · rw [qBalancedness_of_ne_zero q hx, le_div_iff₀ (qLinfNorm_pos_of_ne_zero hq.pos hx)]
    have hsup : qLinfNorm q x ≤ l1Norm x / qmin := by
      rw [qLinfNorm_def]
      refine Finset.sup'_le _ _ fun i _ ↦
        (div_le_div_of_nonneg_left (abs_nonneg _) hqmin_pos
          (Finset.inf'_le _ (Finset.mem_univ i))).trans
          (div_le_div_of_nonneg_right
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)) hqmin_pos.le)
    exact (mul_le_mul_of_nonneg_left hsup hqmin_pos.le).trans_eq (mul_div_cancel₀ _ hqmin_pos.ne')

/-- Sharp upper bound $\mathfrak{B}_q(x) \le 1$ for a strictly positive probability distribution
$q$. -/
theorem qBalancedness_le_one [Fintype m] [Nonempty m] {q : m → ℝ} (hq : IsPosProbDist q)
    (x : m → ℝ) : qBalancedness q x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [qBalancedness_of_ne_zero q hx]
    refine div_le_one_of_le₀ ?_ (qLinfNorm_pos_of_ne_zero hq.pos hx).le
    rw [l1Norm_def]
    calc
      ∑ i, |x i| = ∑ i, q i * (|x i| / q i) :=
        Finset.sum_congr rfl fun i _ ↦ (mul_div_cancel₀ _ (hq.ne_zero i)).symm
      _ ≤ ∑ i, q i * qLinfNorm q x :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (abs_div_le_qLinfNorm q x i)
          (hq.nonneg i)
      _ = qLinfNorm q x := by rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]

/-- Weighted balancedness $\mathfrak{B}_q(x)$ is strictly positive for a strictly positive
probability distribution $q$. -/
theorem qBalancedness_pos [Fintype m] [Nonempty m] {q : m → ℝ} (hq : IsPosProbDist q)
    (x : m → ℝ) : 0 < qBalancedness q x :=
  lt_of_lt_of_le ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hq.pos i) (inf_le_qBalancedness hq x)

/-- For the uniform distribution $q = (1/m, \dots, 1/m)$, $q$-balancedness coincides with
unweighted balancedness: $\mathfrak{B}_q(x) = \mathfrak{B}(x)$. -/
theorem qBalancedness_uniform_eq_vecBalancedness [Fintype m] [Nonempty m] (x : m → ℝ) :
    qBalancedness (fun _ : m ↦ 1 / (Fintype.card m : ℝ)) x = vecBalancedness x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [qBalancedness_of_ne_zero _ hx, vecBalancedness_of_ne_zero hx]
    congr 1
    have hcard_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_ne : (Fintype.card m : ℝ) ≠ 0 := hcard_pos.ne'
    apply le_antisymm
    · rw [qLinfNorm_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [show |x i| / (1 / (Fintype.card m : ℝ)) = (Fintype.card m : ℝ) * |x i| by field_simp]
      exact mul_le_mul_of_nonneg_left (abs_le_linfNorm x i) hcard_pos.le
    · rw [← le_div_iff₀' hcard_pos, linfNorm_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [le_div_iff₀' hcard_pos]
      have hle := abs_div_le_qLinfNorm (fun _ : m ↦ 1 / (Fintype.card m : ℝ)) x i
      rwa [show |x i| / (1 / (Fintype.card m : ℝ)) = (Fintype.card m : ℝ) * |x i| by
        field_simp] at hle

/-- Comparison between unweighted and $q$-weighted balancedness: for any strictly positive
probability distribution $q$ and any $x \in \mathbb{R}^m$,
$m (\min_i q_i) \mathfrak{B}(x) \le \mathfrak{B}_q(x)$. -/
theorem card_mul_inf_mul_vecBalancedness_le_qBalancedness [Fintype m] [Nonempty m] {q : m → ℝ}
    (hq : IsPosProbDist q) (x : m → ℝ) :
    (Fintype.card m : ℝ) * (Finset.univ.inf' Finset.univ_nonempty q) * vecBalancedness x ≤
      qBalancedness q x := by
  let qmin := Finset.univ.inf' Finset.univ_nonempty q
  have hqmin_pos : 0 < qmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hq.pos i
  have hcard_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hx : x = 0
  · rw [hx, vecBalancedness_zero, qBalancedness_zero, mul_one]
    exact card_mul_inf_le_one hq.isProbDist
  · rw [vecBalancedness_of_ne_zero hx, qBalancedness_of_ne_zero q hx]
    have hcard_ne : (Fintype.card m : ℝ) ≠ 0 := hcard_pos.ne'
    have hqmin_ne : qmin ≠ 0 := hqmin_pos.ne'
    have hlinf_ne : linfNorm x ≠ 0 := (linfNorm_pos_of_ne_zero hx).ne'
    rw [show (Fintype.card m : ℝ) * qmin * (l1Norm x / ((Fintype.card m : ℝ) * linfNorm x)) =
      l1Norm x / (linfNorm x / qmin) by field_simp]
    exact div_le_div_of_nonneg_left (l1Norm_nonneg x) (qLinfNorm_pos_of_ne_zero hq.pos hx)
      (qLinfNorm_le_linfNorm_div_inf hq.pos x)

end Balancedness

/-! ### 2. Extended relative perturbation parameter $\alpha(u, v)$ -/

section PinskerAlpha

variable {m : Type*}

/-- Extended relative perturbation parameter
$\alpha(u, v) = \frac{2}{3} \max_i \frac{|u_i - v_i|}{u_i} \in [0, \infty]$, obeying $0 / 0 = 0$
and $c / 0 = \infty$ for $c > 0$. -/
noncomputable def pinskerAlpha [Fintype m] (u v : m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / 3) *
    Finset.univ.sup (fun i ↦ ENNReal.ofReal |u i - v i| / ENNReal.ofReal (u i))

theorem pinskerAlpha_def [Fintype m] (u v : m → ℝ) :
    pinskerAlpha u v = ENNReal.ofReal (2 / 3) *
      Finset.univ.sup (fun i ↦ ENNReal.ofReal |u i - v i| / ENNReal.ofReal (u i)) := by
  unfold pinskerAlpha; rfl

@[simp, grind =]
theorem pinskerAlpha_self [Fintype m] (u : m → ℝ) : pinskerAlpha u u = 0 := by
  simp [pinskerAlpha_def]

/-- If $u_i = 0$ and $v_i \ne 0$ for some coordinate $i$, then $\alpha(u, v) = \infty$. -/
theorem pinskerAlpha_eq_top_of_zero_lt [Fintype m] {u v : m → ℝ}
    (h : ∃ i, u i = 0 ∧ v i ≠ 0) : pinskerAlpha u v = ⊤ := by
  obtain ⟨i, hui, hvi⟩ := h
  rw [pinskerAlpha_def]
  have hnum_ne : ENNReal.ofReal |0 - v i| ≠ 0 := by
    rw [zero_sub, abs_neg, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr hvi
  have hterm_top : ENNReal.ofReal |u i - v i| / ENNReal.ofReal (u i) = ⊤ := by
    rw [hui, ENNReal.ofReal_zero, div_eq_mul_inv, ENNReal.inv_zero, ENNReal.mul_top hnum_ne]
  have hsup_top :
      Finset.univ.sup (fun j ↦ ENNReal.ofReal |u j - v j| / ENNReal.ofReal (u j)) = ⊤ :=
    top_unique (hterm_top ▸ Finset.le_sup (f := fun j ↦
      ENNReal.ofReal |u j - v j| / ENNReal.ofReal (u j)) (Finset.mem_univ i))
  have hc_ne : ENNReal.ofReal (2 / 3 : ℝ) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [hsup_top, ENNReal.mul_top hc_ne]

/-- Whenever $\alpha(u, v) < \infty$, $u_i = 0$ implies $v_i = 0$. -/
theorem eq_zero_of_pinskerAlpha_ne_top [Fintype m] {u v : m → ℝ} (h : pinskerAlpha u v ≠ ⊤)
    {i : m} (hi : u i = 0) : v i = 0 := by
  by_contra hvi; exact h (pinskerAlpha_eq_top_of_zero_lt ⟨i, hi, hvi⟩)

/-- Whenever $\alpha(u, v) < \infty$ and $u_i > 0$,
$\frac{2}{3} \frac{|u_i - v_i|}{u_i} \le \alpha(u, v)$. -/
theorem two_thirds_mul_abs_sub_div_le_toReal_pinskerAlpha [Fintype m] {u v : m → ℝ}
    (h : pinskerAlpha u v ≠ ⊤) {i : m} (hi : 0 < u i) :
    (2 / 3 : ℝ) * (|u i - v i| / u i) ≤ (pinskerAlpha u v).toReal := by
  have hle : ENNReal.ofReal ((2 / 3 : ℝ) * (|u i - v i| / u i)) ≤ pinskerAlpha u v := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hi, pinskerAlpha_def]
    exact mul_le_mul_right (Finset.le_sup (f := fun j ↦
      ENNReal.ofReal |u j - v j| / ENNReal.ofReal (u j)) (Finset.mem_univ i)) _
  exact (ENNReal.ofReal_le_iff_le_toReal h).mp hle

theorem pinskerAlpha_ne_top_of_lt_one [Fintype m] {u v : m → ℝ} (hα : pinskerAlpha u v < 1) :
    pinskerAlpha u v ≠ ⊤ := ne_top_of_lt hα

theorem toReal_pinskerAlpha_lt_one [Fintype m] {u v : m → ℝ} (hα : pinskerAlpha u v < 1) :
    (pinskerAlpha u v).toReal < 1 := by
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp] at hα
  exact ENNReal.toReal_lt_of_lt_ofReal hα

end PinskerAlpha

/-! ### 3. Third-order logarithmic Taylor upper bound -/

section LogTaylor

private theorem hasDerivAt_cubic_sub_log {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s ↦ s - s ^ 2 / 2 + s ^ 3 / 3 - Real.log (1 + s)) (t ^ 3 / (1 + t)) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have hd_id : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
  have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    convert (hd_id.pow 2).div_const (2 : ℝ) using 1; ring
  have hd_cube : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
    convert (hd_id.pow 3).div_const (3 : ℝ) using 1; ring
  have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
    (hd_id.const_add (1 : ℝ)).log h1t
  convert ((hd_id.sub hd_sq).add hd_cube).sub hd_log using 1
  field_simp; ring

/-- Third-order logarithmic inequality: for all $x > -1$,
$\log(1 + x) \le x - x^2 / 2 + x^3 / 3$. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  suffices h0 : 0 ≤ f x by dsimp [f] at h0; linarith
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  by_cases hx0 : 0 ≤ x
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0) hx0
    · exact (hasDerivAt_cubic_sub_log (by linarith [Set.mem_Ici.mp ht])).continuousAt
        |>.continuousWithinAt
    · exact (hasDerivAt_cubic_sub_log
        (by linarith [Set.mem_Ici.mp (interior_subset ht)])).differentiableAt
        |>.differentiableWithinAt
    · have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      rw [(hasDerivAt_cubic_sub_log (by linarith)).deriv]
      exact div_nonneg (pow_nonneg ht0 3) (by linarith)
  · push Not at hx0
    refine antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) ⟨hx, hx0.le⟩ ⟨by norm_num, le_rfl⟩ hx0.le
    · exact (hasDerivAt_cubic_sub_log ht.1).continuousAt.continuousWithinAt
    · exact (hasDerivAt_cubic_sub_log (interior_subset ht).1).differentiableAt
        |>.differentiableWithinAt
    · have ht_mem : t ∈ Set.Ioc (-1 : ℝ) 0 := interior_subset ht
      rw [(hasDerivAt_cubic_sub_log ht_mem.1).deriv]
      have ht3 : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t, ht_mem.2]
      exact div_nonpos_of_nonpos_of_nonneg ht3 (by linarith [ht_mem.1])

end LogTaylor

/-! ### 4. Classical $\ell^1$ Pinsker's inequality -/

section ClassicalPinsker

variable {m : Type*}

private theorem discreteKLDiv_nonneg_of_isVecAbsCont [Fintype m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) (habs : IsVecAbsCont u v) :
    0 ≤ discreteKLDiv u v :=
  discreteKLDiv_nonneg hu.nonneg hv.nonneg hu.sum_eq_one hv.sum_eq_one
    fun i hvi ↦ by_contra fun hui ↦ isVecAbsCont_iff.mp habs i hui hvi

private theorem measureReal_toMeasure_finset [Fintype m] [MeasurableSpace m]
    [MeasurableSingletonClass m] {u : m → ℝ} (hu : IsProbDist u) (S : Finset m) :
    (hu.toPMF.toMeasure).real (S : Set m) = ∑ i ∈ S, u i := by
  rw [Measure.real, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum fun i _ ↦ by simp [IsProbDist.toPMF_apply]]
  exact Finset.sum_congr rfl fun i _ ↦ hu.toReal_toPMF_apply i

private theorem l1Norm_sub_eq_two_mul_sum_pos_part [Fintype m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) :
    l1Norm (u - v) =
      2 * ∑ i ∈ Finset.univ.filter (fun i ↦ v i ≤ u i), (u i - v i) := by
  classical
  let S := Finset.univ.filter (fun i ↦ v i ≤ u i)
  let Sc := Finset.univ.filter (fun i ↦ ¬v i ≤ u i)
  have hsum_zero : ∑ i : m, (u i - v i) = 0 := by
    rw [Finset.sum_sub_distrib, hu.sum_eq_one, hv.sum_eq_one, sub_self]
  have hsplit_diff : (∑ i ∈ S, (u i - v i)) + (∑ i ∈ Sc, (u i - v i)) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum_zero]
  have hSc_neg : ∑ i ∈ Sc, |u i - v i| = ∑ i ∈ S, (u i - v i) := by
    have h1 : ∑ i ∈ Sc, |u i - v i| = -(∑ i ∈ Sc, (u i - v i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦
        abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hi).2))
    linarith
  have hS_pos : ∑ i ∈ S, |u i - v i| = ∑ i ∈ S, (u i - v i) :=
    Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
  rw [l1Norm_def]
  simp only [Pi.sub_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ v i ≤ u i)
    (fun i ↦ |u i - v i|), hS_pos, hSc_neg]
  ring

private theorem ofReal_l1Norm_sub_sq_le_two_mul_discreteKLDivENNReal_aux [Fintype m]
    [MeasurableSpace m] [MeasurableSingletonClass m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) :
    ENNReal.ofReal ((l1Norm (u - v)) ^ 2) ≤ 2 * discreteKLDivENNReal u v := by
  classical
  let S : Finset m := Finset.univ.filter (fun i ↦ v i ≤ u i)
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := hu.toPMF.toMeasure) (ν := hv.toPMF.toMeasure) S.measurableSet
  rw [← discreteKLDivENNReal_eq_klDiv_toMeasure hu hv,
    measureReal_toMeasure_finset hu S, measureReal_toMeasure_finset hv S,
    ← Finset.sum_sub_distrib] at hpinsker
  have hl1 : (l1Norm (u - v)) ^ 2 = 2 * (2 * (∑ i ∈ S, (u i - v i)) ^ 2) := by
    rw [l1Norm_sub_eq_two_mul_sum_pos_part hu hv]; ring
  rw [hl1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hpinsker 2

/-- Classical $\ell^1$ Pinsker's inequality in `ℝ≥0∞`: for all discrete probability distributions
$u, v$, $\|u - v\|_1^2 \le 2\,\mathrm{D_{KL}}(u \| v)$. -/
theorem ofReal_l1Norm_sub_sq_le_two_mul_discreteKLDivENNReal [Fintype m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) :
    ENNReal.ofReal ((l1Norm (u - v)) ^ 2) ≤ 2 * discreteKLDivENNReal u v :=
  @ofReal_l1Norm_sub_sq_le_two_mul_discreteKLDivENNReal_aux m _ ⊤
    (@MeasurableSingletonClass.mk m ⊤ fun _ ↦ trivial) u v hu hv

/-- Classical $\ell^1$ Pinsker's inequality in `ℝ` under discrete absolute continuity $u \ll v$:
$\|u - v\|_1^2 \le 2\,\mathrm{D_{KL}}(u \| v)$. -/
theorem l1Norm_sub_sq_le_two_mul_discreteKLDiv [Fintype m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) (habs : IsVecAbsCont u v) :
    (l1Norm (u - v)) ^ 2 ≤ 2 * discreteKLDiv u v := by
  have hkl_nn := discreteKLDiv_nonneg_of_isVecAbsCont hu hv habs
  have henn := ofReal_l1Norm_sub_sq_le_two_mul_discreteKLDivENNReal hu hv
  rw [discreteKLDivENNReal_of_isVecAbsCont habs, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity)] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hkl_nn)).mp henn

end ClassicalPinsker

/-! ### 5. Unweighted and $q$-weighted $\ell^2$ Pinsker inequalities -/

section WeightedL2Pinsker

variable {m : Type*}

/-- Squared Euclidean norm of `WithLp.toLp 2 x` as the sum of squared coordinate moduli. -/
theorem norm_toLp_two_sq [Fintype m] (x : m → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, |x i| ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

/-- Bridge between `weightedNormSq (vecInv q) (u - v)` and $\sum_i |u_i - v_i|^2 / q_i$. -/
theorem weightedNormSq_vecInv_eq_sum_abs_sq_div [Fintype m] (q u v : m → ℝ) :
    weightedNormSq (vecInv q) (u - v) = ∑ i, |u i - v i| ^ 2 / q i := by
  rw [weightedNormSq_def, weightedInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [vecInv_apply, Pi.sub_apply, sq_abs]; ring

private theorem norm_toLp_two_sq_le_linfNorm_mul_l1Norm [Fintype m] [Nonempty m] (x : m → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 ≤ linfNorm x * l1Norm x := by
  rw [norm_toLp_two_sq, l1Norm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_right (abs_le_linfNorm x i) (abs_nonneg (x i))

private theorem sum_sq_div_le_qLinfNorm_mul_l1Norm [Fintype m] [Nonempty m] (q x : m → ℝ) :
    ∑ i, |x i| ^ 2 / q i ≤ qLinfNorm q x * l1Norm x := by
  rw [l1Norm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show |x i| ^ 2 / q i = (|x i| / q i) * |x i| by ring]
  exact mul_le_mul_of_nonneg_right (abs_div_le_qLinfNorm q x i) (abs_nonneg (x i))

private theorem ofReal_le_two_mul_klENNReal_div_of_absCont [Fintype m] {u v : m → ℝ}
    {lhs denom : ℝ} (hdenom : 0 < denom)
    (hreal : IsVecAbsCont u v → lhs ≤ 2 * discreteKLDiv u v / denom) :
    ENNReal.ofReal lhs ≤ 2 * discreteKLDivENNReal u v / ENNReal.ofReal denom := by
  by_cases habs : IsVecAbsCont u v
  · rw [discreteKLDivENNReal_of_isVecAbsCont habs, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hdenom]
    exact ENNReal.ofReal_le_ofReal (hreal habs)
  · rw [discreteKLDivENNReal_of_not_isVecAbsCont habs, ENNReal.mul_top (by norm_num),
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top

/-- Unweighted $\ell^2$ Pinsker inequality via Hölder's inequality (`ℝ` form): for probability
distributions $u \ll v$, $\|u - v\|_2^2 \le 2\,\mathrm{D_{KL}}(u \| v) / (m\,\mathfrak{B}(u - v))$.
-/
theorem norm_sub_sq_le_l2_pinsker_hoelder [Fintype m] [Nonempty m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) (habs : IsVecAbsCont u v) :
    ‖WithLp.toLp 2 (u - v)‖ ^ 2 ≤
      2 * discreteKLDiv u v / ((Fintype.card m : ℝ) * vecBalancedness (u - v)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hdenom_pos : 0 < (Fintype.card m : ℝ) * vecBalancedness (u - v) :=
    mul_pos hcard_pos (vecBalancedness_pos (u - v))
  by_cases hd : u - v = 0
  · rw [show ‖WithLp.toLp 2 (u - v)‖ ^ 2 = 0 by simp [hd]]
    exact div_nonneg (mul_nonneg (by positivity)
      (discreteKLDiv_nonneg_of_isVecAbsCont hu hv habs)) hdenom_pos.le
  · have hc_ne : (Fintype.card m : ℝ) ≠ 0 := hcard_pos.ne'
    have hl1_ne : l1Norm (u - v) ≠ 0 := (l1Norm_pos_of_ne_zero hd).ne'
    have hlinf_ne : linfNorm (u - v) ≠ 0 := (linfNorm_pos_of_ne_zero hd).ne'
    calc
      ‖WithLp.toLp 2 (u - v)‖ ^ 2 ≤ linfNorm (u - v) * l1Norm (u - v) :=
        norm_toLp_two_sq_le_linfNorm_mul_l1Norm (u - v)
      _ = (l1Norm (u - v)) ^ 2 / ((Fintype.card m : ℝ) * vecBalancedness (u - v)) := by
        rw [vecBalancedness_of_ne_zero hd]; field_simp
      _ ≤ 2 * discreteKLDiv u v / ((Fintype.card m : ℝ) * vecBalancedness (u - v)) :=
        div_le_div_of_nonneg_right (l1Norm_sub_sq_le_two_mul_discreteKLDiv hu hv habs)
          hdenom_pos.le

/-- Unweighted $\ell^2$ Pinsker inequality via Hölder's inequality (`ℝ≥0∞` form, unconditional on
absolute continuity). -/
theorem ofReal_norm_sub_sq_le_l2_pinsker_hoelder [Fintype m] [Nonempty m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) :
    ENNReal.ofReal (‖WithLp.toLp 2 (u - v)‖ ^ 2) ≤
      2 * discreteKLDivENNReal u v /
        ENNReal.ofReal ((Fintype.card m : ℝ) * vecBalancedness (u - v)) :=
  ofReal_le_two_mul_klENNReal_div_of_absCont
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (vecBalancedness_pos (u - v)))
    (norm_sub_sq_le_l2_pinsker_hoelder hu hv)

/-- Weighted $\ell^2$ Pinsker inequality via Hölder's inequality (`ℝ` form): for probability
distributions $u \ll v$ and strictly positive $q$,
$\sum_i |u_i - v_i|^2 / q_i \le 2\,\mathrm{D_{KL}}(u \| v) / \mathfrak{B}_q(u - v)$. -/
theorem sum_sub_sq_div_le_weighted_l2_pinsker_hoelder [Fintype m] [Nonempty m] {u v q : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) (hq : IsPosProbDist q) (habs : IsVecAbsCont u v) :
    ∑ i, |u i - v i| ^ 2 / q i ≤ 2 * discreteKLDiv u v / qBalancedness q (u - v) := by
  have hdenom_pos : 0 < qBalancedness q (u - v) := qBalancedness_pos hq (u - v)
  by_cases hd : u - v = 0
  · rw [show (∑ i, |u i - v i| ^ 2 / q i) = 0 by
      simp [show ∀ i, u i - v i = 0 from fun i ↦ congr_fun hd i]]
    exact div_nonneg (mul_nonneg (by positivity)
      (discreteKLDiv_nonneg_of_isVecAbsCont hu hv habs)) hdenom_pos.le
  · have hl1_ne : l1Norm (u - v) ≠ 0 := (l1Norm_pos_of_ne_zero hd).ne'
    have hqn_ne : qLinfNorm q (u - v) ≠ 0 := (qLinfNorm_pos_of_ne_zero hq.pos hd).ne'
    calc
      ∑ i, |u i - v i| ^ 2 / q i ≤ qLinfNorm q (u - v) * l1Norm (u - v) :=
        sum_sq_div_le_qLinfNorm_mul_l1Norm q (u - v)
      _ = (l1Norm (u - v)) ^ 2 / qBalancedness q (u - v) := by
        rw [qBalancedness_of_ne_zero q hd]; field_simp
      _ ≤ 2 * discreteKLDiv u v / qBalancedness q (u - v) :=
        div_le_div_of_nonneg_right (l1Norm_sub_sq_le_two_mul_discreteKLDiv hu hv habs)
          hdenom_pos.le

/-- Weighted $\ell^2$ Pinsker inequality via Hölder's inequality (`ℝ≥0∞` form, unconditional on
absolute continuity). -/
theorem ofReal_sum_sub_sq_div_le_weighted_l2_pinsker_hoelder [Fintype m] [Nonempty m]
    {u v q : m → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) (hq : IsPosProbDist q) :
    ENNReal.ofReal (∑ i, |u i - v i| ^ 2 / q i) ≤
      2 * discreteKLDivENNReal u v / ENNReal.ofReal (qBalancedness q (u - v)) :=
  ofReal_le_two_mul_klENNReal_div_of_absCont (qBalancedness_pos hq (u - v))
    (sum_sub_sq_div_le_weighted_l2_pinsker_hoelder hu hv hq)

private theorem pointwise_taylor_kl_lower_bound [Fintype m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) (habs : IsVecAbsCont u v)
    (hα : pinskerAlpha u v < 1) (i : m) :
    -(v i - u i) + (if u i = 0 then 0
      else (v i - u i) ^ 2 / (2 * u i) * (1 - 2 * (v i - u i) / (3 * u i))) ≤
      u i * Real.log (u i / v i) := by
  have hα_top : pinskerAlpha u v ≠ ⊤ := pinskerAlpha_ne_top_of_lt_one hα
  by_cases hui : u i = 0
  · simp [hui, eq_zero_of_pinskerAlpha_ne_top hα_top hui]
  · simp only [hui, ↓reduceIte]
    have hu_pos : 0 < u i := lt_of_le_of_ne (hu.nonneg i) (Ne.symm hui)
    have hv_pos : 0 < v i :=
      lt_of_le_of_ne (hv.nonneg i) (Ne.symm (isVecAbsCont_iff.mp habs i hui))
    let η := v i - u i
    have h1_add : 1 + η / u i = v i / u i := by dsimp [η]; field_simp; ring
    have hlog_le := log_one_add_le_cubic (x := η / u i)
      (by linarith [show 0 < 1 + η / u i by rw [h1_add]; exact div_pos hv_pos hu_pos])
    rw [h1_add] at hlog_le
    have hu_ne : u i ≠ 0 := hu_pos.ne'
    rw [show Real.log (u i / v i) = -Real.log (v i / u i) by rw [← inv_div, Real.log_inv],
      ← show u i * (-(η / u i) + (η / u i) ^ 2 / 2 - (η / u i) ^ 3 / 3) =
        -η + η ^ 2 / (2 * u i) * (1 - 2 * η / (3 * u i)) by field_simp; ring]
    linarith [mul_le_mul_of_nonneg_left hlog_le hu_pos.le]

private theorem sum_taylor_kl_lower_bound [Fintype m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) (habs : IsVecAbsCont u v)
    (hα : pinskerAlpha u v < 1) :
    ∑ i, (if u i = 0 then 0
      else (v i - u i) ^ 2 / (2 * u i) * (1 - 2 * (v i - u i) / (3 * u i))) ≤
      discreteKLDiv u v := by
  rw [discreteKLDiv_eq_sum]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    pointwise_taylor_kl_lower_bound hu hv habs hα i
  have hzero : ∑ i : m, -(v i - u i) = 0 := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, hv.sum_eq_one, hu.sum_eq_one, sub_self,
      neg_zero]
  rwa [Finset.sum_add_distrib, hzero, zero_add] at hsum

private theorem one_sub_toReal_pinskerAlpha_le_term [Fintype m] {u v : m → ℝ}
    (hα : pinskerAlpha u v < 1) {i : m} (hu_pos : 0 < u i) :
    1 - (pinskerAlpha u v).toReal ≤ 1 - 2 * (v i - u i) / (3 * u i) := by
  have hbound := two_thirds_mul_abs_sub_div_le_toReal_pinskerAlpha
    (pinskerAlpha_ne_top_of_lt_one hα) hu_pos
  have hle_abs : 2 * (v i - u i) / (3 * u i) ≤ (2 / 3 : ℝ) * (|u i - v i| / u i) := by
    calc
      2 * (v i - u i) / (3 * u i) = (2 / 3 : ℝ) * ((v i - u i) / u i) := by ring
      _ ≤ (2 / 3 : ℝ) * (|v i - u i| / u i) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self _) hu_pos.le)
          (by positivity)
      _ = (2 / 3 : ℝ) * (|u i - v i| / u i) := by rw [abs_sub_comm]
  linarith

/-- Unweighted $\ell^2$ Pinsker inequality via third-order Taylor expansion (`ℝ` form): for
probability distributions $u \ll v$ satisfying $\alpha(u, v) < 1$,
$\|u - v\|_2^2 \le 2\,\mathrm{D_{KL}}(u \| v) / (m\,\mathfrak{B}(u)\,(1 - \alpha(u, v)))$. -/
theorem norm_sub_sq_le_l2_pinsker_taylor [Fintype m] [Nonempty m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) (habs : IsVecAbsCont u v)
    (hα : pinskerAlpha u v < 1) :
    ‖WithLp.toLp 2 (u - v)‖ ^ 2 ≤
      2 * discreteKLDiv u v /
        ((Fintype.card m : ℝ) * vecBalancedness u * (1 - (pinskerAlpha u v).toReal)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have h1mα_pos : 0 < 1 - (pinskerAlpha u v).toReal := sub_pos.mpr (toReal_pinskerAlpha_lt_one hα)
  have hdenom_pos :
      0 < (Fintype.card m : ℝ) * vecBalancedness u * (1 - (pinskerAlpha u v).toReal) :=
    mul_pos (mul_pos hcard_pos (vecBalancedness_pos u)) h1mα_pos
  have hlinf_pos : 0 < linfNorm u := linfNorm_pos_of_ne_zero (ne_zero_of_isProbDist hu)
  have hα_top : pinskerAlpha u v ≠ ⊤ := pinskerAlpha_ne_top_of_lt_one hα
  have hterm_le :
      ((1 - (pinskerAlpha u v).toReal) / (2 * linfNorm u)) * ‖WithLp.toLp 2 (u - v)‖ ^ 2 ≤
        discreteKLDiv u v := by
    rw [norm_toLp_two_sq, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (sum_taylor_kl_lower_bound hu hv habs hα)
    by_cases hui : u i = 0
    · simp [hui, eq_zero_of_pinskerAlpha_ne_top hα_top hui]
    · simp only [hui, ↓reduceIte, Pi.sub_apply]
      have hu_pos : 0 < u i := lt_of_le_of_ne (hu.nonneg i) (Ne.symm hui)
      have hu_le : u i ≤ linfNorm u := by
        simpa [abs_of_nonneg (hu.nonneg i)] using abs_le_linfNorm u i
      have hfactor :
          (1 - (pinskerAlpha u v).toReal) / (2 * linfNorm u) ≤
            (1 - 2 * (v i - u i) / (3 * u i)) / (2 * u i) :=
        (div_le_div_of_nonneg_left h1mα_pos.le (by positivity) (by linarith)).trans
          (div_le_div_of_nonneg_right (one_sub_toReal_pinskerAlpha_le_term hα hu_pos)
            (by positivity))
      calc
        (1 - (pinskerAlpha u v).toReal) / (2 * linfNorm u) * |u i - v i| ^ 2
          ≤ (1 - 2 * (v i - u i) / (3 * u i)) / (2 * u i) * |u i - v i| ^ 2 :=
            mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
        _ = (v i - u i) ^ 2 / (2 * u i) * (1 - 2 * (v i - u i) / (3 * u i)) := by
            rw [sq_abs]; ring
  have hc_ne : (Fintype.card m : ℝ) ≠ 0 := hcard_pos.ne'
  have hl_ne : linfNorm u ≠ 0 := hlinf_pos.ne'
  rw [show (1 - (pinskerAlpha u v).toReal) / (2 * linfNorm u) =
      ((Fintype.card m : ℝ) * vecBalancedness u * (1 - (pinskerAlpha u v).toReal)) / 2 by
    rw [vecBalancedness_of_isProbDist hu]; field_simp] at hterm_le
  rw [le_div_iff₀ hdenom_pos]; linarith

/-- Unweighted $\ell^2$ Pinsker inequality via third-order Taylor expansion (`ℝ≥0∞` form,
unconditional on absolute continuity). -/
theorem ofReal_norm_sub_sq_le_l2_pinsker_taylor [Fintype m] [Nonempty m] {u v : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) (hα : pinskerAlpha u v < 1) :
    ENNReal.ofReal (‖WithLp.toLp 2 (u - v)‖ ^ 2) ≤
      2 * discreteKLDivENNReal u v /
        ENNReal.ofReal
          ((Fintype.card m : ℝ) * vecBalancedness u * (1 - (pinskerAlpha u v).toReal)) :=
  ofReal_le_two_mul_klENNReal_div_of_absCont
    (mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (vecBalancedness_pos u))
      (sub_pos.mpr (toReal_pinskerAlpha_lt_one hα)))
    fun habs ↦ norm_sub_sq_le_l2_pinsker_taylor hu hv habs hα

/-- Weighted $\ell^2$ Pinsker inequality via third-order Taylor expansion (`ℝ` form): for
probability distributions $u \ll v$, strictly positive $q$, and $\alpha(u, v) < 1$,
$\sum_i |u_i - v_i|^2 / q_i \le
2\,\mathrm{D_{KL}}(u \| v) / (\mathfrak{B}_q(u)\,(1 - \alpha(u, v)))$. -/
theorem sum_sub_sq_div_le_weighted_l2_pinsker_taylor [Fintype m] [Nonempty m] {u v q : m → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) (hq : IsPosProbDist q) (habs : IsVecAbsCont u v)
    (hα : pinskerAlpha u v < 1) :
    ∑ i, |u i - v i| ^ 2 / q i ≤
      2 * discreteKLDiv u v / (qBalancedness q u * (1 - (pinskerAlpha u v).toReal)) := by
  have h1mα_pos : 0 < 1 - (pinskerAlpha u v).toReal := sub_pos.mpr (toReal_pinskerAlpha_lt_one hα)
  have hdenom_pos : 0 < qBalancedness q u * (1 - (pinskerAlpha u v).toReal) :=
    mul_pos (qBalancedness_pos hq u) h1mα_pos
  have hqn_ne : qLinfNorm q u ≠ 0 :=
    (qLinfNorm_pos_of_ne_zero hq.pos (ne_zero_of_isProbDist hu)).ne'
  have hα_top : pinskerAlpha u v ≠ ⊤ := pinskerAlpha_ne_top_of_lt_one hα
  have hterm_le :
      ((1 - (pinskerAlpha u v).toReal) / (2 * qLinfNorm q u)) *
          (∑ i, |u i - v i| ^ 2 / q i) ≤
        discreteKLDiv u v := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (sum_taylor_kl_lower_bound hu hv habs hα)
    by_cases hui : u i = 0
    · simp [hui, eq_zero_of_pinskerAlpha_ne_top hα_top hui]
    · simp only [hui, ↓reduceIte]
      have hu_pos : 0 < u i := lt_of_le_of_ne (hu.nonneg i) (Ne.symm hui)
      have hqi_pos : 0 < q i := hq.pos i
      have huq_le : u i / q i ≤ qLinfNorm q u := by
        simpa [abs_of_nonneg (hu.nonneg i)] using abs_div_le_qLinfNorm q u i
      have h2uq_pos : 0 < 2 * (u i / q i) := mul_pos (by positivity) (div_pos hu_pos hqi_pos)
      have hfactor :
          (1 - (pinskerAlpha u v).toReal) / (2 * qLinfNorm q u) ≤
            (1 - 2 * (v i - u i) / (3 * u i)) / (2 * (u i / q i)) :=
        (div_le_div_of_nonneg_left h1mα_pos.le h2uq_pos (by linarith)).trans
          (div_le_div_of_nonneg_right (one_sub_toReal_pinskerAlpha_le_term hα hu_pos)
            h2uq_pos.le)
      have hqi_ne : q i ≠ 0 := hqi_pos.ne'
      have hui_ne : u i ≠ 0 := hu_pos.ne'
      calc
        (1 - (pinskerAlpha u v).toReal) / (2 * qLinfNorm q u) * (|u i - v i| ^ 2 / q i)
          ≤ (1 - 2 * (v i - u i) / (3 * u i)) / (2 * (u i / q i)) * (|u i - v i| ^ 2 / q i) :=
            mul_le_mul_of_nonneg_right hfactor (div_nonneg (sq_nonneg _) hqi_pos.le)
        _ = (v i - u i) ^ 2 / (2 * u i) * (1 - 2 * (v i - u i) / (3 * u i)) := by
            rw [sq_abs]; field_simp; ring
  rw [show (1 - (pinskerAlpha u v).toReal) / (2 * qLinfNorm q u) =
      (qBalancedness q u * (1 - (pinskerAlpha u v).toReal)) / 2 by
    rw [qBalancedness_of_isProbDist q hu]; field_simp] at hterm_le
  rw [le_div_iff₀ hdenom_pos]; linarith

/-- Weighted $\ell^2$ Pinsker inequality via third-order Taylor expansion (`ℝ≥0∞` form,
unconditional on absolute continuity). -/
theorem ofReal_sum_sub_sq_div_le_weighted_l2_pinsker_taylor [Fintype m] [Nonempty m]
    {u v q : m → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) (hq : IsPosProbDist q)
    (hα : pinskerAlpha u v < 1) :
    ENNReal.ofReal (∑ i, |u i - v i| ^ 2 / q i) ≤
      2 * discreteKLDivENNReal u v /
        ENNReal.ofReal (qBalancedness q u * (1 - (pinskerAlpha u v).toReal)) :=
  ofReal_le_two_mul_klENNReal_div_of_absCont
    (mul_pos (qBalancedness_pos hq u) (sub_pos.mpr (toReal_pinskerAlpha_lt_one hα)))
    fun habs ↦ sum_sub_sq_div_le_weighted_l2_pinsker_taylor hu hv hq habs hα

end WeightedL2Pinsker

end Papers.arxiv_2308_07663
