module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Stewart, "On sequences of integers
   with small prime factors", arXiv:2308.02444, https://arxiv.org/abs/2308.02444. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.Rankin
public import Papers.arxiv_2308_02444.Defs

import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import PaperLib.NumberTheory.SmoothNumbers.Ennola
import TauCeti.NumberTheory.PrimeCounting

/-!
# Infinitely Many Small Consecutive Gaps via Ennola's Smooth-Number Estimate

This module formalizes Lemma 4 (Section 2), the upper-bound half of Theorem 1 (Section 1, Eq. (7)
and Section 3), and Tijdeman's constant-threshold optimality remark (Section 1) of C. L. Stewart,
*On sequences of integers with small prime factors* (`main.tex`),
proved unconditionally under standard Lean axioms:

* `Nat.exists_abs_card_smoothUpToReal_sub_log_pow_div_prod_le` and
  `Nat.isBigO_card_smoothUpToReal_sub_log_pow_div_prod`: Ennola's asymptotic formula for the
  smooth-number counting function $\Psi(x, y) = |\mathcal{S}(x, y)|$ in the range
  $2 \le y \le (\log x)^{1 / 2}$,
  $$\Psi(x, y) = \frac{(\log x)^r}{\prod_{i = 1}^r (i \log p_i)}
    \bigl(1 + O\bigl(y^2 (\log x)^{-1} (\log y)^{-1}\bigr)\bigr),
    \qquad r = \pi(\lfloor y \rfloor_+);$$
* `Nat.exists_uniform_infinite_smoothSeq_gap_upper_bound`,
  `Nat.exists_infinite_smoothSeq_gap_upper_bound`, and
  `Nat.exists_infinite_isSmoothSeq_gap_upper_bound`: there exists an absolute constant $c_1 > 0$
  such that for every nondecreasing function $y : (0, \infty) \to [3, \infty)$, infinitely many
  indices $i \ge 1$ of the $y$-smooth sequence $(n_i)_{i = 1}^\infty$ satisfy
  $$n_{i + 1} - n_i < \frac{n_i \exp(c_1 y(n_i))}{(\log n_i)^{r - 1}},
    \qquad r = \pi\bigl(\lfloor y(\sqrt{n_i}) \rfloor_+\bigr);$$
* `Nat.infinite_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one`,
  `Nat.forall_exists_gt_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one`, and
  `Nat.infinite_isSmoothSeq_const_gap_lt_of_lt_primeCounting_sub_one`: for any constant threshold
  $y_0 \ge 3$ and any exponent $c < \pi(\lfloor y_0 \rfloor_+) - 1$, there are infinitely many
  indices $i$ (and hence arbitrarily large terms $n_i \ge 3$) with
  $n_{i + 1} - n_i < n_i / (\log n_i)^c$, showing that Tijdeman's lower-bound exponent range cannot
  exceed $\pi(\lfloor y_0 \rfloor_+) - 1$.

## Main declarations

- `Nat.exists_abs_card_smoothUpToReal_sub_log_pow_div_prod_le`,
  `Nat.isBigO_card_smoothUpToReal_sub_log_pow_div_prod`: Ennola's smooth-counting asymptotic in
  explicit existential and `Asymptotics.IsBigO` forms.
- `Nat.exists_uniform_infinite_smoothSeq_gap_upper_bound`: uniform upper bound producing infinitely
  many small gaps $n_{i + 1} - n_i$ with a single absolute constant $c_1 > 0$.
- `Nat.exists_infinite_smoothSeq_gap_upper_bound`,
  `Nat.exists_infinite_isSmoothSeq_gap_upper_bound`: per-function and abstract `Nat.IsSmoothSeq`
  specializations of the upper bound of Theorem 1.
- `Nat.infinite_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one`,
  `Nat.forall_exists_gt_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one`,
  `Nat.infinite_isSmoothSeq_const_gap_lt_of_lt_primeCounting_sub_one`: failure of
  $n_{i + 1} - n_i > n_i / (\log n_i)^c$ for infinitely many (arbitrarily large) $n_i \ge 3$
  whenever $c < \pi(\lfloor y_0 \rfloor_+) - 1$.

## Source correspondence

- Section 2, Lemma 4 (`\label{lem 2}`, lines 211–221):
  `Nat.exists_abs_card_smoothUpToReal_sub_log_pow_div_prod_le`,
  `Nat.isBigO_card_smoothUpToReal_sub_log_pow_div_prod`.
- Section 1, Theorem 1 (`\label{Theorem 1}`, Eq. `\label{7}`, lines 158–163) and Section 3, Eqs.
  `\label{a}`–`\label{g}` and `\label{19a}`–`\label{23}` (lines 297–405):
  `Nat.exists_uniform_infinite_smoothSeq_gap_upper_bound`,
  `Nat.exists_infinite_smoothSeq_gap_upper_bound`,
  `Nat.exists_infinite_isSmoothSeq_gap_upper_bound`.
- Section 1, p. 1 (lines 128–129, failure of Eq. `\label{2}` for arbitrarily large $n_i$ when
  $c < \pi(y) - 1$):
  `Nat.infinite_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one`,
  `Nat.forall_exists_gt_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one`,
  `Nat.infinite_isSmoothSeq_const_gap_lt_of_lt_primeCounting_sub_one`.

## Formalization notes

None.
-/

public section

namespace Nat

/-! ### Section 2: Ennola's Smooth-Number Counting Asymptotic (Lemma 4) -/

/-- Explicit error-bound form of Ennola's asymptotic for $\Psi(x, y) = |\mathcal{S}(x, y)|$: there
exists $C > 0$ such that for all $x > 0$ and $2 \le y \le (\log x)^{1 / 2}$,
$$\left|\Psi(x, y) - \frac{(\log x)^r}{\prod_{i = 0}^{r - 1} (i + 1) \log p_i}\right|
  \le C \frac{(\log x)^r}{\prod_{i = 0}^{r - 1} (i + 1) \log p_i}
    \cdot y^2 (\log x)^{-1} (\log y)^{-1},$$
where $r = \pi(\lfloor y \rfloor_+)$ and $p_i$ is the $i$-th prime (`Nat.nth Nat.Prime i`). -/
theorem exists_abs_card_smoothUpToReal_sub_log_pow_div_prod_le :
    ∃ C > 0, ∀ x y : ℝ, 0 < x → 2 ≤ y → y ≤ (Real.log x) ^ ((1 : ℝ) / 2) →
      |((Nat.smoothUpToReal x y).card : ℝ) -
          (Real.log x) ^ (Nat.primeCounting ⌊y⌋₊) /
            ∏ i ∈ Finset.range (Nat.primeCounting ⌊y⌋₊),
              (((i + 1 : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime i))| ≤
        C * ((Real.log x) ^ (Nat.primeCounting ⌊y⌋₊) /
          ∏ i ∈ Finset.range (Nat.primeCounting ⌊y⌋₊),
            (((i + 1 : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime i))) *
          (y ^ 2 * (Real.log x)⁻¹ * (Real.log y)⁻¹) := by
  obtain ⟨C, hC_pos, hC⟩ := Nat.exists_abs_card_smoothUpToReal_sub_ennolaMainTerm_le
  refine ⟨C, hC_pos, fun x y hx hy hyx ↦ ?_⟩
  rw [← Nat.ennolaMainTerm_def]
  exact hC x y hx hy hyx

/-- `Asymptotics.IsBigO` formulation of Ennola's smooth-number estimate on the region
$\{(x, y) \in \mathbb{R}^2 : x > 0 \text{ and } 2 \le y \le (\log x)^{1 / 2}\}$. -/
theorem isBigO_card_smoothUpToReal_sub_log_pow_div_prod :
    (fun p : ℝ × ℝ ↦
      ((Nat.smoothUpToReal p.1 p.2).card : ℝ) -
        (Real.log p.1) ^ (Nat.primeCounting ⌊p.2⌋₊) /
          ∏ i ∈ Finset.range (Nat.primeCounting ⌊p.2⌋₊),
            (((i + 1 : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime i))) =O[
      Filter.principal
        {p : ℝ × ℝ | 0 < p.1 ∧ 2 ≤ p.2 ∧ p.2 ≤ (Real.log p.1) ^ ((1 : ℝ) / 2)}]
    (fun p : ℝ × ℝ ↦
      ((Real.log p.1) ^ (Nat.primeCounting ⌊p.2⌋₊) /
        ∏ i ∈ Finset.range (Nat.primeCounting ⌊p.2⌋₊),
          (((i + 1 : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime i))) *
        (p.2 ^ 2 * (Real.log p.1)⁻¹ * (Real.log p.2)⁻¹)) := by
  obtain ⟨C, _, hC⟩ := Nat.exists_abs_card_smoothUpToReal_sub_ennolaMainTerm_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_principal.mpr fun ⟨x, y⟩ ⟨hx, hy, hyx⟩ ↦ ?_⟩
  dsimp only
  rw [← Nat.ennolaMainTerm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hy_sqrt : y ≤ Real.sqrt (Real.log x) := by rwa [Real.sqrt_eq_rpow]
  have hlogx_pos : 0 < Real.log x := by
    by_contra hle
    push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hy_sqrt
    linarith
  have hx1 : 1 < x := (Real.log_pos_iff hx.le).mp hlogx_pos
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hrhs_nn : 0 ≤ Nat.ennolaMainTerm x y * (y ^ 2 * (Real.log x)⁻¹ * (Real.log y)⁻¹) :=
    mul_nonneg (Nat.ennolaMainTerm_pos hx1 hy).le (by positivity)
  rw [abs_of_nonneg hrhs_nn, ← mul_assoc]
  exact hC x y hx hy hyx

/-! ### Section 3: Auxiliary Elementary Logarithmic and Prime-Counting Estimates -/

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 := Real.add_one_le_exp (-(1 / 6 : ℝ))
  have hmul : (5 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) ≤
      Real.exp (-(1 / 6 : ℝ)) * Real.exp (1 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hexp6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by linarith
  have hpow : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hexp6 6
  have heq : (Real.exp (1 / 6 : ℝ)) ^ 6 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [heq] at hpow
  exact hpow.trans_lt (by norm_num)

private lemma one_lt_log_three : 1 < Real.log 3 := by
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three

private lemma three_fifths_le_log_two : (3 / 5 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.add_one_le_exp (-(1 / 5 : ℝ))
  have hmul : (4 / 5 : ℝ) * Real.exp (1 / 5 : ℝ) ≤
      Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hpow : (Real.exp (1 / 5 : ℝ)) ^ 3 ≤ (5 / 4 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 3
  have heq : (Real.exp (1 / 5 : ℝ)) ^ 3 = Real.exp (3 / 5 : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hle2 : Real.exp (3 / 5 : ℝ) ≤ 2 := by rw [← heq]; linarith
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle2

private lemma primeCounting_floor_le_two_mul_div_log {z : ℝ} (hz : 1 < z) :
    ((Nat.primeCounting ⌊z⌋₊) : ℝ) ≤ 2 * z / Real.log z := by
  have h := Nat.primeCounting_floor_le_125506_mul_div_log hz
  have hlog : 0 < Real.log z := Real.log_pos hz
  refine h.trans (div_le_div_of_nonneg_right ?_ hlog.le)
  exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith)

private lemma two_le_primeCounting_floor {z : ℝ} (hz : 3 ≤ z) :
    2 ≤ Nat.primeCounting ⌊z⌋₊ := by
  have hfl : 3 ≤ ⌊z⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hz
  have h3 : (3 : ℕ).primeCounting = 2 := by decide
  exact h3 ▸ Nat.monotone_primeCounting hfl

private lemma four_le_sqrt_of_exp_sixteen_le {X : ℝ} (hX : Real.exp 16 ≤ X) :
    4 ≤ Real.sqrt X := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow : (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) he1 16
  have he16 : (Real.exp 1) ^ 16 = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
  have hX16 : (4 : ℝ) ^ 2 ≤ X := by linarith [show (4 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 16 by norm_num]
  calc
    (4 : ℝ) = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hX16

/-! ### Section 3: Case 1 (Large Threshold $y(\sqrt{X}) > (\log X)^{1 / 4}$) -/

private lemma exists_gap_upper_bound_case_large {y : ℝ → ℝ}
    (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {X : ℝ} (hX : Real.exp 16 ≤ X) (hy_large : (Real.log X) ^ ((1 : ℝ) / 4) < y (Real.sqrt X)) :
    ∃ i : ℕ, 1 ≤ i ∧ Real.sqrt X < (Nat.smoothSeq y i : ℝ) ∧
      (Nat.smoothSeq y (i + 1) : ℝ) ≤ X ∧
      (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i <
        (Nat.smoothSeq y i : ℝ) * Real.exp (9 * y (Nat.smoothSeq y i)) /
          (Real.log (Nat.smoothSeq y i)) ^
            (Nat.primeCounting ⌊y (Real.sqrt (Nat.smoothSeq y i))⌋₊ - 1) := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
  have hlogX_ge : 16 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) hX
  have hsqrt_ge4 : 4 ≤ Real.sqrt X := four_le_sqrt_of_exp_sixteen_le hX
  set M := ⌊Real.sqrt X⌋₊
  have hM_ge4 : 4 ≤ M := (Nat.le_floor_iff (by positivity)).mpr hsqrt_ge4
  set k := Nat.log 2 M + 1
  have h2k_gt : Real.sqrt X < ((2 ^ k : ℕ) : ℝ) := by
    have hlt_nat : M + 1 ≤ 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
    exact (Nat.lt_floor_add_one (Real.sqrt X)).trans_le (by exact_mod_cast hlt_nat)
  have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ 2 * Real.sqrt X := by
    have hle_nat : 2 ^ k ≤ 2 * M := by
      rw [_root_.pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have hleR : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hle_nat
    exact hleR.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  rcases (Nat.mem_smoothSeqSet_iff_exists_smoothSeq hy2).mp
      (Nat.two_pow_mem_smoothSeqSet hy2 k) with ⟨i, hi, hi_eq⟩
  set ni := Nat.smoothSeq y i
  have hni_gt : Real.sqrt X < (ni : ℝ) := hi_eq.symm ▸ h2k_gt
  have hni_le2 : (ni : ℝ) ≤ 2 * Real.sqrt X := hi_eq.symm ▸ h2k_le
  have hni_pos : 0 < (ni : ℝ) := by linarith
  have hsucc_le : (Nat.smoothSeq y (i + 1) : ℝ) ≤ X := by
    have h2 : (Nat.smoothSeq y (i + 1) : ℝ) ≤ 2 * (ni : ℝ) := by
      exact_mod_cast Nat.smoothSeq_succ_le_two_mul hy_mono hy2 hi
    have h4 : 4 * Real.sqrt X ≤ X := by
      have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
      nlinarith
    linarith
  have hni_le_X : (ni : ℝ) ≤ X := by
    have hlt : (ni : ℝ) < (Nat.smoothSeq y (i + 1) : ℝ) := by
      exact_mod_cast Nat.strictMono_smoothSeq hy2 (Nat.lt_succ_self i)
    exact hlt.le.trans hsucc_le
  refine ⟨i, hi, hni_gt, hsucc_le, ?_⟩
  have hlog_ni_ge8 : 8 ≤ Real.log (ni : ℝ) := by
    have hlog_sq : Real.log (Real.sqrt X) = Real.log X / 2 := Real.log_sqrt hX_pos.le
    have hlt := Real.log_lt_log (by positivity) hni_gt
    linarith
  have hllog_pos : 0 < Real.log (Real.log (ni : ℝ)) :=
    Real.log_pos (by linarith : 1 < Real.log (ni : ℝ))
  have hy_ni_gt : (Real.log (ni : ℝ)) ^ ((1 : ℝ) / 4) < y ni := by
    have h1 : (Real.log (ni : ℝ)) ^ ((1 : ℝ) / 4) ≤ (Real.log X) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith) (Real.log_le_log hni_pos hni_le_X) (by norm_num)
    have h2 : y (Real.sqrt X) ≤ y ni :=
      hy_mono (show (0 : ℝ) < Real.sqrt X by positivity) hni_pos hni_gt.le
    exact (h1.trans_lt hy_large).trans_le h2
  have hy_ni_ge3 : 3 ≤ y ni := hy_ge ni hni_pos
  have hlog_yni_gt : ((1 : ℝ) / 4) * Real.log (Real.log (ni : ℝ)) < Real.log (y ni) := by
    have hlt := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) _) hy_ni_gt
    rwa [Real.log_rpow (by linarith)] at hlt
  set r' := Nat.primeCounting ⌊y (Real.sqrt ni)⌋₊
  have hr'_le : r' - 1 ≤ Nat.primeCounting ⌊y ni⌋₊ := by
    have hsq_le : Real.sqrt ni ≤ (ni : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ni := by
        calc
          (1 : ℝ) = Real.sqrt ((1 : ℝ) ^ 2) := (Real.sqrt_sq zero_le_one).symm
          _ ≤ Real.sqrt ni := Real.sqrt_le_sqrt (by linarith)
      have hself : Real.sqrt ni * Real.sqrt ni = (ni : ℝ) := Real.mul_self_sqrt hni_pos.le
      nlinarith
    have hy_sq_le : y (Real.sqrt ni) ≤ y ni :=
      hy_mono (show (0 : ℝ) < Real.sqrt ni by positivity) hni_pos hsq_le
    exact (Nat.sub_le r' 1).trans (Nat.monotone_primeCounting (Nat.floor_mono hy_sq_le))
  have hpi_ni : ((Nat.primeCounting ⌊y ni⌋₊) : ℝ) * Real.log (Real.log (ni : ℝ)) ≤ 8 * y ni := by
    have hpi := primeCounting_floor_le_two_mul_div_log (by linarith : 1 < y ni)
    have hdiv_le : 2 * y ni / Real.log (y ni) ≤
        2 * y ni / (((1 : ℝ) / 4) * Real.log (Real.log (ni : ℝ))) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hlog_yni_gt.le
    have h8 : 2 * y ni / (((1 : ℝ) / 4) * Real.log (Real.log (ni : ℝ))) =
        8 * y ni / Real.log (Real.log (ni : ℝ)) := by
      field_simp [hllog_pos.ne']
      ring
    exact (le_div_iff₀ hllog_pos).mp ((hpi.trans hdiv_le).trans_eq h8)
  have hpow_le : (Real.log (ni : ℝ)) ^ (r' - 1) ≤ Real.exp (8 * y ni) := by
    have hr'_R : ((r' - 1 : ℕ) : ℝ) ≤ (Nat.primeCounting ⌊y ni⌋₊ : ℝ) := by exact_mod_cast hr'_le
    have hmul_le : ((r' - 1 : ℕ) : ℝ) * Real.log (Real.log (ni : ℝ)) ≤ 8 * y ni :=
      (mul_le_mul_of_nonneg_right hr'_R hllog_pos.le).trans hpi_ni
    have hexp_eq : Real.exp (((r' - 1 : ℕ) : ℝ) * Real.log (Real.log (ni : ℝ))) =
        (Real.log (ni : ℝ)) ^ (r' - 1) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [← hexp_eq]
    exact Real.exp_le_exp.mpr hmul_le
  have hpow_pos : 0 < (Real.log (ni : ℝ)) ^ (r' - 1) := pow_pos (by linarith) _
  have hratio_gt2 : 2 < Real.exp (9 * y ni) / (Real.log (ni : ℝ)) ^ (r' - 1) := by
    have hge : Real.exp (y ni) ≤ Real.exp (9 * y ni) / (Real.log (ni : ℝ)) ^ (r' - 1) := by
      rw [le_div_iff₀ hpow_pos]
      calc
        Real.exp (y ni) * (Real.log (ni : ℝ)) ^ (r' - 1)
          ≤ Real.exp (y ni) * Real.exp (8 * y ni) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
        _ = Real.exp (9 * y ni) := by rw [← Real.exp_add]; congr 1; ring
    have hexp3_ge4 : (4 : ℝ) ≤ Real.exp (y ni) := by
      calc
        (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
        _ ≤ Real.exp (y ni) := Real.exp_le_exp.mpr hy_ni_ge3
    linarith
  calc
    (Nat.smoothSeq y (i + 1) : ℝ) - ni < (ni : ℝ) * 2 := by
      linarith [Nat.smoothSeq_gap_lt_two_mul hy_mono hy2 hi]
    _ < (ni : ℝ) * (Real.exp (9 * y ni) / (Real.log (ni : ℝ)) ^ (r' - 1)) :=
      mul_lt_mul_of_pos_left hratio_gt2 hni_pos
    _ = (ni : ℝ) * Real.exp (9 * y ni) / (Real.log (ni : ℝ)) ^ (r' - 1) :=
      (mul_div_assoc _ _ _).symm

/-! ### Section 3: Case 2 (Small Threshold $y(\sqrt{X}) \le (\log X)^{1 / 4}$) -/

private lemma exists_adjacent_lt_div_card_sub_one {I : Finset ℕ} {A B : ℝ}
    (hcard : 2 ≤ I.card) (hAB : ∀ m ∈ I, A < (m : ℝ) ∧ (m : ℝ) ≤ B) :
    ∃ a ∈ I, ∃ b ∈ I, a < b ∧ (b : ℝ) - a < (B - A) / ((I.card - 1 : ℕ) : ℝ) := by
  set M := I.card
  let e : Fin M ↪o ℕ := I.orderEmbOfFin rfl
  let u : ℕ → ℕ := fun t ↦ e ⟨min t (M - 1), by omega⟩
  have hu_mem : ∀ t : ℕ, u t ∈ I := fun t ↦ I.orderEmbOfFin_mem rfl _
  have hu0 : A < (u 0 : ℝ) := (hAB _ (hu_mem 0)).1
  have huM : (u (M - 1) : ℝ) ≤ B := (hAB _ (hu_mem (M - 1))).2
  have htel : ∑ t ∈ Finset.range (M - 1), ((u (t + 1) : ℝ) - u t) =
      (u (M - 1) : ℝ) - u 0 := Finset.sum_range_sub (fun t ↦ (u t : ℝ)) (M - 1)
  have hsum_lt : ∑ t ∈ Finset.range (M - 1), ((u (t + 1) : ℝ) - u t) < B - A := by linarith
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
  have hex : ∃ t ∈ Finset.range (M - 1),
      (u (t + 1) : ℝ) - u t < (B - A) / ((M - 1 : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_ge : ∑ _t ∈ Finset.range (M - 1), (B - A) / ((M - 1 : ℕ) : ℝ) ≤
        ∑ t ∈ Finset.range (M - 1), ((u (t + 1) : ℝ) - u t) := Finset.sum_le_sum hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hM1_pos.ne'] at hsum_ge
    linarith
  rcases hex with ⟨t, ht_mem, ht_lt⟩
  have ht : t < M - 1 := Finset.mem_range.mp ht_mem
  have hlt_fin : (⟨min t (M - 1), by omega⟩ : Fin M) < ⟨min (t + 1) (M - 1), by omega⟩ := by
    simp only [Fin.lt_def, Nat.min_eq_left ht.le, Nat.min_eq_left (by omega : t + 1 ≤ M - 1)]
    omega
  exact ⟨u t, hu_mem t, u (t + 1), hu_mem (t + 1), e.strictMono hlt_fin, ht_lt⟩

private lemma three_mul_prod_pow_lt_exp_nine_mul {Z : ℝ} (hZ : 3 ≤ Z) :
    3 * (((Nat.primeCounting ⌊Z⌋₊) : ℝ) * Real.log Z) ^ (Nat.primeCounting ⌊Z⌋₊) <
      Real.exp (9 * Z) := by
  set s := Nat.primeCounting ⌊Z⌋₊
  have hs_ge2 : 2 ≤ s := two_le_primeCounting_floor hZ
  have hlogZ_gt1 : 1 < Real.log Z :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hZ)
  have hs_ub : (s : ℝ) ≤ 2 * Z / Real.log Z :=
    primeCounting_floor_le_two_mul_div_log (by linarith)
  have hslog_le : (s : ℝ) * Real.log Z ≤ 2 * Z :=
    (le_div_iff₀ (by linarith)).mp hs_ub
  have hslog_ge2 : 2 ≤ (s : ℝ) * Real.log Z := by
    have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
    nlinarith
  have hlog_slog : Real.log ((s : ℝ) * Real.log Z) ≤ 2 * Real.log Z := by
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      Real.log ((s : ℝ) * Real.log Z) ≤ Real.log (2 * Z) :=
        Real.log_le_log (by linarith) hslog_le
      _ = Real.log 2 + Real.log Z := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log Z := by linarith
  have hexp_s : (((s : ℝ) * Real.log Z) ^ s) ≤ Real.exp (4 * Z) := by
    have hlog_nn : 0 ≤ Real.log ((s : ℝ) * Real.log Z) := Real.log_nonneg (by linarith)
    have hmul : (s : ℝ) * Real.log ((s : ℝ) * Real.log Z) ≤ 4 * Z := by
      calc
        (s : ℝ) * Real.log ((s : ℝ) * Real.log Z)
          ≤ (2 * Z / Real.log Z) * (2 * Real.log Z) :=
            mul_le_mul hs_ub hlog_slog hlog_nn (div_nonneg (by linarith) (by linarith))
        _ = 4 * Z := by field_simp [(zero_lt_one.trans hlogZ_gt1).ne']; ring
    have heq : Real.exp ((s : ℝ) * Real.log ((s : ℝ) * Real.log Z)) =
        ((s : ℝ) * Real.log Z) ^ s := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [← heq]
    exact Real.exp_le_exp.mpr hmul
  have h3_lt : (3 : ℝ) < Real.exp (5 * Z) := by
    have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
    have h35 : Real.exp 3 ≤ Real.exp (5 * Z) := Real.exp_le_exp.mpr (by linarith)
    linarith
  calc
    3 * (((s : ℝ) * Real.log Z) ^ s)
      ≤ 3 * Real.exp (4 * Z) := mul_le_mul_of_nonneg_left hexp_s (by norm_num)
    _ < Real.exp (5 * Z) * Real.exp (4 * Z) := mul_lt_mul_of_pos_right h3_lt (Real.exp_pos _)
    _ = Real.exp (9 * Z) := by rw [← Real.exp_add]; congr 1; ring

private lemma card_sdiff_smoothUpToReal_ge {X Y : ℝ}
    (hX : Real.exp ((30000 : ℝ) ^ 2) ≤ X) (hY3 : 3 ≤ Y)
    (hY_small : Y ≤ (Real.log X) ^ ((1 : ℝ) / 4)) :
    (1 / 2 : ℝ) * Nat.ennolaMainTerm X Y ≤
      ((Nat.smoothUpToReal X Y \ Nat.smoothUpToReal (Real.sqrt X) Y).card : ℝ) := by
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hL_ge : (30000 : ℝ) ^ 2 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  have hsqrtL_ge : (30000 : ℝ) ≤ Real.sqrt (Real.log X) := by
    calc
      (30000 : ℝ) = Real.sqrt ((30000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Real.log X) := Real.sqrt_le_sqrt hL_ge
  have hX16 : Real.exp 16 ≤ X :=
    (Real.exp_le_exp.mpr (by norm_num : (16 : ℝ) ≤ (30000 : ℝ) ^ 2)).trans hX
  have hsqrt_ge4 : 4 ≤ Real.sqrt X := four_le_sqrt_of_exp_sixteen_le hX16
  have hsub_smooth : Nat.smoothUpToReal (Real.sqrt X) Y ⊆ Nat.smoothUpToReal X Y := by
    intro m hm
    rw [Nat.mem_smoothUpToReal_iff_prime_dvd] at hm ⊢
    have hsq_le : Real.sqrt X ≤ X := by
      have hsq := Real.mul_self_sqrt hX_pos.le
      nlinarith
    exact ⟨hm.1, hm.2.1.trans hsq_le, hm.2.2⟩
  have hcard_sub : ((Nat.smoothUpToReal X Y \ Nat.smoothUpToReal (Real.sqrt X) Y).card : ℝ) =
      ((Nat.smoothUpToReal X Y).card : ℝ) -
        ((Nat.smoothUpToReal (Real.sqrt X) Y).card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_smooth,
      Nat.cast_sub (Finset.card_le_card hsub_smooth)]
  have hY_sq_le : Y ^ 2 ≤ Real.sqrt (Real.log X) := by
    calc
      Y ^ 2 ≤ ((Real.log X) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith) hY_small 2
      _ = (Real.log X) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      _ = Real.sqrt (Real.log X) := (Real.sqrt_eq_rpow _).symm
  have hlog_sqX : Real.log (Real.sqrt X) = Real.log X / 2 := Real.log_sqrt hX_pos.le
  have hY_le_sqrt_log_sqX : Y ≤ Real.sqrt (Real.log (Real.sqrt X)) := by
    rw [hlog_sqX]
    have hle_sq : Y ^ 2 ≤ Real.log X / 2 := by
      have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ Real.log X)
      nlinarith
    calc
      Y = Real.sqrt (Y ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (Real.log X / 2) := Real.sqrt_le_sqrt hle_sq
  have hlogY_gt1 : 1 < Real.log Y :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hY3)
  have hX1 : 1 ≤ X := by
    have hsq := Real.mul_self_sqrt hX_pos.le
    nlinarith
  have hlo_X := Nat.ennolaMainTerm_le_card_smoothUpToReal (x := X) (y := Y) hX1 (by linarith)
  have herr_sq := Nat.abs_card_smoothUpToReal_sub_ennolaMainTerm_le
    (by positivity : 0 < Real.sqrt X) (by linarith : 2 ≤ Y) hY_le_sqrt_log_sqX
  have herr_ratio_le1 :
      12288 * (Y ^ 2 * (Real.log (Real.sqrt X))⁻¹ * (Real.log Y)⁻¹) ≤ 1 := by
    rw [hlog_sqX]
    have hinv_logY : (Real.log Y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlogY_gt1.le
    have h1 : Y ^ 2 * (Real.log X / 2)⁻¹ * (Real.log Y)⁻¹ ≤
        Y ^ 2 * (Real.log X / 2)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hinv_logY (by positivity)
    have hL_pos : 0 < Real.log X := lt_of_lt_of_le (by positivity) hL_ge
    have h2 : 12288 * (Y ^ 2 * (Real.log X / 2)⁻¹) ≤ 1 := by
      rw [← div_eq_mul_inv, mul_div_assoc', div_le_one (by linarith)]
      have hsq := Real.mul_self_sqrt hL_pos.le
      nlinarith
    linarith
  have hM_sq_nn : 0 ≤ Nat.ennolaMainTerm (Real.sqrt X) Y :=
    Nat.ennolaMainTerm_nonneg (x := Real.sqrt X) (y := Y) (by linarith) (by linarith)
  have hup_sq : ((Nat.smoothUpToReal (Real.sqrt X) Y).card : ℝ) ≤
      2 * Nat.ennolaMainTerm (Real.sqrt X) Y := by
    have hmul := mul_le_mul_of_nonneg_left herr_ratio_le1 hM_sq_nn
    have habs := (le_abs_self _).trans herr_sq
    linarith
  set r := Nat.primeCounting ⌊Y⌋₊
  have hr_ge2 : 2 ≤ r := two_le_primeCounting_floor hY3
  have hscale : Nat.ennolaMainTerm (Real.sqrt X) Y =
      (1 / 2 : ℝ) ^ r * Nat.ennolaMainTerm X Y := by
    rw [Nat.ennolaMainTerm_def, Nat.ennolaMainTerm_def, hlog_sqX]
    have hpow : (Real.log X / 2) ^ r = (1 / 2 : ℝ) ^ r * (Real.log X) ^ r := by
      rw [div_eq_inv_mul, mul_pow, one_div]
    rw [hpow, mul_div_assoc]
  have hpow_quarter : (1 / 2 : ℝ) ^ r ≤ 1 / 4 := by
    calc
      (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_ge2
      _ = 1 / 4 := by norm_num
  have hM_X_nn : 0 ≤ Nat.ennolaMainTerm X Y :=
    Nat.ennolaMainTerm_nonneg (x := X) (y := Y) hX1 (by linarith)
  have hup_quarter : ((Nat.smoothUpToReal (Real.sqrt X) Y).card : ℝ) ≤
      (1 / 2 : ℝ) * Nat.ennolaMainTerm X Y := by
    rw [hscale] at hup_sq
    nlinarith [mul_le_mul_of_nonneg_right hpow_quarter hM_X_nn]
  linarith

private lemma exists_dyadic_fiber_card_ge {AX : Finset ℕ} {X : ℝ}
    (hX : Real.exp 16 ≤ X)
    (hAX_int : ∀ m ∈ AX, Real.sqrt X < (m : ℝ) ∧ (m : ℝ) ≤ X) :
    ∃ h : ℕ, 1 ≤ h ∧
      (AX.card : ℝ) / Real.log X ≤
        ((AX.filter fun m : ℕ ↦ X / (2 : ℝ) ^ h < (m : ℝ) ∧
          (m : ℝ) ≤ X / (2 : ℝ) ^ (h - 1)).card : ℝ) := by
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
  have hlogX_ge : 16 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) hX
  have hsqrt_ge4 : 4 ≤ Real.sqrt X := four_le_sqrt_of_exp_sixteen_le hX
  set Mfl := ⌊Real.sqrt X⌋₊
  have hMfl_ge4 : 4 ≤ Mfl := (Nat.le_floor_iff (by positivity)).mpr hsqrt_ge4
  set j := Nat.log 2 Mfl + 1
  have hj_pos : 1 ≤ j := Nat.succ_pos _
  have h2j_gt : Real.sqrt X < (2 : ℝ) ^ j := by
    have hlt_nat : Mfl + 1 ≤ 2 ^ j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Mfl
    exact (Nat.lt_floor_add_one (Real.sqrt X)).trans_le (by exact_mod_cast hlt_nat)
  have h2j1_le : (2 : ℝ) ^ (j - 1) ≤ Real.sqrt X := by
    have hle_nat : 2 ^ (j - 1) ≤ Mfl := Nat.pow_log_le_self 2 (by omega)
    exact (by exact_mod_cast hle_nat : (2 : ℝ) ^ (j - 1) ≤ Mfl).trans
      (Nat.floor_le (by positivity))
  have hj_le_L : (j : ℝ) ≤ Real.log X := by
    have hlog_pow : ((j - 1 : ℕ) : ℝ) * (3 / 5 : ℝ) ≤ Real.log X / 2 := by
      calc
        ((j - 1 : ℕ) : ℝ) * (3 / 5 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left three_fifths_le_log_two (Nat.cast_nonneg _)
        _ = Real.log ((2 : ℝ) ^ (j - 1)) := (Real.log_pow 2 (j - 1)).symm
        _ ≤ Real.log (Real.sqrt X) := Real.log_le_log (by positivity) h2j1_le
        _ = Real.log X / 2 := Real.log_sqrt hX_pos.le
    have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by dsimp [j]; push_cast; ring
    linarith
  let Ik : ℕ → Finset ℕ := fun k ↦
    AX.filter fun m : ℕ ↦ X / (2 : ℝ) ^ k < (m : ℝ) ∧ (m : ℝ) ≤ X / (2 : ℝ) ^ (k - 1)
  have hAX_sub : AX ⊆ (Finset.Icc 1 j).biUnion Ik := by
    intro m hm
    rcases hAX_int m hm with ⟨hm_gt, hm_le⟩
    let S := (Finset.Icc 1 j).filter fun k ↦ X / (2 : ℝ) ^ k < (m : ℝ)
    have hj_in_S : j ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj_pos, le_rfl⟩, ?_⟩
      have hdiv_lt : X / (2 : ℝ) ^ j < Real.sqrt X := by
        rw [div_lt_iff₀ (by positivity)]
        have hsq := Real.mul_self_sqrt hX_pos.le
        nlinarith [Real.sqrt_pos.mpr hX_pos]
      exact hdiv_lt.trans hm_gt
    set k₀ := S.min' ⟨j, hj_in_S⟩
    have hk₀_S : k₀ ∈ S := Finset.min'_mem S ⟨j, hj_in_S⟩
    rcases Finset.mem_filter.mp hk₀_S with ⟨hk₀_Icc, hk₀_gt⟩
    rcases Finset.mem_Icc.mp hk₀_Icc with ⟨hk₀_ge1, _⟩
    refine Finset.mem_biUnion.mpr ⟨k₀, hk₀_Icc, Finset.mem_filter.mpr ⟨hm, hk₀_gt, ?_⟩⟩
    rcases eq_or_lt_of_le hk₀_ge1 with h1 | _
    · rw [← h1]
      simpa using hm_le
    · by_contra hgt
      push Not at hgt
      have hpred_in_S : k₀ - 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩
      have hmin_le : k₀ ≤ k₀ - 1 := Finset.min'_le S (k₀ - 1) hpred_in_S
      omega
  have hex_h : ∃ h ∈ Finset.Icc 1 j, (AX.card : ℝ) / (j : ℝ) ≤ ((Ik h).card : ℝ) := by
    have hsum_nat : AX.card ≤ ∑ k ∈ Finset.Icc 1 j, (Ik k).card :=
      (Finset.card_le_card hAX_sub).trans Finset.card_biUnion_le
    have hsum_R : (AX.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 j, ((Ik k).card : ℝ) := by
      exact_mod_cast hsum_nat
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ k ∈ Finset.Icc 1 j, ((Ik k).card : ℝ) <
        ∑ _k ∈ Finset.Icc 1 j, (AX.card : ℝ) / (j : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj_pos⟩⟩ hall
    have hj_posR : (0 : ℝ) < (j : ℝ) := by positivity
    rw [Finset.sum_const, Nat.card_Icc, show j + 1 - 1 = j by omega, nsmul_eq_mul,
      mul_div_cancel₀ _ hj_posR.ne'] at hlt_sum
    linarith
  rcases hex_h with ⟨h, hh_Icc, hh_card⟩
  have hj_posR : (0 : ℝ) < (j : ℝ) := by positivity
  exact ⟨h, (Finset.mem_Icc.mp hh_Icc).1,
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hj_posR hj_le_L).trans hh_card⟩

private lemma prod_index_log_nth_prime_le {Y : ℝ} (hY3 : 3 ≤ Y) :
    ∏ m ∈ Finset.range (Nat.primeCounting ⌊Y⌋₊),
        (((m + 1 : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime m)) ≤
      (((Nat.primeCounting ⌊Y⌋₊) : ℝ) * Real.log Y) ^ (Nat.primeCounting ⌊Y⌋₊) := by
  set r := Nat.primeCounting ⌊Y⌋₊
  calc
    ∏ m ∈ Finset.range r, (((m + 1 : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime m))
      ≤ ∏ _m ∈ Finset.range r, ((r : ℝ) * Real.log Y) := by
        refine Finset.prod_le_prod₀ (fun m _ ↦ ?_) (fun m hm ↦ ?_)
        · have hp1 : (1 : ℝ) ≤ (Nat.nth Nat.Prime m : ℝ) := by
            exact_mod_cast (Nat.prime_nth_prime m).one_le
          exact mul_nonneg (by positivity) (Real.log_nonneg hp1)
        · have hm_lt : m < r := Finset.mem_range.mp hm
          have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hm_lt
          have hp_mem : Nat.nth Nat.Prime m ∈ Nat.primesLE ⌊Y⌋₊ := by
            rw [Nat.primesLE_eq_image_nth]
            exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
          have hp_le_Y : (Nat.nth Nat.Prime m : ℝ) ≤ Y :=
            (by exact_mod_cast Nat.le_of_mem_primesLE hp_mem :
              (Nat.nth Nat.Prime m : ℝ) ≤ ⌊Y⌋₊).trans (Nat.floor_le (by linarith))
          have hp1 : (1 : ℝ) ≤ (Nat.nth Nat.Prime m : ℝ) := by
            exact_mod_cast (Nat.prime_nth_prime m).one_le
          exact mul_le_mul hm1_le
            (Real.log_le_log (by exact_mod_cast (Nat.prime_nth_prime m).pos) hp_le_Y)
            (Real.log_nonneg hp1) (by positivity)
    _ = ((r : ℝ) * Real.log Y) ^ r := by rw [Finset.prod_const, Finset.card_range]

private lemma six_mul_pow_le_log_pow_sub_one {L Y : ℝ}
    (hL_ge : (30000 : ℝ) ^ 2 ≤ L) (hY3 : 3 ≤ Y)
    (hY_small : Y ≤ L ^ ((1 : ℝ) / 4)) :
    6 * (((Nat.primeCounting ⌊Y⌋₊) : ℝ) * Real.log Y) ^ (Nat.primeCounting ⌊Y⌋₊) ≤
      L ^ (Nat.primeCounting ⌊Y⌋₊ - 1) := by
  set r := Nat.primeCounting ⌊Y⌋₊
  have hr_ge2 : 2 ≤ r := two_le_primeCounting_floor hY3
  have hlogY_gt1 : 1 < Real.log Y :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hY3)
  have hrlogY_pos : 0 < (r : ℝ) * Real.log Y := by positivity
  have hsqrtL_ge : (30000 : ℝ) ≤ Real.sqrt L := by
    calc
      (30000 : ℝ) = Real.sqrt ((30000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL_ge
  have hY_sq_le_sqrtL : Y ^ 2 ≤ Real.sqrt L := by
    calc
      Y ^ 2 ≤ ((L ^ ((1 : ℝ) / 4)) ^ (2 : ℕ)) := pow_le_pow_left₀ (by linarith) hY_small 2
      _ = L ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      _ = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
  have hr_ub : (r : ℝ) * Real.log Y ≤ 2 * Y :=
    (le_div_iff₀ (zero_lt_one.trans hlogY_gt1)).mp
      (primeCounting_floor_le_two_mul_div_log (by linarith))
  have h2Y_le : 2 * Y ≤ (1 / 8 : ℝ) * Real.sqrt L := by
    have h1 : (2 * Y) ^ 2 ≤ ((1 / 8 : ℝ) * Real.sqrt L) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg L]
  have hpow1 : ((r : ℝ) * Real.log Y) ^ r ≤ (1 / 8 : ℝ) ^ r * (Real.sqrt L) ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hrlogY_pos.le (hr_ub.trans h2Y_le) r
  have h18_le : (1 / 8 : ℝ) ^ r ≤ 1 / 64 := by
    calc
      (1 / 8 : ℝ) ^ r ≤ (1 / 8 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_ge2
      _ = 1 / 64 := by norm_num
  have hsqrt_pow_le : (Real.sqrt L) ^ r ≤ L ^ (r - 1) := by
    calc
      (Real.sqrt L) ^ r ≤ (Real.sqrt L) ^ (2 * (r - 1)) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      _ = ((Real.sqrt L) ^ 2) ^ (r - 1) := pow_mul (Real.sqrt L) 2 (r - 1)
      _ = L ^ (r - 1) := by rw [Real.sq_sqrt (by positivity)]
  have hcomb : (1 / 8 : ℝ) ^ r * (Real.sqrt L) ^ r ≤ (1 / 64 : ℝ) * L ^ (r - 1) :=
    mul_le_mul h18_le hsqrt_pow_le (by positivity) (by norm_num)
  linarith [pow_nonneg (by positivity : 0 ≤ L) (r - 1)]

private lemma exists_gap_upper_bound_case_small {y : ℝ → ℝ}
    (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {X : ℝ} (hX : Real.exp ((30000 : ℝ) ^ 2) ≤ X)
    (hy_small : y (Real.sqrt X) ≤ (Real.log X) ^ ((1 : ℝ) / 4)) :
    ∃ i : ℕ, 1 ≤ i ∧ Real.sqrt X < (Nat.smoothSeq y i : ℝ) ∧
      (Nat.smoothSeq y (i + 1) : ℝ) ≤ X ∧
      (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i <
        (Nat.smoothSeq y i : ℝ) * Real.exp (9 * y (Nat.smoothSeq y i)) /
          (Real.log (Nat.smoothSeq y i)) ^
            (Nat.primeCounting ⌊y (Real.sqrt (Nat.smoothSeq y i))⌋₊ - 1) := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  set L := Real.log X
  have hL_ge : (30000 : ℝ) ^ 2 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hX16 : Real.exp 16 ≤ X :=
    (Real.exp_le_exp.mpr (by norm_num : (16 : ℝ) ≤ (30000 : ℝ) ^ 2)).trans hX
  have hsqrt_ge4 : 4 ≤ Real.sqrt X := four_le_sqrt_of_exp_sixteen_le hX16
  set Y := y (Real.sqrt X)
  have hY_ge3 : 3 ≤ Y := hy_ge (Real.sqrt X) (by positivity)
  have hlogY_gt1 : 1 < Real.log Y :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hY_ge3)
  set r := Nat.primeCounting ⌊Y⌋₊
  have hr_ge2 : 2 ≤ r := two_le_primeCounting_floor hY_ge3
  have hrlogY_pos : 0 < (r : ℝ) * Real.log Y := by positivity
  set AX := Nat.smoothUpToReal X Y \ Nat.smoothUpToReal (Real.sqrt X) Y
  have hAX_mem : ∀ m ∈ AX, Real.sqrt X < (m : ℝ) ∧ (m : ℝ) ≤ X ∧ m ∈ Nat.smoothSeqSet y := by
    intro m hm
    rcases Finset.mem_sdiff.mp hm with ⟨hmX, hm_not⟩
    rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le (by linarith)] at hmX hm_not
    have hm_gt : Real.sqrt X < (m : ℝ) := by
      by_contra hle
      push Not at hle
      exact hm_not ⟨hmX.1, hle, hmX.2.2⟩
    have hm_pos : (0 : ℝ) < m := by linarith
    have hm_seq : m ∈ Nat.smoothSeqSet y := by
      rw [Nat.mem_smoothSeqSet_iff]
      exact ⟨hmX.1, hmX.2.2.trans
        (hy_mono (show (0 : ℝ) < Real.sqrt X by positivity) hm_pos hm_gt.le)⟩
    exact ⟨hm_gt, hmX.2.1, hm_seq⟩
  have hcard_AX_ge : (1 / 2 : ℝ) * Nat.ennolaMainTerm X Y ≤ (AX.card : ℝ) :=
    card_sdiff_smoothUpToReal_ge hX hY_ge3 hy_small
  rcases exists_dyadic_fiber_card_ge hX16
      (fun m hm ↦ ⟨(hAX_mem m hm).1, (hAX_mem m hm).2.1⟩) with ⟨h, hh_ge1, hh_card⟩
  set Ikh := AX.filter fun m : ℕ ↦
    X / (2 : ℝ) ^ h < (m : ℝ) ∧ (m : ℝ) ≤ X / (2 : ℝ) ^ (h - 1)
  set Dprod := ∏ m ∈ Finset.range r, (((m + 1 : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime m))
  have hDprod_pos : 0 < Dprod := Finset.prod_pos fun m _ ↦
    mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (Nat.prime_nth_prime m).one_lt))
  have hDprod_le : Dprod ≤ ((r : ℝ) * Real.log Y) ^ r := prod_index_log_nth_prime_le hY_ge3
  have hIkh_ge_half : L ^ (r - 1) / (2 * ((r : ℝ) * Real.log Y) ^ r) ≤ (Ikh.card : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * Nat.ennolaMainTerm X Y) / L ≤ (Ikh.card : ℝ) :=
      (div_le_div_of_nonneg_right hcard_AX_ge hL_pos.le).trans hh_card
    have heq_enn : ((1 / 2 : ℝ) * Nat.ennolaMainTerm X Y) / L = L ^ (r - 1) / (2 * Dprod) := by
      rw [Nat.ennolaMainTerm_def]
      change ((1 / 2 : ℝ) * (L ^ r / Dprod)) / L = L ^ (r - 1) / (2 * Dprod)
      have hr_eq : r = r - 1 + 1 := by omega
      conv_lhs => rw [hr_eq, _root_.pow_succ]
      field_simp [hDprod_pos.ne', hL_pos.ne']
    rw [heq_enn] at h1
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hDprod_le (by norm_num))).trans h1
  have h6_pow_le := six_mul_pow_le_log_pow_sub_one hL_ge hY_ge3 hy_small
  have hIkh_ge_third_add_one :
      L ^ (r - 1) / (3 * ((r : ℝ) * Real.log Y) ^ r) + 1 ≤ (Ikh.card : ℝ) := by
    have h1_le_sixth : 1 ≤ L ^ (r - 1) / (6 * ((r : ℝ) * Real.log Y) ^ r) :=
      (one_le_div (by positivity)).mpr h6_pow_le
    have hsplit : L ^ (r - 1) / (3 * ((r : ℝ) * Real.log Y) ^ r) +
        L ^ (r - 1) / (6 * ((r : ℝ) * Real.log Y) ^ r) =
        L ^ (r - 1) / (2 * ((r : ℝ) * Real.log Y) ^ r) := by
      field_simp [(pow_pos hrlogY_pos r).ne']; ring
    linarith
  have hcard_ge2 : 2 ≤ Ikh.card := by
    have hpos_third : 0 < L ^ (r - 1) / (3 * ((r : ℝ) * Real.log Y) ^ r) := by positivity
    have hgt1_nat : 1 < Ikh.card := by exact_mod_cast (by linarith : (1 : ℝ) < (Ikh.card : ℝ))
    omega
  rcases exists_adjacent_lt_div_card_sub_one (I := Ikh) hcard_ge2
      (fun m hm ↦ (Finset.mem_filter.mp hm).2) with ⟨a, ha_Ik, b, hb_Ik, hab, hdiff_lt⟩
  have ha_AX : a ∈ AX := (Finset.mem_filter.mp ha_Ik).1
  have hb_AX : b ∈ AX := (Finset.mem_filter.mp hb_Ik).1
  rcases hAX_mem a ha_AX with ⟨ha_gt_sq, _, ha_seq⟩
  rcases hAX_mem b hb_AX with ⟨_, hb_le_X, hb_seq⟩
  rcases (Nat.mem_smoothSeqSet_iff_exists_smoothSeq hy2).mp ha_seq with ⟨i, hi, hi_eq⟩
  rcases (Nat.mem_smoothSeqSet_iff_exists_smoothSeq hy2).mp hb_seq with ⟨i', _, hi'_eq⟩
  have hii' : i + 1 ≤ i' := by
    have hlt_seq : Nat.smoothSeq y i < Nat.smoothSeq y i' := by omega
    exact (Nat.strictMono_smoothSeq hy2).lt_iff_lt.mp hlt_seq
  have hsucc_le_b : Nat.smoothSeq y (i + 1) ≤ b :=
    ((Nat.strictMono_smoothSeq hy2).monotone hii').trans_eq hi'_eq
  set ni := Nat.smoothSeq y i
  have hni_eq_a : ni = a := hi_eq
  have hni_gt_sq : Real.sqrt X < (ni : ℝ) := hni_eq_a.symm ▸ ha_gt_sq
  have hsucc_le_X : (Nat.smoothSeq y (i + 1) : ℝ) ≤ X :=
    (by exact_mod_cast hsucc_le_b : (Nat.smoothSeq y (i + 1) : ℝ) ≤ b).trans hb_le_X
  refine ⟨i, hi, hni_gt_sq, hsucc_le_X, ?_⟩
  have hni_gt_div : X / (2 : ℝ) ^ h < (ni : ℝ) :=
    hni_eq_a.symm ▸ (Finset.mem_filter.mp ha_Ik).2.1
  have hni_le_X : (ni : ℝ) ≤ X := by
    have hlt : (ni : ℝ) < (Nat.smoothSeq y (i + 1) : ℝ) := by
      exact_mod_cast Nat.strictMono_smoothSeq hy2 (Nat.lt_succ_self i)
    exact hlt.le.trans hsucc_le_X
  have hni_pos : 0 < (ni : ℝ) := by linarith
  have hlen_eq : X / (2 : ℝ) ^ (h - 1) - X / (2 : ℝ) ^ h = X / (2 : ℝ) ^ h := by
    have hh_eq : h = h - 1 + 1 := by omega
    conv_lhs => arg 2; rw [hh_eq, _root_.pow_succ']
    conv_rhs => rw [hh_eq, _root_.pow_succ']
    field_simp
    ring
  rw [hlen_eq] at hdiff_lt
  have hM1_ge : L ^ (r - 1) / (3 * ((r : ℝ) * Real.log Y) ^ r) ≤
      ((Ikh.card - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ Ikh.card), Nat.cast_one]
    linarith
  have hgap_step1 : (Nat.smoothSeq y (i + 1) : ℝ) - ni <
      3 * ((ni : ℝ) / L ^ (r - 1)) * ((r : ℝ) * Real.log Y) ^ r := by
    have hsub_le_ba : (Nat.smoothSeq y (i + 1) : ℝ) - ni ≤ (b : ℝ) - a := by
      have h1 : (Nat.smoothSeq y (i + 1) : ℝ) ≤ b := by exact_mod_cast hsucc_le_b
      have h2 : (ni : ℝ) = a := by exact_mod_cast hni_eq_a
      linarith
    have hdiv_le : (X / (2 : ℝ) ^ h) / ((Ikh.card - 1 : ℕ) : ℝ) ≤
        (ni : ℝ) / (L ^ (r - 1) / (3 * ((r : ℝ) * Real.log Y) ^ r)) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hM1_ge).trans ?_
      exact div_le_div_of_nonneg_right hni_gt_div.le (by positivity)
    have hsimp_rhs : (ni : ℝ) / (L ^ (r - 1) / (3 * ((r : ℝ) * Real.log Y) ^ r)) =
        3 * ((ni : ℝ) / L ^ (r - 1)) * ((r : ℝ) * Real.log Y) ^ r := by
      field_simp [(pow_pos hL_pos (r - 1)).ne', (pow_pos hrlogY_pos r).ne']
    exact (hsub_le_ba.trans_lt hdiff_lt).trans_le (hdiv_le.trans_eq hsimp_rhs)
  set r' := Nat.primeCounting ⌊y (Real.sqrt ni)⌋₊
  set s := Nat.primeCounting ⌊y ni⌋₊
  have hy_sqni_le_Y : y (Real.sqrt ni) ≤ Y :=
    hy_mono (show (0 : ℝ) < Real.sqrt ni by positivity)
      (show (0 : ℝ) < Real.sqrt X by positivity) (Real.sqrt_le_sqrt hni_le_X)
  have hY_le_yni : Y ≤ y ni :=
    hy_mono (show (0 : ℝ) < Real.sqrt X by positivity) hni_pos hni_gt_sq.le
  have hr'_le_r : r' ≤ r := Nat.monotone_primeCounting (Nat.floor_mono hy_sqni_le_Y)
  have hr_le_s : r ≤ s := Nat.monotone_primeCounting (Nat.floor_mono hY_le_yni)
  have hlog_ni_gt1 : 1 < Real.log (ni : ℝ) := by
    have h4 : Real.exp 1 < 4 := exp_one_lt_three.trans (by norm_num)
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (h4.trans_le (by linarith : (4 : ℝ) ≤ ni))
  have hlog_pow_le : (Real.log (ni : ℝ)) ^ (r' - 1) ≤ L ^ (r - 1) := by
    calc
      (Real.log (ni : ℝ)) ^ (r' - 1) ≤ (Real.log (ni : ℝ)) ^ (r - 1) :=
        pow_le_pow_right₀ hlog_ni_gt1.le (by omega)
      _ ≤ L ^ (r - 1) :=
        pow_le_pow_left₀ (by linarith) (Real.log_le_log hni_pos hni_le_X) (r - 1)
  have hrY_le_sy : ((r : ℝ) * Real.log Y) ^ r ≤ ((s : ℝ) * Real.log (y ni)) ^ s := by
    have hr_le_sR : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hr_le_s
    have hbase : (r : ℝ) * Real.log Y ≤ (s : ℝ) * Real.log (y ni) :=
      mul_le_mul hr_le_sR (Real.log_le_log (by linarith) hY_le_yni)
        (by linarith) (Nat.cast_nonneg s)
    have hbase_ge1 : 1 ≤ (s : ℝ) * Real.log (y ni) := by
      have hrR_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
      have h1 : 1 ≤ (r : ℝ) * Real.log Y := by nlinarith
      exact h1.trans hbase
    calc
      ((r : ℝ) * Real.log Y) ^ r ≤ ((s : ℝ) * Real.log (y ni)) ^ r :=
        pow_le_pow_left₀ hrlogY_pos.le hbase r
      _ ≤ ((s : ℝ) * Real.log (y ni)) ^ s :=
        pow_le_pow_right₀ hbase_ge1 hr_le_s
  have hgap_eq22 : (Nat.smoothSeq y (i + 1) : ℝ) - ni <
      3 * ((ni : ℝ) / (Real.log (ni : ℝ)) ^ (r' - 1)) * ((s : ℝ) * Real.log (y ni)) ^ s := by
    refine hgap_step1.trans_le ?_
    have hdiv_ni : (ni : ℝ) / L ^ (r - 1) ≤ (ni : ℝ) / (Real.log (ni : ℝ)) ^ (r' - 1) :=
      div_le_div_of_nonneg_left hni_pos.le (pow_pos (by linarith) _) hlog_pow_le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv_ni (by norm_num)) hrY_le_sy
      (by positivity) (by positivity)
  have hexp_eq23 := three_mul_prod_pow_lt_exp_nine_mul (hy_ge ni hni_pos)
  have hassoc : 3 * ((ni : ℝ) / (Real.log (ni : ℝ)) ^ (r' - 1)) *
      ((s : ℝ) * Real.log (y ni)) ^ s =
      ((ni : ℝ) / (Real.log (ni : ℝ)) ^ (r' - 1)) *
        (3 * ((s : ℝ) * Real.log (y ni)) ^ s) := by ring
  rw [hassoc] at hgap_eq22
  calc
    (Nat.smoothSeq y (i + 1) : ℝ) - ni
      < ((ni : ℝ) / (Real.log (ni : ℝ)) ^ (r' - 1)) *
          (3 * ((s : ℝ) * Real.log (y ni)) ^ s) := hgap_eq22
    _ < ((ni : ℝ) / (Real.log (ni : ℝ)) ^ (r' - 1)) * Real.exp (9 * y ni) :=
        mul_lt_mul_of_pos_left hexp_eq23
          (_root_.div_pos hni_pos (pow_pos (zero_lt_one.trans hlog_ni_gt1) _))
    _ = (ni : ℝ) * Real.exp (9 * y ni) / (Real.log (ni : ℝ)) ^ (r' - 1) :=
        div_mul_eq_mul_div _ _ _

/-! ### Section 3: Theorem 1 Upper Bound (`\label{7}`) -/

/-- **Uniform upper bound on smooth-sequence consecutive gaps**: there exists an absolute constant
$c_1 > 0$ such that for every function $y : \mathbb{R} \to \mathbb{R}$ that is nondecreasing on
$(0, \infty)$ with $y(x) \ge 3$ for all $x > 0$, infinitely many indices $i \ge 1$ satisfy
$$n_{i + 1} - n_i < \frac{n_i \exp(c_1 y(n_i))}{(\log n_i)^{r - 1}},
  \qquad r = \pi\bigl(\lfloor y(\sqrt{n_i}) \rfloor_+\bigr).$$ -/
theorem exists_uniform_infinite_smoothSeq_gap_upper_bound :
    ∃ c₁ > 0, ∀ (y : ℝ → ℝ),
      MonotoneOn y (Set.Ioi 0) →
      (∀ x > 0, 3 ≤ y x) →
      {i : ℕ | 1 ≤ i ∧
        (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i <
          (Nat.smoothSeq y i : ℝ) * Real.exp (c₁ * y (Nat.smoothSeq y i)) /
            (Real.log (Nat.smoothSeq y i)) ^
              (Nat.primeCounting ⌊y (Real.sqrt (Nat.smoothSeq y i))⌋₊ - 1)}.Infinite := by
  refine ⟨9, by norm_num, fun y hy_mono hy_ge ↦ ?_⟩
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  set X := max (Real.exp ((30000 : ℝ) ^ 2)) (((Nat.smoothSeq y N + 1 : ℕ) : ℝ) ^ 2)
  have hX_ge : Real.exp ((30000 : ℝ) ^ 2) ≤ X := le_max_left _ _
  have hX_sq : (((Nat.smoothSeq y N + 1 : ℕ) : ℝ) ^ 2) ≤ X := le_max_right _ _
  have hex : ∃ i : ℕ, 1 ≤ i ∧ Real.sqrt X < (Nat.smoothSeq y i : ℝ) ∧
      (Nat.smoothSeq y (i + 1) : ℝ) ≤ X ∧
      (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i <
        (Nat.smoothSeq y i : ℝ) * Real.exp (9 * y (Nat.smoothSeq y i)) /
          (Real.log (Nat.smoothSeq y i)) ^
            (Nat.primeCounting ⌊y (Real.sqrt (Nat.smoothSeq y i))⌋₊ - 1) := by
    by_cases hcase : (Real.log X) ^ ((1 : ℝ) / 4) < y (Real.sqrt X)
    · exact exists_gap_upper_bound_case_large hy_mono hy_ge
        ((Real.exp_le_exp.mpr (by norm_num : (16 : ℝ) ≤ (30000 : ℝ) ^ 2)).trans hX_ge) hcase
    · push Not at hcase
      exact exists_gap_upper_bound_case_small hy_mono hy_ge hX_ge hcase
  rcases hex with ⟨i, hi1, hni_gt, _, hgap⟩
  have hsqrt_ge : ((Nat.smoothSeq y N + 1 : ℕ) : ℝ) ≤ Real.sqrt X := by
    calc
      ((Nat.smoothSeq y N + 1 : ℕ) : ℝ)
        = Real.sqrt (((Nat.smoothSeq y N + 1 : ℕ) : ℝ) ^ 2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hX_sq
  have hlt_seq : Nat.smoothSeq y N < Nat.smoothSeq y i := by
    have hltR : ((Nat.smoothSeq y N + 1 : ℕ) : ℝ) < (Nat.smoothSeq y i : ℝ) :=
      hsqrt_ge.trans_lt hni_gt
    have hle_nat : Nat.smoothSeq y N + 1 ≤ Nat.smoothSeq y i := by exact_mod_cast hltR.le
    omega
  exact ⟨i, ⟨hi1, hgap⟩, (Nat.strictMono_smoothSeq hy2).lt_iff_lt.mp hlt_seq⟩

/-- **Upper bound on smooth-sequence consecutive gaps**: for every function
$y : \mathbb{R} \to \mathbb{R}$ that is nondecreasing on $(0, \infty)$ with $y(x) \ge 3$ for all
$x > 0$, there exists $c_1 > 0$ such that infinitely many indices $i \ge 1$ satisfy
$$n_{i + 1} - n_i < \frac{n_i \exp(c_1 y(n_i))}{(\log n_i)^{r - 1}},
  \qquad r = \pi\bigl(\lfloor y(\sqrt{n_i}) \rfloor_+\bigr).$$ -/
theorem exists_infinite_smoothSeq_gap_upper_bound
    (y : ℝ → ℝ) (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x) :
    ∃ c₁ > 0,
      {i : ℕ | 1 ≤ i ∧
        (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i <
          (Nat.smoothSeq y i : ℝ) * Real.exp (c₁ * y (Nat.smoothSeq y i)) /
            (Real.log (Nat.smoothSeq y i)) ^
              (Nat.primeCounting ⌊y (Real.sqrt (Nat.smoothSeq y i))⌋₊ - 1)}.Infinite := by
  obtain ⟨c₁, hc₁, h⟩ := exists_uniform_infinite_smoothSeq_gap_upper_bound
  exact ⟨c₁, hc₁, h y hy_mono hy_ge⟩

/-- Consecutive-gap upper bound transported to any $1$-indexed strictly increasing enumeration $n$
satisfying `Nat.IsSmoothSeq y n`, where $y : \mathbb{R} \to \mathbb{R}$ is nondecreasing on
$(0, \infty)$ with $y(x) \ge 3$ for all $x > 0$: there exists $c_1 > 0$ such that infinitely many
$i \ge 1$ satisfy
$n_{i + 1} - n_i < n_i \exp(c_1 y(n_i)) / (\log n_i)^{\pi(\lfloor y(\sqrt{n_i}) \rfloor_+) - 1}$. -/
theorem exists_infinite_isSmoothSeq_gap_upper_bound
    {y : ℝ → ℝ} {n : ℕ → ℕ} (hy_mono : MonotoneOn y (Set.Ioi 0))
    (hy_ge : ∀ x > 0, 3 ≤ y x) (hn : Nat.IsSmoothSeq y n) :
    ∃ c₁ > 0,
      {i : ℕ | 1 ≤ i ∧
        (n (i + 1) : ℝ) - n i <
          (n i : ℝ) * Real.exp (c₁ * y (n i)) /
            (Real.log (n i)) ^
              (Nat.primeCounting ⌊y (Real.sqrt (n i))⌋₊ - 1)}.Infinite := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  obtain ⟨c₁, hc₁, hinf⟩ := exists_infinite_smoothSeq_gap_upper_bound y hy_mono hy_ge
  refine ⟨c₁, hc₁, Set.Infinite.mono ?_ hinf⟩
  rintro i ⟨hi1, hgap⟩
  refine ⟨hi1, ?_⟩
  rw [hn.eq_smoothSeq hy2 hi1, hn.eq_smoothSeq hy2 (by omega : 1 ≤ i + 1)]
  exact hgap

/-! ### Section 1: Tijdeman's Constant-Threshold Optimality Upper Bound -/

/-- **Tijdeman's optimality upper bound**: for any constant smoothness bound $y_0 \ge 3$ and any
real exponent $c < \pi(\lfloor y_0 \rfloor_+) - 1$, infinitely many indices $i$ of the
$y_0$-smooth sequence $(n_i)_{i = 1}^\infty$ satisfy $n_i \ge 3$ and
$$n_{i + 1} - n_i < \frac{n_i}{(\log n_i)^c}.$$ -/
theorem infinite_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one
    {y₀ c : ℝ} (hy₀ : 3 ≤ y₀) (hc : c < (Nat.primeCounting ⌊y₀⌋₊ : ℝ) - 1) :
    {i : ℕ | 3 ≤ Nat.smoothSeq (fun _ ↦ y₀) i ∧
      (Nat.smoothSeq (fun _ ↦ y₀) (i + 1) : ℝ) - Nat.smoothSeq (fun _ ↦ y₀) i <
        (Nat.smoothSeq (fun _ ↦ y₀) i : ℝ) /
          (Real.log (Nat.smoothSeq (fun _ ↦ y₀) i)) ^ c}.Infinite := by
  let y : ℝ → ℝ := fun _ ↦ y₀
  have hy_ge : ∀ x > 0, 3 ≤ y x := fun _ _ ↦ hy₀
  have hy2 : ∀ x > 0, 2 ≤ y x := fun _ _ ↦ by linarith
  obtain ⟨c₁, _, hinf⟩ := exists_infinite_smoothSeq_gap_upper_bound y monotoneOn_const hy_ge
  set r := Nat.primeCounting ⌊y₀⌋₊
  have hr_ge2 : 2 ≤ r := two_le_primeCounting_floor hy₀
  have hr_sub_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  set δ := ((r - 1 : ℕ) : ℝ) - c
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  set B := max (3 : ℝ) (Real.exp (max 1 ((Real.exp (c₁ * y₀)) ^ (1 / δ))))
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  rcases hinf.exists_gt (max N ⌊B⌋₊) with ⟨i, ⟨_, hgap⟩, hi_gt⟩
  have hN_lt : N < i := (le_max_left N ⌊B⌋₊).trans_lt hi_gt
  have hfl_lt : ⌊B⌋₊ < Nat.smoothSeq y i :=
    ((le_max_right N ⌊B⌋₊).trans_lt hi_gt).trans_le (Nat.le_smoothSeq hy2 i)
  have hB_lt : B < (Nat.smoothSeq y i : ℝ) := Nat.lt_of_floor_lt hfl_lt
  set ni := Nat.smoothSeq y i
  have h3_lt_ni : (3 : ℝ) < (ni : ℝ) := (le_max_left _ _).trans_lt hB_lt
  have hni_ge3 : 3 ≤ ni := by
    have hlt_nat : 3 < ni := by exact_mod_cast h3_lt_ni
    omega
  have hexp_lt_ni : Real.exp (max 1 ((Real.exp (c₁ * y₀)) ^ (1 / δ))) < (ni : ℝ) :=
    (le_max_right _ _).trans_lt hB_lt
  have hlog_gt_max : max 1 ((Real.exp (c₁ * y₀)) ^ (1 / δ)) < Real.log (ni : ℝ) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt_ni
  have hlog_pos : 0 < Real.log (ni : ℝ) :=
    zero_lt_one.trans ((le_max_left _ _).trans_lt hlog_gt_max)
  have hexp_lt_rpow : Real.exp (c₁ * y₀) < (Real.log (ni : ℝ)) ^ δ := by
    have hlt_base : (Real.exp (c₁ * y₀)) ^ (1 / δ) < Real.log (ni : ℝ) :=
      (le_max_right _ _).trans_lt hlog_gt_max
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt_base hδ_pos
    rw [← Real.rpow_mul (Real.exp_pos _).le, one_div_mul_cancel hδ_pos.ne',
      Real.rpow_one] at hrpow
    exact hrpow
  have hpow_split : ((Real.log (ni : ℝ)) ^ (r - 1) : ℝ) =
      (Real.log (ni : ℝ)) ^ δ * (Real.log (ni : ℝ)) ^ c := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hlog_pos]
    congr 1
    dsimp [δ]
    ring
  have hni_pos : 0 < (ni : ℝ) := by linarith
  refine ⟨i, ⟨hni_ge3, ?_⟩, hN_lt⟩
  refine hgap.trans ?_
  change (ni : ℝ) * Real.exp (c₁ * y₀) / (Real.log (ni : ℝ)) ^ (r - 1) <
    (ni : ℝ) / (Real.log (ni : ℝ)) ^ c
  rw [hpow_split, ← div_div, mul_div_assoc]
  have hfrac_lt1 : Real.exp (c₁ * y₀) / (Real.log (ni : ℝ)) ^ δ < 1 :=
    (div_lt_one (Real.rpow_pos_of_pos hlog_pos δ)).mpr hexp_lt_rpow
  have hmul_lt : (ni : ℝ) * (Real.exp (c₁ * y₀) / (Real.log (ni : ℝ)) ^ δ) < (ni : ℝ) := by
    simpa using mul_lt_mul_of_pos_left hfrac_lt1 hni_pos
  exact div_lt_div_of_pos_right hmul_lt (Real.rpow_pos_of_pos hlog_pos c)

/-- Arbitrarily-large-term formulation of Tijdeman's optimality remark: for any $y_0 \ge 3$,
any $c < \pi(\lfloor y_0 \rfloor_+) - 1$, and any bound $M \in \mathbb{N}$, there exists $i \ge 1$
such that $n_i > M$, $n_i \ge 3$, and $n_{i + 1} - n_i < n_i / (\log n_i)^c$. -/
theorem forall_exists_gt_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one
    {y₀ c : ℝ} (hy₀ : 3 ≤ y₀) (hc : c < (Nat.primeCounting ⌊y₀⌋₊ : ℝ) - 1) (M : ℕ) :
    ∃ i ≥ 1, M < Nat.smoothSeq (fun _ ↦ y₀) i ∧ 3 ≤ Nat.smoothSeq (fun _ ↦ y₀) i ∧
      (Nat.smoothSeq (fun _ ↦ y₀) (i + 1) : ℝ) - Nat.smoothSeq (fun _ ↦ y₀) i <
        (Nat.smoothSeq (fun _ ↦ y₀) i : ℝ) /
          (Real.log (Nat.smoothSeq (fun _ ↦ y₀) i)) ^ c := by
  have hy2 : ∀ x > 0, 2 ≤ (fun _ : ℝ ↦ y₀) x := fun _ _ ↦ by linarith
  have hinf := infinite_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one hy₀ hc
  rcases hinf.exists_gt (max 1 M) with ⟨i, ⟨hni3, hgap⟩, hi_gt⟩
  have hi1 : 1 ≤ i := (le_max_left 1 M).trans hi_gt.le
  have hM_lt : M < Nat.smoothSeq (fun _ ↦ y₀) i :=
    ((le_max_right 1 M).trans_lt hi_gt).trans_le (Nat.le_smoothSeq hy2 i)
  exact ⟨i, hi1, hM_lt, hni3, hgap⟩

/-- Abstract `Nat.IsSmoothSeq` version of Tijdeman's constant-threshold optimality bound. -/
theorem infinite_isSmoothSeq_const_gap_lt_of_lt_primeCounting_sub_one
    {y₀ c : ℝ} {n : ℕ → ℕ} (hy₀ : 3 ≤ y₀) (hc : c < (Nat.primeCounting ⌊y₀⌋₊ : ℝ) - 1)
    (hn : Nat.IsSmoothSeq (fun _ ↦ y₀) n) :
    {i : ℕ | 1 ≤ i ∧ 3 ≤ n i ∧
      (n (i + 1) : ℝ) - n i < (n i : ℝ) / (Real.log (n i)) ^ c}.Infinite := by
  have hy2 : ∀ x > 0, 2 ≤ (fun _ : ℝ ↦ y₀) x := fun _ _ ↦ by linarith
  have hinf := infinite_smoothSeq_const_gap_lt_of_lt_primeCounting_sub_one hy₀ hc
  refine Set.Infinite.mono ?_ hinf
  rintro i ⟨hni3, hgap⟩
  have hi1 : 1 ≤ i := by
    rcases eq_or_ne i 0 with rfl | hne
    · simp at hni3
    · omega
  refine ⟨hi1, ?_, ?_⟩
  · rwa [hn.eq_smoothSeq hy2 hi1]
  · rw [hn.eq_smoothSeq hy2 hi1, hn.eq_smoothSeq hy2 (by omega : 1 ≤ i + 1)]
    exact hgap

end Nat
