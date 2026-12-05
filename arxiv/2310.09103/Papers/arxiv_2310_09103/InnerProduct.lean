module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wu, Guangwu Xu, "Qin's Algorithm,
   Continued Fractions and 2-dimensional Lattices", arXiv:2310.09103,
   https://arxiv.org/abs/2310.09103v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09103.Lattice

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inner Products of s-States and Worked Example $\Lambda(38887, 41130)$

Formalization of the inner-product recursion (Proposition 4.2), monotonicity and sign-change
analysis (including the sharp sign-change repair and counterexample for strict sign change),
positivity of the final inner product in the nontrivial case, and the worked example
$\Lambda(38887, 41130)$ from Section 4 of Han Wu and Guangwu Xu, *Qin's Algorithm, Continued
Fractions and 2-dimensional Lattices* (`arXiv:2310.09103v3`), under standard Lean axioms.

## Main declarations

- **Inner product of s-state row vectors**: `qinInner`, `qinInner_def`,
  `inner_sStateVec_eq_qinInner`, `qinInner_zero`, `qinInner_zero_neg`.
- **Recursion and strict monotonicity (Proposition 4.2)**: `qinInner_step_int`,
  `qinInner_step_real`, `qinInner_lt_succ`, `qinInner_strictMono`.
- **Final positivity, sign change, and counterexample**: `qinInner_final_pos_of_not_shortest`,
  `qinInner_final_pos_of_sStateVec1_not_shortest`, `exists_qinInner_sign_change_and_min_abs`,
  `exists_qinInner_strict_sign_change_and_min_abs`, `not_strict_sign_change_two_five`.
- **Worked example $\Lambda(38887, 41130)$**: `example_params`, `example_qinSteps`,
  `example_sStates_and_inner`, `example_shortestVector`, `example_secondShortestVector`.

## Source correspondence

From `QinAlgoirthmAndConsequences.tex` (`arXiv:2310.09103v3`),
Section 4:
- **Inner product definition** ($\mathcal{I}_k$, lines 1294–1304): `qinInner`,
  `inner_sStateVec_eq_qinInner`.
- **Proposition 4.2** (`\label{prop:Inner}`, lines 1308–1326): `qinInner_step_int`,
  `qinInner_step_real`, `qinInner_lt_succ`, `qinInner_strictMono`.
- **Final inner product positivity** ($\mathcal{I}_N > 0$ when $(a^{-1}, -1)$ is not shortest,
  lines 1411–1469): `qinInner_final_pos_of_not_shortest`,
  `qinInner_final_pos_of_sStateVec1_not_shortest`.
- **Sign change and minimum $|\mathcal{I}_k|$** (lines 1471–1476):
  `exists_qinInner_sign_change_and_min_abs`, `exists_qinInner_strict_sign_change_and_min_abs`,
  `not_strict_sign_change_two_five`.
- **Worked example $\Lambda(38887, 41130)$** (lines 1509–1545): `example_params`,
  `example_qinSteps`, `example_sStates_and_inner`, `example_shortestVector`,
  `example_secondShortestVector`.

## Formalization notes

In Section 4 (lines 1471–1474 of `QinAlgoirthmAndConsequences.tex`), the paper asserts that
$\mathcal{I}_0 < 0$ and $\mathcal{I}_N > 0$ imply the existence of $k_0$ with strict
inequalities $\mathcal{I}_{k_0} < 0$ and $\mathcal{I}_{k_0 + 1} > 0$. This fails when
$\mathcal{I}_k = 0$ at an intermediate step; `not_strict_sign_change_two_five` exhibits the
counterexample $(a, m) = (2, 5)$ with $N = 2$, $\mathcal{I}_0 = -10$, $\mathcal{I}_1 = 0$,
$\mathcal{I}_2 = 5$, and $(a^{-1}, -1) = (3, -1)$ not shortest. The sharp statement holds with
$\mathcal{I}_{k_0} \le 0 < \mathcal{I}_{k_0 + 1}$ (`exists_qinInner_sign_change_and_min_abs`),
and with strict inequality when $\mathcal{I}_k \ne 0$ for all $k \le N$
(`exists_qinInner_strict_sign_change_and_min_abs`).
-/

public section

namespace Papers.arxiv_2310_09103

/-! ### 1. Inner product $\mathcal{I}_k$ and Proposition 4.2 -/

/-- The integer inner product
$\mathcal{I}_k = \langle \widehat{v_1}^{(k)}, \widehat{v_2}^{(k)} \rangle
= x_{11}^{(k)} x_{21}^{(k)} - x_{12}^{(k)} x_{22}^{(k)}$
of the two row vectors of the `k`-th s-state $\widehat{\mathcal{X}_k}$. -/
def qinInner (a m k : ℕ) : ℤ :=
  (qinState a m k 0 0 : ℤ) * qinState a m k 1 0 -
    (qinState a m k 0 1 : ℤ) * qinState a m k 1 1

/-- Definitional unfolding of `qinInner`. -/
theorem qinInner_def (a m k : ℕ) :
    qinInner a m k =
      (qinState a m k 0 0 : ℤ) * qinState a m k 1 0 -
        (qinState a m k 0 1 : ℤ) * qinState a m k 1 1 := by rfl

/-- The Euclidean inner product of the two row vectors of $\widehat{\mathcal{X}_k}$ equals
`qinInner a m k`. -/
theorem inner_sStateVec_eq_qinInner (a m k : ℕ) :
    @inner ℝ _ _ (sStateVec1 a m k) (sStateVec2 a m k) = (qinInner a m k : ℝ) := by
  rw [sStateVec1_def, sStateVec2_def, inner_intVec2, qinInner_def]
  push_cast
  ring

/-- Initial inner product $\mathcal{I}_0 = -a m$. -/
@[simp]
theorem qinInner_zero (a m : ℕ) : qinInner a m 0 = -(a : ℤ) * m := by
  simp [qinInner_def]

/-- For positive parameters `a` and `m`, the initial inner product $\mathcal{I}_0$ is strictly
negative. -/
theorem qinInner_zero_neg {a m : ℕ} (ha : 0 < a) (hm : 0 < m) : qinInner a m 0 < 0 := by
  rw [qinInner_zero]
  have ha' : (0 : ℤ) < a := Nat.cast_pos.mpr ha
  have hm' : (0 : ℤ) < m := Nat.cast_pos.mpr hm
  nlinarith

/-- Integer form of the s-state inner-product recursion: for $1 \le k \le N$,
$\mathcal{I}_k = \mathcal{I}_{k-1} + q_k ((x_{11}^{(k)})^2 + (x_{12}^{(k)})^2)$ for odd `k`, and
$\mathcal{I}_k = \mathcal{I}_{k-1} + q_k ((x_{21}^{(k)})^2 + (x_{22}^{(k)})^2)$ for even `k`. -/
theorem qinInner_step_int {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    (Odd k → qinInner a m k = qinInner a m (k - 1) +
        (qinQuot a m k : ℤ) *
          ((qinState a m k 0 0 : ℤ) ^ 2 + (qinState a m k 0 1 : ℤ) ^ 2)) ∧
      (Even k → qinInner a m k = qinInner a m (k - 1) +
        (qinQuot a m k : ℤ) *
          ((qinState a m k 1 0 : ℤ) ^ 2 + (qinState a m k 1 1 : ℤ) ^ 2)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.add_sub_cancel]
  have hjN : j < qinSteps a m ha hm hcop := by omega
  have hpos := qinState_pos_entries ha hm hcop hjN.le
  constructor
  · intro hodd
    have hj_e : Even j := by
      rcases Nat.even_or_odd j with he | ho
      · exact he
      · exact absurd hodd (Nat.not_odd_iff_even.mpr ho.add_one)
    obtain ⟨hq, hst⟩ := qinState_step_even_eq ha hm hcop hjN hj_e
    have hdiv := (leastPosDiv_spec hpos.2.2.1 hpos.2.1).2.2
    have hqmul : qinQuot a m (j + 1) * qinState a m j 0 1 ≤ qinState a m j 1 1 := by
      rw [hq]; nlinarith
    have hrem : leastPosRem (qinState a m j 1 1) (qinState a m j 0 1) =
        qinState a m j 1 1 - qinQuot a m (j + 1) * qinState a m j 0 1 := by
      rw [leastPosRem_def, hq]
    rw [qinInner_def, qinInner_def, hst, hrem]
    simp only [mat2_00, mat2_01, mat2_10, mat2_11]
    push_cast [hqmul]
    ring
  · intro heven
    have hj_o : Odd j := by
      rcases Nat.even_or_odd j with he | ho
      · exact absurd heven (Nat.not_even_iff_odd.mpr he.add_one)
      · exact ho
    obtain ⟨hq, hst⟩ := qinState_step_odd_eq ha hm hcop hjN hj_o
    have hdiv := (leastPosDiv_spec hpos.2.1 hpos.2.2.1).2.2
    have hqmul : qinQuot a m (j + 1) * qinState a m j 1 1 ≤ qinState a m j 0 1 := by
      rw [hq]; nlinarith
    have hrem : leastPosRem (qinState a m j 0 1) (qinState a m j 1 1) =
        qinState a m j 0 1 - qinQuot a m (j + 1) * qinState a m j 1 1 := by
      rw [leastPosRem_def, hq]
    rw [qinInner_def, qinInner_def, hst, hrem]
    simp only [mat2_00, mat2_01, mat2_10, mat2_11]
    push_cast [hqmul]
    ring

/-- Real-norm form of the s-state inner-product recursion: for $1 \le k \le N$,
$\mathcal{I}_k = \mathcal{I}_{k-1} + q_k \|\widehat{v_1}^{(k)}\|^2$ if `k` is odd, and
$\mathcal{I}_k = \mathcal{I}_{k-1} + q_k \|\widehat{v_2}^{(k)}\|^2$ if `k` is even. -/
theorem qinInner_step_real {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    (Odd k → (qinInner a m k : ℝ) =
        (qinInner a m (k - 1) : ℝ) + (qinQuot a m k : ℝ) * ‖sStateVec1 a m k‖ ^ 2) ∧
      (Even k → (qinInner a m k : ℝ) =
        (qinInner a m (k - 1) : ℝ) + (qinQuot a m k : ℝ) * ‖sStateVec2 a m k‖ ^ 2) := by
  obtain ⟨hodd, heven⟩ := qinInner_step_int ha hm hcop hk1 hkN
  constructor
  · intro hk
    rw [norm_sStateVec1_sq]
    exact_mod_cast hodd hk
  · intro hk
    rw [norm_sStateVec2_sq]
    exact_mod_cast heven hk

/-- Each step `k < N` of Qin's algorithm strictly increases the s-state inner product. -/
theorem qinInner_lt_succ {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k < qinSteps a m ha hm hcop) :
    qinInner a m k < qinInner a m (k + 1) := by
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  have hkN : k + 1 ≤ qinSteps a m ha hm hcop := hk
  have hq : 1 ≤ qinQuot a m (k + 1) := one_le_qinQuot ha hm hcop hk1 hkN
  have hpos := qinState_pos_entries ha hm hcop hkN
  obtain ⟨hodd, heven⟩ := qinInner_step_int ha hm hcop hk1 hkN
  have hqZ : (1 : ℤ) ≤ qinQuot a m (k + 1) := by exact_mod_cast hq
  rcases Nat.even_or_odd (k + 1) with he | ho
  · have hstep := heven he
    simp only [Nat.add_sub_cancel] at hstep
    have h22 : (1 : ℤ) ≤ qinState a m (k + 1) 1 1 := by exact_mod_cast hpos.2.2.1
    nlinarith
  · have hstep := hodd ho
    simp only [Nat.add_sub_cancel] at hstep
    have h11 : (1 : ℤ) ≤ qinState a m (k + 1) 0 0 := by exact_mod_cast hpos.1
    nlinarith

/-- Strict monotonicity of the inner product sequence $\mathcal{I}_0 < \mathcal{I}_1 < \dots <
\mathcal{I}_N$. -/
theorem qinInner_strictMono {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {j k : ℕ} (hjk : j < k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    qinInner a m j < qinInner a m k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt
    · exact qinInner_lt_succ ha hm hcop hkN
    · exact (ih hlt (Nat.le_of_succ_le hkN)).trans (qinInner_lt_succ ha hm hcop hkN)

/-! ### 2. Positivity of $\mathcal{I}_N$, sign-change theorem, and counterexample -/

/-- If the final dual vector $(a^{-1} \bmod m, -1)$ is not a shortest vector of $\Lambda(a, m)$,
then the final s-state inner product $\mathcal{I}_N$ is strictly positive. -/
theorem qinInner_final_pos_of_not_shortest {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m)
    (hns : ¬ IsShortestVector a m (intVec2 (qinInverse a m ha hm hcop : ℤ) (-1))) :
    0 < qinInner a m (qinSteps a m ha hm hcop) := by
  set N := qinSteps a m ha hm hcop
  by_contra hle
  push Not at hle
  have hx12 : qinState a m N 0 1 = 1 := qinState_final_x12 ha hm hcop
  have hpos := qinState_pos_entries ha hm hcop le_rfl
  have hN1 : 1 ≤ N := qinSteps_pos ha hm hcop
  have hx21 : 1 ≤ qinState a m N 1 0 := hpos.2.2.2 hN1
  have hinv : qinState a m N 0 0 * qinState a m N 1 1 +
      qinState a m N 0 1 * qinState a m N 1 0 = m := qinInvariant ha hm hcop le_rfl
  rw [hx12, one_mul] at hinv
  have hinner : (qinState a m N 0 0 : ℤ) * qinState a m N 1 0 -
      (qinState a m N 1 1 : ℤ) ≤ 0 := by
    have h0 := hle
    rw [qinInner_def, hx12, Nat.cast_one, one_mul] at h0
    exact h0
  have hineq : qinState a m N 0 0 * qinState a m N 1 0 ≤ qinState a m N 1 1 := by
    have hZ : (qinState a m N 0 0 : ℤ) * qinState a m N 1 0 ≤ qinState a m N 1 1 := by linarith
    exact_mod_cast hZ
  have hsq : (qinInverse a m ha hm hcop) ^ 2 < m := by
    rw [qinInverse_def]
    change qinState a m N 0 0 ^ 2 < m
    have h1 : qinState a m N 0 0 ^ 2 * qinState a m N 1 0 ≤
        qinState a m N 0 0 * qinState a m N 1 1 := by
      have hmul := Nat.mul_le_mul_left (qinState a m N 0 0) hineq
      simpa [sq, mul_assoc] using hmul
    have h2 : qinState a m N 0 0 ^ 2 ≤ qinState a m N 0 0 ^ 2 * qinState a m N 1 0 :=
      Nat.le_mul_of_pos_right _ hx21
    omega
  exact hns (isShortestVector_dual_of_sq_lt ha hm hcop hsq)

/-- Corollary of `qinInner_final_pos_of_not_shortest` stated directly for `sStateVec1 a m N`. -/
theorem qinInner_final_pos_of_sStateVec1_not_shortest {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m)
    (hns : ¬ IsShortestVector a m (sStateVec1 a m (qinSteps a m ha hm hcop))) :
    0 < qinInner a m (qinSteps a m ha hm hcop) := by
  rw [sStateVec1_final ha hm hcop] at hns
  exact qinInner_final_pos_of_not_shortest ha hm hcop hns

/-- Sharp sign-change and minimum-magnitude theorem: when $\mathcal{I}_N > 0$, there exists an
index $k_0 < N$ where $\mathcal{I}_{k_0} \le 0 < \mathcal{I}_{k_0 + 1}$, and either
$|\mathcal{I}_{k_0}|$ or $|\mathcal{I}_{k_0 + 1}|$ attains the minimum of $|\mathcal{I}_k|$ over
all $0 \le k \le N$. -/
theorem exists_qinInner_sign_change_and_min_abs {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (hpos : 0 < qinInner a m (qinSteps a m ha hm hcop)) :
    ∃ k₀ < qinSteps a m ha hm hcop,
      qinInner a m k₀ ≤ 0 ∧ 0 < qinInner a m (k₀ + 1) ∧
        ((∀ k ≤ qinSteps a m ha hm hcop, |qinInner a m k₀| ≤ |qinInner a m k|) ∨
          (∀ k ≤ qinSteps a m ha hm hcop, |qinInner a m (k₀ + 1)| ≤ |qinInner a m k|)) := by
  set N := qinSteps a m ha hm hcop
  have hex : ∃ n : ℕ, 0 < qinInner a m n := ⟨N, hpos⟩
  set j := Nat.find hex
  have hj_pos : 0 < qinInner a m j := Nat.find_spec hex
  have hj_le_N : j ≤ N := Nat.find_min' hex hpos
  have hj_ne_zero : j ≠ 0 := by
    intro h0
    have hneg : qinInner a m 0 < 0 := qinInner_zero_neg (by omega) (by omega)
    rw [h0] at hj_pos
    omega
  obtain ⟨k₀, hk₀_eq⟩ := Nat.exists_eq_add_one_of_ne_zero hj_ne_zero
  have hk₀_lt : k₀ < N := by omega
  have hk₀_le : qinInner a m k₀ ≤ 0 := by
    by_contra hgt
    push Not at hgt
    exact absurd (Nat.find_min' hex hgt) (by omega)
  have hk₀1_pos : 0 < qinInner a m (k₀ + 1) := hk₀_eq ▸ hj_pos
  have hle_left : ∀ k ≤ k₀, |qinInner a m k₀| ≤ |qinInner a m k| := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · have hmono : qinInner a m k < qinInner a m k₀ :=
        qinInner_strictMono ha hm hcop hlt hk₀_lt.le
      rw [abs_of_nonpos hk₀_le, abs_of_neg (lt_of_lt_of_le hmono hk₀_le)]
      omega
  have hle_right : ∀ k, k₀ + 1 ≤ k → k ≤ N → |qinInner a m (k₀ + 1)| ≤ |qinInner a m k| := by
    intro k hk hkN
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · have hmono : qinInner a m (k₀ + 1) < qinInner a m k :=
        qinInner_strictMono ha hm hcop hlt hkN
      rw [abs_of_pos hk₀1_pos, abs_of_pos (lt_trans hk₀1_pos hmono)]
      omega
  refine ⟨k₀, hk₀_lt, hk₀_le, hk₀1_pos, ?_⟩
  rcases le_total |qinInner a m k₀| |qinInner a m (k₀ + 1)| with hcmp | hcmp
  · left
    intro k hkN
    rcases le_or_gt k k₀ with hk | hk
    · exact hle_left k hk
    · exact hcmp.trans (hle_right k hk hkN)
  · right
    intro k hkN
    rcases le_or_gt k k₀ with hk | hk
    · exact hcmp.trans (hle_left k hk)
    · exact hle_right k hk hkN

/-- Strict sign-change variant: when $\mathcal{I}_N > 0$ and no intermediate inner product
vanishes ($\mathcal{I}_k \ne 0$ for all $k \le N$), there exists $k_0 < N$ with
$\mathcal{I}_{k_0} < 0 < \mathcal{I}_{k_0 + 1}$ such that $|\mathcal{I}_{k_0}|$ or
$|\mathcal{I}_{k_0 + 1}|$ minimizes $|\mathcal{I}_k|$. -/
theorem exists_qinInner_strict_sign_change_and_min_abs {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (hpos : 0 < qinInner a m (qinSteps a m ha hm hcop))
    (hnonzero : ∀ k ≤ qinSteps a m ha hm hcop, qinInner a m k ≠ 0) :
    ∃ k₀ < qinSteps a m ha hm hcop,
      qinInner a m k₀ < 0 ∧ 0 < qinInner a m (k₀ + 1) ∧
        ((∀ k ≤ qinSteps a m ha hm hcop, |qinInner a m k₀| ≤ |qinInner a m k|) ∨
          (∀ k ≤ qinSteps a m ha hm hcop, |qinInner a m (k₀ + 1)| ≤ |qinInner a m k|)) := by
  obtain ⟨k₀, hk₀_lt, hk₀_le, hk₀1_pos, hmin⟩ :=
    exists_qinInner_sign_change_and_min_abs ha hm hcop hpos
  have hk₀_ne : qinInner a m k₀ ≠ 0 := hnonzero k₀ hk₀_lt.le
  exact ⟨k₀, hk₀_lt, lt_of_le_of_ne hk₀_le hk₀_ne, hk₀1_pos, hmin⟩

private theorem qinSteps_eq_of_trace {a m n : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (hfinal : qinState a m n 0 1 = 1)
    (hprev : ∀ k < n, qinState a m k 0 1 ≠ 1) :
    qinSteps a m ha hm hcop = n := by
  set N := qinSteps a m ha hm hcop
  rcases lt_trichotomy N n with hlt | heq | hgt
  · exact absurd (qinState_final_x12 ha hm hcop) (hprev N hlt)
  · exact heq
  · exact absurd hfinal (qinState_x12_ne_one_of_lt ha hm hcop hgt)

private theorem two_five_state_0 : qinState 2 5 0 = mat2 1 2 0 5 := by
  rw [qinState_zero, qinInit_def]

private theorem two_five_state_1 : qinState 2 5 1 = mat2 1 2 2 1 := by
  rw [qinState_succ, two_five_state_0, mat2_01, ite_eq_right (by decide : (2 : ℕ) ≠ 1),
    qinStep_of_gt (by simp)]
  simp [leastPosQuot_def, leastPosRem_def]

private theorem two_five_state_2 : qinState 2 5 2 = mat2 3 1 2 1 := by
  rw [qinState_succ, two_five_state_1, mat2_01, ite_eq_right (by decide : (2 : ℕ) ≠ 1),
    qinStep_of_lt (by simp)]
  simp [leastPosQuot_def, leastPosRem_def]

/-- Counterexample showing that strict sign change $\mathcal{I}_{k_0} < 0 < \mathcal{I}_{k_0 + 1}$
fails in general under all standing assumptions: for $(a, m) = (2, 5)$ we have $N = 2$,
$\mathcal{I}_0 = -10$, $\mathcal{I}_1 = 0$, $\mathcal{I}_2 = 5 > 0$, and $(a^{-1}, -1) = (3, -1)$
is not a shortest vector of $\Lambda(2, 5)$, yet no $k_0 < N$ satisfies
$\mathcal{I}_{k_0} < 0 < \mathcal{I}_{k_0 + 1}$. -/
theorem not_strict_sign_change_two_five :
    ∃ (ha : 1 < 2) (hm : 2 < 5) (hcop : Nat.Coprime 2 5),
      qinSteps 2 5 ha hm hcop = 2 ∧
      qinInner 2 5 0 = -10 ∧
      qinInner 2 5 1 = 0 ∧
      qinInner 2 5 2 = 5 ∧
      ¬ IsShortestVector 2 5 (intVec2 (qinInverse 2 5 ha hm hcop : ℤ) (-1)) ∧
      ¬ ∃ k₀ < qinSteps 2 5 ha hm hcop,
        qinInner 2 5 k₀ < 0 ∧ 0 < qinInner 2 5 (k₀ + 1) := by
  have ha : 1 < 2 := by decide
  have hm : 2 < 5 := by decide
  have hcop : Nat.Coprime 2 5 := by decide
  have hN : qinSteps 2 5 ha hm hcop = 2 := by
    refine qinSteps_eq_of_trace ha hm hcop (by simp [two_five_state_2]) ?_
    intro k hk
    interval_cases k
    · simp
    · simp [two_five_state_1]
  have hI0 : qinInner 2 5 0 = -10 := by simp [qinInner_def]
  have hI1 : qinInner 2 5 1 = 0 := by simp [qinInner_def, two_five_state_1]
  have hI2 : qinInner 2 5 2 = 5 := by simp [qinInner_def, two_five_state_2]
  have hinv : qinInverse 2 5 ha hm hcop = 3 := by
    rw [qinInverse_def, hN, two_five_state_2, mat2_00]
  have hns : ¬ IsShortestVector 2 5 (intVec2 (qinInverse 2 5 ha hm hcop : ℤ) (-1)) := by
    rw [hinv, isShortestVector_iff_forall_le (by decide : 0 < 5)]
    rintro ⟨_, _, hmin⟩
    have hw_mem : intVec2 1 (-2) ∈ qinLattice 2 5 := by
      rw [intVec2_mem_qinLattice_iff]
      norm_num
    have hw_ne : intVec2 1 (-2) ≠ 0 := intVec2_ne_zero_iff.mpr (Or.inl one_ne_zero)
    have hle := hmin (intVec2 1 (-2)) hw_mem hw_ne
    have hsq1 : ‖intVec2 (3 : ℕ) (-1)‖ ^ 2 = 10 := by rw [norm_intVec2_sq]; norm_num
    have hsq2 : ‖intVec2 1 (-2)‖ ^ 2 = 5 := by rw [norm_intVec2_sq]; norm_num
    nlinarith [norm_nonneg (intVec2 (3 : ℕ) (-1)), norm_nonneg (intVec2 1 (-2))]
  have hnostrict : ¬ ∃ k₀ < qinSteps 2 5 ha hm hcop,
      qinInner 2 5 k₀ < 0 ∧ 0 < qinInner 2 5 (k₀ + 1) := by
    rw [hN]
    rintro ⟨k₀, hk₀, hneg, hpos⟩
    interval_cases k₀
    · simp only [zero_add] at hpos; omega
    · omega
  exact ⟨ha, hm, hcop, hN, hI0, hI1, hI2, hns, hnostrict⟩

/-! ### 3. Worked example $\Lambda(38887, 41130)$ -/

/-- Parameter validity for the worked example $\Lambda(38887, 41130)$. -/
theorem example_params : 1 < 38887 ∧ 38887 < 41130 ∧ Nat.Coprime 38887 41130 := by
  refine ⟨by decide, by decide, ?_⟩
  norm_num

private theorem example_state_0 : qinState 38887 41130 0 = mat2 1 38887 0 41130 := by
  rw [qinState_zero, qinInit_def]

private theorem example_state_1 : qinState 38887 41130 1 = mat2 1 38887 1 2243 := by
  rw [qinState_succ, example_state_0, mat2_01,
    ite_eq_right (by decide : (38887 : ℕ) ≠ 1), qinStep_of_gt (by simp)]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11, leastPosQuot_def, leastPosRem_def]

private theorem example_state_2 : qinState 38887 41130 2 = mat2 18 756 1 2243 := by
  rw [qinState_succ, example_state_1, mat2_01,
    ite_eq_right (by decide : (38887 : ℕ) ≠ 1), qinStep_of_lt (by simp)]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11, leastPosQuot_def, leastPosRem_def]

private theorem example_state_3 : qinState 38887 41130 3 = mat2 18 756 37 731 := by
  rw [qinState_succ, example_state_2, mat2_01,
    ite_eq_right (by decide : (756 : ℕ) ≠ 1), qinStep_of_gt (by simp)]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11, leastPosQuot_def, leastPosRem_def]

private theorem example_state_4 : qinState 38887 41130 4 = mat2 55 25 37 731 := by
  rw [qinState_succ, example_state_3, mat2_01,
    ite_eq_right (by decide : (756 : ℕ) ≠ 1), qinStep_of_lt (by simp)]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11, leastPosQuot_def, leastPosRem_def]

private theorem example_state_5 : qinState 38887 41130 5 = mat2 55 25 1632 6 := by
  rw [qinState_succ, example_state_4, mat2_01,
    ite_eq_right (by decide : (25 : ℕ) ≠ 1), qinStep_of_gt (by simp)]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11, leastPosQuot_def, leastPosRem_def]

private theorem example_state_6 : qinState 38887 41130 6 = mat2 6583 1 1632 6 := by
  rw [qinState_succ, example_state_5, mat2_01,
    ite_eq_right (by decide : (25 : ℕ) ≠ 1), qinStep_of_lt (by simp)]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11, leastPosQuot_def, leastPosRem_def]

/-- Qin's algorithm terminates in `N = 6` steps on inputs `(38887, 41130)`. -/
theorem example_qinSteps :
    qinSteps 38887 41130 example_params.1 example_params.2.1 example_params.2.2 = 6 := by
  refine qinSteps_eq_of_trace example_params.1 example_params.2.1 example_params.2.2
    (by simp [example_state_6]) ?_
  intro k hk
  interval_cases k
  · simp
  · simp [example_state_1]
  · simp [example_state_2]
  · simp [example_state_3]
  · simp [example_state_4]
  · simp [example_state_5]

/-- Complete table of s-states $\widehat{\mathcal{X}_k}$ and inner products $\mathcal{I}_k$
for $k = 0, \dots, 6$ in the worked example $\Lambda(38887, 41130)$, together with the sign
change $\mathcal{I}_4 < 0 < \mathcal{I}_5$. -/
theorem example_sStates_and_inner :
    qinSState 38887 41130 0 = mat2 1 (-38887) 0 41130 ∧
    qinInner 38887 41130 0 = -1599422310 ∧
    qinSState 38887 41130 1 = mat2 1 (-38887) 1 2243 ∧
    qinInner 38887 41130 1 = -87223540 ∧
    qinSState 38887 41130 2 = mat2 18 (-756) 1 2243 ∧
    qinInner 38887 41130 2 = -1695690 ∧
    qinSState 38887 41130 3 = mat2 18 (-756) 37 731 ∧
    qinInner 38887 41130 3 = -551970 ∧
    qinSState 38887 41130 4 = mat2 55 (-25) 37 731 ∧
    qinInner 38887 41130 4 = -16240 ∧
    qinSState 38887 41130 5 = mat2 55 (-25) 1632 6 ∧
    qinInner 38887 41130 5 = 89610 ∧
    qinSState 38887 41130 6 = mat2 6583 (-1) 1632 6 ∧
    qinInner 38887 41130 6 = 10743450 ∧
    qinInner 38887 41130 4 < 0 ∧
    0 < qinInner 38887 41130 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [qinSState_def]
  · simp [qinInner_def]
  · simp [qinSState_def, example_state_1]
  · simp [qinInner_def, example_state_1]
  · simp [qinSState_def, example_state_2]
  · simp [qinInner_def, example_state_2]
  · simp [qinSState_def, example_state_3]
  · simp [qinInner_def, example_state_3]
  · simp [qinSState_def, example_state_4]
  · simp [qinInner_def, example_state_4]
  · simp [qinSState_def, example_state_5]
  · simp [qinInner_def, example_state_5]
  · simp [qinSState_def, example_state_6]
  · simp [qinInner_def, example_state_6]
  · simp [qinInner_def, example_state_4]
  · simp [qinInner_def, example_state_5]

/-- Decomposition of any integer vector in $\Lambda(38887, 41130)$ in the basis
`v₁ = (55, -25)` and `v₂ = (257, 631)`, together with the quadratic form of its squared norm. -/
private theorem example_basis_decomp {x y : ℤ}
    (hmem : intVec2 x y ∈ qinLattice 38887 41130) :
    ∃ c₁ c₂ : ℤ,
      x = 55 * c₁ + 257 * c₂ ∧
      y = -25 * c₁ + 631 * c₂ ∧
      x ^ 2 + y ^ 2 = 3650 * c₁ ^ 2 - 3280 * c₁ * c₂ + 464210 * c₂ ^ 2 := by
  rw [intVec2_mem_qinLattice_iff] at hmem
  obtain ⟨t, ht⟩ := hmem
  norm_num at ht
  have hx : x = 55 * (243 * x - 257 * t) + 257 * (55 * t - 52 * x) := by ring
  have hy : y = -25 * (243 * x - 257 * t) + 631 * (55 * t - 52 * x) := by linarith
  refine ⟨243 * x - 257 * t, 55 * t - 52 * x, hx, hy, ?_⟩
  rw [hx, hy]
  ring

private theorem example_quad_lower_bound_of_c2_ne_zero {c₁ c₂ : ℤ} (hc₂ : c₂ ≠ 0) :
    464210 ≤ 3650 * c₁ ^ 2 - 3280 * c₁ * c₂ + 464210 * c₂ ^ 2 := by
  rcases lt_trichotomy (|c₂|) 1 with hlt | h1 | hgt
  · have hpos : 0 < |c₂| := abs_pos.mpr hc₂
    omega
  · have hsq : c₂ ^ 2 = 1 := by
      have : |c₂| ^ 2 = 1 := by rw [h1]; norm_num
      simpa [sq_abs] using this
    have hc1_bound : 3280 * |c₁| ≤ 3650 * c₁ ^ 2 := by
      rcases eq_or_ne c₁ 0 with rfl | hc1_ne
      · simp
      · have hpos : 0 < |c₁| := abs_pos.mpr hc1_ne
        have h1le : (1 : ℤ) ≤ |c₁| := by omega
        have hsq_eq : c₁ ^ 2 = |c₁| ^ 2 := (sq_abs c₁).symm
        rw [hsq_eq]
        nlinarith
    have habs : c₁ * c₂ ≤ |c₁| := by
      have h1' : |c₁ * c₂| = |c₁| := by rw [abs_mul, h1, mul_one]
      linarith [le_abs_self (c₁ * c₂)]
    nlinarith
  · have hge2 : (2 : ℤ) ≤ |c₂| := by omega
    have hsq_ge : (4 : ℤ) ≤ c₂ ^ 2 := by
      have hsq_eq : c₂ ^ 2 = |c₂| ^ 2 := (sq_abs c₂).symm
      rw [hsq_eq]
      nlinarith
    have hcomp : 3650 * (3650 * c₁ ^ 2 - 3280 * c₁ * c₂ + 464210 * c₂ ^ 2) =
        (3650 * c₁ - 1640 * c₂) ^ 2 + 1691676900 * c₂ ^ 2 := by ring
    nlinarith [sq_nonneg (3650 * c₁ - 1640 * c₂)]

/-- A shortest vector of $\Lambda(38887, 41130)$ is $(55, -25)$, which appears as the first row
vector of both $\widehat{\mathcal{X}_4}$ and $\widehat{\mathcal{X}_5}$. -/
theorem example_shortestVector :
    IsShortestVector 38887 41130 (intVec2 55 (-25)) ∧
    intVec2 55 (-25) = sStateVec1 38887 41130 4 ∧
    intVec2 55 (-25) = sStateVec1 38887 41130 5 := by
  have hv4 : intVec2 55 (-25) = sStateVec1 38887 41130 4 := by
    simp [sStateVec1_def, example_state_4]
  have hv5 : intVec2 55 (-25) = sStateVec1 38887 41130 5 := by
    simp [sStateVec1_def, example_state_5]
  refine ⟨?_, hv4, hv5⟩
  rw [isShortestVector_iff_forall_le (by decide : 0 < 41130)]
  refine ⟨by rw [intVec2_mem_qinLattice_iff]; exact ⟨52, by norm_num⟩,
    intVec2_ne_zero_iff.mpr (Or.inl (by decide)), ?_⟩
  rintro w hwL hw0
  obtain ⟨x, y, rfl, hdvd⟩ := mem_qinLattice_iff.mp hwL
  obtain ⟨c₁, c₂, hx, hy, hquad⟩ :=
    example_basis_decomp (intVec2_mem_qinLattice_iff.mpr hdvd)
  have hsq_int : (3650 : ℤ) ≤ x ^ 2 + y ^ 2 := by
    rcases eq_or_ne c₂ 0 with rfl | hc₂
    · have hc₁ : c₁ ≠ 0 := by
        intro hc1
        rw [hc1] at hx hy
        exact hw0 (by rw [hx, hy]; simp)
      have hc1_sq : (1 : ℤ) ≤ c₁ ^ 2 := by
        rcases lt_or_gt_of_ne hc₁ with hneg | hpos <;> nlinarith
      nlinarith
    · have h2 := example_quad_lower_bound_of_c2_ne_zero (c₁ := c₁) hc₂
      linarith
  have hsq_real : ‖intVec2 55 (-25)‖ ^ 2 ≤ ‖intVec2 x y‖ ^ 2 := by
    rw [norm_intVec2_sq, norm_intVec2_sq]
    have hr : (3650 : ℝ) ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by exact_mod_cast hsq_int
    norm_num
    linarith
  nlinarith [norm_nonneg (intVec2 55 (-25)), norm_nonneg (intVec2 x y)]

/-- The second shortest vector of $\Lambda(38887, 41130)$ is
$(257, 631) = (4, 1)\widehat{\mathcal{X}_4}$: it belongs to $\Lambda(38887, 41130)$, is linearly
independent of the shortest vector $(55, -25)$, minimizes the Euclidean norm among all lattice
vectors linearly independent of $(55, -25)$, and does not appear (up to sign) in any s-state
$\widehat{\mathcal{X}_k}$ for $0 \le k \le 6$. -/
theorem example_secondShortestVector :
    intVec2 257 631 ∈ qinLattice 38887 41130 ∧
    intVec2 257 631 = (4 : ℤ) • sStateVec1 38887 41130 4 + sStateVec2 38887 41130 4 ∧
    (¬ ∃ t : ℝ, intVec2 257 631 = t • intVec2 55 (-25)) ∧
    (∀ w ∈ qinLattice 38887 41130,
      (¬ ∃ t : ℝ, w = t • intVec2 55 (-25)) → ‖intVec2 257 631‖ ≤ ‖w‖) ∧
    (∀ k ≤ 6,
      intVec2 257 631 ≠ sStateVec1 38887 41130 k ∧
      intVec2 257 631 ≠ sStateVec2 38887 41130 k ∧
      intVec2 257 631 ≠ -sStateVec1 38887 41130 k ∧
      intVec2 257 631 ≠ -sStateVec2 38887 41130 k) := by
  have hmem : intVec2 257 631 ∈ qinLattice 38887 41130 := by
    rw [intVec2_mem_qinLattice_iff]
    exact ⟨243, by norm_num⟩
  have hrep : intVec2 257 631 = (4 : ℤ) • sStateVec1 38887 41130 4 + sStateVec2 38887 41130 4 := by
    simp [sStateVec1_def, sStateVec2_def, example_state_4]
  have hli : ¬ ∃ t : ℝ, intVec2 257 631 = t • intVec2 55 (-25) := by
    rintro ⟨t, ht⟩
    have h0 : (257 : ℝ) = t * 55 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
    have h1 : (631 : ℝ) = t * (-25) := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
    linarith
  have hmin : ∀ w ∈ qinLattice 38887 41130,
      (¬ ∃ t : ℝ, w = t • intVec2 55 (-25)) → ‖intVec2 257 631‖ ≤ ‖w‖ := by
    intro w hwL hw_li
    obtain ⟨x, y, rfl, hdvd⟩ := mem_qinLattice_iff.mp hwL
    obtain ⟨c₁, c₂, hx, hy, hquad⟩ :=
      example_basis_decomp (intVec2_mem_qinLattice_iff.mpr hdvd)
    have hc₂ : c₂ ≠ 0 := by
      intro hc2_zero
      apply hw_li
      refine ⟨(c₁ : ℝ), ?_⟩
      ext i
      fin_cases i
      · simp [hx, hc2_zero, mul_comm]
      · simp [hy, hc2_zero, mul_comm]
    have hsq_int : (464210 : ℤ) ≤ x ^ 2 + y ^ 2 := by
      have h2 := example_quad_lower_bound_of_c2_ne_zero (c₁ := c₁) hc₂
      linarith
    have hsq_real : ‖intVec2 257 631‖ ^ 2 ≤ ‖intVec2 x y‖ ^ 2 := by
      rw [norm_intVec2_sq, norm_intVec2_sq]
      have hr : (464210 : ℝ) ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by exact_mod_cast hsq_int
      norm_num
      linarith
    nlinarith [norm_nonneg (intVec2 257 631), norm_nonneg (intVec2 x y)]
  have hnot_sstate : ∀ k ≤ 6,
      intVec2 257 631 ≠ sStateVec1 38887 41130 k ∧
      intVec2 257 631 ≠ sStateVec2 38887 41130 k ∧
      intVec2 257 631 ≠ -sStateVec1 38887 41130 k ∧
      intVec2 257 631 ≠ -sStateVec2 38887 41130 k := by
    intro k hk
    interval_cases k <;>
      simp [sStateVec1_def, sStateVec2_def, example_state_1, example_state_2,
        example_state_3, example_state_4, example_state_5, example_state_6, intVec2_inj]
  exact ⟨hmem, hrep, hli, hmin, hnot_sstate⟩

end Papers.arxiv_2310_09103
