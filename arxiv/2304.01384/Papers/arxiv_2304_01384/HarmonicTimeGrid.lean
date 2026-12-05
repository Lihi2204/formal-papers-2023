module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Harmonic Time Grid, Step-Inverse, and Exponential Asymptotics

Deterministic harmonic time-grid infrastructure on $t_k = \sum_{j=0}^{k-1} (j + 2)^{-1}$,
step-inverse and density-weight integration identities, Euler–Mascheroni harmonic bounds, and
exponential scaling asymptotics under standard Lean axioms, formalizing the time-grid foundations of
Amarjit Budhiraja, Adam Waterbury, and Pavlos Zoubouloglou, *"Large deviations for empirical
measures of self-interacting Markov chains"*, `arXiv:2304.01384`.

## Main declarations

- **Shifted Harmonic Time Grid and Euler–Mascheroni Bounds** (`Papers.arxiv_2304_01384`):
  `harmonicTime`, `log_div_add_two_le_harmonicTime_sub`, `harmonicTime_sub_le_log_div_add_one`,
  `tendsto_harmonicTime_atTop`, `eulerMascheroniConstant_sub_one_add_log_lt_harmonicTime`,
  `harmonicTime_lt_eulerMascheroniConstant_sub_one_add_log`,
  `eulerMascheroniConstant_add_lt_harmonic_sub_log`,
  `harmonic_sub_log_lt_eulerMascheroniConstant_add`.
- **Step-Inverse, Left Grid Endpoint, and Density Weight**: `stepIndex`, `leftGridTime`,
  `stepWeight`, `intervalIntegrable_comp_stepIndex`, `integral_comp_stepIndex_harmonicTime`,
  `integral_zero_comp_stepIndex`, `integral_stepWeight_smul_comp_stepIndex_harmonicTime`,
  `integral_zero_harmonicTime_stepWeight`, `inv_mul_integral_zero_harmonicTime_stepWeight`.
- **Exponential Asymptotics and Tightness Tail-Mass Bounds**: `mul_exp_neg_sub_one_le_stepWeight`,
  `stepWeight_le_mul_exp_neg_add_one`, `abs_stepWeight_div_sub_exp_neg_le`,
  `tendsto_stepIndex_add_div_exp`, `tendsto_stepIndex_div_exp_neg`,
  `tendsto_sup_stepWeight_div_sub_exp_neg`, `one_sub_stepIndex_div_le_inv_mul_integral_stepWeight`,
  `exists_tail_stepWeight_integral_ge`.

## Source correspondence

- Shifted harmonic time grid $t_k$, step-inverse $m(s)$ `\eqref{def:stepinv}`, left grid endpoint
  $a(s)$ (`main.tex:597`), and density weight
  $\psi_e(t) = m(t) + 2$ `\eqref{eq:psiedef1}`, `\eqref{eq:526}`
  (`main.tex:498-625`).
- Euler–Mascheroni harmonic bounds `\eqref{eq:eulermaschestimate}`
  (`main.tex:658-661`), Lemma 4.2 `\label{lem:mtpsieasymptotics}`,
  and uniform convergence `\eqref{eq:532to0}` (`main.tex:663-695`).
- Tightness tail-mass lower bound (`main.tex:758-769`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Shifted harmonic time grid and Euler–Mascheroni bounds -/

/-- The shifted harmonic time grid $t_k = \sum_{j=0}^{k-1} (j + 2)^{-1}$ ($t_0 = 0$,
$t_k = \sum_{j=1}^k (j + 1)^{-1}$ for $k \ge 1$). -/
noncomputable def harmonicTime (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, ((j : ℝ) + 2)⁻¹

/-- Definitional expansion of `harmonicTime k` as a finite sum over `Finset.range k`. -/
theorem harmonicTime_def (k : ℕ) : harmonicTime k = ∑ j ∈ Finset.range k, ((j : ℝ) + 2)⁻¹ := rfl

/-- Initial value $t_0 = 0$ of the harmonic time grid. -/
@[simp, grind =] theorem harmonicTime_zero : harmonicTime 0 = 0 := by simp [harmonicTime]

/-- One-step recursion $t_{k+1} = t_k + (k + 2)^{-1}$ of the harmonic time grid. -/
@[simp, grind =] theorem harmonicTime_succ (k : ℕ) :
    harmonicTime (k + 1) = harmonicTime k + ((k : ℝ) + 2)⁻¹ := Finset.sum_range_succ _ k

/-- Value $t_1 = 2^{-1}$ at index `1`. -/
theorem harmonicTime_one : harmonicTime 1 = 2⁻¹ := by simp

/-- Relation between `harmonicTime k` and the `(k + 1)`-st harmonic number: $t_k = H_{k+1} - 1$. -/
theorem harmonicTime_eq_harmonic_succ_sub_one (k : ℕ) :
    harmonicTime k = (harmonic (k + 1) : ℝ) - 1 := by
  induction k with
  | zero => simp [harmonic]
  | succ k ih =>
    rw [harmonicTime_succ, ih, harmonic_succ (k + 1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast; ring

/-- Increment $t_n - t_k = \sum_{j=k}^{n-1} (j + 2)^{-1}$ for $k \le n$. -/
theorem harmonicTime_sub_harmonicTime {k n : ℕ} (hkn : k ≤ n) :
    harmonicTime n - harmonicTime k = ∑ j ∈ Finset.Ico k n, ((j : ℝ) + 2)⁻¹ := by
  rw [harmonicTime_def, harmonicTime_def, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) (Nat.zero_le k) hkn]; ring

/-- `harmonicTime` is strictly increasing on `ℕ`. -/
theorem harmonicTime_strictMono : StrictMono harmonicTime :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [harmonicTime_succ, lt_add_iff_pos_right]; positivity

/-- `harmonicTime` is monotone on `ℕ`. -/
theorem harmonicTime_mono : Monotone harmonicTime := harmonicTime_strictMono.monotone

/-- Strict order-preservation characterization for `harmonicTime`. -/
@[simp, grind =] theorem harmonicTime_lt_iff {j k : ℕ} : harmonicTime j < harmonicTime k ↔ j < k :=
  harmonicTime_strictMono.lt_iff_lt

/-- Non-strict order-preservation characterization for `harmonicTime`. -/
@[simp, grind =] theorem harmonicTime_le_iff {j k : ℕ} : harmonicTime j ≤ harmonicTime k ↔ j ≤ k :=
  harmonicTime_strictMono.le_iff_le

/-- Injectivity characterization for `harmonicTime`. -/
@[simp, grind =] theorem harmonicTime_inj {j k : ℕ} : harmonicTime j = harmonicTime k ↔ j = k :=
  harmonicTime_strictMono.injective.eq_iff

/-- Every grid point `harmonicTime k` is nonnegative. -/
@[simp] theorem harmonicTime_nonneg (k : ℕ) : 0 ≤ harmonicTime k := by
  simpa using harmonicTime_mono (Nat.zero_le k)

/-- Positivity characterization $0 < t_k \iff 0 < k$. -/
theorem harmonicTime_pos_iff {k : ℕ} : 0 < harmonicTime k ↔ 0 < k := by
  simpa using harmonicTime_lt_iff (j := 0) (k := k)

/-- Logarithmic lower bound: for $k \le n$, $\log((n + 2) / (k + 2)) \le t_n - t_k$. -/
theorem log_div_add_two_le_harmonicTime_sub {k n : ℕ} (hkn : k ≤ n) :
    Real.log (((n : ℝ) + 2) / ((k : ℝ) + 2)) ≤ harmonicTime n - harmonicTime k := by
  induction n, hkn using Nat.le_induction with
  | base => simp [div_self (by positivity : ((k : ℝ) + 2) ≠ 0)]
  | succ m _ ih =>
    have hstep : Real.log ((((m + 1 : ℕ) : ℝ) + 2) / ((m : ℝ) + 2)) ≤ ((m : ℝ) + 2)⁻¹ := by
      rw [show (((m + 1 : ℕ) : ℝ) + 2) / ((m : ℝ) + 2) = 1 + ((m : ℝ) + 2)⁻¹ by
        push_cast; field_simp; ring]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((m : ℝ) + 2)⁻¹)]
    rw [show (((m + 1 : ℕ) : ℝ) + 2) / ((k : ℝ) + 2) =
        (((m : ℝ) + 2) / ((k : ℝ) + 2)) * ((((m + 1 : ℕ) : ℝ) + 2) / ((m : ℝ) + 2)) by field_simp,
      Real.log_mul (by positivity) (by positivity), harmonicTime_succ]; linarith

/-- Logarithmic upper bound: for $k \le n$, $t_n - t_k \le \log((n + 1) / (k + 1))$. -/
theorem harmonicTime_sub_le_log_div_add_one {k n : ℕ} (hkn : k ≤ n) :
    harmonicTime n - harmonicTime k ≤ Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) := by
  induction n, hkn using Nat.le_induction with
  | base => simp [div_self (by positivity : ((k : ℝ) + 1) ≠ 0)]
  | succ m _ ih =>
    have hstep : ((m : ℝ) + 2)⁻¹ ≤ Real.log ((((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) := by
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      have hdiv : ((m : ℝ) + 1) / ((m : ℝ) + 2) = 1 - ((m : ℝ) + 2)⁻¹ := by field_simp; ring
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((m : ℝ) + 1) / ((m : ℝ) + 2))
      have h2 : Real.log (((m : ℝ) + 1) / ((m : ℝ) + 2)) =
          -Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by rw [← Real.log_inv, inv_div]
      rw [hcast]; linarith
    rw [show (((m + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) =
        (((m : ℝ) + 1) / ((k : ℝ) + 1)) * ((((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) by field_simp,
      Real.log_mul (by positivity) (by positivity), harmonicTime_succ]; linarith

/-- `harmonicTime n` diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_harmonicTime_atTop : Tendsto harmonicTime atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) * (2 : ℝ)⁻¹) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (2 : ℝ)))).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono (fun n ↦ ?_) (Real.tendsto_log_atTop.comp hlin)
  simpa [Function.comp_def, div_eq_mul_inv] using
    log_div_add_two_le_harmonicTime_sub (Nat.zero_le n)

/-- Strict lower bound for `harmonicTime k` via the Euler–Mascheroni constant $\gamma$. -/
theorem eulerMascheroniConstant_sub_one_add_log_lt_harmonicTime (k : ℕ) :
    Real.eulerMascheroniConstant - 1 + Real.log ((k : ℝ) + 1) < harmonicTime k := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (k + 1)
  simp only [Real.eulerMascheroniSeq', Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add,
    Nat.cast_one] at h
  linarith [harmonicTime_eq_harmonic_succ_sub_one k]

/-- Strict upper bound for `harmonicTime k` via the Euler–Mascheroni constant $\gamma$. -/
theorem harmonicTime_lt_eulerMascheroniConstant_sub_one_add_log (k : ℕ) :
    harmonicTime k < Real.eulerMascheroniConstant - 1 + Real.log ((k : ℝ) + 2) := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (k + 1)
  simp only [Real.eulerMascheroniSeq, Nat.cast_add, Nat.cast_one] at h
  have hlog : Real.log ((k : ℝ) + 1 + 1) = Real.log ((k : ℝ) + 2) := by ring_nf
  linarith [harmonicTime_eq_harmonic_succ_sub_one k]

private lemma tendsto_natCast_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- Sharp lower Euler–Mascheroni harmonic bound: for $n \ge 1$,
$\gamma + \frac{1}{2(n + 1)} < H_n - \log n$. -/
theorem eulerMascheroniConstant_add_lt_harmonic_sub_log {n : ℕ} (hn : 1 ≤ n) :
    Real.eulerMascheroniConstant + (2 * ((n : ℝ) + 1))⁻¹ < (harmonic n : ℝ) - Real.log n := by
  let a : ℕ → ℝ := fun k ↦
    (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) - (2 * (((k + 1 : ℕ) : ℝ) + 1))⁻¹
  have hanti : StrictAnti a := strictAnti_nat_of_succ_lt fun k ↦ by
    dsimp [a]; set m : ℝ := ((k + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    set x : ℝ := 1 / (2 * m + 1)
    have hx_lt : x < 1 := by dsimp [x]; rw [div_lt_one (by linarith)]; linarith
    have hle := Real.sum_range_le_log_div (by positivity : 0 ≤ x) hx_lt 2
    rw [Finset.sum_range_succ, Finset.sum_range_one,
      show (1 + x) / (1 - x) = (m + 1) / m by dsimp [x]; field_simp; ring] at hle
    have hx3 : 0 < x ^ (2 * 1 + 1) / (2 * (1 : ℕ) + 1) := by positivity
    have hx0 : x ^ (2 * 0 + 1) / (2 * (0 : ℕ) + 1) = x := by norm_num
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have hlog := (Real.log_div (by positivity : m + 1 ≠ 0) hm_pos.ne').symm
    rw [harmonic_succ (k + 1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, hcast]
    have halg : 2 * x - ((m + 1)⁻¹ - (2 * (m + 1 + 1))⁻¹ + (2 * (m + 1))⁻¹) =
        3 / (2 * (2 * m + 1) * (m + 1) * (m + 2)) := by dsimp [x]; field_simp; ring
    linarith [show 0 < 3 / (2 * (2 * m + 1) * (m + 1) * (m + 2)) by positivity]
  have htend : Tendsto a atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h1 := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have hlin : Tendsto (fun k : ℕ ↦ 2 * (((k + 1 : ℕ) : ℝ) + 1)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop (by positivity)
    have h2 : Tendsto (fun k : ℕ ↦ (2 * (((k + 1 : ℕ) : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hlin
    simpa [a] using h1.sub h2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlt := lt_of_le_of_lt (hanti.antitone.le_of_tendsto htend (k + 1))
    (hanti (Nat.lt_succ_self k))
  dsimp [a] at hlt; linarith

/-- Sharp upper Euler–Mascheroni harmonic bound: for $n \ge 2$,
$H_n - \log n < \gamma + \frac{1}{2(n - 1)}$. -/
theorem harmonic_sub_log_lt_eulerMascheroniConstant_add {n : ℕ} (hn : 2 ≤ n) :
    (harmonic n : ℝ) - Real.log n < Real.eulerMascheroniConstant + (2 * ((n : ℝ) - 1))⁻¹ := by
  let c : ℕ → ℝ := fun k ↦
    (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) - (2 * ((k + 1 : ℕ) : ℝ))⁻¹
  have hmono : StrictMono c := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [c]; set m : ℝ := ((k + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    set s : ℝ := (2 * m)⁻¹ + (2 * (m + 1))⁻¹
    have hexp : 1 + s + s ^ 2 / 2 ≤ Real.exp s := by
      simpa [Finset.sum_range_succ, pow_two] using Real.sum_le_exp_of_nonneg (by positivity) 3
    have hrat : (m + 1) / m < 1 + s + s ^ 2 / 2 := sub_pos.mp <| by
      rw [show 1 + s + s ^ 2 / 2 - (m + 1) / m = 1 / (8 * m ^ 2 * (m + 1) ^ 2) by
        dsimp [s]; field_simp; ring]; positivity
    have hstep := (Real.log_lt_iff_lt_exp (by positivity)).mpr (hrat.trans_le hexp)
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have hlog := (Real.log_div (by positivity : m + 1 ≠ 0) hm_pos.ne').symm
    have halg : (m + 1)⁻¹ - (2 * (m + 1))⁻¹ + (2 * m)⁻¹ = s := by dsimp [s]; field_simp; ring
    rw [harmonic_succ (k + 1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, hcast]; linarith
  have htend : Tendsto c atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hlin := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
      (by positivity : (0 : ℝ) < 2)
    have h2 : Tendsto (fun k : ℕ ↦ (2 * ((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hlin
    simpa [c] using (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).sub h2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hn)
  have hlt := (hmono (Nat.lt_succ_self k)).trans_le (hmono.monotone.ge_of_tendsto htend (k + 1))
  dsimp [c] at hlt; have hn_gt_one : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  linarith [inv_strictAnti₀ (by linarith : (0 : ℝ) < 2 * (((k + 1 : ℕ) : ℝ) - 1))
    (by linarith : 2 * (((k + 1 : ℕ) : ℝ) - 1) < 2 * ((k + 1 : ℕ) : ℝ))]

/-! ### 2. Step-inverse `stepIndex`, left grid endpoint `leftGridTime`, and `stepWeight` -/

/-- Every real number lies strictly below `harmonicTime (k + 1)` for some `k : ℕ`. -/
theorem exists_lt_harmonicTime_succ (s : ℝ) : ∃ k : ℕ, s < harmonicTime (k + 1) :=
  ((tendsto_harmonicTime_atTop.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop s).exists

/-- Step-inverse $m(s) = \sup\{k \in \mathbb{N} : t_k \le s\}$ for $s \ge 0$, equal to `0` for
$s \le 0$, realized as the least `k : ℕ` with $s < t_{k+1}$. -/
noncomputable def stepIndex (s : ℝ) : ℕ :=
  @Nat.find (fun k ↦ s < harmonicTime (k + 1)) (Classical.decPred _) (exists_lt_harmonicTime_succ s)

/-- Definitional characterization of `stepIndex s` via `Nat.find`. -/
theorem stepIndex_def (s : ℝ) :
    stepIndex s = @Nat.find (fun k ↦ s < harmonicTime (k + 1)) (Classical.decPred _)
      (exists_lt_harmonicTime_succ s) := rfl

/-- Every real time `s` is strictly bounded above by `harmonicTime (stepIndex s + 1)`. -/
theorem lt_harmonicTime_stepIndex_succ (s : ℝ) : s < harmonicTime (stepIndex s + 1) :=
  @Nat.find_spec (fun k ↦ s < harmonicTime (k + 1)) (Classical.decPred _)
    (exists_lt_harmonicTime_succ s)

/-- Upper-bound characterization $m(s) \le k \iff s < t_{k+1}$. -/
theorem stepIndex_le_iff {s : ℝ} {k : ℕ} : stepIndex s ≤ k ↔ s < harmonicTime (k + 1) :=
  ⟨fun h ↦ (lt_harmonicTime_stepIndex_succ s).trans_le
      (harmonicTime_mono (Nat.add_le_add_right h 1)),
    fun h ↦ @Nat.find_min' (fun m ↦ s < harmonicTime (m + 1)) (Classical.decPred _)
      (exists_lt_harmonicTime_succ s) k h⟩

/-- On $(-\infty, 0]$, `stepIndex` vanishes identically. -/
theorem stepIndex_of_nonpos {s : ℝ} (hs : s ≤ 0) : stepIndex s = 0 := by
  rw [← Nat.le_zero, stepIndex_le_iff, harmonicTime_one]; linarith

/-- Value $m(0) = 0$ at the origin. -/
@[simp, grind =] theorem stepIndex_zero : stepIndex 0 = 0 := stepIndex_of_nonpos le_rfl

/-- For $s \ge 0$, the grid point `harmonicTime (stepIndex s)` does not exceed `s`. -/
theorem harmonicTime_stepIndex_le {s : ℝ} (hs : 0 ≤ s) : harmonicTime (stepIndex s) ≤ s := by
  rcases eq_or_ne (stepIndex s) 0 with h0 | hpos
  · simpa [h0] using hs
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [hk]; by_contra! hlt; have := stepIndex_le_iff.mpr hlt; omega

/-- Lower-bound characterization $k \le m(s) \iff t_k \le s$ for $s \ge 0$. -/
theorem le_stepIndex_iff {k : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    k ≤ stepIndex s ↔ harmonicTime k ≤ s := by
  rcases k with _ | k
  · simp [hs]
  · rw [← not_lt, ← Nat.le_iff_lt_add_one, stepIndex_le_iff, not_lt]

/-- Characterization of `stepIndex s` on $s \ge 0$ by half-open intervals $[t_k, t_{k+1})$. -/
theorem stepIndex_eq_iff {s : ℝ} {k : ℕ} (hs : 0 ≤ s) :
    stepIndex s = k ↔ s ∈ Ico (harmonicTime k) (harmonicTime (k + 1)) := by
  rw [le_antisymm_iff, stepIndex_le_iff, le_stepIndex_iff hs, mem_Ico, and_comm]

/-- If $s \in [t_k, t_{k+1})$, then `stepIndex s = k`. -/
theorem stepIndex_eq_of_mem_Ico {s : ℝ} {k : ℕ}
    (hs : s ∈ Ico (harmonicTime k) (harmonicTime (k + 1))) : stepIndex s = k :=
  (stepIndex_eq_iff ((harmonicTime_nonneg k).trans hs.1)).mpr hs

/-- Exact left-inverse identity $m(t_k) = k$ at every harmonic grid point. -/
@[simp, grind =] theorem stepIndex_harmonicTime (k : ℕ) : stepIndex (harmonicTime k) = k :=
  stepIndex_eq_of_mem_Ico ⟨le_rfl, harmonicTime_strictMono (Nat.lt_succ_self k)⟩

/-- On $s \ge 0$, `stepIndex s` coincides with $\sup\{k \in \mathbb{N} : t_k \le s\}$. -/
theorem stepIndex_eq_sSup {s : ℝ} (hs : 0 ≤ s) :
    stepIndex s = sSup {k : ℕ | harmonicTime k ≤ s} :=
  le_antisymm
    (le_csSup ⟨stepIndex s, fun _ hk ↦ (le_stepIndex_iff hs).mpr hk⟩ (harmonicTime_stepIndex_le hs))
    (csSup_le ⟨0, by simpa using hs⟩ fun _ hk ↦ (le_stepIndex_iff hs).mpr hk)

/-- `stepIndex` is monotone on `ℝ`. -/
theorem stepIndex_mono : Monotone stepIndex := by
  intro s₁ s₂ hs; change stepIndex s₁ ≤ stepIndex s₂
  exact stepIndex_le_iff.mpr (hs.trans_lt (lt_harmonicTime_stepIndex_succ s₂))

/-- `stepIndex s` diverges to $+\infty$ as $s \to +\infty$. -/
theorem tendsto_stepIndex_atTop : Tendsto stepIndex atTop atTop :=
  tendsto_atTop_atTop.mpr fun k ↦
    ⟨harmonicTime k, fun s hs ↦ by simpa using stepIndex_mono (a := harmonicTime k) (b := s) hs⟩

/-- Borel measurability of `stepIndex`. -/
@[fun_prop] theorem measurable_stepIndex : Measurable stepIndex := stepIndex_mono.measurable

/-- Left harmonic grid endpoint $a(s) = t_{m(s)}$. -/
noncomputable def leftGridTime (s : ℝ) : ℝ := harmonicTime (stepIndex s)

/-- Definitional expansion $a(s) = t_{m(s)}$ of `leftGridTime`. -/
theorem leftGridTime_def (s : ℝ) : leftGridTime s = harmonicTime (stepIndex s) := rfl

/-- At every grid point $t_k$, `leftGridTime (harmonicTime k) = harmonicTime k`. -/
@[simp, grind =] theorem leftGridTime_harmonicTime (k : ℕ) :
    leftGridTime (harmonicTime k) = harmonicTime k := by simp [leftGridTime]

/-- On $(-\infty, 0]$, `leftGridTime` vanishes identically. -/
theorem leftGridTime_of_nonpos {s : ℝ} (hs : s ≤ 0) : leftGridTime s = 0 := by
  simp [leftGridTime, stepIndex_of_nonpos hs]

/-- Value $a(0) = 0$ at the origin. -/
@[simp, grind =] theorem leftGridTime_zero : leftGridTime 0 = 0 := leftGridTime_of_nonpos le_rfl

/-- For $s \ge 0$, `leftGridTime s` lies at or to the left of `s`. -/
theorem leftGridTime_le {s : ℝ} (hs : 0 ≤ s) : leftGridTime s ≤ s := harmonicTime_stepIndex_le hs

/-- Nonnegativity of $s - a(s)$ for $s \ge 0$. -/
theorem sub_leftGridTime_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ s - leftGridTime s :=
  sub_nonneg.mpr (leftGridTime_le hs)

/-- Distance from `s` to `leftGridTime s` is strictly bounded by `((stepIndex s : ℝ) + 2)⁻¹`. -/
theorem sub_leftGridTime_lt (s : ℝ) : s - leftGridTime s < ((stepIndex s : ℝ) + 2)⁻¹ := by
  have h := lt_harmonicTime_stepIndex_succ s
  rw [harmonicTime_succ] at h; linarith [leftGridTime_def s]

/-- Monotonicity of `leftGridTime` on `ℝ`. -/
theorem leftGridTime_mono : Monotone leftGridTime := harmonicTime_mono.comp stepIndex_mono

/-- Borel measurability of `leftGridTime`. -/
@[fun_prop] theorem measurable_leftGridTime : Measurable leftGridTime :=
  leftGridTime_mono.measurable

/-- Piecewise-constant harmonic density weight $\psi_e(t) = m(t) + 2$. -/
noncomputable def stepWeight (t : ℝ) : ℝ := (stepIndex t : ℝ) + 2

/-- Definitional expansion $\psi_e(t) = m(t) + 2$ of `stepWeight`. -/
theorem stepWeight_def (t : ℝ) : stepWeight t = (stepIndex t : ℝ) + 2 := rfl

/-- Monotonicity of `stepWeight` on `ℝ`. -/
theorem stepWeight_mono : Monotone stepWeight := (Nat.mono_cast.comp stepIndex_mono).add_const 2

/-- Borel measurability of `stepWeight`. -/
@[fun_prop] theorem measurable_stepWeight : Measurable stepWeight := stepWeight_mono.measurable

/-- Uniform lower bound $2 \le \psi_e(t)$ for all $t \in \mathbb{R}$. -/
theorem two_le_stepWeight (t : ℝ) : 2 ≤ stepWeight t := by
  dsimp [stepWeight]; linarith [Nat.cast_nonneg (α := ℝ) (stepIndex t)]

/-- Strict positivity $0 < \psi_e(t)$ for all $t \in \mathbb{R}$. -/
theorem stepWeight_pos (t : ℝ) : 0 < stepWeight t := lt_of_lt_of_le two_pos (two_le_stepWeight t)

/-- Grid evaluation $\psi_e(t_k) = k + 2$. -/
@[simp, grind =] theorem stepWeight_harmonicTime (k : ℕ) :
    stepWeight (harmonicTime k) = (k : ℝ) + 2 := by simp [stepWeight]

/-- On $(-\infty, 0]$, `stepWeight` equals `2`. -/
theorem stepWeight_of_nonpos {t : ℝ} (ht : t ≤ 0) : stepWeight t = 2 := by
  simp [stepWeight, stepIndex_of_nonpos ht]

/-- Value $\psi_e(0) = 2$ at the origin. -/
@[simp, grind =] theorem stepWeight_zero : stepWeight 0 = 2 := stepWeight_of_nonpos le_rfl

/-- Constant value $\psi_e(t) = k + 2$ across $[t_k, t_{k+1})$. -/
theorem stepWeight_eq_on_Ico {t : ℝ} {k : ℕ}
    (ht : t ∈ Ico (harmonicTime k) (harmonicTime (k + 1))) : stepWeight t = (k : ℝ) + 2 := by
  simp [stepWeight, stepIndex_eq_of_mem_Ico ht]

/-- Constant offset $\psi_e(t) - m(t) = 2$. -/
@[simp, grind =] theorem stepWeight_sub_stepIndex (t : ℝ) : stepWeight t - (stepIndex t : ℝ) = 2 :=
  by simp [stepWeight]

/-- Almost everywhere on `uIoc (harmonicTime k) (harmonicTime (k + 1))`, `stepIndex` equals `k`. -/
theorem ae_stepIndex_eq_on_uIoc_succ (k : ℕ) :
    ∀ᵐ s ∂volume, s ∈ uIoc (harmonicTime k) (harmonicTime (k + 1)) → stepIndex s = k := by
  rw [uIoc_of_le (harmonicTime_mono (Nat.le_succ k))]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (harmonicTime (k + 1)))] with s hs hmem
  exact stepIndex_eq_of_mem_Ico ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hs⟩

section StepIntegration
variable {E : Type*} [NormedAddCommGroup E]

/-- Any sequence evaluated along `stepIndex` is interval-integrable on every compact interval. -/
theorem intervalIntegrable_comp_stepIndex (f : ℕ → E) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ f (stepIndex s)) volume a b := by
  have hgrid : ∀ m : ℕ, IntervalIntegrable (fun s ↦ f (stepIndex s)) volume 0 (harmonicTime m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ((intervalIntegrable_const (c := f m)).congr_ae ?_)
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact (ae_stepIndex_eq_on_uIoc_succ m).mono fun s hs hmem ↦ by rw [hs hmem]
  have hzero : ∀ y : ℝ, IntervalIntegrable (fun s ↦ f (stepIndex s)) volume 0 y := fun y ↦ by
    rcases le_or_gt y 0 with hy | hy
    · refine ((intervalIntegrable_const (c := f 0)).congr fun s hs ↦ ?_).symm
      rw [uIoc_of_le hy] at hs; rw [stepIndex_of_nonpos hs.2]
    · refine (hgrid (stepIndex y)).trans
        ((intervalIntegrable_const (c := f (stepIndex y))).congr fun s hs ↦ ?_)
      rw [uIoc_of_le (harmonicTime_stepIndex_le hy.le)] at hs
      rw [stepIndex_eq_of_mem_Ico ⟨hs.1.le, hs.2.trans_lt (lt_harmonicTime_stepIndex_succ y)⟩]
  exact (hzero a).symm.trans (hzero b)

/-- `stepWeight` is interval-integrable on every compact interval $[a, b]$. -/
theorem intervalIntegrable_stepWeight (a b : ℝ) : IntervalIntegrable stepWeight volume a b :=
  intervalIntegrable_comp_stepIndex (fun k ↦ (k : ℝ) + 2) a b

section Complete

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Integral of `s ↦ f (stepIndex s)` over $[t_k, t_{k+1}]$. -/
theorem integral_comp_stepIndex_harmonicTime_succ (f : ℕ → E) (k : ℕ) :
    ∫ s in harmonicTime k..harmonicTime (k + 1), f (stepIndex s) = ((k : ℝ) + 2)⁻¹ • f k := by
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc (harmonicTime k) (harmonicTime (k + 1)) →
      f (stepIndex s) = f k :=
    (ae_stepIndex_eq_on_uIoc_succ k).mono fun s hs hmem ↦ by rw [hs hmem]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
    harmonicTime_succ, add_sub_cancel_left]

/-- Integral of `s ↦ f (stepIndex s)` across $[t_k, t_n]$ for $k \le n$. -/
theorem integral_comp_stepIndex_harmonicTime {k n : ℕ} (hkn : k ≤ n) (f : ℕ → E) :
    ∫ s in harmonicTime k..harmonicTime n, f (stepIndex s) =
      ∑ j ∈ Finset.Ico k n, ((j : ℝ) + 2)⁻¹ • f j := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_comp_stepIndex f _ _) (intervalIntegrable_comp_stepIndex f _ _),
      ih, integral_comp_stepIndex_harmonicTime_succ, Finset.sum_Ico_succ_top hkm]

/-- Integral of `s ↦ f (stepIndex s)` on $[0, t]$ for arbitrary $t \ge 0$. -/
theorem integral_zero_comp_stepIndex (f : ℕ → E) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, f (stepIndex s) =
      (∑ j ∈ Finset.range (stepIndex t), ((j : ℝ) + 2)⁻¹ • f j) +
        (t - leftGridTime t) • f (stepIndex t) := by
  set m := stepIndex t
  rw [(intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_stepIndex f 0 (harmonicTime m))
    (intervalIntegrable_comp_stepIndex f (harmonicTime m) t)).symm]
  have h1 : ∫ s in (0 : ℝ)..harmonicTime m, f (stepIndex s) =
      ∑ j ∈ Finset.range m, ((j : ℝ) + 2)⁻¹ • f j := by
    rw [← harmonicTime_zero, integral_comp_stepIndex_harmonicTime (Nat.zero_le m) f,
      ← Finset.range_eq_Ico]
  have hcongr : EqOn (fun s ↦ f (stepIndex s)) (fun _ ↦ f m) (uIoc (harmonicTime m) t) := by
    intro s hs; rw [uIoc_of_le (harmonicTime_stepIndex_le ht)] at hs; dsimp [m]
    rw [stepIndex_eq_of_mem_Ico ⟨hs.1.le, hs.2.trans_lt (lt_harmonicTime_stepIndex_succ t)⟩]
  rw [h1, intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr),
    intervalIntegral.integral_const, leftGridTime_def]

/-- Weighted integral identity: multiplying by `stepWeight s` cancels `((j : ℝ) + 2)⁻¹`. -/
theorem integral_stepWeight_smul_comp_stepIndex_harmonicTime {k n : ℕ} (hkn : k ≤ n) (f : ℕ → E) :
    ∫ s in harmonicTime k..harmonicTime n, stepWeight s • f (stepIndex s) =
      ∑ j ∈ Finset.Ico k n, f j := by
  refine (integral_comp_stepIndex_harmonicTime hkn
    (fun j : ℕ ↦ ((j : ℝ) + 2) • f j)).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [smul_smul, inv_mul_cancel₀ (by positivity : ((j : ℝ) + 2) ≠ 0), one_smul]

end Complete
end StepIntegration

/-- Unit mass identity $\int_{t_k}^{t_{k+1}} \psi_e(s)\,ds = 1$ across a single grid interval. -/
theorem integral_stepWeight_harmonicTime_succ (k : ℕ) :
    ∫ s in harmonicTime k..harmonicTime (k + 1), stepWeight s = 1 := by
  simpa using integral_stepWeight_smul_comp_stepIndex_harmonicTime
    (Nat.le_succ k) (fun _ : ℕ ↦ (1 : ℝ))

/-- Step-count mass identity $\int_{t_k}^{t_n} \psi_e(s)\,ds = n - k$ for $k \le n$. -/
theorem integral_stepWeight_harmonicTime {k n : ℕ} (hkn : k ≤ n) :
    ∫ s in harmonicTime k..harmonicTime n, stepWeight s = (n : ℝ) - (k : ℝ) := by
  have h := integral_stepWeight_smul_comp_stepIndex_harmonicTime hkn (fun _ : ℕ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h
  rw [h, Nat.cast_sub hkn]

/-- Exact total mass identity $\int_0^{t_n} \psi_e(s)\,ds = n$. -/
@[simp, grind =] theorem integral_zero_harmonicTime_stepWeight (n : ℕ) :
    ∫ s in (0 : ℝ)..harmonicTime n, stepWeight s = (n : ℝ) := by
  simpa using integral_stepWeight_harmonicTime (Nat.zero_le n)

/-- Normalized total mass identity $n^{-1} \int_0^{t_n} \psi_e(s)\,ds = 1$ for $n \ge 1$. -/
theorem inv_mul_integral_zero_harmonicTime_stepWeight {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..harmonicTime n, stepWeight s = 1 := by
  rw [integral_zero_harmonicTime_stepWeight,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]

/-! ### 3. Exponential asymptotics of `stepIndex` and `stepWeight`, and tail-mass bounds -/

/-- Sharp non-asymptotic lower bound: $(n + 2) e^{-s} - 1 \le \psi_e(t_n - s)$ for $s \ge 0$. -/
theorem mul_exp_neg_sub_one_le_stepWeight (n : ℕ) {s : ℝ} (hs₀ : 0 ≤ s) :
    ((n : ℝ) + 2) * Real.exp (-s) - 1 ≤ stepWeight (harmonicTime n - s) := by
  set k := stepIndex (harmonicTime n - s)
  have hk_le : k ≤ n := by
    simpa [k] using stepIndex_mono (by linarith : harmonicTime n - s ≤ harmonicTime n)
  rcases eq_or_lt_of_le hk_le with hkn | hlt
  · have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
    have hsw : stepWeight (harmonicTime n - s) = (k : ℝ) + 2 := rfl
    rw [hkn] at hsw
    linarith
  · have hlt_grid := lt_harmonicTime_stepIndex_succ (harmonicTime n - s)
    have hlog := log_div_add_two_le_harmonicTime_sub (Nat.succ_le_of_lt hlt)
    have hs_gt : Real.log (((n : ℝ) + 2) / ((k : ℝ) + 3)) < s := by
      have hcast : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      rw [hcast] at hlog; linarith
    have h1 : (n : ℝ) + 2 < Real.exp s * ((k : ℝ) + 3) :=
      (div_lt_iff₀ (by positivity)).mp ((Real.log_lt_iff_lt_exp (by positivity)).mp hs_gt)
    have hprod : ((n : ℝ) + 2) * Real.exp (-s) < (k : ℝ) + 3 := by
      calc ((n : ℝ) + 2) * Real.exp (-s) < (Real.exp s * ((k : ℝ) + 3)) * Real.exp (-s) :=
            mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
        _ = ((k : ℝ) + 3) * (Real.exp s * Real.exp (-s)) := by ring
        _ = (k : ℝ) + 3 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hsw : stepWeight (harmonicTime n - s) = (k : ℝ) + 2 := rfl
    linarith

/-- Sharp non-asymptotic upper bound: $\psi_e(t_n - s) \le (n + 1) e^{-s} + 1$ for
$0 \le s \le t_n$. -/
theorem stepWeight_le_mul_exp_neg_add_one {n : ℕ} {s : ℝ}
    (hs₀ : 0 ≤ s) (hsn : s ≤ harmonicTime n) :
    stepWeight (harmonicTime n - s) ≤ ((n : ℝ) + 1) * Real.exp (-s) + 1 := by
  set k := stepIndex (harmonicTime n - s)
  have hk_le : k ≤ n := by
    simpa [k] using stepIndex_mono (by linarith : harmonicTime n - s ≤ harmonicTime n)
  have hgrid_le := harmonicTime_stepIndex_le (sub_nonneg.mpr hsn)
  have hlog := harmonicTime_sub_le_log_div_add_one hk_le
  have hinv : Real.log (((k : ℝ) + 1) / ((n : ℝ) + 1)) =
      -Real.log (((n : ℝ) + 1) / ((k : ℝ) + 1)) := by rw [← Real.log_inv, inv_div]
  have hexp_le : ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ Real.exp (-s) :=
    (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
  have hk1_le := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hexp_le
  have hsw : stepWeight (harmonicTime n - s) = (k : ℝ) + 2 := rfl; linarith

/-- Non-asymptotic $3 / n$ error bound for $n^{-1} \psi_e(t_n - s) - e^{-s}$ across all
$0 \le s \le t_n$ and $n \ge 1$. -/
theorem abs_stepWeight_div_sub_exp_neg_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs₀ : 0 ≤ s) (hsn : s ≤ harmonicTime n) :
    |stepWeight (harmonicTime n - s) / (n : ℝ) - Real.exp (-s)| ≤ 3 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlow := mul_exp_neg_sub_one_le_stepWeight n hs₀
  have hhigh := stepWeight_le_mul_exp_neg_add_one hs₀ hsn
  have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
  have hexp_le_one : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [show stepWeight (harmonicTime n - s) / (n : ℝ) - Real.exp (-s) =
      (stepWeight (harmonicTime n - s) - (n : ℝ) * Real.exp (-s)) / (n : ℝ) by field_simp,
    abs_div, abs_of_pos hn_pos, div_le_div_iff_of_pos_right hn_pos, abs_le]
  constructor <;> linarith

/-- General shifted scaling: for every $u \in \mathbb{R}$, $n^{-1} m(t_n + u) \to e^u$. -/
theorem tendsto_stepIndex_add_div_exp (u : ℝ) :
    Tendsto (fun n : ℕ ↦ (stepIndex (harmonicTime n + u) : ℝ) / (n : ℝ))
      atTop (𝓝 (Real.exp u)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      Real.exp u + (Real.exp u - 3) / (n : ℝ) ≤ (stepIndex (harmonicTime n + u) : ℝ) / (n : ℝ) ∧
      (stepIndex (harmonicTime n + u) : ℝ) / (n : ℝ) ≤
        Real.exp u + (2 * Real.exp u - 1) / (n : ℝ) := by
    filter_upwards [tendsto_harmonicTime_atTop.eventually_ge_atTop (-u),
      eventually_ge_atTop (1 : ℕ)] with n hn_u hn1
    have hn0 : 0 ≤ harmonicTime n + u := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    set k := stepIndex (harmonicTime n + u)
    have hlb : Real.exp u + (Real.exp u - 3) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
      have h1 := eulerMascheroniConstant_sub_one_add_log_lt_harmonicTime n
      have h2 := lt_harmonicTime_stepIndex_succ (harmonicTime n + u)
      have h3 := harmonicTime_lt_eulerMascheroniConstant_sub_one_add_log (k + 1)
      rw [show ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 by push_cast; ring] at h3
      have hexp := (Real.log_lt_log_iff (by positivity) (by positivity)).mp
        (show Real.log (((n : ℝ) + 1) * Real.exp u) < Real.log ((k : ℝ) + 3) by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; linarith)
      rw [show Real.exp u + (Real.exp u - 3) / (n : ℝ) =
          ((n : ℝ) * Real.exp u + (Real.exp u - 3)) / (n : ℝ) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hub : (k : ℝ) / (n : ℝ) ≤ Real.exp u + (2 * Real.exp u - 1) / (n : ℝ) := by
      have h1 := eulerMascheroniConstant_sub_one_add_log_lt_harmonicTime k
      have h2 := harmonicTime_stepIndex_le hn0
      have h3 := harmonicTime_lt_eulerMascheroniConstant_sub_one_add_log n
      have hexp := (Real.log_lt_log_iff (by positivity) (by positivity)).mp
        (show Real.log ((k : ℝ) + 1) < Real.log (((n : ℝ) + 2) * Real.exp u) by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; linarith)
      rw [show Real.exp u + (2 * Real.exp u - 1) / (n : ℝ) =
          ((n : ℝ) * Real.exp u + (2 * Real.exp u - 1)) / (n : ℝ) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    exact ⟨hlb, hub⟩
  have htend_inv : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ Real.exp u + c / (n : ℝ)) atTop
      (𝓝 (Real.exp u)) := fun c ↦ by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.exp u)).add
      ((tendsto_const_nhds (x := c)).mul tendsto_natCast_inv)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (htend_inv (Real.exp u - 3))
    (htend_inv (2 * Real.exp u - 1)) (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- Exponential limit: for every $t \in \mathbb{R}$, $n^{-1} m(t_n - t) \to e^{-t}$. -/
theorem tendsto_stepIndex_div_exp_neg (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (stepIndex (harmonicTime n - t) : ℝ) / (n : ℝ))
      atTop (𝓝 (Real.exp (-t))) := by
  simpa [sub_eq_add_neg] using tendsto_stepIndex_add_div_exp (-t)

/-- Uniform convergence on $[0, t]$ ($t \ge 0$) of $n^{-1} \psi_e(t_n - s)$ to $e^{-s}$. -/
theorem tendsto_sup_stepWeight_div_sub_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦
        sSup ((fun s : ℝ ↦ |stepWeight (harmonicTime n - s) / (n : ℝ) - Real.exp (-s)|) ''
          Icc 0 t)) atTop (𝓝 0) := by
  set S : ℕ → Set ℝ := fun n ↦
    (fun s : ℝ ↦ |stepWeight (harmonicTime n - s) / (n : ℝ) - Real.exp (-s)|) '' Icc 0 t
  have hev : ∀ᶠ n : ℕ in atTop, 0 ≤ sSup (S n) ∧ sSup (S n) ≤ 3 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      tendsto_harmonicTime_atTop.eventually_ge_atTop t] with n hn1 htn
    have hbdd : BddAbove (S n) := ⟨3 / (n : ℝ), by
      rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
      exact abs_stepWeight_div_sub_exp_neg_le hn1 hs0 (hst.trans htn)⟩
    refine ⟨(abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, ht⟩, rfl⟩),
      csSup_le ((nonempty_Icc.mpr ht).image _) ?_⟩
    rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩; exact abs_stepWeight_div_sub_exp_neg_le hn1 hs0 (hst.trans htn)
  have h3n : Tendsto (fun n : ℕ ↦ 3 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_natCast_inv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3n
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- Non-asymptotic lower bound for the normalized tail mass of `stepWeight`: for $n \ge 1$ and
$t \ge 0$, $1 - n^{-1}(m(t_n - t) + 1) \le n^{-1} \int_0^{\min(t_n, t)} \psi_e(t_n - s)\,ds$. -/
theorem one_sub_stepIndex_div_le_inv_mul_integral_stepWeight {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - ((stepIndex (harmonicTime n - t) : ℝ) + 1) / (n : ℝ) ≤
      (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..min (harmonicTime n) t, stepWeight (harmonicTime n - s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases le_or_gt (harmonicTime n) t with htn | htn
  · rw [min_eq_left htn]
    have hcomp := intervalIntegral.integral_comp_sub_left stepWeight (harmonicTime n)
      (a := (0 : ℝ)) (b := harmonicTime n)
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, inv_mul_integral_zero_harmonicTime_stepWeight hn]
    linarith [show 0 ≤ ((stepIndex (harmonicTime n - t) : ℝ) + 1) / (n : ℝ) by positivity]
  · rw [min_eq_right htn.le]
    have hcomp := intervalIntegral.integral_comp_sub_left stepWeight (harmonicTime n)
      (a := (0 : ℝ)) (b := t)
    rw [sub_zero] at hcomp; rw [hcomp]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [sub_zero, intervalIntegral.integral_same, mul_zero, stepIndex_harmonicTime]
      rw [sub_nonpos, le_div_iff₀ hn_pos]; linarith
    · set m := stepIndex (harmonicTime n - t)
      have hm1_le : m + 1 ≤ n := Nat.succ_le_of_lt (by
        by_contra! hnm
        linarith [harmonicTime_stepIndex_le (sub_nonneg.mpr htn.le), harmonicTime_mono hnm])
      have ha_le := (lt_harmonicTime_stepIndex_succ (harmonicTime n - t)).le
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_stepWeight (harmonicTime n - t) (harmonicTime (m + 1)))
        (intervalIntegrable_stepWeight (harmonicTime (m + 1)) (harmonicTime n))).symm
      have hfirst := intervalIntegral.integral_nonneg (μ := volume) ha_le
        fun s _ ↦ (stepWeight_pos s).le
      have hsecond : ∫ s in harmonicTime (m + 1)..harmonicTime n, stepWeight s =
          (n : ℝ) - ((m : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using integral_stepWeight_harmonicTime hm1_le
      rw [show 1 - ((m : ℝ) + 1) / (n : ℝ) =
        (n : ℝ)⁻¹ * ((n : ℝ) - ((m : ℝ) + 1)) by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)

/-- Uniform tightness tail-mass lower bound: for every $\varepsilon > 0$, there exist $t > 0$
and $n_0 \ge 1$ such that $1 - \varepsilon \le n^{-1} \int_0^{\min(t_n, t)} \psi_e(t_n - s)\,ds$
for all $n \ge n_0$. -/
theorem exists_tail_stepWeight_integral_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ t > (0 : ℝ), ∃ n₀ ≥ (1 : ℕ), ∀ n ≥ n₀,
      1 - ε ≤
        (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..min (harmonicTime n) t, stepWeight (harmonicTime n - s) := by
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
  let t : ℝ := -Real.log δ
  have ht_pos : 0 < t :=
    neg_pos.mpr (Real.log_neg hδ_pos ((min_le_right _ _).trans_lt (by norm_num)))
  have hexp_lt : Real.exp (-t) < ε := by
    rw [show Real.exp (-t) = δ by simp [t, Real.exp_log hδ_pos]]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have htend : Tendsto (fun n : ℕ ↦ ((stepIndex (harmonicTime n - t) : ℝ) + 1) / (n : ℝ))
      atTop (𝓝 (Real.exp (-t))) := by
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_natCast_inv
    simpa [add_div] using (tendsto_stepIndex_div_exp_neg t).add h2
  obtain ⟨n₀, hn₀⟩ := ((htend.eventually (gt_mem_nhds hexp_lt)).and
    (eventually_ge_atTop (1 : ℕ))).exists_forall_of_atTop
  refine ⟨t, ht_pos, max n₀ 1, le_max_right _ _, fun n hn ↦ ?_⟩
  obtain ⟨hlt_ε, hn1⟩ := hn₀ n ((le_max_left _ _).trans hn)
  linarith [one_sub_stepIndex_div_le_inv_mul_integral_stepWeight hn1 ht_pos.le]

end Papers.arxiv_2304_01384
