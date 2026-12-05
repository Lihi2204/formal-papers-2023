module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Adway Girish, Manjesh
   Kumar Hanawal, Nikhil Karamchandani, "ICQ: A Quantization Scheme for Best-Arm Identification
   Over Bit-Constrained Channels", arXiv:2305.00528 (v1), https://arxiv.org/abs/2305.00528v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2305_00528.Algorithms
import PaperLib.Analysis.SpecialFunctions.LambertLower
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Confidence-Width Inflation Bounds and Lambert $W_{-1}$ Threshold Inversion

Establishes the closed-form expansion of $U(i, \delta)$, monotonicity and lower bounds of the
inflation factors, the multiplicative comparison $U(i, \delta) \le 2c\, U'(i, \delta)$ under
exponentially sparse communication ($t_i = \alpha^i$), and the Lambert $W_{-1}$ sample- and
round-threshold inversions for `SE` and `ICQ-SE` from `arXiv:2305.00528v1` (Section 5 and Appendix).

## Main declarations

* `Papers.arxiv_2305_00528.learnerConfWidth_eq_sum`: closed-form sum expansion of $U(i, \delta)$.
* `Papers.arxiv_2305_00528.sqrt_natCast_lt_two_pow`,
  `Papers.arxiv_2305_00528.one_le_icqAppendixFactor`,
  `Papers.arxiv_2305_00528.icqAppendixFactor_le_icqInflationFactor`,
  `Papers.arxiv_2305_00528.one_lt_icqInflationFactor`,
  `Papers.arxiv_2305_00528.icqInflationFactor_strictAnti_bits`: inflation-factor bounds.
* `Papers.arxiv_2305_00528.learnerConfWidth_le_two_mul_icqAppendixFactor`,
  `Papers.arxiv_2305_00528.learnerConfWidth_le_two_mul_icqInflationFactor`,
  `Papers.arxiv_2305_00528.learnerConfWidth_le_two_mul_icqInflationFactor_of_hoeffding`:
  multiplicative width comparison $U(i, \delta) \le 2c\, U'(i, \delta)$ for $t_i = \alpha^i$.
* `Papers.arxiv_2305_00528.seArmTerm`, `Papers.arxiv_2305_00528.icqArmTerm`,
  `Papers.arxiv_2305_00528.exists_round_agentConfWidth_le`,
  `Papers.arxiv_2305_00528.exists_round_se_width_le_quarter_gap`,
  `Papers.arxiv_2305_00528.exists_round_icq_width_le_quarter_gap`: Lambert $W_{-1}$ inversions.

## Source correspondence

* `sections/analysis.tex` & `sections/appendix.tex` (lines 75--123):
  expansion of $U(i, \delta)$, inflation factors, and $U(i, \delta) \le 2c\, U'(i, \delta)$.
* `sections/analysis.tex` &
  `sections/appendix.tex` (lines 152--173): Lambert $W_{-1}$ threshold inversion.

## Formalization Notes

See `README.md#formalization-notes` for the constant shift between `icqAppendixFactor` and
`icqInflationFactor`, the initial-width decay hypothesis (`sections/appendix.tex:117`), and the
transcription to $\sqrt{4K / \delta}$ (`sections/appendix.tex:166,172`, `analysis.tex:6,93`).
-/

public section

namespace Papers.arxiv_2305_00528

/-! ### Closed-form expansion of $U(i, \delta)$ and inflation-factor properties -/

/-- Closed-form expansion of $U(i, \delta)$ as a discounted sum of $U'(j, \delta)$ plus
$(2^{-B})^i (b - a)$. -/
theorem learnerConfWidth_eq_sum (a b : ℝ) (B : ℕ) (σ : ℝ) (K : ℕ) (batch : ℕ → ℕ) (i : ℕ) (δ : ℝ) :
    learnerConfWidth a b B σ K batch i δ = (1 + 1 / (2 ^ B : ℝ)) *
      (∑ j ∈ Finset.Icc 1 i, (1 / (2 ^ B : ℝ)) ^ (i - j) * agentConfWidth σ K batch j δ) +
      (1 / (2 ^ B : ℝ)) ^ i * (b - a) := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [learnerConfWidth_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    have hsum : ∑ j ∈ Finset.Icc 1 n,
        (1 / (2 ^ B : ℝ)) ^ (n + 1 - j) * agentConfWidth σ K batch j δ =
        (1 / (2 ^ B : ℝ)) * ∑ j ∈ Finset.Icc 1 n,
          (1 / (2 ^ B : ℝ)) ^ (n - j) * agentConfWidth σ K batch j δ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show n + 1 - j = n - j + 1 by have := (Finset.mem_Icc.mp hj).2; omega, pow_succ']; ring
    rw [hsum, Nat.sub_self, pow_zero]; ring

/-- Whenever $\alpha < 2^{2B}$, the square root $\sqrt{\alpha}$ is strictly smaller than $2^B$. -/
theorem sqrt_natCast_lt_two_pow {B α : ℕ} (hα : α < 2 ^ (2 * B)) :
    Real.sqrt (α : ℝ) < (2 ^ B : ℝ) := by
  have hcast : (α : ℝ) < (2 ^ B : ℝ) ^ 2 := by
    convert (Nat.cast_lt (α := ℝ)).mpr hα using 1; push_cast; ring
  exact (Real.sqrt_lt_sqrt (Nat.cast_nonneg α) hcast).trans_eq (Real.sqrt_sq (by positivity))

/-- For $\alpha < 2^{2B}$, the appendix width-inflation factor is at least $1$. -/
theorem one_le_icqAppendixFactor {B α : ℕ} (hα : α < 2 ^ (2 * B)) : 1 ≤ icqAppendixFactor B α := by
  rw [icqAppendixFactor_def]
  have hden : 0 < (2 ^ B : ℝ) - Real.sqrt (α : ℝ) := sub_pos.mpr (sqrt_natCast_lt_two_pow hα)
  have hq : 1 ≤ (2 ^ B : ℝ) / ((2 ^ B : ℝ) - Real.sqrt (α : ℝ)) :=
    (one_le_div hden).mpr (by linarith [Real.sqrt_nonneg (α : ℝ)])
  nlinarith [show (0 : ℝ) ≤ 1 / (2 ^ B : ℝ) by positivity]

/-- For $\alpha < 2^{2B}$, `icqAppendixFactor B α ≤ icqInflationFactor B α`. -/
theorem icqAppendixFactor_le_icqInflationFactor {B α : ℕ} (hα : α < 2 ^ (2 * B)) :
    icqAppendixFactor B α ≤ icqInflationFactor B α := by
  rw [icqAppendixFactor_def, icqInflationFactor_def]
  have hden : 0 < (2 ^ B : ℝ) - Real.sqrt (α : ℝ) := sub_pos.mpr (sqrt_natCast_lt_two_pow hα)
  exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (div_nonneg (by positivity) hden.le)

/-- For $\alpha < 2^{2B}$, the main-text inflation factor satisfies $1 < c$. -/
theorem one_lt_icqInflationFactor {B α : ℕ} (hα : α < 2 ^ (2 * B)) :
    1 < icqInflationFactor B α := by
  rw [icqInflationFactor_def]
  have hden : 0 < (2 ^ B : ℝ) - Real.sqrt (α : ℝ) := sub_pos.mpr (sqrt_natCast_lt_two_pow hα)
  have hq : 1 ≤ (2 ^ B : ℝ) / ((2 ^ B : ℝ) - Real.sqrt (α : ℝ)) :=
    (one_le_div hden).mpr (by linarith [Real.sqrt_nonneg (α : ℝ)])
  nlinarith [show (0 : ℝ) < 2 / (2 ^ B : ℝ) by positivity]

/-- Increasing the per-round bit budget from $B_1$ to $B_2 > B_1$ strictly decreases $c$. -/
theorem icqInflationFactor_strictAnti_bits {B₁ B₂ α : ℕ} (hB : B₁ < B₂)
    (hα : α < 2 ^ (2 * B₁)) : icqInflationFactor B₂ α < icqInflationFactor B₁ α := by
  rw [icqInflationFactor_def, icqInflationFactor_def]
  set x₁ : ℝ := (2 ^ B₁ : ℝ); set x₂ : ℝ := (2 ^ B₂ : ℝ); set s : ℝ := Real.sqrt (α : ℝ)
  have hx_lt : x₁ < x₂ := by
    dsimp [x₁, x₂]; exact_mod_cast (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr hB
  have hden₁ : 0 < x₁ - s := sub_pos.mpr (sqrt_natCast_lt_two_pow hα)
  have hden₂ : 0 < x₂ - s := by linarith
  have hquot_le : x₂ / (x₂ - s) ≤ x₁ / (x₁ - s) :=
    (div_le_div_iff₀ hden₂ hden₁).mpr (by nlinarith [Real.sqrt_nonneg (α : ℝ)])
  exact (mul_lt_mul_of_pos_right (by gcongr)
    (div_pos ((by positivity : 0 < x₁).trans hx_lt) hden₂)).trans_le
    (mul_le_mul_of_nonneg_left hquot_le (by positivity))

/-! ### Multiplicative confidence-width bound $U(i, \delta) \le 2c\, U'(i, \delta)$ -/

private lemma geom_sum_Icc_one (r : ℝ) (i : ℕ) :
    (r - 1) * (∑ j ∈ Finset.Icc 1 i, r ^ j) = r * (r ^ i - 1) := by
  induction i with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih, pow_succ]; ring

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

/-- Tighter appendix confidence-width bound: under $t_i = \alpha^i$ with $1 \le B$,
$1 \le \alpha < 2^{2B}$, $1 \le K$, $a \le b$, $\sigma > 0$, and
$0 < \delta \le 4 K \alpha^2 \exp(-(b - a)^2 / (2 \sigma^2))$, every round $i \ge 1$ satisfies
$U(i, \delta) \le 2 c_{\mathrm{app}}\, U'(i, \delta)$. -/
theorem learnerConfWidth_le_two_mul_icqAppendixFactor {B α K i : ℕ} {a b σ δ : ℝ}
    (hB : 1 ≤ B) (hα_pos : 1 ≤ α) (hα : α < 2 ^ (2 * B)) (hK : 1 ≤ K) (hab : a ≤ b)
    (hσ : 0 < σ) (hδ_pos : 0 < δ)
    (hδ : δ ≤ 4 * (K : ℝ) * (α : ℝ) ^ 2 * Real.exp (-(b - a) ^ 2 / (2 * σ ^ 2))) (hi : 1 ≤ i) :
    learnerConfWidth a b B σ K (expBatch α) i δ ≤
      2 * icqAppendixFactor B α * agentConfWidth σ K (expBatch α) i δ := by
  rw [learnerConfWidth_eq_sum]
  set x : ℝ := (2 ^ B : ℝ); set s : ℝ := Real.sqrt (α : ℝ); set ti : ℝ := (α : ℝ) ^ i
  have hx_pos : 0 < x := zero_lt_one.trans (one_lt_pow₀ one_lt_two (by omega))
  have hα_real : 1 ≤ (α : ℝ) := by exact_mod_cast hα_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (zero_lt_one.trans_le hα_real)
  have hs_lt : s < x := sqrt_natCast_lt_two_pow hα
  have hden : 0 < x - s := sub_pos.mpr hs_lt
  have hK_real : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hα_le_ti : (α : ℝ) ≤ ti := (pow_one (α : ℝ)).symm.trans_le (pow_le_pow_right₀ hα_real hi)
  have hexp_le : Real.exp ((b - a) ^ 2 / (2 * σ ^ 2)) ≤ 4 * (K : ℝ) * (α : ℝ) ^ 2 / δ := by
    rw [le_div_iff₀ hδ_pos]
    have hmul := mul_le_mul_of_nonneg_right hδ (Real.exp_pos ((b - a) ^ 2 / (2 * σ ^ 2))).le
    rw [mul_assoc (4 * (K : ℝ) * (α : ℝ) ^ 2), ← Real.exp_add,
      show -(b - a) ^ 2 / (2 * σ ^ 2) + (b - a) ^ 2 / (2 * σ ^ 2) = 0 by ring,
      Real.exp_zero, mul_one] at hmul; linarith
  have harg_base : 1 ≤ 4 * (K : ℝ) * (α : ℝ) ^ 2 / δ :=
    (Real.one_le_exp (by positivity)).trans hexp_le
  have harg_i_le : 4 * (K : ℝ) * (α : ℝ) ^ 2 / δ ≤ 4 * (K : ℝ) * ti ^ 2 / δ := by gcongr
  set L : ℝ := Real.sqrt (2 * Real.log (4 * (K : ℝ) * ti ^ 2 / δ))
  have hlog_i_nn : 0 ≤ 2 * Real.log (4 * (K : ℝ) * ti ^ 2 / δ) :=
    mul_nonneg zero_le_two (Real.log_nonneg (harg_base.trans harg_i_le))
  have hU_i_eq : agentConfWidth σ K (expBatch α) i δ = σ * (L / s ^ i) := by
    rw [agentConfWidth_def, show (cumPulls (expBatch α) i : ℝ) = ti by
      rw [cumPulls_expBatch hα_pos hi]; push_cast; rfl,
      Real.sqrt_div hlog_i_nn, sqrt_pow_nonneg (Nat.cast_nonneg α) i]
  have hsum_le : (1 + 1 / x) *
      (∑ j ∈ Finset.Icc 1 i, (1 / x) ^ (i - j) * agentConfWidth σ K (expBatch α) j δ) ≤
      icqAppendixFactor B α * agentConfWidth σ K (expBatch α) i δ := by
    have hterm_le : ∀ j ∈ Finset.Icc 1 i,
        (1 / x) ^ (i - j) * agentConfWidth σ K (expBatch α) j δ ≤
          σ * L * (1 / x) ^ i * (x / s) ^ j := by
      intro j hj; obtain ⟨hj1, hji⟩ := Finset.mem_Icc.mp hj
      have hα_le_tj : (α : ℝ) ≤ (α : ℝ) ^ j :=
        (pow_one (α : ℝ)).symm.trans_le (pow_le_pow_right₀ hα_real hj1)
      have htj_le_ti : (α : ℝ) ^ j ≤ ti := pow_le_pow_right₀ hα_real hji
      have harg_j : 1 ≤ 4 * (K : ℝ) * ((α : ℝ) ^ j) ^ 2 / δ := harg_base.trans (by gcongr)
      have hUj_le : agentConfWidth σ K (expBatch α) j δ ≤ σ * (L / s ^ j) := by
        rw [agentConfWidth_def, show (cumPulls (expBatch α) j : ℝ) = (α : ℝ) ^ j by
          rw [cumPulls_expBatch hα_pos hj1]; push_cast; rfl,
          Real.sqrt_div (mul_nonneg zero_le_two (Real.log_nonneg harg_j)),
          sqrt_pow_nonneg (Nat.cast_nonneg α) j]
        have hlj : Real.sqrt (2 * Real.log (4 * (K : ℝ) * ((α : ℝ) ^ j) ^ 2 / δ)) ≤ L :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (Real.log_le_log (zero_lt_one.trans_le harg_j) (by gcongr)) zero_le_two)
        gcongr
      have hpow_split : (1 / x) ^ (i - j) * (1 / s ^ j) = (1 / x) ^ i * (x / s) ^ j := by
        rw [one_div_pow, one_div_pow, div_pow, show x ^ i = x ^ (i - j) * x ^ j by
          rw [← pow_add, Nat.sub_add_cancel hji]]; field_simp [hx_pos.ne', hs_pos.ne']
      exact (mul_le_mul_of_nonneg_left hUj_le (by positivity)).trans_eq (by
        rw [show (1 / x) ^ (i - j) * (σ * (L / s ^ j)) =
          σ * L * ((1 / x) ^ (i - j) * (1 / s ^ j)) by ring, hpow_split]; ring)
    set r : ℝ := x / s
    have hr_gt_one : 1 < r := (one_lt_div hs_pos).mpr hs_lt
    have hgeom : ∑ j ∈ Finset.Icc 1 i, r ^ j ≤ r ^ (i + 1) / (r - 1) := by
      rw [le_div_iff₀ (sub_pos.mpr hr_gt_one), mul_comm, geom_sum_Icc_one, pow_succ']
      linarith [zero_lt_one.trans hr_gt_one]
    have hgeom_simp : (1 / x) ^ i * (r ^ (i + 1) / (r - 1)) = (x / (x - s)) / s ^ i := by
      rw [one_div_pow, show r - 1 = (x - s) / s by dsimp [r]; field_simp [hs_pos.ne']]
      dsimp [r]; rw [div_pow, pow_succ, pow_succ]; field_simp [hx_pos.ne', hs_pos.ne', hden.ne']
    calc (1 + 1 / x) *
          (∑ j ∈ Finset.Icc 1 i, (1 / x) ^ (i - j) * agentConfWidth σ K (expBatch α) j δ)
        ≤ (1 + 1 / x) * (∑ j ∈ Finset.Icc 1 i, σ * L * (1 / x) ^ i * r ^ j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = (1 + 1 / x) * (σ * L * ((1 / x) ^ i * ∑ j ∈ Finset.Icc 1 i, r ^ j)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 + 1 / x) * (σ * L * ((1 / x) ^ i * (r ^ (i + 1) / (r - 1)))) := by gcongr
      _ = icqAppendixFactor B α * agentConfWidth σ K (expBatch α) i δ := by
          rw [hgeom_simp, icqAppendixFactor_def, hU_i_eq]; dsimp [x, s]; ring
  have hinit_le :
      (1 / x) ^ i * (b - a) ≤ icqAppendixFactor B α * agentConfWidth σ K (expBatch α) i δ := by
    have hlog_ge : (b - a) ^ 2 / (2 * σ ^ 2) ≤ Real.log (4 * (K : ℝ) * ti ^ 2 / δ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (hexp_le.trans harg_i_le))
    have hba_sq : (b - a) ^ 2 ≤ (σ * L) ^ 2 := by
      nlinarith [(div_le_iff₀ (by positivity : 0 < 2 * σ ^ 2)).mp hlog_ge, Real.sq_sqrt hlog_i_nn]
    have hba_le : b - a ≤ σ * L := (Real.sqrt_sq (sub_nonneg.mpr hab)).symm.trans_le
      ((Real.sqrt_le_sqrt hba_sq).trans_eq (Real.sqrt_sq (by positivity)))
    have hpow_le : (1 / x) ^ i ≤ 1 / s ^ i := (one_div_pow x i).trans_le
      (one_div_le_one_div_of_le (pow_pos hs_pos i) (pow_le_pow_left₀ hs_pos.le hs_lt.le i))
    exact (mul_le_mul hpow_le hba_le (sub_nonneg.mpr hab) (by positivity)).trans
      ((by rw [hU_i_eq]; ring : (1 / s ^ i) * (σ * L) =
          1 * agentConfWidth σ K (expBatch α) i δ).trans_le
        (mul_le_mul_of_nonneg_right (one_le_icqAppendixFactor hα) (by rw [hU_i_eq]; positivity)))
  linarith

/-- Main-text confidence-width bound: under $t_i = \alpha^i$ with $1 \le B$,
$1 \le \alpha < 2^{2B}$, $1 \le K$, $a \le b$, $\sigma > 0$, and
$0 < \delta \le 4 K \alpha^2 \exp(-(b - a)^2 / (2 \sigma^2))$, every round $i \ge 1$ satisfies
$U(i, \delta) \le 2 c\, U'(i, \delta)$. -/
theorem learnerConfWidth_le_two_mul_icqInflationFactor {B α K i : ℕ} {a b σ δ : ℝ}
    (hB : 1 ≤ B) (hα_pos : 1 ≤ α) (hα : α < 2 ^ (2 * B)) (hK : 1 ≤ K) (hab : a ≤ b)
    (hσ : 0 < σ) (hδ_pos : 0 < δ)
    (hδ : δ ≤ 4 * (K : ℝ) * (α : ℝ) ^ 2 * Real.exp (-(b - a) ^ 2 / (2 * σ ^ 2))) (hi : 1 ≤ i) :
    learnerConfWidth a b B σ K (expBatch α) i δ ≤
      2 * icqInflationFactor B α * agentConfWidth σ K (expBatch α) i δ := by
  have happ := learnerConfWidth_le_two_mul_icqAppendixFactor hB hα_pos hα hK hab hσ hδ_pos hδ hi
  have hfac := icqAppendixFactor_le_icqInflationFactor hα
  have hU_nn : 0 ≤ agentConfWidth σ K (expBatch α) i δ := by rw [agentConfWidth_def]; positivity
  exact happ.trans (by gcongr)

/-- In the Hoeffding subgaussian regime $(b - a) / 2 \le \sigma$ with $1 < \alpha$, $1 \le K$, and
$\delta \le 1$, $\delta \le 4 K \alpha^2 \exp(-(b - a)^2 / (2 \sigma^2))$ holds automatically. -/
theorem le_four_mul_sq_mul_exp_of_hoeffding {α K : ℕ} {a b σ δ : ℝ}
    (hα : 1 < α) (hK : 1 ≤ K) (hab : a ≤ b) (hσ_pos : 0 < σ)
    (hσ : (b - a) / 2 ≤ σ) (hδ : δ ≤ 1) :
    δ ≤ 4 * (K : ℝ) * (α : ℝ) ^ 2 * Real.exp (-(b - a) ^ 2 / (2 * σ ^ 2)) := by
  have hα2 : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (show 2 ≤ α from hα)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hexp_ge : Real.exp (-2) ≤ Real.exp (-(b - a) ^ 2 / (2 * σ ^ 2)) :=
    Real.exp_le_exp.mpr ((le_div_iff₀ (by positivity : 0 < 2 * σ ^ 2)).mpr
      (by nlinarith [sub_nonneg.mpr hab]))
  have he2_lt : Real.exp 2 < 16 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have hone_le : 1 ≤ 16 * Real.exp (-2) := by
    rw [Real.exp_neg]; exact (le_mul_inv_iff₀ (Real.exp_pos 2)).mpr (by linarith)
  exact hδ.trans (hone_le.trans
    (mul_le_mul (by nlinarith) hexp_ge (Real.exp_pos _).le (by positivity)))

/-- Unconditional Hoeffding-regime confidence-width bound: when $(b - a) / 2 \le \sigma$,
$1 < \alpha < 2^{2B}$, $1 \le K$, and $0 < \delta \le 1$, $U(i, \delta) \le 2 c\, U'(i, \delta)$. -/
theorem learnerConfWidth_le_two_mul_icqInflationFactor_of_hoeffding {B α K i : ℕ} {a b σ δ : ℝ}
    (hB : 1 ≤ B) (hα_gt : 1 < α) (hα : α < 2 ^ (2 * B)) (hK : 1 ≤ K) (hab : a ≤ b)
    (hσ_pos : 0 < σ) (hσ : (b - a) / 2 ≤ σ) (hδ_pos : 0 < δ) (hδ : δ ≤ 1) (hi : 1 ≤ i) :
    learnerConfWidth a b B σ K (expBatch α) i δ ≤
      2 * icqInflationFactor B α * agentConfWidth σ K (expBatch α) i δ :=
  learnerConfWidth_le_two_mul_icqInflationFactor hB (by omega) hα hK hab hσ_pos hδ_pos
    (le_four_mul_sq_mul_exp_of_hoeffding hα_gt hK hab hσ_pos hσ hδ) hi

/-! ### Lambert $W_{-1}$ threshold inversion for `SE` and `ICQ-SE` -/

/-- Per-arm sample-complexity term for unquantized batched `SE`:
`(102 * α * σ ^ 2 / Δ ^ 2) * log (64 * σ ^ 2 * √(4 * K / δ) / Δ ^ 2) + 1`. -/
noncomputable def seArmTerm (α K : ℕ) (σ Δ δ : ℝ) : ℝ :=
  102 * (α : ℝ) * σ ^ 2 / Δ ^ 2 * Real.log (64 * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) + 1

lemma seArmTerm_def (α K : ℕ) (σ Δ δ : ℝ) :
    seArmTerm α K σ Δ δ = 102 * (α : ℝ) * σ ^ 2 / Δ ^ 2 *
      Real.log (64 * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) + 1 := by rfl

/-- Per-arm sample-complexity term for `ICQ-SE` with `c = icqInflationFactor B α`:
`(410 * α * c ^ 2 * σ ^ 2 / Δ ^ 2) * log (256 * c ^ 2 * σ ^ 2 * √(4 * K / δ) / Δ ^ 2) + 1`. -/
noncomputable def icqArmTerm (B α K : ℕ) (σ Δ δ : ℝ) : ℝ :=
  410 * (α : ℝ) * (icqInflationFactor B α) ^ 2 * σ ^ 2 / Δ ^ 2 *
    Real.log (256 * (icqInflationFactor B α) ^ 2 * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) + 1

lemma icqArmTerm_def (B α K : ℕ) (σ Δ δ : ℝ) :
    icqArmTerm B α K σ Δ δ = 410 * (α : ℝ) * (icqInflationFactor B α) ^ 2 * σ ^ 2 / Δ ^ 2 *
      Real.log (256 * (icqInflationFactor B α) ^ 2 * σ ^ 2 *
        Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) + 1 := by rfl

private lemma sqrt_inv_eq {K : ℕ} {δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) :
    Real.sqrt (4 * (K : ℝ) / δ) * Real.sqrt (δ / (4 * (K : ℝ))) = 1 := by
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
  rw [← Real.sqrt_mul (by positivity),
    show (4 * (K : ℝ) / δ) * (δ / (4 * (K : ℝ))) = 1 by field_simp [hδ.ne', hK_pos.ne'],
    Real.sqrt_one]

private lemma log_scaled_inv_pos {K : ℕ} {m σ Δ δ : ℝ} (hK : 1 ≤ K) (hm : 0 < m)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hsmall : (Δ ^ 2 / (m * σ ^ 2)) * Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    0 < Real.log (m * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) := by
  set y : ℝ := (Δ ^ 2 / (m * σ ^ 2)) * Real.sqrt (δ / (4 * (K : ℝ)))
  set z : ℝ := m * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2
  have hyz : z * y = 1 := by
    have hsq := sqrt_inv_eq hK hδ; dsimp [y, z]; field_simp [hm.ne', hσ.ne', hΔ.ne']; nlinarith
  have hy_lt_one : y < 1 := hsmall.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  exact Real.log_pos (by have hz : 0 < z := (by positivity); rw [← hyz]; nlinarith)

/-- Under $\frac{\Delta^2}{64 \sigma^2} \sqrt{\frac{\delta}{4K}} < e^{-1}$ with $1 \le \alpha$,
the `SE` per-arm sample-complexity term exceeds $1$. -/
theorem one_lt_seArmTerm {α K : ℕ} {σ Δ δ : ℝ}
    (hα : 1 ≤ α) (hK : 1 ≤ K) (hσ : 0 < σ) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hsmall : (Δ ^ 2 / (64 * σ ^ 2)) * Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    1 < seArmTerm α K σ Δ δ := by
  rw [seArmTerm_def]; have hα_pos : 0 < (α : ℝ) := by exact_mod_cast hα
  have hlog := log_scaled_inv_pos hK (by norm_num : (0 : ℝ) < 64) hσ hΔ hδ hsmall
  linarith [show 0 < 102 * (α : ℝ) * σ ^ 2 / Δ ^ 2 *
    Real.log (64 * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) by positivity]

/-- Under $\frac{\Delta^2}{256 c^2 \sigma^2} \sqrt{\frac{\delta}{4K}} < e^{-1}$ with
$1 \le \alpha < 2^{2B}$, the `ICQ-SE` per-arm sample-complexity term exceeds $1$. -/
theorem one_lt_icqArmTerm {B α K : ℕ} {σ Δ δ : ℝ}
    (hα_pos : 1 ≤ α) (hα : α < 2 ^ (2 * B)) (hK : 1 ≤ K) (hσ : 0 < σ) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hsmall : (Δ ^ 2 / (256 * (icqInflationFactor B α) ^ 2 * σ ^ 2)) *
      Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    1 < icqArmTerm B α K σ Δ δ := by
  rw [icqArmTerm_def]; have hα_real : 0 < (α : ℝ) := by exact_mod_cast hα_pos
  have hc_pos : 0 < icqInflationFactor B α := zero_lt_one.trans (one_lt_icqInflationFactor hα)
  have hlog := log_scaled_inv_pos hK (by positivity : 0 < 256 * (icqInflationFactor B α) ^ 2)
    hσ hΔ hδ hsmall
  linarith [show 0 < 410 * (α : ℝ) * (icqInflationFactor B α) ^ 2 * σ ^ 2 / Δ ^ 2 *
    Real.log (256 * (icqInflationFactor B α) ^ 2 * σ ^ 2 *
      Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) by positivity]

/-- Unified Lambert $W_{-1}$ threshold inversion for `agentConfWidth` under $t_i = \alpha^i$:
whenever $A \sqrt{\delta / (4K)} < e^{-1}$ for $A = \kappa^2 / (4 \sigma^2)$, there exists an
active round $i \ge 1$ at which $U'(i, \delta) \le \kappa$ with explicit bounds on $\alpha^i$ and
$i$. -/
theorem exists_round_agentConfWidth_le {α K : ℕ} {σ δ κ : ℝ}
    (hα : 1 < α) (hK : 1 ≤ K) (hσ : 0 < σ) (hδ : 0 < δ) (hκ : 0 < κ)
    (hsmall : (κ ^ 2 / (4 * σ ^ 2)) * Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    let A := κ ^ 2 / (4 * σ ^ 2)
    ∃ i : ℕ, 1 ≤ i ∧ agentConfWidth σ K (expBatch α) i δ ≤ κ ∧
      ((α ^ i : ℕ) : ℝ) ≤ max (α : ℝ) ((α : ℝ) * (Real.exp 1 / (Real.exp 1 - 1)) / A *
        Real.log (Real.sqrt (4 * (K : ℝ) / δ) / A)) ∧
      (i : ℝ) ≤ Real.logb (α : ℝ) (max (α : ℝ) ((α : ℝ) * (Real.exp 1 / (Real.exp 1 - 1)) / A *
        Real.log (Real.sqrt (4 * (K : ℝ) / δ) / A))) := by
  intro A
  have hα_real : 1 < (α : ℝ) := by exact_mod_cast hα
  have hα_pos : 0 < (α : ℝ) := zero_lt_one.trans hα_real
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set y : ℝ := A * Real.sqrt (δ / (4 * (K : ℝ)))
  have hy_pos : 0 < y := by positivity
  have hy_mem : y ∈ Set.Ioc 0 (Real.exp (-1)) := ⟨hy_pos, hsmall.le⟩
  have hny_mem : -y ∈ Set.Ico (-Real.exp (-1)) 0 := ⟨neg_le_neg hsmall.le, neg_lt_zero.mpr hy_pos⟩
  set w : ℝ := -Real.lambertWLower (-y); set xStar : ℝ := w / A
  have hw_ge_one : 1 ≤ w := by linarith [Real.lambertWLower_le_neg_one hny_mem]
  have hxStar_pos : 0 < xStar := div_pos (zero_lt_one.trans_le hw_ge_one) hA_pos
  set M₀ : ℝ := (α : ℝ) * (Real.exp 1 / (Real.exp 1 - 1)) / A *
    Real.log (Real.sqrt (4 * (K : ℝ) / δ) / A)
  set M : ℝ := max (α : ℝ) M₀
  have hw_le : w ≤ (Real.exp 1 / (Real.exp 1 - 1)) *
      Real.log (Real.sqrt (4 * (K : ℝ) / δ) / A) := by
    have hinv_y : Real.sqrt (4 * (K : ℝ) / δ) / A = y⁻¹ := by
      have hsq := sqrt_inv_eq hK hδ; dsimp [y]; field_simp [hA_pos.ne']; linarith
    have hge := Real.lambertWLower_ge_mul_log_neg hny_mem
    rw [neg_neg] at hge; rw [hinv_y, Real.log_inv]; linarith
  have hxStar_mul_le : (α : ℝ) * xStar ≤ M₀ :=
    (by dsimp [xStar]; ring : (α : ℝ) * xStar = ((α : ℝ) / A) * w).trans_le
      ((mul_le_mul_of_nonneg_left hw_le (by positivity)).trans_eq (by dsimp [M₀]; ring))
  have hexists_i : ∃ i : ℕ, 1 ≤ i ∧ xStar ≤ ((α ^ i : ℕ) : ℝ) ∧ ((α ^ i : ℕ) : ℝ) ≤ M := by
    by_cases hle : xStar ≤ (α : ℝ)
    · exact ⟨1, le_rfl, by simpa using hle, by rw [pow_one]; exact le_max_left (α : ℝ) M₀⟩
    · push Not at hle; set k : ℕ := ⌊Real.logb (α : ℝ) xStar⌋₊
      refine ⟨k + 1, Nat.le_add_left 1 k, ?_, ?_⟩
      · have hlt_logb : Real.logb (α : ℝ) xStar < ((k + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb (α : ℝ) xStar)
        have hlt_rpow := (Real.logb_lt_iff_lt_rpow hα_real hxStar_pos).mp hlt_logb
        rw [Real.rpow_natCast] at hlt_rpow; exact_mod_cast hlt_rpow.le
      · have hle_rpow := (Real.le_logb_iff_rpow_le hα_real hxStar_pos).mp
          (Nat.floor_le (Real.logb_pos hα_real (hα_real.trans hle)).le)
        rw [Real.rpow_natCast] at hle_rpow
        exact (by push_cast; rw [pow_succ'] : ((α ^ (k + 1) : ℕ) : ℝ) =
          (α : ℝ) * (α : ℝ) ^ k).trans_le ((mul_le_mul_of_nonneg_left hle_rpow hα_pos.le).trans
            (hxStar_mul_le.trans (le_max_right (α : ℝ) M₀)))
  obtain ⟨i, hi, hxStar_le, hpow_le_M⟩ := hexists_i
  refine ⟨i, hi, ?_, hpow_le_M, ?_⟩
  · set ti : ℝ := ((α ^ i : ℕ) : ℝ)
    have hti_pos : 0 < ti := by dsimp [ti]; positivity
    have hw_le_Ati : w ≤ A * ti := by
      have hmul := mul_le_mul_of_nonneg_left hxStar_le hA_pos.le
      linarith [show A * xStar = w by dsimp [xStar]; field_simp [hA_pos.ne']]
    have hti_exp_le : ti * Real.exp (-(A * ti)) ≤ Real.sqrt (δ / (4 * (K : ℝ))) :=
      le_of_mul_le_mul_left (by simpa [y, mul_assoc] using
        (Real.neg_mul_exp_neg_le_iff (hw_ge_one.trans hw_le_Ati) hy_mem).mpr hw_le_Ati) hA_pos
    have hsq_le : ti ^ 2 * Real.exp (-(2 * A * ti)) ≤ δ / (4 * (K : ℝ)) := by
      have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hti_exp_le
      rw [Real.sq_sqrt (by positivity), mul_pow, sq (Real.exp _), ← Real.exp_add] at hsq
      rwa [show -(A * ti) + -(A * ti) = -(2 * A * ti) by ring] at hsq
    have harg_le_exp : 4 * (K : ℝ) * ti ^ 2 / δ ≤ Real.exp (2 * A * ti) := by
      rw [div_le_iff₀ hδ]
      have hmul := mul_le_mul_of_nonneg_right hsq_le
        (mul_nonneg (by positivity : 0 ≤ 4 * (K : ℝ)) (Real.exp_pos (2 * A * ti)).le)
      have hcancel : Real.exp (-(2 * A * ti)) * Real.exp (2 * A * ti) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact (by rw [show ti ^ 2 * Real.exp (-(2 * A * ti)) *
          (4 * (K : ℝ) * Real.exp (2 * A * ti)) =
          4 * (K : ℝ) * ti ^ 2 * (Real.exp (-(2 * A * ti)) * Real.exp (2 * A * ti)) by ring,
        hcancel, mul_one] : 4 * (K : ℝ) * ti ^ 2 =
          ti ^ 2 * Real.exp (-(2 * A * ti)) * (4 * (K : ℝ) * Real.exp (2 * A * ti))).trans_le
        (hmul.trans_eq (by field_simp [hK_pos.ne']))
    have hlog_le : Real.log (4 * (K : ℝ) * ti ^ 2 / δ) ≤ 2 * A * ti :=
      (Real.log_le_log (by positivity) harg_le_exp).trans_eq (Real.log_exp _)
    have hquot_le : 2 * Real.log (4 * (K : ℝ) * ti ^ 2 / δ) / ti ≤ (κ / σ) ^ 2 := by
      rw [div_le_iff₀ hti_pos]
      have h4A : 4 * A = (κ / σ) ^ 2 := by dsimp [A]; field_simp [hσ.ne']
      linarith [show (4 * A) * ti = (κ / σ) ^ 2 * ti by rw [h4A]]
    have hsqrt_le : Real.sqrt (2 * Real.log (4 * (K : ℝ) * ti ^ 2 / δ) / ti) ≤ κ / σ :=
      (Real.sqrt_le_sqrt hquot_le).trans_eq (Real.sqrt_sq (by positivity))
    rw [agentConfWidth_def, cumPulls_expBatch (by omega) hi]
    exact (mul_le_mul_of_nonneg_left hsqrt_le hσ.le).trans_eq (by field_simp [hσ.ne'])
  · rw [show ((α ^ i : ℕ) : ℝ) = (α : ℝ) ^ i by push_cast; rfl] at hpow_le_M
    exact (by rw [Real.logb_self_eq_one hα_real, mul_one] :
      (i : ℝ) = (i : ℝ) * Real.logb (α : ℝ) (α : ℝ)).trans_le
      ((Real.logb_pow (α : ℝ) (α : ℝ) i).symm.trans_le
        (Real.logb_le_logb_of_le hα_real (pow_pos hα_pos i) hpow_le_M))

private lemma exists_round_scaled_armTerm {α K : ℕ} {m C σ Δ δ κ : ℝ}
    (hα : 1 < α) (hK : 1 ≤ K) (hm : 0 < m) (hσ : 0 < σ) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hκ : 0 < κ) (hA_eq : κ ^ 2 / (4 * σ ^ 2) = Δ ^ 2 / (m * σ ^ 2))
    (hconst : m * (Real.exp 1 / (Real.exp 1 - 1)) ≤ C)
    (hsmall : (Δ ^ 2 / (m * σ ^ 2)) * Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    let T := C * (α : ℝ) * σ ^ 2 / Δ ^ 2 *
      Real.log (m * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) + 1
    ∃ i : ℕ, 1 ≤ i ∧ agentConfWidth σ K (expBatch α) i δ ≤ κ ∧
      ((α ^ i : ℕ) : ℝ) ≤ max (α : ℝ) T ∧ (i : ℝ) ≤ max 1 (Real.logb (α : ℝ) T) := by
  intro T
  obtain ⟨i, hi, hw, hpow, hlogb⟩ := exists_round_agentConfWidth_le hα hK hσ hδ hκ (by rwa [hA_eq])
  rw [hA_eq] at hpow hlogb
  set L : ℝ := Real.log (m * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2)
  have hL_pos : 0 < L := log_scaled_inv_pos hK hm hσ hΔ hδ hsmall
  have hM_le : (α : ℝ) * (Real.exp 1 / (Real.exp 1 - 1)) / (Δ ^ 2 / (m * σ ^ 2)) *
      Real.log (Real.sqrt (4 * (K : ℝ) / δ) / (Δ ^ 2 / (m * σ ^ 2))) ≤ T := by
    rw [show Real.sqrt (4 * (K : ℝ) / δ) / (Δ ^ 2 / (m * σ ^ 2)) =
      m * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2 by field_simp [hm.ne', hσ.ne', hΔ.ne']]
    change (α : ℝ) * (Real.exp 1 / (Real.exp 1 - 1)) / (Δ ^ 2 / (m * σ ^ 2)) * L ≤ T
    rw [show (α : ℝ) * (Real.exp 1 / (Real.exp 1 - 1)) / (Δ ^ 2 / (m * σ ^ 2)) * L =
      (m * (Real.exp 1 / (Real.exp 1 - 1))) * ((α : ℝ) * σ ^ 2 / Δ ^ 2 * L) by
      field_simp [hm.ne', hσ.ne', hΔ.ne']]
    have hstep := mul_le_mul_of_nonneg_right hconst
      (by positivity : 0 ≤ (α : ℝ) * σ ^ 2 / Δ ^ 2 * L)
    dsimp [T]; linarith [show C * ((α : ℝ) * σ ^ 2 / Δ ^ 2 * L) =
      C * (α : ℝ) * σ ^ 2 / Δ ^ 2 * L by ring]
  have hmax_le := max_le_max_left (α : ℝ) hM_le
  have hα_real : 1 < (α : ℝ) := by exact_mod_cast hα
  have hlogb_max : Real.logb (α : ℝ) (max (α : ℝ) T) ≤ max 1 (Real.logb (α : ℝ) T) := by
    rcases max_choice (α : ℝ) T with hmax | hmax
    · rw [hmax, Real.logb_self_eq_one hα_real]; exact le_max_left 1 _
    · rw [hmax]; exact le_max_right 1 _
  exact ⟨i, hi, hw, hpow.trans hmax_le, (hlogb.trans (Real.logb_le_logb_of_le hα_real
    (lt_of_lt_of_le (zero_lt_one.trans hα_real) (le_max_left _ _)) hmax_le)).trans hlogb_max⟩

/-- Quarter-gap round and sample threshold for unquantized batched `SE`: when
$\frac{\Delta^2}{64 \sigma^2} \sqrt{\frac{\delta}{4K}} < e^{-1}$, there exists an active round
$i \ge 1$ with $4 U'(i, \delta) \le \Delta$, $\alpha^i \le \max(\alpha, \mathrm{seArmTerm})$, and
$i \le \max(1, \log_\alpha(\mathrm{seArmTerm}))$. -/
theorem exists_round_se_width_le_quarter_gap {α K : ℕ} {σ Δ δ : ℝ}
    (hα : 1 < α) (hK : 1 ≤ K) (hσ : 0 < σ) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hsmall : (Δ ^ 2 / (64 * σ ^ 2)) * Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    ∃ i : ℕ, 1 ≤ i ∧ 4 * agentConfWidth σ K (expBatch α) i δ ≤ Δ ∧
      ((α ^ i : ℕ) : ℝ) ≤ max (α : ℝ) (seArmTerm α K σ Δ δ) ∧
      (i : ℝ) ≤ max 1 (Real.logb (α : ℝ) (seArmTerm α K σ Δ δ)) := by
  have h64 : 64 * (Real.exp 1 / (Real.exp 1 - 1)) ≤ 102 := by
    have he := Real.exp_one_gt_d9; rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨i, hi, hw, hpow, hlogb⟩ := exists_round_scaled_armTerm hα hK (by norm_num) hσ hΔ hδ
    (by positivity : 0 < Δ / 4) (by ring) h64 hsmall
  rw [← seArmTerm_def] at hpow hlogb; exact ⟨i, hi, by linarith, hpow, hlogb⟩

/-- Quarter-gap round and sample threshold for `ICQ-SE`: under $1 \le B$, $1 < \alpha < 2^{2B}$,
$\delta \le 4 K \alpha^2 \exp(-(b - a)^2 / (2 \sigma^2))$, and
$\frac{\Delta^2}{256 c^2 \sigma^2} \sqrt{\frac{\delta}{4K}} < e^{-1}$, there exists an active round
$i \ge 1$ with $4 U(i, \delta) \le \Delta$, $\alpha^i \le \max(\alpha, \mathrm{icqArmTerm})$, and
$i \le \max(1, \log_\alpha(\mathrm{icqArmTerm}))$. -/
theorem exists_round_icq_width_le_quarter_gap {B α K : ℕ} {a b σ Δ δ : ℝ}
    (hB : 1 ≤ B) (hα_gt : 1 < α) (hα : α < 2 ^ (2 * B)) (hK : 1 ≤ K) (hab : a ≤ b)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hδ_pos : 0 < δ)
    (hδ : δ ≤ 4 * (K : ℝ) * (α : ℝ) ^ 2 * Real.exp (-(b - a) ^ 2 / (2 * σ ^ 2)))
    (hsmall : (Δ ^ 2 / (256 * (icqInflationFactor B α) ^ 2 * σ ^ 2)) *
      Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    ∃ i : ℕ, 1 ≤ i ∧ 4 * learnerConfWidth a b B σ K (expBatch α) i δ ≤ Δ ∧
      ((α ^ i : ℕ) : ℝ) ≤ max (α : ℝ) (icqArmTerm B α K σ Δ δ) ∧
      (i : ℝ) ≤ max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ Δ δ)) := by
  set c : ℝ := icqInflationFactor B α
  have hc_pos : 0 < c := zero_lt_one.trans (one_lt_icqInflationFactor hα)
  have h256 : (256 * c ^ 2) * (Real.exp 1 / (Real.exp 1 - 1)) ≤ 410 * c ^ 2 := by
    have hbase : 256 * (Real.exp 1 / (Real.exp 1 - 1)) ≤ 410 := by
      have he := Real.exp_one_gt_d9; rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
    nlinarith [sq_nonneg c]
  obtain ⟨i, hi, hw, hpow, hlogb⟩ := exists_round_scaled_armTerm hα_gt hK
    (by positivity : 0 < 256 * c ^ 2) hσ hΔ hδ_pos (by positivity : 0 < Δ / (8 * c))
    (by field_simp [hc_pos.ne', hσ.ne']; ring) h256 hsmall
  have hTeq : 410 * c ^ 2 * (α : ℝ) * σ ^ 2 / Δ ^ 2 *
      Real.log (256 * c ^ 2 * σ ^ 2 * Real.sqrt (4 * (K : ℝ) / δ) / Δ ^ 2) + 1 =
      icqArmTerm B α K σ Δ δ := by rw [icqArmTerm_def]; dsimp [c]; ring
  rw [hTeq] at hpow hlogb
  have hU_le : learnerConfWidth a b B σ K (expBatch α) i δ ≤ 2 * c * (Δ / (8 * c)) :=
    (learnerConfWidth_le_two_mul_icqInflationFactor hB (by omega) hα hK hab hσ hδ_pos hδ hi).trans
      (by gcongr)
  exact ⟨i, hi, by linarith [show 4 * (2 * c * (Δ / (8 * c))) = Δ by field_simp [hc_pos.ne']; ring],
    hpow, hlogb⟩

/-- Hoeffding-regime quarter-gap round and sample threshold for `ICQ-SE`: when
$(b - a) / 2 \le \sigma$ and $0 < \delta \le 1$, only the Lambert-branch hypothesis
$\frac{\Delta^2}{256 c^2 \sigma^2} \sqrt{\frac{\delta}{4K}} < e^{-1}$ is needed to guarantee a
round $i \ge 1$ with $4 U(i, \delta) \le \Delta$. -/
theorem exists_round_icq_width_le_quarter_gap_of_hoeffding {B α K : ℕ} {a b σ Δ δ : ℝ}
    (hB : 1 ≤ B) (hα_gt : 1 < α) (hα : α < 2 ^ (2 * B)) (hK : 1 ≤ K) (hab : a ≤ b)
    (hσ_pos : 0 < σ) (hσ : (b - a) / 2 ≤ σ) (hΔ : 0 < Δ) (hδ_pos : 0 < δ) (hδ : δ ≤ 1)
    (hsmall : (Δ ^ 2 / (256 * (icqInflationFactor B α) ^ 2 * σ ^ 2)) *
      Real.sqrt (δ / (4 * (K : ℝ))) < Real.exp (-1)) :
    ∃ i : ℕ, 1 ≤ i ∧ 4 * learnerConfWidth a b B σ K (expBatch α) i δ ≤ Δ ∧
      ((α ^ i : ℕ) : ℝ) ≤ max (α : ℝ) (icqArmTerm B α K σ Δ δ) ∧
      (i : ℝ) ≤ max 1 (Real.logb (α : ℝ) (icqArmTerm B α K σ Δ δ)) :=
  exists_round_icq_width_le_quarter_gap hB hα_gt hα hK hab hσ_pos hΔ hδ_pos
    (le_four_mul_sq_mul_exp_of_hoeffding hα_gt hK hab hσ_pos hσ hδ) hsmall

end Papers.arxiv_2305_00528
