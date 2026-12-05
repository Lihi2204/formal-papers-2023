module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Eva G. Villalba, Juan R.
   Torregrosa, Paula Triguero-Navarro, "Introducing memory to a family of multi-step
   multidimensional iterative methods with weight function", arXiv:2301.07991,
   https://arxiv.org/abs/2301.07991, DOI: https://doi.org/10.1016/j.exmath.2023.04.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Convergence Order Theory and Memory Recurrence Rates

Q-order and R-order convergence predicates, asymptotic validity of the Approximated Computational
Order of Convergence (ACOC), general Ortega--Rheinboldt delayed-monomial recurrence upper and lower
bounds, and characteristic order numbers for `SWD_m` and `SWK_m` from A. Cordero, E. G. Villalba,
J. R. Torregrosa, and P. Triguero-Navarro, *Introducing memory to a family of multi-step
multidimensional iterative methods with weight function* (`arXiv:2301.07991`, `arXiv:2301.07991v1`,
*Expositiones Mathematicae*, 2023), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_07991.HasQOrderAtLeast`, `Papers.arxiv_2301_07991.HasROrderAtLeast`,
  `Papers.arxiv_2301_07991.hasROrderAtLeast_mono`,
  `Papers.arxiv_2301_07991.hasROrderAtLeast_of_hasQOrderAtLeast`,
  `Papers.arxiv_2301_07991.eventually_rpow_inv_le_of_hasROrderAtLeast`,
  `Papers.arxiv_2301_07991.hasROrderAtLeast_shift_iff`.
* `Papers.arxiv_2301_07991.approxCompOrderConv`,
  `Papers.arxiv_2301_07991.tendsto_approxCompOrderConv_of_asymptotic_error`.
* `Papers.arxiv_2301_07991.hasROrderAtLeast_of_monomial_sum`,
  `Papers.arxiv_2301_07991.hasROrderAtLeast_of_delayed_sum_recurrence`,
  `Papers.arxiv_2301_07991.not_hasROrderAtLeast_of_lower_monomial`,
  `Papers.arxiv_2301_07991.not_hasROrderAtLeast_of_lower_monomial_seq`.
* `Papers.arxiv_2301_07991.swdOrder`, `Papers.arxiv_2301_07991.swkOrder`,
  `Papers.arxiv_2301_07991.swdCorrOrder`, `Papers.arxiv_2301_07991.swkCorrOrder`,
  `Papers.arxiv_2301_07991.swdMemOneOrder`, `Papers.arxiv_2301_07991.swkMemOneOrder`,
  with `_def`, `_sq`, `four_lt_*`, comparisons, and `pRoot_two_mul`.

## Source correspondence

* Section 5 (`Articulo_sinformato.tex`, lines 442–445): `approxCompOrderConv`,
  `tendsto_approxCompOrderConv_of_asymptotic_error`.
* Sections 2–3 (`\label{TeoremaM1}`,
  lines 250–331): Q/R-orders and delayed-monomial upper/lower bounds.
* Section 3 & Table 1 (lines 242–330, 461–470): `swdOrder`, `swkOrder`, `swdCorrOrder`,
  `swkCorrOrder`, `swdMemOneOrder`, `swkMemOneOrder`.

## Formalization Notes

For $m \ge 3$, `\label{TeoremaM1}` (`Articulo_sinformato.tex`, lines 242–331) states R-orders
$m + \sqrt{m^2 + 2m - 2}$ (`swdCorrOrder`) and $m + \sqrt{m^2 + 4m - 4}$ (`swkCorrOrder`),
arising under $v^{(k)} = z_1^{(k)} - \delta F(z_1^{(k)})$ (line 162). Under Eq. `\label{Method}`
($v^{(k)} = z_1^{(k)} + \delta F(z_1^{(k)})$, line 72) with $\delta_k = 2[\dots]^{-1}$,
$2I + \delta_k F'(\alpha) \to 4I$, giving $m + \sqrt{m^2 + m}$ (`swdOrder`) and
$m + \sqrt{m^2 + 2m}$ (`swkOrder`), matching at $m = 2$ and strictly smaller for $m \ge 3$.
-/

@[expose] public section

namespace Papers.arxiv_2301_07991

open Filter Topology

noncomputable section

/-! ### 1. Q-order and R-order convergence predicates -/

/-- Sequence `x : ℕ → E` has Q-order at least `p` at `α`. -/
def HasQOrderAtLeast {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (α : E) (p : ℝ) : Prop :=
  Tendsto x atTop (𝓝 α) ∧ ∃ C > 0, ∃ K : ℕ, ∀ k ≥ K, ‖x (k + 1) - α‖ ≤ C * ‖x k - α‖ ^ p

theorem hasQOrderAtLeast_def {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (α : E) (p : ℝ) :
    HasQOrderAtLeast x α p = (Tendsto x atTop (𝓝 α) ∧
      ∃ C > 0, ∃ K : ℕ, ∀ k ≥ K, ‖x (k + 1) - α‖ ≤ C * ‖x k - α‖ ^ p) := rfl

@[grind =] theorem hasQOrderAtLeast_iff {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (α : E) (p : ℝ) : HasQOrderAtLeast x α p ↔ Tendsto x atTop (𝓝 α) ∧
      ∃ C > 0, ∃ K : ℕ, ∀ k ≥ K, ‖x (k + 1) - α‖ ≤ C * ‖x k - α‖ ^ p := Iff.rfl

/-- Q-order convergence implies convergence of `x` to `α`. -/
theorem HasQOrderAtLeast.tendsto {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} {p : ℝ} (hx : HasQOrderAtLeast x α p) : Tendsto x atTop (𝓝 α) := hx.1

/-- Sequence `x : ℕ → E` has R-order at least `p` at `α`. -/
def HasROrderAtLeast {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (α : E) (p : ℝ) : Prop :=
  Tendsto x atTop (𝓝 α) ∧
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K, ‖x k - α‖ ≤ C * θ ^ (p ^ k)

theorem hasROrderAtLeast_def {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (α : E) (p : ℝ) :
    HasROrderAtLeast x α p = (Tendsto x atTop (𝓝 α) ∧
      ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K, ‖x k - α‖ ≤ C * θ ^ (p ^ k)) := rfl

@[grind =] theorem hasROrderAtLeast_iff {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (α : E) (p : ℝ) : HasROrderAtLeast x α p ↔ Tendsto x atTop (𝓝 α) ∧
      ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K, ‖x k - α‖ ≤ C * θ ^ (p ^ k) := Iff.rfl

/-- R-order convergence implies convergence of `x` to `α`. -/
theorem HasROrderAtLeast.tendsto {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} {p : ℝ} (hx : HasROrderAtLeast x α p) : Tendsto x atTop (𝓝 α) := hx.1

/-- R-order is antitone in the order parameter for `1 < q ≤ p`. -/
theorem hasROrderAtLeast_mono {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p) (hx : HasROrderAtLeast x α p) :
    HasROrderAtLeast x α q := by
  rcases hx with ⟨htend, C, hC, θ, hθ, K, hK⟩
  exact ⟨htend, C, hC, θ, hθ, K, fun k hk ↦ (hK k hk).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hθ.1 hθ.2.le (pow_le_pow_left₀ (by linarith) hqp k))
    hC.le)⟩

/-- Q-order at least `p > 1` implies R-order at least `p`. -/
theorem hasROrderAtLeast_of_hasQOrderAtLeast {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} {p : ℝ} (hp : 1 < p) (hx : HasQOrderAtLeast x α p) :
    HasROrderAtLeast x α p := by
  rcases hx with ⟨htend, C, hC, K, hK⟩
  let r : ℝ := C ^ (1 / (p - 1))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hC _
  have hp_pos : 0 < p := by linarith
  have hrC : r * C = r ^ p := by
    dsimp [r]; nth_rw 2 [← Real.rpow_one C]; rw [← Real.rpow_add hC, ← Real.rpow_mul hC.le]
    congr 1; field_simp [(sub_pos.mpr hp).ne']; ring
  have hnorm_tend : Tendsto (fun k ↦ r * ‖x k - α‖) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp htend)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hnorm_tend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N : ℕ := max K N₀
  have hstep : ∀ n : ℕ, r * ‖x (N + n) - α‖ ≤ (1 / 2 : ℝ) ^ (p ^ n) := by
    intro n; induction n with
    | zero => simpa using hN₀ N (le_max_right K N₀)
    | succ n ih =>
      have hmul : r * ‖x (N + n + 1) - α‖ ≤ (r * ‖x (N + n) - α‖) ^ p := calc
        r * ‖x (N + n + 1) - α‖ ≤ r * (C * ‖x (N + n) - α‖ ^ p) := mul_le_mul_of_nonneg_left
          (hK (N + n) (le_trans (le_max_left K N₀) (Nat.le_add_right N n))) hr_pos.le
        _ = (r * ‖x (N + n) - α‖) ^ p := by
          rw [← mul_assoc, hrC, Real.mul_rpow hr_pos.le (norm_nonneg _)]
      have hpow : (r * ‖x (N + n) - α‖) ^ p ≤ ((1 / 2 : ℝ) ^ (p ^ n)) ^ p :=
        Real.rpow_le_rpow (mul_nonneg hr_pos.le (norm_nonneg _)) ih hp_pos.le
      rw [← Nat.add_assoc]
      exact (hmul.trans hpow).trans_eq (by rw [← Real.rpow_mul (by norm_num), pow_succ])
  let θ : ℝ := (1 / 2 : ℝ) ^ (1 / p ^ N)
  refine ⟨htend, 1 / r, one_div_pos.mpr hr_pos, θ, ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)⟩, N, fun k hk ↦ ?_⟩
  have hpow_eq : θ ^ (p ^ k) = (1 / 2 : ℝ) ^ (p ^ (k - N)) := by
    dsimp [θ]; rw [← Real.rpow_mul (by norm_num)]; congr 1
    rw [show p ^ k = p ^ N * p ^ (k - N) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    field_simp [pow_ne_zero N hp_pos.ne']
  rw [hpow_eq, one_div_mul_eq_div, le_div_iff₀' hr_pos]
  simpa [Nat.add_sub_cancel' hk] using hstep (k - N)

/-- From `HasROrderAtLeast x α p` with `1 < p`, eventually `‖x k - α‖ ^ (1 / p ^ k) ≤ θ` for some
`θ ∈ (0, 1)`. -/
theorem eventually_rpow_inv_le_of_hasROrderAtLeast {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} {p : ℝ} (hp : 1 < p) (hx : HasROrderAtLeast x α p) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k in atTop, ‖x k - α‖ ^ (1 / p ^ k) ≤ θ := by
  rcases hx with ⟨_, C, hC, θ₀, hθ₀, K, hK⟩
  let θ : ℝ := (θ₀ + 1) / 2
  have hC_tend : Tendsto (fun k : ℕ ↦ C ^ (1 / p ^ k)) atTop (𝓝 1) := by
    simpa [Real.rpow_zero] using Filter.Tendsto.rpow tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))
      (Or.inl hC.ne')
  refine ⟨θ, ⟨by dsimp [θ]; linarith [hθ₀.1], by dsimp [θ]; linarith [hθ₀.2]⟩, ?_⟩
  have hratio_gt : 1 < θ / θ₀ := (one_lt_div hθ₀.1).mpr (by dsimp [θ]; linarith [hθ₀.2])
  filter_upwards [eventually_ge_atTop K, hC_tend.eventually (ge_mem_nhds hratio_gt)] with k hk hCk
  have hrpow : ‖x k - α‖ ^ (1 / p ^ k) ≤ C ^ (1 / p ^ k) * θ₀ := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (hK k hk) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hθ₀.1.le _), ← Real.rpow_mul hθ₀.1.le,
      mul_one_div_cancel (pow_ne_zero k (by linarith : p ≠ 0)), Real.rpow_one]
  exact hrpow.trans
    ((mul_le_mul_of_nonneg_right hCk hθ₀.1.le).trans_eq (div_mul_cancel₀ θ hθ₀.1.ne'))

/-- Index-shift invariance of `HasROrderAtLeast` for `0 < p`. -/
theorem hasROrderAtLeast_shift_iff {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} {p : ℝ} (hp : 0 < p) (K : ℕ) :
    HasROrderAtLeast (fun k ↦ x (k + K)) α p ↔ HasROrderAtLeast x α p := by
  constructor
  · rintro ⟨htend, C, hC, θ, hθ, M, hM⟩
    refine ⟨(tendsto_add_atTop_iff_nat K).mp htend, C, hC, θ ^ (1 / p ^ K),
      ⟨Real.rpow_pos_of_pos hθ.1 _, Real.rpow_lt_one hθ.1.le hθ.2 (by positivity)⟩, M + K,
      fun k hk ↦ ?_⟩
    have hbound := hM (k - K) (Nat.le_sub_of_add_le hk); dsimp only at hbound
    rw [Nat.sub_add_cancel (le_trans (Nat.le_add_left K M) hk)] at hbound
    refine hbound.trans_eq ?_; rw [← Real.rpow_mul hθ.1.le]; congr 2
    rw [show p ^ k = p ^ K * p ^ (k - K) by
      rw [← pow_add, Nat.add_sub_cancel' (le_trans (Nat.le_add_left K M) hk)]]
    field_simp [pow_ne_zero K hp.ne']
  · rintro ⟨htend, C, hC, θ, hθ, M, hM⟩
    refine ⟨htend.comp (tendsto_add_atTop_nat K), C, hC, θ ^ (p ^ K),
      ⟨Real.rpow_pos_of_pos hθ.1 _, Real.rpow_lt_one hθ.1.le hθ.2 (pow_pos hp K)⟩, M,
      fun k hk ↦ (hM (k + K) (le_trans hk (Nat.le_add_right k K))).trans_eq ?_⟩
    rw [← Real.rpow_mul hθ.1.le, mul_comm (p ^ K), ← pow_add, add_comm k K]

/-! ### 2. Approximated Computational Order of Convergence (ACOC) -/

/-- Approximated Computational Order of Convergence (ACOC) at step `k`, defined by
`ln(‖x (k + 1) - x k‖ / ‖x k - x (k - 1)‖) / ln(‖x k - x (k - 1)‖ / ‖x (k - 1) - x (k - 2)‖)`. -/
def approxCompOrderConv {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (k : ℕ) : ℝ :=
  Real.log (‖x (k + 1) - x k‖ / ‖x k - x (k - 1)‖) /
    Real.log (‖x k - x (k - 1)‖ / ‖x (k - 1) - x (k - 2)‖)

theorem approxCompOrderConv_def {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (k : ℕ) :
    approxCompOrderConv x k = Real.log (‖x (k + 1) - x k‖ / ‖x k - x (k - 1)‖) /
      Real.log (‖x k - x (k - 1)‖ / ‖x (k - 1) - x (k - 2)‖) := rfl

private lemma tendsto_sub_one_atTop : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ ha ↦ Nat.le_sub_of_add_le ha⟩

private lemma rpow_eq_self_mul_sub_one {t p : ℝ} (ht : 0 < t) : t ^ p = t * t ^ (p - 1) := by
  conv_lhs => rw [show p = 1 + (p - 1) by ring]
  rw [Real.rpow_add ht, Real.rpow_one]

private lemma tendsto_step_err_ratio {e q : ℕ → ℝ} {p c : ℝ}
    (he_pos : ∀ᶠ k in atTop, 0 < e k) (he_tend : Tendsto e atTop (𝓝 0)) (hp : 1 < p)
    (hq_tend : Tendsto q atTop (𝓝 c)) (hq_eq : ∀ᶠ k in atTop, q k = e (k + 1) / e k ^ p) :
    Tendsto (fun k ↦ e (k + 1) / e k) atTop (𝓝 0) := by
  have hmul : Tendsto (fun k ↦ q k * e k ^ (p - 1)) atTop (𝓝 (c * 0)) :=
    hq_tend.mul (Filter.Tendsto.rpow_const_nhds_zero he_tend (sub_pos.mpr hp))
  rw [mul_zero] at hmul; refine hmul.congr' ?_
  filter_upwards [he_pos, hq_eq] with k hk hqk
  rw [hqk, rpow_eq_self_mul_sub_one hk]; field_simp [hk.ne']

private lemma tendsto_ratio_norm_step {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} {p c : ℝ} (hx : Tendsto x atTop (𝓝 α)) (hp : 1 < p)
    (hne : ∀ᶠ k in atTop, x k ≠ α)
    (herr : Tendsto (fun k ↦ ‖x (k + 1) - α‖ / ‖x k - α‖ ^ p) atTop (𝓝 c)) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖ / ‖x k - α‖) atTop (𝓝 1) := by
  let e : ℕ → ℝ := fun k ↦ ‖x k - α‖
  have he_pos : ∀ᶠ k in atTop, 0 < e k := hne.mono fun _ hk ↦ norm_sub_pos_iff.mpr hk
  have hstep := tendsto_step_err_ratio he_pos (tendsto_iff_norm_sub_tendsto_zero.mp hx) hp herr
    (Eventually.of_forall fun _ ↦ rfl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hstep) (by simpa using tendsto_const_nhds.add hstep)
    ?_ ?_
  · filter_upwards [he_pos] with k hk
    have hrev : e k - e (k + 1) ≤ ‖x (k + 1) - x k‖ := by
      have h1 := (le_abs_self _).trans (abs_norm_sub_norm_le (x k - α) (x (k + 1) - α))
      rwa [show (x k - α) - (x (k + 1) - α) = -(x (k + 1) - x k) by abel, norm_neg] at h1
    exact (by field_simp [hk.ne'] : 1 - e (k + 1) / e k = (e k - e (k + 1)) / e k).trans_le
      (div_le_div_of_nonneg_right hrev hk.le)
  · filter_upwards [he_pos] with k hk
    have hadd : ‖x (k + 1) - x k‖ ≤ e (k + 1) + e k := by
      rw [show x (k + 1) - x k = (x (k + 1) - α) - (x k - α) by abel]; exact norm_sub_le _ _
    exact (div_le_div_of_nonneg_right hadd hk.le).trans_eq (by field_simp [hk.ne']; ring)

private lemma tendsto_acoc_pow_ratio {e q r : ℕ → ℝ} {p c : ℝ} (hc : 0 < c)
    (he_pos : ∀ᶠ k in atTop, 0 < e k) (hr_tend : Tendsto r atTop (𝓝 1))
    (hq_tend : Tendsto q atTop (𝓝 c)) (hq_eq : ∀ᶠ k in atTop, q k = e (k + 1) / e k ^ p) :
    Tendsto (fun k ↦ ((r (k + 1) * e (k + 1)) / (r k * e k)) /
      ((r k * e k) / (r (k - 1) * e (k - 1))) ^ p) atTop (𝓝 1) := by
  let num : ℕ → ℝ := fun k ↦ (r (k + 1) / r k) * q k * q (k - 1) ^ (p - 1)
  let den : ℕ → ℝ := fun k ↦ (r k / r (k - 1)) ^ p * q (k - 1) ^ p
  have hnum_tend : Tendsto num atTop (𝓝 (1 / 1 * c * c ^ (p - 1))) :=
    (((hr_tend.comp (tendsto_add_atTop_nat 1)).div hr_tend one_ne_zero).mul hq_tend).mul
      (Filter.Tendsto.rpow_const (hq_tend.comp tendsto_sub_one_atTop) (Or.inl hc.ne'))
  have hden_tend : Tendsto den atTop (𝓝 ((1 / 1) ^ p * c ^ p)) :=
    (Filter.Tendsto.rpow_const (hr_tend.div (hr_tend.comp tendsto_sub_one_atTop) one_ne_zero)
      (Or.inl (by norm_num))).mul
      (Filter.Tendsto.rpow_const (hq_tend.comp tendsto_sub_one_atTop) (Or.inl hc.ne'))
  have hden_ne : (1 / 1 : ℝ) ^ p * c ^ p ≠ 0 := by
    rw [div_one, Real.one_rpow, one_mul]; exact (Real.rpow_pos_of_pos hc p).ne'
  have hc_eq : 1 / 1 * c * c ^ (p - 1) = (1 / 1) ^ p * c ^ p := by
    rw [div_one, one_mul, Real.one_rpow, one_mul, ← rpow_eq_self_mul_sub_one hc]
  have hdiv := hnum_tend.div hden_tend hden_ne
  rw [hc_eq, div_self hden_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1, he_pos, tendsto_sub_one_atTop.eventually he_pos,
    hr_tend.eventually (lt_mem_nhds one_pos),
    tendsto_sub_one_atTop.eventually (hr_tend.eventually (lt_mem_nhds one_pos)),
    tendsto_sub_one_atTop.eventually (hq_tend.eventually (lt_mem_nhds hc)),
    hq_eq, tendsto_sub_one_atTop.eventually hq_eq] with
    k hk hek hekm hrk hrkm hqkm hqk hqkm_eq
  have hek_eq : e k = q (k - 1) * e (k - 1) ^ p := by
    rw [hqkm_eq, Nat.sub_add_cancel hk]; field_simp [(Real.rpow_pos_of_pos hekm p).ne']
  have hekp_eq : e (k + 1) = q k * e k ^ p := by
    rw [hqk]; field_simp [(Real.rpow_pos_of_pos hek p).ne']
  have hA : (r (k + 1) * e (k + 1)) / (r k * e k) = (r (k + 1) / r k) * q k * e k ^ (p - 1) := by
    rw [hekp_eq, rpow_eq_self_mul_sub_one hek]; field_simp [hek.ne', hrk.ne']
  have hB : (r k * e k) / (r (k - 1) * e (k - 1)) =
      (r k / r (k - 1)) * q (k - 1) * e (k - 1) ^ (p - 1) := by
    rw [hek_eq, rpow_eq_self_mul_sub_one hekm]; field_simp [hekm.ne', hrkm.ne']
  have hek_pow : e k ^ (p - 1) = q (k - 1) ^ (p - 1) * (e (k - 1) ^ (p - 1)) ^ p := by
    rw [hek_eq, Real.mul_rpow hqkm.le (Real.rpow_nonneg hekm.le _),
      ← Real.rpow_mul hekm.le, mul_comm p (p - 1), Real.rpow_mul hekm.le]
  have hB_pow : ((r k * e k) / (r (k - 1) * e (k - 1))) ^ p =
      (r k / r (k - 1)) ^ p * q (k - 1) ^ p * (e (k - 1) ^ (p - 1)) ^ p := by
    rw [hB, Real.mul_rpow (mul_nonneg (div_nonneg hrk.le hrkm.le) hqkm.le)
      (Real.rpow_nonneg hekm.le _), Real.mul_rpow (div_nonneg hrk.le hrkm.le) hqkm.le]
  have hpow_ne : (e (k - 1) ^ (p - 1)) ^ p ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hekm (p - 1)) p).ne'
  dsimp [num, den]; rw [hA, hek_pow, hB_pow]; field_simp [hpow_ne]

private lemma tendsto_approxCompOrderConv_succ {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} {p c : ℝ} (hx : Tendsto x atTop (𝓝 α)) (hp : 1 < p) (hc : 0 < c)
    (hne : ∀ᶠ k in atTop, x k ≠ α)
    (herr : Tendsto (fun k ↦ ‖x (k + 1) - α‖ / ‖x k - α‖ ^ p) atTop (𝓝 c)) :
    Tendsto (fun k ↦ approxCompOrderConv x (k + 1)) atTop (𝓝 p) := by
  let e : ℕ → ℝ := fun k ↦ ‖x k - α‖
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
  let r : ℕ → ℝ := fun k ↦ d k / e k
  let A : ℕ → ℝ := fun k ↦ d (k + 1) / d k
  let B : ℕ → ℝ := fun k ↦ d k / d (k - 1)
  have he_pos : ∀ᶠ k in atTop, 0 < e k := hne.mono fun _ hk ↦ norm_sub_pos_iff.mpr hk
  have hr_tend : Tendsto r atTop (𝓝 1) := tendsto_ratio_norm_step hx hp hne herr
  have hd_eq : ∀ᶠ k in atTop, d k = r k * e k := by
    filter_upwards [he_pos] with k hk; dsimp [r]; field_simp [hk.ne']
  have hd_pos : ∀ᶠ k in atTop, 0 < d k :=
    ((he_pos.and (hr_tend.eventually (lt_mem_nhds one_pos))).and hd_eq).mono
      fun _ ⟨⟨hk, hr⟩, hd⟩ ↦ hd ▸ mul_pos hr hk
  have hB_pos : ∀ᶠ k in atTop, 0 < B k :=
    (hd_pos.and (tendsto_sub_one_atTop.eventually hd_pos)).mono fun _ ⟨h1, h2⟩ ↦ div_pos h1 h2
  have hA_pos : ∀ᶠ k in atTop, 0 < A k :=
    (((tendsto_add_atTop_nat 1).eventually hd_pos).and hd_pos).mono fun _ ⟨h1, h2⟩ ↦ div_pos h1 h2
  have he_step : Tendsto (fun k ↦ e k / e (k - 1)) atTop (𝓝 0) :=
    ((tendsto_step_err_ratio he_pos (tendsto_iff_norm_sub_tendsto_zero.mp hx) hp herr
      (Eventually.of_forall fun _ ↦ rfl)).comp tendsto_sub_one_atTop).congr' (by
      filter_upwards [eventually_ge_atTop 1] with k hk; simp [Nat.sub_add_cancel hk])
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ (r k / r (k - 1)) * (e k / e (k - 1))) atTop (𝓝 0) := by
      simpa using (hr_tend.div (hr_tend.comp tendsto_sub_one_atTop) one_ne_zero).mul he_step
    refine hmul.congr' ?_
    filter_upwards [hd_eq, tendsto_sub_one_atTop.eventually hd_eq] with k h1 h2
    dsimp [B]; rw [h1, h2]; ring
  have hlogB_bot : Tendsto (fun k ↦ Real.log (B k)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hB_tend, hB_pos⟩)
  have hratio_tend : Tendsto (fun k ↦ A k / B k ^ p) atTop (𝓝 1) := by
    refine (tendsto_acoc_pow_ratio hc he_pos hr_tend herr
      (Eventually.of_forall fun _ ↦ rfl)).congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hd_eq, hd_eq,
      tendsto_sub_one_atTop.eventually hd_eq] with k hkp hk hkm
    dsimp [A, B]; rw [hkp, hk, hkm]
  have hlog_diff : Tendsto (fun k ↦ Real.log (A k) - p * Real.log (B k)) atTop (𝓝 0) := by
    refine (by simpa [Real.log_one] using hratio_tend.log one_ne_zero :
      Tendsto (fun k ↦ Real.log (A k / B k ^ p)) atTop (𝓝 0)).congr' ?_
    filter_upwards [hA_pos, hB_pos] with k hAk hBk
    rw [Real.log_div hAk.ne' (Real.rpow_pos_of_pos hBk p).ne', Real.log_rpow hBk p]
  refine (by simpa using tendsto_const_nhds.add (hlog_diff.mul hlogB_bot.inv_tendsto_atBot) :
    Tendsto (fun k ↦ p + (Real.log (A k) - p * Real.log (B k)) *
      (Real.log (B k))⁻¹) atTop (𝓝 p)).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hlogB_bot.eventually (eventually_ne_atBot 0)] with
    k hk hBk_ne
  dsimp [approxCompOrderConv, A, B, d] at hBk_ne ⊢
  rw [Nat.sub_add_cancel hk] at hBk_ne ⊢
  rw [show k + 1 - 2 = k - 1 by omega]
  field_simp [hBk_ne]; ring

/-- If `x k → α`, `1 < p`, `0 < c`, `x k ≠ α` eventually, and
`‖x (k + 1) - α‖ / ‖x k - α‖ ^ p → c`, then `approxCompOrderConv x` converges to `p`. -/
theorem tendsto_approxCompOrderConv_of_asymptotic_error {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} {p c : ℝ} (hx : Tendsto x atTop (𝓝 α)) (hp : 1 < p) (hc : 0 < c)
    (hne : ∀ᶠ k in atTop, x k ≠ α)
    (herr : Tendsto (fun k ↦ ‖x (k + 1) - α‖ / ‖x k - α‖ ^ p) atTop (𝓝 c)) :
    Tendsto (approxCompOrderConv x) atTop (𝓝 p) :=
  (tendsto_add_atTop_iff_nat 1).mp (tendsto_approxCompOrderConv_succ hx hp hc hne herr)

/-! ### 3. General Ortega--Rheinboldt delayed-monomial recurrence theorems -/

/-- General Ortega--Rheinboldt upper bound for delayed-monomial sum recurrences. -/
theorem hasROrderAtLeast_of_monomial_sum
    {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) {p C : ℝ} (hp : 1 < p) (hC : 0 < C)
    {ι : Type*} [Fintype ι] [Nonempty ι] (exps : ι → ℕ × ℕ)
    (hsum_ge : ∀ i, 2 ≤ (exps i).1 + (exps i).2)
    (hchar : ∀ i, p ^ 2 ≤ (exps i).1 * p + (exps i).2)
    (hrec : ∀ k ≥ 1, e (k + 1) ≤ C * ∑ i : ι, e k ^ (exps i).1 * e (k - 1) ^ (exps i).2)
    (h0 : e 0 ≤ (1 / (2 * (C * (Fintype.card ι : ℝ) + 1))) / 2)
    (h1 : e 1 ≤ (1 / (2 * (C * (Fintype.card ι : ℝ) + 1))) / 2) :
    ∀ k, e k ≤ (1 / (2 * (C * (Fintype.card ι : ℝ) + 1))) *
      ((1 / 2 : ℝ) ^ (1 / p)) ^ (p ^ k) := by
  let Ctot : ℝ := C * (Fintype.card ι : ℝ)
  let η : ℝ := 1 / (2 * (Ctot + 1))
  let θ : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  have hCtot_pos : 0 < Ctot := mul_pos hC (Nat.cast_pos.mpr Fintype.card_pos)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le_one : η ≤ 1 := by dsimp [η]; rw [div_le_one (by linarith)]; linarith
  have hCtot_η : Ctot * η ≤ 1 := by dsimp [η]; rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ_lt : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hp_pos : 0 < p := by linarith
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · have hhalf_le : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ θ ^ (p ^ 0) := by
        dsimp [θ]; rw [pow_zero]; nth_rw 2 [Real.rpow_one]
        exact Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          (div_le_self zero_le_one hp.le)
      exact h0.trans ((by rw [Real.rpow_one]; ring : η / 2 = η * (1 / 2 : ℝ) ^ (1 : ℝ)).le.trans
        (mul_le_mul_of_nonneg_left hhalf_le hη_pos.le))
    · refine h1.trans_eq ?_; dsimp [θ]
      rw [pow_one, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hp_pos.ne',
        Real.rpow_one]; ring
    · have hih_cur : e (k + 1) ≤ η * θ ^ (p ^ (k + 1)) := ih (k + 1) (Nat.lt_succ_self _)
      have hih_prev : e k ≤ η * θ ^ (p ^ k) :=
        ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self _))
      have hterm : ∀ i : ι, e (k + 1) ^ (exps i).1 * e k ^ (exps i).2 ≤
          η ^ 2 * θ ^ (p ^ (k + 2)) := by
        intro i
        have hprod : e (k + 1) ^ (exps i).1 * e k ^ (exps i).2 ≤
            η ^ ((exps i).1 + (exps i).2) *
              θ ^ ((exps i).1 * p ^ (k + 1) + (exps i).2 * p ^ k) := by
          refine (mul_le_mul (pow_le_pow_left₀ (he _) hih_cur _) (pow_le_pow_left₀ (he _)
            hih_prev _) (pow_nonneg (he _) _) (by positivity)).trans_eq ?_
          rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add]; congr 1
          rw [← Real.rpow_natCast (θ ^ (p ^ (k + 1))), ← Real.rpow_mul hθ_pos.le,
            ← Real.rpow_natCast (θ ^ (p ^ k)), ← Real.rpow_mul hθ_pos.le, ← Real.rpow_add hθ_pos]
          ring_nf
        have hexp_ge : p ^ (k + 2) ≤ (exps i).1 * p ^ (k + 1) + (exps i).2 * p ^ k := calc
          p ^ (k + 2) = p ^ 2 * p ^ k := by rw [← pow_add]; ring_nf
          _ ≤ ((exps i).1 * p + (exps i).2) * p ^ k :=
            mul_le_mul_of_nonneg_right (hchar i) (pow_nonneg hp_pos.le k)
          _ = (exps i).1 * p ^ (k + 1) + (exps i).2 * p ^ k := by rw [pow_succ]; ring
        exact hprod.trans (mul_le_mul (pow_le_pow_of_le_one hη_pos.le hη_le_one (hsum_ge i))
          (Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt.le hexp_ge)
          (Real.rpow_nonneg hθ_pos.le _) (by positivity))
      calc e (k + 2) ≤ C * ∑ i : ι, e (k + 1) ^ (exps i).1 * e k ^ (exps i).2 :=
          hrec (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        _ ≤ C * ∑ _i : ι, η ^ 2 * θ ^ (p ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) hC.le
        _ = (Ctot * η) * (η * θ ^ (p ^ (k + 2))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [Ctot]; ring
        _ ≤ 1 * (η * θ ^ (p ^ (k + 2))) :=
          mul_le_mul_of_nonneg_right hCtot_η (mul_nonneg hη_pos.le (Real.rpow_nonneg hθ_pos.le _))
        _ = η * θ ^ (p ^ (k + 2)) := one_mul _

/-- Sequence corollary of `hasROrderAtLeast_of_monomial_sum`. -/
theorem hasROrderAtLeast_of_delayed_sum_recurrence {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} {p C : ℝ} (hp : 1 < p) (hC : 0 < C)
    {ι : Type*} [Fintype ι] [Nonempty ι] (exps : ι → ℕ × ℕ)
    (hsum_ge : ∀ i, 2 ≤ (exps i).1 + (exps i).2)
    (hchar : ∀ i, p ^ 2 ≤ (exps i).1 * p + (exps i).2)
    (hrec : ∀ k ≥ 1, ‖x (k + 1) - α‖ ≤
      C * ∑ i : ι, ‖x k - α‖ ^ (exps i).1 * ‖x (k - 1) - α‖ ^ (exps i).2)
    (h0 : ‖x 0 - α‖ ≤ (1 / (2 * (C * (Fintype.card ι : ℝ) + 1))) / 2)
    (h1 : ‖x 1 - α‖ ≤ (1 / (2 * (C * (Fintype.card ι : ℝ) + 1))) / 2) :
    HasROrderAtLeast x α p := by
  let η : ℝ := 1 / (2 * (C * (Fintype.card ι : ℝ) + 1))
  let θ : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)⟩
  have hbound := hasROrderAtLeast_of_monomial_sum (fun k ↦ norm_nonneg (x k - α)) hp hC exps
    hsum_ge hchar hrec h0 h1
  have htend_rhs : Tendsto (fun k : ℕ ↦ η * θ ^ (p ^ k)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_atTop_of_base_lt_one θ (by linarith [hθ_mem.1]) hθ_mem.2).comp
        (tendsto_pow_atTop_atTop_of_one_lt hp))
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds htend_rhs (fun k ↦ norm_nonneg _) hbound),
    η, by dsimp [η]; positivity, θ, hθ_mem, 0, fun k _ ↦ hbound k⟩

private lemma pRoot_gt_one_and_sq {a b : ℕ} (ha : 1 ≤ a) (hab : 2 ≤ a + b) :
    1 < ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2 ∧
      (((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2) ^ 2 =
        (a : ℝ) * (((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2) + (b : ℝ) := by
  set p : ℝ := ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2
  have hp_gt : 1 < p := by
    dsimp [p]; by_cases hb0 : b = 0
    · subst hb0; have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
      rw [Nat.cast_zero, mul_zero, add_zero, Real.sqrt_sq (Nat.cast_nonneg a)]; linarith
    · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero hb0
      have hsq : 1 < Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) :=
        Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
      linarith
  have hp_sq : p ^ 2 = (a : ℝ) * p + (b : ℝ) := by
    have hmul : (2 * p - a) ^ 2 = (a : ℝ) ^ 2 + 4 * (b : ℝ) := by
      rw [show 2 * p - a = Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) by dsimp [p]; ring,
        Real.sq_sqrt (by positivity)]
    nlinarith
  exact ⟨hp_gt, hp_sq⟩

/-- Converse lower bound for delayed-monomial recurrences: if `0 < e k`, `e k → 0`,
`1 ≤ a`, `2 ≤ a + b`, and `c * e k ^ a * e (k - 1) ^ b ≤ e (k + 1)` for `k ≥ 1`, then `e`
cannot admit an R-order bound of order `q > (a + √(a^2 + 4b)) / 2`. -/
theorem not_hasROrderAtLeast_of_lower_monomial
    {e : ℕ → ℝ} (he : ∀ k, 0 < e k) (htend : Tendsto e atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) {a b : ℕ} (ha : 1 ≤ a) (hab : 2 ≤ a + b)
    (hrec : ∀ k ≥ 1, c * e k ^ a * e (k - 1) ^ b ≤ e (k + 1))
    {q : ℝ} (hq : ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2 < q) :
    ¬ ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K, e k ≤ C * θ ^ (q ^ k) := by
  rintro ⟨C, hC, θ, hθ, K, hK⟩
  let s : ℝ := min 1 c
  have hs_pos : 0 < s := lt_min one_pos hc
  have hscaled_rec : ∀ k ≥ 1, (s * e k) ^ a * (s * e (k - 1)) ^ b ≤ s * e (k + 1) := by
    intro k hk
    have hpow_le : s ^ (a + b - 1) ≤ s := by
      simpa using pow_le_pow_of_le_one hs_pos.le (min_le_left 1 c) (by omega : 1 ≤ a + b - 1)
    have hsc : s ^ (a + b) ≤ s * c := by
      simpa [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a + b)] using
        mul_le_mul_of_nonneg_left (hpow_le.trans (min_le_right 1 c)) hs_pos.le
    calc (s * e k) ^ a * (s * e (k - 1)) ^ b
        = s ^ (a + b) * (e k ^ a * e (k - 1) ^ b) := by rw [mul_pow, mul_pow, pow_add]; ring
      _ ≤ (s * c) * (e k ^ a * e (k - 1) ^ b) := mul_le_mul_of_nonneg_right hsc
        (mul_nonneg (pow_nonneg (he _).le _) (pow_nonneg (he _).le _))
      _ ≤ s * e (k + 1) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hrec k hk) hs_pos.le
  let w : ℕ → ℝ := fun k ↦ -Real.log (s * e k)
  have hw_rec : ∀ k ≥ 1, w (k + 1) ≤ (a : ℝ) * w k + (b : ℝ) * w (k - 1) := by
    intro k hk
    have hlog := Real.log_le_log (mul_pos (pow_pos (mul_pos hs_pos (he k)) a)
      (pow_pos (mul_pos hs_pos (he (k - 1))) b)) (hscaled_rec k hk)
    rw [Real.log_mul (pow_pos (mul_pos hs_pos (he k)) a).ne'
      (pow_pos (mul_pos hs_pos (he (k - 1))) b).ne', Real.log_pow, Real.log_pow] at hlog
    dsimp [w]; linarith
  have hw_tend : Tendsto w atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [mul_zero] using tendsto_const_nhds.mul htend,
        Eventually.of_forall fun k ↦ mul_pos hs_pos (he k)⟩))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hw_tend.eventually (eventually_gt_atTop (0 : ℝ)))
  let p : ℝ := ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2
  obtain ⟨hp_gt_one, hp_sq⟩ := pRoot_gt_one_and_sq ha hab
  have hp_pos : 0 < p := by dsimp [p]; linarith
  let N : ℕ := max K (max K₁ 1)
  let M : ℝ := max (w N / p ^ N) (w (N + 1) / p ^ (N + 1))
  have hw_upper : ∀ n : ℕ, w (N + n) ≤ M * p ^ (N + n) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · rw [Nat.add_zero]
        exact (div_mul_cancel₀ (w N) (pow_ne_zero N hp_pos.ne')).symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact (div_mul_cancel₀ (w (N + 1)) (pow_ne_zero (N + 1) hp_pos.ne')).symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · have hw_step := hw_rec (N + n + 1) (by omega)
        rw [show N + n + 1 - 1 = N + n by omega] at hw_step
        calc w (N + (n + 2)) = w (N + n + 1 + 1) := by ring_nf
          _ ≤ (a : ℝ) * w (N + n + 1) + (b : ℝ) * w (N + n) := hw_step
          _ ≤ (a : ℝ) * (M * p ^ (N + n + 1)) + (b : ℝ) * (M * p ^ (N + n)) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih (n + 1) (Nat.lt_succ_self _))
              (Nat.cast_nonneg a)) (mul_le_mul_of_nonneg_left
              (ih n (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self _))) (Nat.cast_nonneg b))
          _ = M * p ^ (N + n) * ((a : ℝ) * p + (b : ℝ)) := by rw [pow_succ]; ring
          _ = M * p ^ (N + (n + 2)) := by
            dsimp [p]; rw [← hp_sq, mul_assoc, ← pow_add]; ring_nf
  let β : ℝ := -Real.log θ
  let γ : ℝ := -Real.log (s * C)
  have hdiv : ∀ k ≥ N, β * (q / p) ^ k + γ / p ^ k ≤ M := by
    intro k hk
    have hlog := Real.log_le_log (mul_pos hs_pos (he k)) (by
      have h1 := mul_le_mul_of_nonneg_left (hK k (le_trans (le_max_left K _) hk)) hs_pos.le
      linarith : s * e k ≤ s * C * θ ^ (q ^ k))
    rw [Real.log_mul (mul_pos hs_pos hC).ne' (Real.rpow_pos_of_pos hθ.1 _).ne',
      Real.log_rpow hθ.1] at hlog
    have hlower : β * (q / p) ^ k * p ^ k + γ ≤ M * p ^ k := by
      rw [mul_assoc β _ _, div_pow, div_mul_cancel₀ _ (pow_ne_zero k hp_pos.ne')]
      exact (by dsimp [γ, β, w]; linarith : β * q ^ k + γ ≤ w k).trans
        (by simpa [Nat.add_sub_cancel' hk] using hw_upper (k - N))
    have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
    have h1 := div_le_div_of_nonneg_right hlower hpk_pos.le
    rwa [add_div, mul_div_cancel_right₀ _ hpk_pos.ne', mul_div_cancel_right₀ _ hpk_pos.ne'] at h1
  have h_blowup : Tendsto (fun k : ℕ ↦ β * (q / p) ^ k + γ / p ^ k) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hp_pos).mpr hq)).const_mul_atTop
      (neg_pos.mpr (Real.log_neg hθ.1 hθ.2))).atTop_add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp_gt_one))
  obtain ⟨k, hkN, hkM⟩ :=
    ((eventually_ge_atTop N).and (h_blowup.eventually (eventually_gt_atTop M))).exists
  linarith [hdiv k hkN]

/-- Sequence corollary of `not_hasROrderAtLeast_of_lower_monomial`. -/
theorem not_hasROrderAtLeast_of_lower_monomial_seq {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {α : E} (hne : ∀ k, x k ≠ α) {c : ℝ} (hc : 0 < c)
    {a b : ℕ} (ha : 1 ≤ a) (hab : 2 ≤ a + b)
    (hrec : ∀ k ≥ 1, c * ‖x k - α‖ ^ a * ‖x (k - 1) - α‖ ^ b ≤ ‖x (k + 1) - α‖)
    {q : ℝ} (hq : ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2 < q) :
    ¬ HasROrderAtLeast x α q := by
  rintro ⟨htend, hbound⟩
  exact not_hasROrderAtLeast_of_lower_monomial (fun k ↦ norm_sub_pos_iff.mpr (hne k))
    (tendsto_iff_norm_sub_tendsto_zero.mp htend) hc ha hab hrec hq hbound

/-! ### 4. Characteristic order numbers for `SWD_m` and `SWK_m` -/

/-- Recurrence convergence order `m + √(m^2 + m)` for `SWD_m` under `v = z₁ + δ F(z₁)`. -/
def swdOrder (m : ℕ) : ℝ := (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + (m : ℝ))
theorem swdOrder_def (m : ℕ) : swdOrder m = (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + (m : ℝ)) := rfl

/-- Recurrence convergence order `m + √(m^2 + 2m)` for `SWK_m` under `v = z₁ + δ F(z₁)`. -/
def swkOrder (m : ℕ) : ℝ := (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ))
theorem swkOrder_def (m : ℕ) : swkOrder m = (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ)) := rfl

/-- Convergence order `m + √(m^2 + 2m - 2)` for `SWD_m` when `v = z₁ - δ F(z₁)`. -/
def swdCorrOrder (m : ℕ) : ℝ := (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 2)
theorem swdCorrOrder_def (m : ℕ) :
    swdCorrOrder m = (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 2) := rfl

/-- Convergence order `m + √(m^2 + 4m - 4)` for `SWK_m` when `v = z₁ - δ F(z₁)`. -/
def swkCorrOrder (m : ℕ) : ℝ := (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 4 * (m : ℝ) - 4)
theorem swkCorrOrder_def (m : ℕ) :
    swkCorrOrder m = (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 4 * (m : ℝ) - 4) := rfl

/-- Convergence order `1 + √2` for `SWD_1`. -/
def swdMemOneOrder : ℝ := 1 + Real.sqrt 2
theorem swdMemOneOrder_def : swdMemOneOrder = 1 + Real.sqrt 2 := rfl

/-- Convergence order `1 + √3` for `SWK_1`. -/
def swkMemOneOrder : ℝ := 1 + Real.sqrt 3
theorem swkMemOneOrder_def : swkMemOneOrder = 1 + Real.sqrt 3 := rfl

private lemma add_sqrt_sq_add_sq {x c : ℝ} (h : 0 ≤ x ^ 2 + c) :
    (x + Real.sqrt (x ^ 2 + c)) ^ 2 = 2 * x * (x + Real.sqrt (x ^ 2 + c)) + c := by
  have hsq : ((x + Real.sqrt (x ^ 2 + c)) - x) ^ 2 = x ^ 2 + c := by
    rw [add_sub_cancel_left, Real.sq_sqrt h]
  linarith

private lemma four_lt_nat_add_sqrt_sq_add {m : ℕ} (hm : 2 ≤ m) {c : ℝ}
    (hc : (2 : ℝ) ≤ m → 0 < c) : 4 < (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + c) := by
  have hx : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt : (m : ℝ) < Real.sqrt ((m : ℝ) ^ 2 + c) :=
    (Real.sqrt_sq (by linarith)).symm.trans_lt
      (Real.sqrt_lt_sqrt (by positivity) (by linarith [hc hx]))
  linarith

private lemma two_lt_one_add_sqrt {a : ℝ} (ha : 1 < a) : 2 < 1 + Real.sqrt a := by
  linarith [Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one ha)]

/-- Characteristic equation `(swdOrder m)^2 = 2m * swdOrder m + m`. -/
theorem swdOrder_sq (m : ℕ) : swdOrder m ^ 2 = 2 * (m : ℝ) * swdOrder m + (m : ℝ) :=
  swdOrder_def m ▸ add_sqrt_sq_add_sq (by positivity)

/-- Characteristic equation `(swkOrder m)^2 = 2m * swkOrder m + 2m`. -/
theorem swkOrder_sq (m : ℕ) : swkOrder m ^ 2 = 2 * (m : ℝ) * swkOrder m + 2 * (m : ℝ) :=
  swkOrder_def m ▸ add_sqrt_sq_add_sq (by positivity)

/-- Characteristic equation `(swdCorrOrder m)^2 = 2m * swdCorrOrder m + 2m - 2` (`m ≥ 1`). -/
theorem swdCorrOrder_sq {m : ℕ} (hm : 1 ≤ m) :
    swdCorrOrder m ^ 2 = 2 * (m : ℝ) * swdCorrOrder m + 2 * (m : ℝ) - 2 := by
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [swdCorrOrder_def, add_sub_assoc]
  linarith [add_sqrt_sq_add_sq (x := (m : ℝ)) (c := 2 * (m : ℝ) - 2) (by nlinarith)]

/-- Characteristic equation `(swkCorrOrder m)^2 = 2m * swkCorrOrder m + 4m - 4` (`m ≥ 1`). -/
theorem swkCorrOrder_sq {m : ℕ} (hm : 1 ≤ m) :
    swkCorrOrder m ^ 2 = 2 * (m : ℝ) * swkCorrOrder m + 4 * (m : ℝ) - 4 := by
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [swkCorrOrder_def, add_sub_assoc]
  linarith [add_sqrt_sq_add_sq (x := (m : ℝ)) (c := 4 * (m : ℝ) - 4) (by nlinarith)]

/-- Characteristic equation `swdMemOneOrder^2 = 2 * swdMemOneOrder + 1`. -/
theorem swdMemOneOrder_sq : swdMemOneOrder ^ 2 = 2 * swdMemOneOrder + 1 := by
  have h := add_sqrt_sq_add_sq (x := (1 : ℝ)) (c := 1) (by norm_num)
  rw [swdMemOneOrder_def]; norm_num at h ⊢; exact h

/-- Characteristic equation `swkMemOneOrder^2 = 2 * swkMemOneOrder + 2`. -/
theorem swkMemOneOrder_sq : swkMemOneOrder ^ 2 = 2 * swkMemOneOrder + 2 := by
  have h := add_sqrt_sq_add_sq (x := (1 : ℝ)) (c := 2) (by norm_num)
  rw [swkMemOneOrder_def]; norm_num at h ⊢; exact h

/-- Strict lower bound `4 < swdOrder m` for `m ≥ 2`. -/
theorem four_lt_swdOrder {m : ℕ} (hm : 2 ≤ m) : 4 < swdOrder m :=
  swdOrder_def m ▸ four_lt_nat_add_sqrt_sq_add hm fun hx ↦ by linarith

/-- Strict lower bound `4 < swkOrder m` for `m ≥ 2`. -/
theorem four_lt_swkOrder {m : ℕ} (hm : 2 ≤ m) : 4 < swkOrder m :=
  swkOrder_def m ▸ four_lt_nat_add_sqrt_sq_add hm fun hx ↦ by linarith

/-- Strict lower bound `4 < swdCorrOrder m` for `m ≥ 2`. -/
theorem four_lt_swdCorrOrder {m : ℕ} (hm : 2 ≤ m) : 4 < swdCorrOrder m := by
  rw [swdCorrOrder_def, add_sub_assoc]
  exact four_lt_nat_add_sqrt_sq_add hm fun hx ↦ by linarith

/-- Strict lower bound `4 < swkCorrOrder m` for `m ≥ 2`. -/
theorem four_lt_swkCorrOrder {m : ℕ} (hm : 2 ≤ m) : 4 < swkCorrOrder m := by
  rw [swkCorrOrder_def, add_sub_assoc]
  exact four_lt_nat_add_sqrt_sq_add hm fun hx ↦ by linarith

/-- Strict lower bound `2 < swdMemOneOrder`. -/
theorem two_lt_swdMemOneOrder : 2 < swdMemOneOrder :=
  swdMemOneOrder_def ▸ two_lt_one_add_sqrt one_lt_two

/-- Strict lower bound `2 < swkMemOneOrder`. -/
theorem two_lt_swkMemOneOrder : 2 < swkMemOneOrder :=
  swkMemOneOrder_def ▸ two_lt_one_add_sqrt (by norm_num)

@[simp, grind =] theorem swdOrder_one_eq : swdOrder 1 = swdMemOneOrder := by
  rw [swdOrder_def, swdMemOneOrder_def]; norm_num
@[simp, grind =] theorem swkOrder_one_eq : swkOrder 1 = swkMemOneOrder := by
  rw [swkOrder_def, swkMemOneOrder_def]; norm_num
@[simp, grind =] theorem swdOrder_two_eq : swdOrder 2 = 2 + Real.sqrt 6 := by
  rw [swdOrder_def]; norm_num
@[simp, grind =] theorem swkOrder_two_eq : swkOrder 2 = 2 + Real.sqrt 8 := by
  rw [swkOrder_def]; norm_num
@[simp, grind =] theorem swdCorrOrder_two_eq : swdCorrOrder 2 = 2 + Real.sqrt 6 := by
  rw [swdCorrOrder_def]; norm_num
@[simp, grind =] theorem swkCorrOrder_two_eq : swkCorrOrder 2 = 2 + Real.sqrt 8 := by
  rw [swkCorrOrder_def]; norm_num

/-- For `m ≥ 3`, `swdOrder m < swdCorrOrder m`. -/
theorem swdOrder_lt_swdCorrOrder {m : ℕ} (hm : 3 ≤ m) : swdOrder m < swdCorrOrder m := by
  have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [swdOrder_def, swdCorrOrder_def]; gcongr; linarith

/-- For `m ≥ 3`, `swkOrder m < swkCorrOrder m`. -/
theorem swkOrder_lt_swkCorrOrder {m : ℕ} (hm : 3 ≤ m) : swkOrder m < swkCorrOrder m := by
  have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [swkOrder_def, swkCorrOrder_def]; gcongr; linarith

/-- For `m ≥ 1`, `swdOrder m < swkOrder m`. -/
theorem swdOrder_lt_swkOrder {m : ℕ} (hm : 1 ≤ m) : swdOrder m < swkOrder m := by
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [swdOrder_def, swkOrder_def]; gcongr; linarith

/-- For `m ≥ 2`, `swdCorrOrder m < swkCorrOrder m`. -/
theorem swdCorrOrder_lt_swkCorrOrder {m : ℕ} (hm : 2 ≤ m) :
    swdCorrOrder m < swkCorrOrder m := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [swdCorrOrder_def, swkCorrOrder_def]
  linarith [Real.sqrt_lt_sqrt (by nlinarith : 0 ≤ (m : ℝ) ^ 2 + 2 * (m : ℝ) - 2)
    (by linarith : (m : ℝ) ^ 2 + 2 * (m : ℝ) - 2 < (m : ℝ) ^ 2 + 4 * (m : ℝ) - 4)]

/-- Characteristic-root identity `(2m + √((2m)^2 + 4b)) / 2 = m + √(m^2 + b)`. -/
theorem pRoot_two_mul (m b : ℕ) :
    (((2 * m : ℕ) : ℝ) + Real.sqrt (((2 * m : ℕ) : ℝ) ^ 2 + 4 * (b : ℝ))) / 2 =
      (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + (b : ℝ)) := by
  have hrad : ((2 * m : ℕ) : ℝ) ^ 2 + 4 * (b : ℝ) = 2 ^ 2 * ((m : ℝ) ^ 2 + (b : ℝ)) := by
    push_cast; ring
  rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; push_cast; ring

end

end Papers.arxiv_2301_07991
