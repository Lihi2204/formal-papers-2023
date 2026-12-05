module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2306_06886.ExponentEquation

import PaperLib.MeasureTheory.Geometric.PointwiseFrostman

/-!
# Parameterized Cantor Set, Fundamental Intervals, and Gap Estimates

This module formalizes the mass distribution principle on $\mathbb{R}$ and constructs the
parameterized two-weight Lüroth Cantor set $E$, its allowed digit trees $D$ and $D_n$, fundamental
intervals $J_n(\mathbf{d})$, length comparisons, and inter-interval gaps $G_n(\mathbf{d})$ from
Brown-Sarre, González Robert, and Hussain (`arXiv:2306.06886v1`), proved in Lean with standard
axioms.

By parameterizing the construction directly over any admissible sparse jump sequence `nSeq`
($n_1 < n_2 < \dots$), the same Cantor set applies simultaneously to the pure exponential threshold
$\Psi(n) = B^n$ and to general threshold functions $\Psi$ along sparse subsequences where
$\Psi(n_k) \le \widetilde{B}^{n_k}$.

## Main declarations

* `Papers.arxiv_2306_06886.mass_distribution_principle_real`: mass distribution principle for
  finite Borel measures on $\mathbb{R}$ using open intervals $(x - r, x + r)$.
* `Papers.arxiv_2306_06886.measurable_lurothSeries`: measurability of the Lüroth evaluation map
  $\Lambda : \mathscr{D}^{\mathbb{N}} \to \mathbb{R}$.
* `Papers.arxiv_2306_06886.IsAdmissibleJumpSeq`,
  `Papers.arxiv_2306_06886.exists_admissibleJumpSeq_of_infinite`: admissibility predicate on a
  sparse jump sequence $(n_k)_{k \ge 1}$ and existence inside any infinite subset $S \subseteq
  \mathbb{N}$.
* `Papers.arxiv_2306_06886.cantorDigitFinset`, `Papers.arxiv_2306_06886.cantorSymSet`,
  `Papers.arxiv_2306_06886.cantorSet`, `Papers.arxiv_2306_06886.cantorPrefixSet`,
  `Papers.arxiv_2306_06886.cantorSet_subset_weightedLurothSet`: coordinate digit finsets,
  symbolic Cantor space $D$, real Cantor set $E \subseteq (0, 1]$, finite prefix sets $D_n$, and
  inclusion $E \subseteq \mathcal{E}_{\mathbf{t}}(\Psi)$.
* `Papers.arxiv_2306_06886.fundamentalInterval`, `Papers.arxiv_2306_06886.fundamentalGap`,
  `Papers.arxiv_2306_06886.fundamentalInterval_eq_Icc`,
  `Papers.arxiv_2306_06886.diam_fundamentalInterval`,
  `Papers.arxiv_2306_06886.fundamentalGap_ge`,
  `Papers.arxiv_2306_06886.disjoint_fundamentalInterval`,
  `Papers.arxiv_2306_06886.tendsto_fundamentalGap_atTop`: fundamental intervals
  $J_n(\mathbf{d})$, exact compact-interval representation and diameter, lower gap bound
  $G_n(\mathbf{d}) \ge \frac{1}{M}|I_n(\mathbf{d})|$, pairwise disjointness, and vanishing gaps.
* `Papers.arxiv_2306_06886.diam_fundamentalInterval_jump_first_gt`,
  `Papers.arxiv_2306_06886.diam_fundamentalInterval_jump_second_gt`: diameter comparison bounds
  comparing $|J_{n_k}(\mathbf{d})|$ and $|J_{n_k + 1}(\mathbf{d})|$ against
  $|J_{n_k - 1}(d_1, \dots, d_{n_k - 1})|$.

## Source correspondence

* Section 5.2.4 (`\label{LE:MDP}`, lines 1158–1169): `mass_distribution_principle_real`.
* Section 5.2.4 & Section 5.3 (`\label{EQ:LWEtB:00}`, lines 1176–1249, 1975–2104):
  `IsAdmissibleJumpSeq`, `exists_admissibleJumpSeq_of_infinite`, `cantorDigitFinset`,
  `cantorSymSet`, `cantorSet`, `cantorPrefixSet`, `fundamentalInterval`,
  `cantorSet_subset_weightedLurothSet`.
* Section 5.2.4 (`\label{Lem:Gap}`,
  lines 1331–1564): `fundamentalGap`, `fundamentalGap_ge`, `diam_fundamentalInterval`,
  `diam_fundamentalInterval_normal_bounds`, `diam_fundamentalInterval_pred_jump_bounds`,
  `diam_fundamentalInterval_jump_bounds`, `diam_fundamentalInterval_jump_first_gt`,
  `diam_fundamentalInterval_jump_second_gt`.

## Formalization Notes

* In Section 5.2.4 (line 1225), the first Cantor digit condition prints
  $\alpha_0^{n_k} A^{n_k / t_0} \le d_{n_k} \le 2 \alpha_0^{n_k}$, duplicating $\alpha_0^{n_k} =
  A^{n_k / t_0}$ on the left (which makes the interval empty whenever $\alpha_0^{n_k} > 2$); lines
  1292, 1474, and 1905 use the intended range $\lceil \alpha_0^{n_k} \rceil \le d_{n_k} \le
  \lfloor 2 \alpha_0^{n_k} \rfloor$ (`cantorDigitFinset`).
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Mass Distribution Principle on $\mathbb{R}$ and Measurability of $\Lambda$ -/

/-- Mass distribution principle on $\mathbb{R}$: if $F \subseteq \mathbb{R}$ is nonempty, $\mu$ is
a finite measure with $\mu(F) > 0$, and $\mu((x - r, x + r)) \le c r^s$ for all $x \in F$ and
$r \in (0, r_0)$ with $c > 0$, $r_0 > 0$, $s \ge 0$, then $\dim_{\mathrm{H}} F \ge s$. -/
theorem mass_distribution_principle_real {F : Set ℝ} (hF : F.Nonempty)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (hμF : 0 < μ F)
    {c r₀ s : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (hs : 0 ≤ s)
    (hball : ∀ x ∈ F, ∀ r ∈ Set.Ioo 0 r₀, μ.real (Set.Ioo (x - r) (x + r)) ≤ c * r ^ s) :
    ENNReal.ofReal s ≤ dimH F := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · obtain ⟨x₀, hx₀⟩ := hF
    exact (by simp : ENNReal.ofReal 0 ≤ dimH ({x₀} : Set ℝ)).trans
      (dimH_mono (Set.singleton_subset_iff.2 hx₀))
  · refine MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hμF.ne'
      fun x hx ↦ ⟨c, hc, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    have hpos : 0 < c * r ^ s := mul_pos hc (Real.rpow_pos_of_pos hr.1 s)
    have hfin : μ (Metric.ball x r) ≠ ⊤ := MeasureTheory.measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hfin, Real.ball_eq_Ioo]
    exact (ENNReal.ofReal_le_ofReal_iff hpos.le).2 (hball x hx r hr)

/-- The Lüroth series evaluation map $\Lambda : \mathscr{D}^{\mathbb{N}} \to \mathbb{R}$ is
measurable with respect to the product measurable space on $\mathscr{D}^{\mathbb{N}}$. -/
theorem measurable_lurothSeries : Measurable lurothSeries := by
  have hval : ∀ j : ℕ, Measurable (fun ω : ℕ → LurothDigit ↦ ((ω j).1 : ℝ)) := fun j ↦
    (measurable_of_countable (fun d : LurothDigit ↦ (d.1 : ℝ))).comp (measurable_pi_apply j)
  have hterm : ∀ k : ℕ, Measurable (fun ω : ℕ → LurothDigit ↦ lurothSeriesTerm ω k) := fun k ↦ by
    have heq : (fun ω : ℕ → LurothDigit ↦ lurothSeriesTerm ω k) = fun ω ↦
        1 / ((∏ j ∈ Finset.range k, ((ω j).1 : ℝ) * (((ω j).1 : ℝ) - 1)) * ((ω k).1 : ℝ)) :=
      funext fun ω ↦ lurothSeriesTerm_def ω k
    rw [heq]
    exact measurable_const.div
      ((Finset.measurable_prod (Finset.range k) fun j _ ↦
        (hval j).mul ((hval j).sub measurable_const)).mul (hval k))
  exact measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hterm k)
    (tendsto_pi_nhds.2 fun ω ↦ by
      rw [lurothSeries_def]
      exact (summable_lurothSeriesTerm ω).hasSum.tendsto_sum_nat)

/-! ### 2. Admissible Sparse Jump Sequences and Coordinate Digit Finsets -/

/-- Admissibility conditions on a `1`-indexed sparse jump sequence `nSeq` ($n_1, n_2, \dots$) for
the two-weight Lüroth Cantor construction with base parameters $\alpha_0, \alpha_1 > 1$. -/
def IsAdmissibleJumpSeq (α₀ α₁ : ℝ) (nSeq : ℕ → ℕ) : Prop :=
  1 < α₀ ∧ 1 < α₁ ∧ (4 : ℝ) ≤ α₀ ^ (nSeq 1) ∧ (4 : ℝ) ≤ α₁ ^ (nSeq 1) ∧ 3 ≤ nSeq 1 ∧
  (∀ k ≥ 1, nSeq k + 3 ≤ nSeq (k + 1)) ∧
  (∀ k ≥ 2, ((2 * k - 1 : ℕ) : ℝ) * Real.log α₀ <
    ((∑ j ∈ Finset.Icc 1 (k - 1), nSeq j : ℕ) : ℝ) * Real.log α₁) ∧
  (∀ k ≥ 2, k * (∑ j ∈ Finset.Icc 1 (k - 1), nSeq j) ≤ nSeq k)

theorem IsAdmissibleJumpSeq_def (α₀ α₁ : ℝ) (nSeq : ℕ → ℕ) :
    IsAdmissibleJumpSeq α₀ α₁ nSeq =
      (1 < α₀ ∧ 1 < α₁ ∧ (4 : ℝ) ≤ α₀ ^ (nSeq 1) ∧ (4 : ℝ) ≤ α₁ ^ (nSeq 1) ∧ 3 ≤ nSeq 1 ∧
       (∀ k ≥ 1, nSeq k + 3 ≤ nSeq (k + 1)) ∧
       (∀ k ≥ 2, ((2 * k - 1 : ℕ) : ℝ) * Real.log α₀ <
         ((∑ j ∈ Finset.Icc 1 (k - 1), nSeq j : ℕ) : ℝ) * Real.log α₁) ∧
       (∀ k ≥ 2, k * (∑ j ∈ Finset.Icc 1 (k - 1), nSeq j) ≤ nSeq k)) := by rfl

private lemma jumpSeq_add_three_mul_le_of_step {nSeq : ℕ → ℕ}
    (hstep : ∀ k ≥ 1, nSeq k + 3 ≤ nSeq (k + 1)) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    nSeq j + 3 * (k - j) ≤ nSeq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hstep (j + m) (by omega)
    have h2 := ih (by omega)
    rw [← add_assoc]
    omega

/-- Every admissible jump sequence satisfies $3 k \le n_k$ for all $k \ge 1$. -/
theorem three_mul_le_admissibleJumpSeq {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {k : ℕ} (hk : 1 ≤ k) :
    3 * k ≤ nSeq k := by
  have h1 := hn.2.2.2.2.1
  have h2 := jumpSeq_add_three_mul_le_of_step hn.2.2.2.2.2.1 le_rfl hk
  omega

/-- Every admissible jump sequence is strictly separated by at least $3$ on $k \ge 1$. -/
theorem admissibleJumpSeq_add_three_le_of_lt {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    nSeq j + 3 ≤ nSeq k := by
  have h := jumpSeq_add_three_mul_le_of_step hn.2.2.2.2.2.1 hj hjk.le
  omega

/-- For every $k \ge 1$, an admissible jump sequence satisfies $4 \le \alpha_0^{n_k}$ and
$4 \le \alpha_1^{n_k}$. -/
theorem four_le_pow_admissibleJumpSeq {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℝ) ≤ α₀ ^ (nSeq k) ∧ (4 : ℝ) ≤ α₁ ^ (nSeq k) := by
  have hle : nSeq 1 ≤ nSeq k := by
    have := jumpSeq_add_three_mul_le_of_step hn.2.2.2.2.2.1 le_rfl hk; omega
  exact ⟨hn.2.2.1.trans (pow_le_pow_right₀ hn.1.le hle),
    hn.2.2.2.1.trans (pow_le_pow_right₀ hn.2.1.le hle)⟩

/-- Any infinite set $S \subseteq \mathbb{N}$ contains an admissible sparse jump sequence
$(n_k)_{k \ge 1}$ with $n_k \in S$ for all $k \ge 1$. -/
theorem exists_admissibleJumpSeq_of_infinite {α₀ α₁ : ℝ} (hα₀ : 1 < α₀) (hα₁ : 1 < α₁)
    {S : Set ℕ} (hS : S.Infinite) :
    ∃ nSeq : ℕ → ℕ, IsAdmissibleJumpSeq α₀ α₁ nSeq ∧ ∀ k ≥ 1, nSeq k ∈ S := by
  have hlog₀ : 0 < Real.log α₀ := Real.log_pos hα₀
  have hlog₁ : 0 < Real.log α₁ := Real.log_pos hα₁
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.log 4 / Real.log α₀)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.log 4 / Real.log α₁)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (3 * Real.log α₀ / Real.log α₁)
  let N₀ : ℕ := max (max 3 N₁) (max N₂ N₃)
  let step : ℕ → ℕ × ℕ → ℕ × ℕ := fun k p ↦
    if k = 0 then
      let n₁ := (hS.exists_gt N₀).choose
      (n₁, n₁)
    else
      let nNext := (hS.exists_gt (max (p.1 + 3) ((k + 1) * p.2))).choose
      (nNext, p.2 + nNext)
  let recPair : ℕ → ℕ × ℕ := fun k ↦ Nat.rec (0, 0) step k
  let nSeq : ℕ → ℕ := fun k ↦ (recPair k).1
  have hrec1 : recPair 1 = ((hS.exists_gt N₀).choose, (hS.exists_gt N₀).choose) := rfl
  have hrec_succ : ∀ k ≥ 1, recPair (k + 1) =
      (let nNext := (hS.exists_gt (max ((recPair k).1 + 3) ((k + 1) * (recPair k).2))).choose
       (nNext, (recPair k).2 + nNext)) := fun k hk ↦ by
    change step k (recPair k) = _
    simp [step, Nat.ne_of_gt hk]
  have hn1_gt : N₀ < nSeq 1 := (hS.exists_gt N₀).choose_spec.2
  have hmem : ∀ k ≥ 1, nSeq k ∈ S := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    cases m with
    | zero => exact (hS.exists_gt N₀).choose_spec.1
    | succ m =>
      change (recPair (m + 1 + 1)).1 ∈ S
      rw [hrec_succ (m + 1) (Nat.succ_pos m)]
      exact (hS.exists_gt _).choose_spec.1
  have hgap : ∀ k ≥ 1, nSeq k + 3 ≤ nSeq (k + 1) := fun k hk ↦ by
    change nSeq k + 3 ≤ (recPair (k + 1)).1
    rw [hrec_succ k hk]
    have hgt := (hS.exists_gt (max ((recPair k).1 + 3) ((k + 1) * (recPair k).2))).choose_spec.2
    exact (le_max_left _ _).trans hgt.le
  have hsum_eq : ∀ k ≥ 1, (recPair k).2 = ∑ j ∈ Finset.Icc 1 k, nSeq j := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simp [nSeq, hrec1]
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [Finset.sum_Icc_succ_top (by omega), ← ih hm1]
      dsimp only [nSeq]
      rw [hrec_succ (m + 1) hm1]
  have hsparse : ∀ k ≥ 2, k * (∑ j ∈ Finset.Icc 1 (k - 1), nSeq j) ≤ nSeq k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    change (m + 2) * (∑ j ∈ Finset.Icc 1 (m + 1), nSeq j) ≤ (recPair (m + 1 + 1)).1
    rw [← hsum_eq (m + 1) hm1, hrec_succ (m + 1) hm1]
    have hgt := (hS.exists_gt
      (max ((recPair (m + 1)).1 + 3) ((m + 1 + 1) * (recPair (m + 1)).2))).choose_spec.2
    exact (le_max_right _ _).trans hgt.le
  have hn1_ge3 : 3 ≤ nSeq 1 :=
    ((le_max_left 3 N₁).trans (le_max_left _ _)).trans hn1_gt.le
  have hpow0 : (4 : ℝ) ≤ α₀ ^ (nSeq 1) := by
    have hlt : Real.log 4 / Real.log α₀ < (nSeq 1 : ℝ) :=
      hN₁.trans_le (by exact_mod_cast ((le_max_right 3 N₁).trans (le_max_left _ _)).trans hn1_gt.le)
    have hlog : Real.log 4 < Real.log (α₀ ^ (nSeq 1)) := by
      rw [Real.log_pow]; exact (div_lt_iff₀ hlog₀).1 hlt
    exact ((Real.log_lt_log_iff (by norm_num) (pow_pos (zero_lt_one.trans hα₀) _)).1 hlog).le
  have hpow1 : (4 : ℝ) ≤ α₁ ^ (nSeq 1) := by
    have hlt : Real.log 4 / Real.log α₁ < (nSeq 1 : ℝ) :=
      hN₂.trans_le
        (by exact_mod_cast ((le_max_left N₂ N₃).trans (le_max_right _ _)).trans hn1_gt.le)
    have hlog : Real.log 4 < Real.log (α₁ ^ (nSeq 1)) := by
      rw [Real.log_pow]; exact (div_lt_iff₀ hlog₁).1 hlt
    exact ((Real.log_lt_log_iff (by norm_num) (pow_pos (zero_lt_one.trans hα₁) _)).1 hlog).le
  have hlog_step : ∀ k ≥ 2, ((2 * k - 1 : ℕ) : ℝ) * Real.log α₀ <
      ((∑ j ∈ Finset.Icc 1 (k - 1), nSeq j : ℕ) : ℝ) * Real.log α₁ := by
    intro k hk
    have hn1_log : 3 * Real.log α₀ < (nSeq 1 : ℝ) * Real.log α₁ := by
      have hlt : 3 * Real.log α₀ / Real.log α₁ < (nSeq 1 : ℝ) :=
        hN₃.trans_le
          (by exact_mod_cast ((le_max_right N₂ N₃).trans (le_max_right _ _)).trans hn1_gt.le)
      exact (div_lt_iff₀ hlog₁).1 hlt
    have hsum_ge : (k - 1) * nSeq 1 ≤ ∑ j ∈ Finset.Icc 1 (k - 1), nSeq j := by
      calc
        (k - 1) * nSeq 1 = ∑ _j ∈ Finset.Icc 1 (k - 1), nSeq 1 := by
          simp [Nat.card_Icc, show k - 1 + 1 - 1 = k - 1 by omega]
        _ ≤ ∑ j ∈ Finset.Icc 1 (k - 1), nSeq j := Finset.sum_le_sum fun j hj ↦ by
          have := jumpSeq_add_three_mul_le_of_step hgap le_rfl (Finset.mem_Icc.1 hj).1
          omega
    have hk_nat : 2 * k - 1 ≤ 3 * (k - 1) := by omega
    have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    calc
      ((2 * k - 1 : ℕ) : ℝ) * Real.log α₀
        ≤ ((3 * (k - 1) : ℕ) : ℝ) * Real.log α₀ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk_nat) hlog₀.le
      _ = ((k - 1 : ℕ) : ℝ) * (3 * Real.log α₀) := by push_cast; ring
      _ < ((k - 1 : ℕ) : ℝ) * ((nSeq 1 : ℝ) * Real.log α₁) :=
          mul_lt_mul_of_pos_left hn1_log hk_pos
      _ = (((k - 1) * nSeq 1 : ℕ) : ℝ) * Real.log α₁ := by push_cast; ring
      _ ≤ ((∑ j ∈ Finset.Icc 1 (k - 1), nSeq j : ℕ) : ℝ) * Real.log α₁ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_ge) hlog₁.le
  exact ⟨nSeq, ⟨hα₀, hα₁, hpow0, hpow1, hn1_ge3, hgap, hlog_step, hsparse⟩, hmem⟩

private lemma four_le_ceil_of_four_le {x : ℝ} (hx : 4 ≤ x) : 4 ≤ ⌈x⌉₊ := by
  have h4 : ⌈(4 : ℝ)⌉₊ = 4 := by norm_num
  exact h4 ▸ Nat.ceil_mono hx

private lemma ceil_add_three_le_floor_two_mul {x : ℝ} (hx : 4 ≤ x) :
    ⌈x⌉₊ + 3 ≤ ⌊2 * x⌋₊ := by
  have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2 : 2 * x - 1 < (⌊2 * x⌋₊ : ℝ) := Nat.sub_one_lt_floor (2 * x)
  have hlt : ((⌈x⌉₊ + 2 : ℕ) : ℝ) < (⌊2 * x⌋₊ : ℝ) := by push_cast; linarith
  have hnat : ⌈x⌉₊ + 2 < ⌊2 * x⌋₊ := by exact_mod_cast hlt
  omega

private lemma four_le_card_jumpIcc {x : ℝ} (hx : 4 ≤ x) :
    4 ≤ (Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card := by
  have h := ceil_add_three_le_floor_two_mul hx
  rw [Nat.card_Icc]; omega

private lemma sub_one_lt_card_jumpIcc {x : ℝ} (hx : 4 ≤ x) :
    x - 1 < ((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card : ℝ) := by
  have hle : ⌈x⌉₊ ≤ ⌊2 * x⌋₊ + 1 := by
    have := ceil_add_three_le_floor_two_mul hx; omega
  have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2 : 2 * x - 1 < (⌊2 * x⌋₊ : ℝ) := Nat.sub_one_lt_floor (2 * x)
  rw [Nat.card_Icc, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  linarith

/-- Upper bound `#(Icc ⌈x⌉ ⌊2x⌋) < 2x` for $x \ge 4$. -/
theorem card_jumpIcc_lt_two_mul {x : ℝ} (hx : 4 ≤ x) :
    ((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card : ℝ) < 2 * x := by
  have hle : ⌈x⌉₊ ≤ ⌊2 * x⌋₊ + 1 := by
    have := ceil_add_three_le_floor_two_mul hx; omega
  have h1 : (4 : ℝ) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast four_le_ceil_of_four_le hx
  have h2 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  rw [Nat.card_Icc, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  linarith

/-- Reciprocal bound `1 / #(Icc ⌈x⌉ ⌊2x⌋) < 1 / (x * (1 - 2 / x))` for $x \ge 4$. -/
theorem inv_card_jumpIcc_lt_inv_mul_one_sub {x : ℝ} (hx : 4 ≤ x) :
    1 / ((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card : ℝ) < 1 / (x * (1 - 2 / x)) := by
  have hcard := sub_one_lt_card_jumpIcc hx
  have heq : x * (1 - 2 / x) = x - 2 := by
    have hx_ne : x ≠ 0 := by linarith
    field_simp
  rw [heq]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Reciprocal bound `1 / #(Icc ⌈x⌉ ⌊2x⌋) < 2 / x` for $x \ge 4$. -/
theorem inv_card_jumpIcc_lt_two_div {x : ℝ} (hx : 4 ≤ x) :
    1 / ((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card : ℝ) < 2 / x := by
  have hcard := sub_one_lt_card_jumpIcc hx
  have hlt : x / 2 < ((Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊).card : ℝ) := by linarith
  exact (one_div_lt_one_div_of_lt (by linarith) hlt).trans_eq (by field_simp)

private lemma jumpIcc_length_factor_bounds {x : ℝ} (hx : 4 ≤ x) :
    1 / (2 * x) < 1 / ((⌈x⌉₊ : ℝ) - 1) - 1 / (⌊2 * x⌋₊ : ℝ) ∧
      1 / ((⌈x⌉₊ : ℝ) - 1) - 1 / (⌊2 * x⌋₊ : ℝ) < 1 / x := by
  let k : ℕ := ⌈x⌉₊
  have hk_ge4 : 4 ≤ k := four_le_ceil_of_four_le hx
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
  have hx_le_k : x ≤ (k : ℝ) := Nat.le_ceil x
  have hk_lt_x : (k : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  have hf_ge : 7 ≤ ⌊2 * x⌋₊ := by have := ceil_add_three_le_floor_two_mul hx; omega
  have hf_pos : (0 : ℝ) < (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊2 * x⌋₊)
  have hf_le : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  constructor
  · by_cases hcase : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * x
    · have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hf_ge_real : 2 * (k : ℝ) - 1 ≤ (⌊2 * x⌋₊ : ℝ) :=
        hcast ▸ (by exact_mod_cast (Nat.le_floor_iff (by linarith)).2 hcase)
      calc
        1 / (2 * x) ≤ 1 / (2 * (k : ℝ) - 1) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        _ < (k : ℝ) / (((k : ℝ) - 1) * (2 * (k : ℝ) - 1)) := by
          rw [div_lt_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]; nlinarith
        _ = 1 / ((k : ℝ) - 1) - 1 / (2 * (k : ℝ) - 1) := by
          rw [div_sub_div _ _ (by linarith : (k : ℝ) - 1 ≠ 0) (by linarith : 2 * (k : ℝ) - 1 ≠ 0)]
          ring
        _ ≤ 1 / ((k : ℝ) - 1) - 1 / (⌊2 * x⌋₊ : ℝ) :=
          sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hf_ge_real) _
    · push Not at hcase
      have hcast : ((2 * k - 2 : ℕ) : ℝ) = 2 * ((k : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; ring
      have hf_ge_even : 2 * k - 2 ≤ ⌊2 * x⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by
        have h1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        linarith)
      have hf_ge_real : 2 * ((k : ℝ) - 1) ≤ (⌊2 * x⌋₊ : ℝ) :=
        hcast ▸ (by exact_mod_cast hf_ge_even)
      calc
        1 / (2 * x) < 1 / (2 * ((k : ℝ) - 1)) :=
          one_div_lt_one_div_of_lt (by linarith) (by linarith)
        _ = 1 / ((k : ℝ) - 1) - 1 / (2 * ((k : ℝ) - 1)) := by
          have : (k : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
        _ ≤ 1 / ((k : ℝ) - 1) - 1 / (⌊2 * x⌋₊ : ℝ) :=
          sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hf_ge_real) _
  · calc
      1 / ((k : ℝ) - 1) - 1 / (⌊2 * x⌋₊ : ℝ)
        ≤ 1 / (x - 1) - 1 / (2 * x) :=
          sub_le_sub (one_div_le_one_div_of_le (by linarith) (by linarith))
            (one_div_le_one_div_of_le hf_pos hf_le)
      _ = (x + 1) / (2 * x * (x - 1)) := by
          rw [div_sub_div _ _ (by linarith : x - 1 ≠ 0) (by linarith : 2 * x ≠ 0)]; ring
      _ < (2 * x - 2) / (2 * x * (x - 1)) := div_lt_div_of_pos_right (by linarith) (by nlinarith)
      _ = 1 / x := by
          have : x ≠ 0 := by linarith
          have : x - 1 ≠ 0 := by linarith
          field_simp

/-- Digit product bounds `x² / 2 ≤ a (a - 1) < 4 x²` for $a \in \{\lceil x \rceil, \dots,
\lfloor 2 x \rfloor\}$ and $x \ge 4$. -/
theorem jumpIcc_digit_prod_bounds {x : ℝ} (hx : 4 ≤ x) {a : ℕ}
    (ha : a ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) :
    (1 / 2 : ℝ) * x ^ 2 ≤ (a : ℝ) * ((a : ℝ) - 1) ∧ (a : ℝ) * ((a : ℝ) - 1) < 4 * x ^ 2 := by
  obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Icc.1 ha
  have hx_le_a : x ≤ (a : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast ha_lo)
  have ha_le_2x : (a : ℝ) ≤ 2 * x :=
    (by exact_mod_cast ha_hi : (a : ℝ) ≤ (⌊2 * x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  exact ⟨by nlinarith, by nlinarith⟩

private lemma min'_Icc {u v : ℕ} (huv : u ≤ v) :
    (Finset.Icc u v).min' (Finset.nonempty_Icc.2 huv) = u :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_Icc.2 ⟨le_rfl, huv⟩))
    (Finset.le_min' _ _ _ fun _ hx ↦ (Finset.mem_Icc.1 hx).1)

private lemma max'_Icc {u v : ℕ} (huv : u ≤ v) :
    (Finset.Icc u v).max' (Finset.nonempty_Icc.2 huv) = v :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hx ↦ (Finset.mem_Icc.1 hx).2)
    (Finset.le_max' _ _ (Finset.mem_Icc.2 ⟨huv, le_rfl⟩))

/-- Allowed digit finset at `1`-indexed coordinate $m \ge 1$ for the parameterized Lüroth Cantor
construction: $\{\lceil \alpha_0^{n_k} \rceil, \dots, \lfloor 2 \alpha_0^{n_k} \rfloor\}$ when
$m = n_k$, $\{\lceil \alpha_1^{n_k} \rceil, \dots, \lfloor 2 \alpha_1^{n_k} \rfloor\}$ when
$m = n_k + 1$, and $\{2, \dots, M\}$ otherwise. -/
noncomputable def cantorDigitFinset (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (m : ℕ) : Finset ℕ := by
  classical
  exact if ∃ k ≥ 1, m = nSeq k then
    Finset.Icc ⌈α₀ ^ m⌉₊ ⌊2 * α₀ ^ m⌋₊
  else if ∃ k ≥ 1, m = nSeq k + 1 then
    Finset.Icc ⌈α₁ ^ (m - 1)⌉₊ ⌊2 * α₁ ^ (m - 1)⌋₊
  else
    Finset.Icc 2 M

theorem cantorDigitFinset_def (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (m : ℕ) :
    cantorDigitFinset α₀ α₁ M nSeq m =
      @ite _ (∃ k ≥ 1, m = nSeq k) (Classical.propDecidable _)
        (Finset.Icc ⌈α₀ ^ m⌉₊ ⌊2 * α₀ ^ m⌋₊)
        (@ite _ (∃ k ≥ 1, m = nSeq k + 1) (Classical.propDecidable _)
          (Finset.Icc ⌈α₁ ^ (m - 1)⌉₊ ⌊2 * α₁ ^ (m - 1)⌋₊)
          (Finset.Icc 2 M)) := by rfl

private lemma jumpSeq_add_one_ne_jumpSeq {α₀ α₁ : ℝ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    nSeq k + 1 ≠ nSeq j := by
  intro heq
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · have := admissibleJumpSeq_add_three_le_of_lt hn hk hlt; omega
  · omega
  · have := admissibleJumpSeq_add_three_le_of_lt hn hj hgt; omega

/-- At a first jump index $m = n_k$ ($k \ge 1$), `cantorDigitFinset` equals
$\{\lceil \alpha_0^{n_k} \rceil, \dots, \lfloor 2 \alpha_0^{n_k} \rfloor\}$. -/
theorem cantorDigitFinset_jump_first {α₀ α₁ : ℝ} (M : ℕ) {nSeq : ℕ → ℕ}
    (_hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {k : ℕ} (hk : 1 ≤ k) :
    cantorDigitFinset α₀ α₁ M nSeq (nSeq k) =
      Finset.Icc ⌈α₀ ^ (nSeq k)⌉₊ ⌊2 * α₀ ^ (nSeq k)⌋₊ := by
  have hex : ∃ j ≥ 1, nSeq k = nSeq j := ⟨k, hk, rfl⟩
  rw [cantorDigitFinset_def, ite_eq_left hex]

/-- At a second jump index $m = n_k + 1$ ($k \ge 1$), `cantorDigitFinset` equals
$\{\lceil \alpha_1^{n_k} \rceil, \dots, \lfloor 2 \alpha_1^{n_k} \rfloor\}$. -/
theorem cantorDigitFinset_jump_second {α₀ α₁ : ℝ} (M : ℕ) {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {k : ℕ} (hk : 1 ≤ k) :
    cantorDigitFinset α₀ α₁ M nSeq (nSeq k + 1) =
      Finset.Icc ⌈α₁ ^ (nSeq k)⌉₊ ⌊2 * α₁ ^ (nSeq k)⌋₊ := by
  have hnot1 : ¬ ∃ j ≥ 1, nSeq k + 1 = nSeq j := fun ⟨j, hj, heq⟩ ↦
    jumpSeq_add_one_ne_jumpSeq hn hk hj heq
  have hex2 : ∃ j ≥ 1, nSeq k + 1 = nSeq j + 1 := ⟨k, hk, rfl⟩
  rw [cantorDigitFinset_def, ite_eq_right hnot1, ite_eq_left hex2, Nat.add_sub_cancel]

/-- At any normal index $m \notin \{n_k, n_k + 1 : k \ge 1\}$, `cantorDigitFinset` equals
$\{2, \dots, M\}$. -/
theorem cantorDigitFinset_normal {α₀ α₁ : ℝ} (M : ℕ) {nSeq : ℕ → ℕ} {m : ℕ}
    (h1 : ∀ k ≥ 1, m ≠ nSeq k) (h2 : ∀ k ≥ 1, m ≠ nSeq k + 1) :
    cantorDigitFinset α₀ α₁ M nSeq m = Finset.Icc 2 M := by
  have hn1 : ¬ ∃ k ≥ 1, m = nSeq k := fun ⟨k, hk, heq⟩ ↦ h1 k hk heq
  have hn2 : ¬ ∃ k ≥ 1, m = nSeq k + 1 := fun ⟨k, hk, heq⟩ ↦ h2 k hk heq
  rw [cantorDigitFinset_def, ite_eq_right hn1, ite_eq_right hn2]

/-- Every coordinate digit finset has cardinality at least $4$ when $M \ge 5$ and `nSeq` is
admissible. -/
theorem four_le_card_cantorDigitFinset {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (m : ℕ) :
    4 ≤ (cantorDigitFinset α₀ α₁ M nSeq m).card := by
  rw [cantorDigitFinset_def]
  split_ifs with h1 h2
  · obtain ⟨k, hk, rfl⟩ := h1
    exact four_le_card_jumpIcc (four_le_pow_admissibleJumpSeq hn hk).1
  · obtain ⟨k, hk, rfl⟩ := h2
    rw [Nat.add_sub_cancel]
    exact four_le_card_jumpIcc (four_le_pow_admissibleJumpSeq hn hk).2
  · rw [Nat.card_Icc]; omega

/-- Every coordinate digit finset is nonempty when $M \ge 5$ and `nSeq` is admissible. -/
theorem cantorDigitFinset_nonempty {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (m : ℕ) :
    (cantorDigitFinset α₀ α₁ M nSeq m).Nonempty :=
  Finset.card_pos.1 (by have := four_le_card_cantorDigitFinset hn hM m; omega)

/-- Every allowed digit in `cantorDigitFinset` is at least $2$. -/
theorem two_le_of_mem_cantorDigitFinset {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {m a : ℕ}
    (ha : a ∈ cantorDigitFinset α₀ α₁ M nSeq m) : 2 ≤ a := by
  rw [cantorDigitFinset_def] at ha
  split_ifs at ha with h1 h2
  · obtain ⟨k, hk, rfl⟩ := h1
    have h4 := four_le_ceil_of_four_le (four_le_pow_admissibleJumpSeq hn hk).1
    have hlo := (Finset.mem_Icc.1 ha).1
    omega
  · obtain ⟨k, hk, rfl⟩ := h2
    rw [Nat.add_sub_cancel] at ha
    have h4 := four_le_ceil_of_four_le (four_le_pow_admissibleJumpSeq hn hk).2
    have hlo := (Finset.mem_Icc.1 ha).1
    omega
  · exact (Finset.mem_Icc.1 ha).1

private lemma cantorDigitFinset_eq_Icc_min_max {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (m : ℕ) :
    cantorDigitFinset α₀ α₁ M nSeq m =
      Finset.Icc
        ((cantorDigitFinset α₀ α₁ M nSeq m).min' (cantorDigitFinset_nonempty hn hM m))
        ((cantorDigitFinset α₀ α₁ M nSeq m).max' (cantorDigitFinset_nonempty hn hM m)) := by
  suffices ∃ u v : ℕ, u ≤ v ∧ cantorDigitFinset α₀ α₁ M nSeq m = Finset.Icc u v by
    obtain ⟨u, v, huv, heq⟩ := this
    simp_rw [heq]
    rw [min'_Icc huv, max'_Icc huv]
  rw [cantorDigitFinset_def]
  split_ifs with h1 h2
  · obtain ⟨k, hk, rfl⟩ := h1
    have := ceil_add_three_le_floor_two_mul (four_le_pow_admissibleJumpSeq hn hk).1
    exact ⟨_, _, by omega, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := h2
    rw [Nat.add_sub_cancel]
    have := ceil_add_three_le_floor_two_mul (four_le_pow_admissibleJumpSeq hn hk).2
    exact ⟨_, _, by omega, rfl⟩
  · exact ⟨2, M, by omega, rfl⟩

/-! ### 3. Symbolic Cantor Space, Cantor Set, Prefix Words, and Fundamental Intervals -/

/-- Symbolic Cantor set $D = \{\omega \in \mathscr{D}^{\mathbb{N}} \mid \forall m \ge 1,\,
\omega_{m-1} \in \mathrm{cantorDigitFinset}(m)\}$. -/
noncomputable def cantorSymSet (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) : Set (ℕ → LurothDigit) :=
  {ω | ∀ m ≥ 1, (ω (m - 1)).1 ∈ cantorDigitFinset α₀ α₁ M nSeq m}

theorem cantorSymSet_def (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) :
    cantorSymSet α₀ α₁ M nSeq =
      {ω | ∀ m ≥ 1, (ω (m - 1)).1 ∈ cantorDigitFinset α₀ α₁ M nSeq m} := by rfl

@[simp, grind =]
theorem mem_cantorSymSet_iff {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ} {ω : ℕ → LurothDigit} :
    ω ∈ cantorSymSet α₀ α₁ M nSeq ↔
      ∀ m ≥ 1, (ω (m - 1)).1 ∈ cantorDigitFinset α₀ α₁ M nSeq m := by rfl

/-- Zero-indexed characterization of membership in `cantorSymSet`. -/
theorem mem_cantorSymSet_iff_zero_idx {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    {ω : ℕ → LurothDigit} :
    ω ∈ cantorSymSet α₀ α₁ M nSeq ↔
      ∀ i : ℕ, (ω i).1 ∈ cantorDigitFinset α₀ α₁ M nSeq (i + 1) :=
  ⟨fun h i ↦ by simpa using h (i + 1) (Nat.succ_pos i),
   fun h m hm ↦ by obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm; simpa using h i⟩

/-- Parameterized Lüroth Cantor set $E = \Lambda(D) \subseteq (0, 1]$. -/
noncomputable def cantorSet (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) : Set ℝ :=
  lurothSeries '' cantorSymSet α₀ α₁ M nSeq

theorem cantorSet_def (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) :
    cantorSet α₀ α₁ M nSeq = lurothSeries '' cantorSymSet α₀ α₁ M nSeq := by rfl

/-- Digit characterization of membership in `cantorSet`. -/
@[simp, grind =]
theorem mem_cantorSet_iff {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ} {x : ℝ} :
    x ∈ cantorSet α₀ α₁ M nSeq ↔
      x ∈ Set.Ioc 0 1 ∧ ∀ m ≥ 1, lurothDigit m x ∈ cantorDigitFinset α₀ α₁ M nSeq m := by
  rw [cantorSet_def]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨lurothSeries_mem_Ioc ω, fun m hm ↦ by
      rw [lurothDigit_lurothSeries ω hm]; exact hω m hm⟩
  · rintro ⟨hx, hdig⟩
    refine ⟨toLurothSeq x hx, fun m hm ↦ ?_, lurothSeries_toLurothSeq hx⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simpa using hdig (i + 1) (Nat.succ_pos i)

/-- `cantorSymSet` is nonempty whenever $M \ge 5$ and `nSeq` is admissible. -/
theorem cantorSymSet_nonempty {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) :
    (cantorSymSet α₀ α₁ M nSeq).Nonempty := by
  refine ⟨fun i ↦ ⟨(cantorDigitFinset α₀ α₁ M nSeq (i + 1)).min'
      (cantorDigitFinset_nonempty hn hM (i + 1)),
    two_le_of_mem_cantorDigitFinset hn (Finset.min'_mem _ _)⟩, ?_⟩
  rw [mem_cantorSymSet_iff_zero_idx]
  intro i; exact Finset.min'_mem _ (cantorDigitFinset_nonempty hn hM (i + 1))

/-- `cantorSet` is nonempty whenever $M \ge 5$ and `nSeq` is admissible. -/
theorem cantorSet_nonempty {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) :
    (cantorSet α₀ α₁ M nSeq).Nonempty :=
  (cantorSymSet_nonempty hn hM).image lurothSeries

/-- Inclusion $E \subseteq \mathcal{E}_{\mathbf{t}}(\Psi)$ whenever $\Psi(n_k) \le B^{n_k}$ along
the jump sequence $(n_k)_{k \ge 1}$. -/
theorem cantorSet_subset_weightedLurothSet {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B s : ℝ} (hB : 1 < B) (hs : s ∈ Set.Ioo (1 / 2) 1) {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq ((balanceBase t B s) ^ (1 / t 0))
      ((B / balanceBase t B s) ^ (1 / t 1)) nSeq)
    {Ψ : ℕ → ℝ} (hΨ : ∀ k ≥ 1, Ψ (nSeq k) ≤ B ^ (nSeq k)) :
    cantorSet ((balanceBase t B s) ^ (1 / t 0)) ((B / balanceBase t B s) ^ (1 / t 1)) M nSeq ⊆
      weightedLurothSet t Ψ := by
  let A : ℝ := balanceBase t B s
  let α₀ : ℝ := A ^ (1 / t 0)
  let α₁ : ℝ := (B / A) ^ (1 / t 1)
  obtain ⟨h1A, hAB⟩ := one_lt_balanceBase_and_lt_B ht hB hs
  have hA_pos : 0 < A := zero_lt_one.trans h1A
  have hBA_pos : 0 < B / A := div_pos (zero_lt_one.trans hB) hA_pos
  have ht0_ne : t 0 ≠ 0 := (ht 0).ne'
  have ht1_ne : t 1 ≠ 0 := (ht 1).ne'
  intro x hx
  rw [mem_cantorSet_iff] at hx
  rw [mem_weightedLurothSet_iff]
  refine ⟨hx.1, ?_⟩
  have hinj : Function.Injective (fun m : ℕ ↦ nSeq (m + 1)) := fun m₁ m₂ heq ↦ by
    dsimp only at heq
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have : nSeq (m₁ + 1) + 3 ≤ nSeq (m₂ + 1) :=
        admissibleJumpSeq_add_three_le_of_lt hn (Nat.succ_pos m₁) (Nat.succ_lt_succ hlt)
      omega
    · rfl
    · have : nSeq (m₂ + 1) + 3 ≤ nSeq (m₁ + 1) :=
        admissibleJumpSeq_add_three_le_of_lt hn (Nat.succ_pos m₂) (Nat.succ_lt_succ hgt)
      omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  let k : ℕ := m + 1
  have hk : 1 ≤ k := Nat.succ_pos m
  have hn_ge1 : 1 ≤ nSeq k := by have := three_mul_le_admissibleJumpSeq hn hk; omega
  refine ⟨hn_ge1, ?_⟩
  have hd0_mem : lurothDigit (nSeq k) x ∈ Finset.Icc ⌈α₀ ^ (nSeq k)⌉₊ ⌊2 * α₀ ^ (nSeq k)⌋₊ := by
    have h := hx.2 (nSeq k) hn_ge1
    rwa [cantorDigitFinset_jump_first M hn hk] at h
  have hd1_mem : lurothDigit (nSeq k + 1) x ∈
      Finset.Icc ⌈α₁ ^ (nSeq k)⌉₊ ⌊2 * α₁ ^ (nSeq k)⌋₊ := by
    have h := hx.2 (nSeq k + 1) (by omega)
    rwa [cantorDigitFinset_jump_second M hn hk] at h
  have hd0_ge : α₀ ^ (nSeq k) ≤ (lurothDigit (nSeq k) x : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.1 hd0_mem).1)
  have hd1_ge : α₁ ^ (nSeq k) ≤ (lurothDigit (nSeq k + 1) x : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.1 hd1_mem).1)
  have hα₀_pos : 0 < α₀ ^ (nSeq k) := pow_pos (zero_lt_one.trans hn.1) _
  have hα₁_pos : 0 < α₁ ^ (nSeq k) := pow_pos (zero_lt_one.trans hn.2.1) _
  have hp0 : (α₀ ^ (nSeq k)) ^ (t 0) = A ^ (nSeq k) := by
    dsimp [α₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hA_pos.le,
      show 1 / t 0 * (nSeq k : ℝ) * t 0 = (nSeq k : ℝ) by field_simp, Real.rpow_natCast]
  have hp1 : (α₁ ^ (nSeq k)) ^ (t 1) = (B / A) ^ (nSeq k) := by
    dsimp [α₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBA_pos.le, ← Real.rpow_mul hBA_pos.le,
      show 1 / t 1 * (nSeq k : ℝ) * t 1 = (nSeq k : ℝ) by field_simp, Real.rpow_natCast]
  calc
    Ψ (nSeq k) ≤ B ^ (nSeq k) := hΨ k hk
    _ = A ^ (nSeq k) * (B / A) ^ (nSeq k) := by
        rw [← mul_pow, mul_div_cancel₀ _ hA_pos.ne']
    _ = (α₀ ^ (nSeq k)) ^ (t 0) * (α₁ ^ (nSeq k)) ^ (t 1) := by rw [hp0, hp1]
    _ ≤ (lurothDigit (nSeq k) x : ℝ) ^ (t 0) * (lurothDigit (nSeq k + 1) x : ℝ) ^ (t 1) :=
        mul_le_mul (Real.rpow_le_rpow hα₀_pos.le hd0_ge (ht 0).le)
          (Real.rpow_le_rpow hα₁_pos.le hd1_ge (ht 1).le) (by positivity) (by positivity)
    _ = ∏ i : Fin 2, (lurothDigit (nSeq k + i.1) x : ℝ) ^ (t i) := by
        rw [Fin.prod_univ_two]; simp

/-- Level-$n$ allowed prefix set $D_n = \{\mathbf{d} \in \mathbb{N}^n \mid \forall j < n,\,
d_j \in \mathrm{cantorDigitFinset}(j + 1)\}$. -/
noncomputable def cantorPrefixSet (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (n : ℕ) : Set (Fin n → ℕ) :=
  {d | ∀ j : Fin n, d j ∈ cantorDigitFinset α₀ α₁ M nSeq (j.1 + 1)}

theorem cantorPrefixSet_def (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (n : ℕ) :
    cantorPrefixSet α₀ α₁ M nSeq n =
      {d | ∀ j : Fin n, d j ∈ cantorDigitFinset α₀ α₁ M nSeq (j.1 + 1)} := by rfl

@[simp, grind =]
theorem mem_cantorPrefixSet_iff {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ} {n : ℕ} {d : Fin n → ℕ} :
    d ∈ cantorPrefixSet α₀ α₁ M nSeq n ↔
      ∀ j : Fin n, d j ∈ cantorDigitFinset α₀ α₁ M nSeq (j.1 + 1) := by rfl

private noncomputable def cantorPrefixFinset (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (n : ℕ) :
    Finset (Fin n → ℕ) :=
  Fintype.piFinset fun j : Fin n ↦ cantorDigitFinset α₀ α₁ M nSeq (j.1 + 1)

private lemma coe_cantorPrefixFinset (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (n : ℕ) :
    (cantorPrefixFinset α₀ α₁ M nSeq n : Set (Fin n → ℕ)) = cantorPrefixSet α₀ α₁ M nSeq n := by
  ext d; simp [cantorPrefixFinset, mem_cantorPrefixSet_iff]

/-- Every level-$n$ prefix set `cantorPrefixSet` is finite. -/
theorem finite_cantorPrefixSet (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (n : ℕ) :
    (cantorPrefixSet α₀ α₁ M nSeq n).Finite := by
  rw [← coe_cantorPrefixFinset]; exact Finset.finite_toSet _

/-- Every digit of $\mathbf{d} \in D_n$ is at least $2$. -/
theorem two_le_of_mem_cantorPrefixSet {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) {n : ℕ} {d : Fin n → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n) (j : Fin n) : 2 ≤ d j :=
  two_le_of_mem_cantorDigitFinset hn (hd j)

/-- Characterization of $D_n$ as the set of length-$n$ prefixes of sequences in $D$. -/
theorem mem_cantorPrefixSet_iff_exists_sym {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} {d : Fin n → ℕ} :
    d ∈ cantorPrefixSet α₀ α₁ M nSeq n ↔
      ∃ ω ∈ cantorSymSet α₀ α₁ M nSeq, ∀ j : Fin n, (ω j.1).1 = d j := by
  constructor
  · intro hd
    obtain ⟨ω₀, hω₀⟩ := cantorSymSet_nonempty hn hM
    rw [mem_cantorSymSet_iff_zero_idx] at hω₀
    let ω : ℕ → LurothDigit := fun i ↦
      if h : i < n then ⟨d ⟨i, h⟩, two_le_of_mem_cantorPrefixSet hn hd ⟨i, h⟩⟩ else ω₀ i
    refine ⟨ω, ?_, fun j ↦ by simp [ω, j.2]⟩
    rw [mem_cantorSymSet_iff_zero_idx]
    intro i
    by_cases hi : i < n
    · simp [ω, hi, hd ⟨i, hi⟩]
    · simp [ω, hi, hω₀ i]
  · rintro ⟨ω, hω, hpre⟩
    rw [mem_cantorSymSet_iff_zero_idx] at hω
    exact fun j ↦ hpre j ▸ hω j.1

/-- `cantorPrefixSet` is nonempty for every level $n$. -/
theorem cantorPrefixSet_nonempty {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (n : ℕ) :
    (cantorPrefixSet α₀ α₁ M nSeq n).Nonempty := by
  obtain ⟨ω, hω⟩ := cantorSymSet_nonempty hn hM
  exact ⟨fun j ↦ (ω j.1).1, (mem_cantorPrefixSet_iff_exists_sym hn hM).2 ⟨ω, hω, fun _ ↦ rfl⟩⟩

theorem mem_cantorPrefixSet_snoc_iff {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ} {n : ℕ}
    {d : Fin n → ℕ} {a : ℕ} :
    Fin.snoc d a ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1) ↔
      d ∈ cantorPrefixSet α₀ α₁ M nSeq n ∧ a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1) := by
  simp only [mem_cantorPrefixSet_iff, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.snoc_last, Fin.val_last]

theorem init_mem_cantorPrefixSet {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ} {n : ℕ}
    {d : Fin (n + 1) → ℕ} (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1)) :
    Fin.init d ∈ cantorPrefixSet α₀ α₁ M nSeq n :=
  fun j ↦ hd j.castSucc

/-- Fundamental interval $J_n(\mathbf{d}) = \bigcup_{a \in \mathrm{cantorDigitFinset}(n + 1)}
\overline{I_{n+1}(\mathbf{d} a)}$ of order $n$. -/
noncomputable def fundamentalInterval (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) {n : ℕ}
    (d : Fin n → ℕ) : Set ℝ :=
  ⋃ a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1), closure (lurothCylinder (Fin.snoc d a))

theorem fundamentalInterval_def (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) {n : ℕ} (d : Fin n → ℕ) :
    fundamentalInterval α₀ α₁ M nSeq d =
      ⋃ a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1),
        closure (lurothCylinder (Fin.snoc d a)) := by rfl

private lemma biUnion_Icc_div_interval {α L : ℝ} (hL : 0 < L) {a b : ℕ} (ha : 2 ≤ a)
    (hab : a ≤ b) :
    (⋃ k ∈ Finset.Icc a b, Set.Icc (α + L / (k : ℝ)) (α + L / ((k : ℝ) - 1))) =
      Set.Icc (α + L / (b : ℝ)) (α + L / ((a : ℝ) - 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (ha.trans hm)
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have h1 : α + L / (((m + 1 : ℕ) : ℝ)) ≤ α + L / (m : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ m
    have h2 : α + L / (m : ℝ) ≤ α + L / ((a : ℝ) - 1) := by
      have hle : (a : ℝ) - 1 ≤ (m : ℝ) := by
        have : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      exact add_le_add_right (div_le_div_of_nonneg_left hL.le (by linarith) hle) α
    have hins : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.set_biUnion_insert, ih,
      show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      Set.Icc_union_Icc_eq_Icc h1 h2]

private lemma two_le_snoc {n : ℕ} {d : Fin n → ℕ} (hd : ∀ j, 2 ≤ d j) {a : ℕ} (ha : 2 ≤ a) :
    ∀ j : Fin (n + 1), 2 ≤ (Fin.snoc d a : Fin (n + 1) → ℕ) j := fun j ↦ by
  cases j using Fin.lastCases with
  | last => simpa using ha
  | cast i => simpa using hd i

/-- Exact compact-interval formula for `fundamentalInterval`: for every $\mathbf{d}$ with
$d_j \ge 2$, $J_n(\mathbf{d}) = [\langle \mathbf{d} \rangle + |I_n(\mathbf{d})| / C_{n+1},
\langle \mathbf{d} \rangle + |I_n(\mathbf{d})| / (c_{n+1} - 1)]$. -/
theorem fundamentalInterval_eq_Icc {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ j : Fin n, 2 ≤ d j) :
    let cMin := (cantorDigitFinset α₀ α₁ M nSeq (n + 1)).min'
      (cantorDigitFinset_nonempty hn hM (n + 1))
    let cMax := (cantorDigitFinset α₀ α₁ M nSeq (n + 1)).max'
      (cantorDigitFinset_nonempty hn hM (n + 1))
    fundamentalInterval α₀ α₁ M nSeq d =
      Set.Icc (lurothConvergent d + lurothCylinderLength d / (cMax : ℝ))
        (lurothConvergent d + lurothCylinderLength d / ((cMin : ℝ) - 1)) := by
  let S := cantorDigitFinset α₀ α₁ M nSeq (n + 1)
  let hS := cantorDigitFinset_nonempty hn hM (n + 1)
  let cMin := S.min' hS
  let cMax := S.max' hS
  have hcMin_two : 2 ≤ cMin := two_le_of_mem_cantorDigitFinset hn (Finset.min'_mem S hS)
  have hle : cMin ≤ cMax := Finset.min'_le S cMax (Finset.max'_mem S hS)
  have hS_eq : S = Finset.Icc cMin cMax := cantorDigitFinset_eq_Icc_min_max hn hM (n + 1)
  rw [fundamentalInterval_def]
  have hcongr : (⋃ a ∈ S, closure (lurothCylinder (Fin.snoc d a))) =
      ⋃ a ∈ Finset.Icc cMin cMax,
        Set.Icc (lurothConvergent d + lurothCylinderLength d / (a : ℝ))
          (lurothConvergent d + lurothCylinderLength d / ((a : ℝ) - 1)) := by
    rw [← hS_eq]
    refine Set.iUnion₂_congr fun a ha ↦ ?_
    have hsnoc := two_le_snoc hd (two_le_of_mem_cantorDigitFinset hn ha)
    rw [closure_lurothCylinder_eq_Icc (Nat.succ_pos n) hsnoc, lurothConvergent_snoc,
      lurothUpperEndpoint_snoc]
  rw [hcongr, biUnion_Icc_div_interval (lurothCylinderLength_pos hd) hcMin_two hle]

/-- Every `fundamentalInterval` is closed. -/
theorem isClosed_fundamentalInterval (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) {n : ℕ}
    (d : Fin n → ℕ) : IsClosed (fundamentalInterval α₀ α₁ M nSeq d) := by
  rw [fundamentalInterval_def]
  exact (Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦ isClosed_closure

/-- Every `fundamentalInterval` with $d_j \ge 2$ is compact. -/
theorem isCompact_fundamentalInterval {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ j : Fin n, 2 ≤ d j) : IsCompact (fundamentalInterval α₀ α₁ M nSeq d) := by
  rw [fundamentalInterval_eq_Icc hn hM hd]; exact isCompact_Icc

/-- Every `fundamentalInterval` with $d_j \ge 2$ is nonempty. -/
theorem fundamentalInterval_nonempty {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ j : Fin n, 2 ≤ d j) : (fundamentalInterval α₀ α₁ M nSeq d).Nonempty := by
  rw [fundamentalInterval_eq_Icc hn hM hd, Set.nonempty_Icc]
  let S := cantorDigitFinset α₀ α₁ M nSeq (n + 1)
  let hS := cantorDigitFinset_nonempty hn hM (n + 1)
  have hcMin : (2 : ℝ) ≤ ((S.min' hS : ℕ) : ℝ) :=
    by exact_mod_cast two_le_of_mem_cantorDigitFinset hn (Finset.min'_mem S hS)
  have hle : ((S.min' hS : ℕ) : ℝ) ≤ ((S.max' hS : ℕ) : ℝ) :=
    by exact_mod_cast Finset.min'_le S _ (Finset.max'_mem S hS)
  exact add_le_add_right (div_le_div_of_nonneg_left (lurothCylinderLength_pos hd).le
    (by linarith) (by linarith)) _

/-- Inclusion $J_n(\mathbf{d}) \subseteq \overline{I_n(\mathbf{d})}$ for $n \ge 1$ and
$d_j \ge 2$. -/
theorem fundamentalInterval_subset_closure_lurothCylinder {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} (hn1 : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ j : Fin n, 2 ≤ d j) :
    fundamentalInterval α₀ α₁ M nSeq d ⊆ closure (lurothCylinder d) := by
  rw [fundamentalInterval_eq_Icc hn hM hd, closure_lurothCylinder_eq_Icc hn1 hd]
  let S := cantorDigitFinset α₀ α₁ M nSeq (n + 1)
  let hS := cantorDigitFinset_nonempty hn hM (n + 1)
  have hcMin : (2 : ℝ) ≤ ((S.min' hS : ℕ) : ℝ) :=
    by exact_mod_cast two_le_of_mem_cantorDigitFinset hn (Finset.min'_mem S hS)
  have hcMax : (2 : ℝ) ≤ ((S.max' hS : ℕ) : ℝ) :=
    by exact_mod_cast two_le_of_mem_cantorDigitFinset hn (Finset.max'_mem S hS)
  have hL := lurothCylinderLength_pos hd
  have hsub := lurothUpperEndpoint_sub_lurothConvergent hn1 hd
  refine Set.Icc_subset_Icc (by linarith [div_pos hL (by linarith : (0 : ℝ) < (S.max' hS : ℝ))]) ?_
  linarith [div_le_self hL.le (by linarith : (1 : ℝ) ≤ (S.min' hS : ℝ) - 1)]

/-- Nestedness $J_{n+1}(\mathbf{d} a) \subseteq J_n(\mathbf{d})$ whenever $a \in
\mathrm{cantorDigitFinset}(n + 1)$ and $d_j \ge 2$. -/
theorem fundamentalInterval_snoc_subset {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ j : Fin n, 2 ≤ d j) {a : ℕ} (ha : a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1)) :
    fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a) ⊆ fundamentalInterval α₀ α₁ M nSeq d := by
  refine (fundamentalInterval_subset_closure_lurothCylinder hn hM (Nat.succ_pos n)
    (two_le_snoc hd (two_le_of_mem_cantorDigitFinset hn ha))).trans ?_
  rw [fundamentalInterval_def]; exact Set.subset_iUnion₂_of_subset a ha subset_rfl

/-- Exact Euclidean diameter formula for `fundamentalInterval`:
$\mathrm{diam}(J_n(\mathbf{d})) = \bigl(\frac{1}{c_{n+1} - 1} - \frac{1}{C_{n+1}}\bigr)
|I_n(\mathbf{d})|$. -/
theorem diam_fundamentalInterval {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ j : Fin n, 2 ≤ d j) :
    let cMin := (cantorDigitFinset α₀ α₁ M nSeq (n + 1)).min'
      (cantorDigitFinset_nonempty hn hM (n + 1))
    let cMax := (cantorDigitFinset α₀ α₁ M nSeq (n + 1)).max'
      (cantorDigitFinset_nonempty hn hM (n + 1))
    Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) =
      (1 / ((cMin : ℝ) - 1) - 1 / (cMax : ℝ)) * lurothCylinderLength d := by
  let S := cantorDigitFinset α₀ α₁ M nSeq (n + 1)
  let hS := cantorDigitFinset_nonempty hn hM (n + 1)
  have hcMin : (2 : ℝ) ≤ ((S.min' hS : ℕ) : ℝ) :=
    by exact_mod_cast two_le_of_mem_cantorDigitFinset hn (Finset.min'_mem S hS)
  have hle : ((S.min' hS : ℕ) : ℝ) ≤ ((S.max' hS : ℕ) : ℝ) :=
    by exact_mod_cast Finset.min'_le S _ (Finset.max'_mem S hS)
  have hord : lurothConvergent d + lurothCylinderLength d / ((S.max' hS : ℕ) : ℝ) ≤
      lurothConvergent d + lurothCylinderLength d / (((S.min' hS : ℕ) : ℝ) - 1) :=
    add_le_add_right (div_le_div_of_nonneg_left (lurothCylinderLength_pos hd).le
      (by linarith) (by linarith)) _
  rw [fundamentalInterval_eq_Icc hn hM hd, Real.diam_Icc hord]; ring

/-- At any level $n$ whose next digit position $n + 1$ is normal,
$|J_n(\mathbf{d})| = \bigl(1 - \frac{1}{M}\bigr)|I_n(\mathbf{d})|$. -/
theorem diam_fundamentalInterval_normal_eq {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ}
    (h1 : ∀ k ≥ 1, n + 1 ≠ nSeq k) (h2 : ∀ k ≥ 1, n + 1 ≠ nSeq k + 1)
    {d : Fin n → ℕ} (hd : ∀ j : Fin n, 2 ≤ d j) :
    Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) =
      (1 - 1 / (M : ℝ)) * lurothCylinderLength d := by
  rw [diam_fundamentalInterval hn hM hd]
  have hnorm := cantorDigitFinset_normal (α₀ := α₀) (α₁ := α₁) M h1 h2
  have hmin : (cantorDigitFinset α₀ α₁ M nSeq (n + 1)).min'
      (cantorDigitFinset_nonempty hn hM (n + 1)) = 2 := by
    simp_rw [hnorm]; exact min'_Icc (by omega)
  have hmax : (cantorDigitFinset α₀ α₁ M nSeq (n + 1)).max'
      (cantorDigitFinset_nonempty hn hM (n + 1)) = M := by
    simp_rw [hnorm]; exact max'_Icc (by omega)
  rw [hmin, hmax]; norm_num

/-- Length bounds $\frac{1}{2}|I_n(\mathbf{d})| \le |J_n(\mathbf{d})| \le
\bigl(1 - \frac{1}{M}\bigr)|I_n(\mathbf{d})|$ when $n + 1$ is a normal digit position. -/
theorem diam_fundamentalInterval_normal_bounds {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ}
    (h1 : ∀ k ≥ 1, n + 1 ≠ nSeq k) (h2 : ∀ k ≥ 1, n + 1 ≠ nSeq k + 1)
    {d : Fin n → ℕ} (hd : ∀ j : Fin n, 2 ≤ d j) :
    (1 / 2 : ℝ) * lurothCylinderLength d ≤ Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) ∧
      Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) ≤
        (1 - 1 / (M : ℝ)) * lurothCylinderLength d := by
  rw [diam_fundamentalInterval_normal_eq hn hM h1 h2 hd]
  have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hinv : 1 / (M : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hM5
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) (lurothCylinderLength_pos hd).le, le_rfl⟩

private lemma diam_fundamentalInterval_Icc_jump {α₀ α₁ x : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ j, 2 ≤ d j) (hx : 4 ≤ x)
    (hS : cantorDigitFinset α₀ α₁ M nSeq (n + 1) = Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊) :
    1 / (2 * x) * lurothCylinderLength d < Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) ∧
      Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) < 1 / x * lurothCylinderLength d := by
  have hle := ceil_add_three_le_floor_two_mul hx
  have hdiam := diam_fundamentalInterval hn hM hd
  have hmin : (cantorDigitFinset α₀ α₁ M nSeq (n + 1)).min'
      (cantorDigitFinset_nonempty hn hM _) = ⌈x⌉₊ := by simp_rw [hS]; exact min'_Icc (by omega)
  have hmax : (cantorDigitFinset α₀ α₁ M nSeq (n + 1)).max'
      (cantorDigitFinset_nonempty hn hM _) = ⌊2 * x⌋₊ := by simp_rw [hS]; exact max'_Icc (by omega)
  rw [hdiam, hmin, hmax]
  obtain ⟨hlo, hhi⟩ := jumpIcc_length_factor_bounds hx
  exact ⟨mul_lt_mul_of_pos_right hlo (lurothCylinderLength_pos hd),
    mul_lt_mul_of_pos_right hhi (lurothCylinderLength_pos hd)⟩

/-- Strict length bounds $\frac{1}{2 \alpha_0^{n_k}}|I_{n_k - 1}(\mathbf{d})| <
|J_{n_k - 1}(\mathbf{d})| < \frac{1}{\alpha_0^{n_k}}|I_{n_k - 1}(\mathbf{d})|$ at $n = n_k - 1$. -/
theorem diam_fundamentalInterval_pred_jump_bounds {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {k : ℕ} (hk : 1 ≤ k)
    {d : Fin (nSeq k - 1) → ℕ} (hd : ∀ j, 2 ≤ d j) :
    1 / (2 * α₀ ^ (nSeq k)) * lurothCylinderLength d <
        Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) ∧
      Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) <
        1 / (α₀ ^ (nSeq k)) * lurothCylinderLength d :=
  diam_fundamentalInterval_Icc_jump hn hM hd (four_le_pow_admissibleJumpSeq hn hk).1 (by
    have := three_mul_le_admissibleJumpSeq hn hk
    rw [show nSeq k - 1 + 1 = nSeq k by omega, cantorDigitFinset_jump_first M hn hk])

/-- Strict length bounds $\frac{1}{2 \alpha_1^{n_k}}|I_{n_k}(\mathbf{d})| <
|J_{n_k}(\mathbf{d})| < \frac{1}{\alpha_1^{n_k}}|I_{n_k}(\mathbf{d})|$ at $n = n_k$. -/
theorem diam_fundamentalInterval_jump_bounds {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {k : ℕ} (hk : 1 ≤ k)
    {d : Fin (nSeq k) → ℕ} (hd : ∀ j, 2 ≤ d j) :
    1 / (2 * α₁ ^ (nSeq k)) * lurothCylinderLength d <
        Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) ∧
      Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) <
        1 / (α₁ ^ (nSeq k)) * lurothCylinderLength d :=
  diam_fundamentalInterval_Icc_jump hn hM hd (four_le_pow_admissibleJumpSeq hn hk).2
    (cantorDigitFinset_jump_second M hn hk)

/-- First jump-level diameter comparison: for $k \ge 1$, $n + 1 = n_k$, and $\mathbf{d} \in
D_{n_k}$, $\frac{1}{8 \alpha_0^{n_k} \alpha_1^{n_k}} |J_{n_k - 1}(\mathrm{init}\,\mathbf{d})| <
|J_{n_k}(\mathbf{d})|$. -/
theorem diam_fundamentalInterval_jump_first_gt {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {k n : ℕ} (hk : 1 ≤ k)
    (hnk : n + 1 = nSeq k) {d : Fin (n + 1) → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1)) :
    1 / (8 * α₀ ^ (nSeq k) * α₁ ^ (nSeq k)) *
        Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init d)) <
      Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) := by
  let d₀ : Fin n → ℕ := Fin.init d
  let a : ℕ := d (Fin.last n)
  have hd_two : ∀ j, 2 ≤ d j := two_le_of_mem_cantorPrefixSet hn hd
  have hd₀_two : ∀ j, 2 ≤ d₀ j := fun j ↦ hd_two j.castSucc
  have h4_0 := (four_le_pow_admissibleJumpSeq hn hk).1
  have ha_mem : a ∈ Finset.Icc ⌈α₀ ^ (nSeq k)⌉₊ ⌊2 * α₀ ^ (nSeq k)⌋₊ := by
    have h := hd (Fin.last n)
    rwa [Fin.val_last, hnk, cantorDigitFinset_jump_first M hn hk] at h
  have ha_prod := jumpIcc_digit_prod_bounds h4_0 ha_mem
  have hL_gt : lurothCylinderLength d₀ / (4 * (α₀ ^ (nSeq k)) ^ 2) < lurothCylinderLength d := by
    rw [← Fin.snoc_init_self d, lurothCylinderLength_snoc, mul_one_div]
    exact div_lt_div_of_pos_left (lurothCylinderLength_pos hd₀_two)
      (lt_of_lt_of_le (by positivity) ha_prod.1) ha_prod.2
  have hJ_gt : 1 / (2 * α₁ ^ (nSeq k)) * lurothCylinderLength d <
      Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) := by
    have hgen : ∀ {m : ℕ} (_hm : m = nSeq k) (e : Fin m → ℕ), (∀ j, 2 ≤ e j) →
        1 / (2 * α₁ ^ (nSeq k)) * lurothCylinderLength e <
          Metric.diam (fundamentalInterval α₀ α₁ M nSeq e) := by
      rintro _ rfl e he; exact (diam_fundamentalInterval_jump_bounds hn hM hk he).1
    exact hgen hnk d hd_two
  have hJ₀_lt : Metric.diam (fundamentalInterval α₀ α₁ M nSeq d₀) <
      1 / (α₀ ^ (nSeq k)) * lurothCylinderLength d₀ := by
    have hn_eq : n = nSeq k - 1 := by omega
    subst hn_eq; exact (diam_fundamentalInterval_pred_jump_bounds hn hM hk hd₀_two).2
  have h4_1 := (four_le_pow_admissibleJumpSeq hn hk).2
  calc
    1 / (8 * α₀ ^ (nSeq k) * α₁ ^ (nSeq k)) *
        Metric.diam (fundamentalInterval α₀ α₁ M nSeq d₀)
      < 1 / (8 * α₀ ^ (nSeq k) * α₁ ^ (nSeq k)) *
          (1 / (α₀ ^ (nSeq k)) * lurothCylinderLength d₀) :=
        mul_lt_mul_of_pos_left hJ₀_lt (by positivity)
    _ = 1 / (2 * α₁ ^ (nSeq k)) * (lurothCylinderLength d₀ / (4 * (α₀ ^ (nSeq k)) ^ 2)) := by
        have : α₀ ^ (nSeq k) ≠ 0 := by positivity
        have : α₁ ^ (nSeq k) ≠ 0 := by positivity
        field_simp; ring
    _ < 1 / (2 * α₁ ^ (nSeq k)) * lurothCylinderLength d :=
        mul_lt_mul_of_pos_left hL_gt (by positivity)
    _ < Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) := hJ_gt

/-- Second jump-level diameter comparison: for $k \ge 1$, $n + 1 = n_k$, and $\mathbf{d} \in
D_{n_k + 1}$, $\frac{1}{2^6 \alpha_0^{n_k} \alpha_1^{2 n_k}}
|J_{n_k - 1}(\mathrm{init}(\mathrm{init}\,\mathbf{d}))| < |J_{n_k + 1}(\mathbf{d})|$. -/
theorem diam_fundamentalInterval_jump_second_gt {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {k n : ℕ} (hk : 1 ≤ k)
    (hnk : n + 1 = nSeq k) {d : Fin (n + 2) → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 2)) :
    1 / (2 ^ 6 * α₀ ^ (nSeq k) * α₁ ^ (2 * nSeq k)) *
        Metric.diam (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d))) <
      Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) := by
  let d₁ : Fin (n + 1) → ℕ := Fin.init d
  let d₀ : Fin n → ℕ := Fin.init d₁
  have hd_two : ∀ j, 2 ≤ d j := two_le_of_mem_cantorPrefixSet hn hd
  have hd₀_two : ∀ j, 2 ≤ d₀ j := fun j ↦ hd_two j.castSucc.castSucc
  have h4_0 := (four_le_pow_admissibleJumpSeq hn hk).1
  have h4_1 := (four_le_pow_admissibleJumpSeq hn hk).2
  have ha₀_prod := jumpIcc_digit_prod_bounds h4_0 (by
    have h : d (Fin.castSucc (Fin.last n)) ∈ cantorDigitFinset α₀ α₁ M nSeq (nSeq k) := by
      simpa [hnk] using hd (Fin.castSucc (Fin.last n))
    rwa [cantorDigitFinset_jump_first M hn hk] at h)
  have ha₁_prod := jumpIcc_digit_prod_bounds h4_1 (by
    have h : d (Fin.last (n + 1)) ∈ cantorDigitFinset α₀ α₁ M nSeq (nSeq k + 1) := by
      simpa [show n + 1 + 1 = nSeq k + 1 by omega] using hd (Fin.last (n + 1))
    rwa [cantorDigitFinset_jump_second M hn hk] at h)
  have hL_gt : lurothCylinderLength d₀ / (16 * (α₀ ^ (nSeq k)) ^ 2 * (α₁ ^ (nSeq k)) ^ 2) <
      lurothCylinderLength d := by
    conv_rhs => rw [← Fin.snoc_init_self d, lurothCylinderLength_snoc]
    change _ < lurothCylinderLength d₁ * _
    rw [← Fin.snoc_init_self d₁, lurothCylinderLength_snoc]
    have hp0 : (0 : ℝ) < (d₁ (Fin.last n) : ℝ) * ((d₁ (Fin.last n) : ℝ) - 1) :=
      lt_of_lt_of_le (by positivity) ha₀_prod.1
    have hp1 : (0 : ℝ) < (d (Fin.last (n + 1)) : ℝ) * ((d (Fin.last (n + 1)) : ℝ) - 1) :=
      lt_of_lt_of_le (by positivity) ha₁_prod.1
    have hprod_lt := (mul_lt_mul'' ha₀_prod.2 ha₁_prod.2 hp0.le hp1.le).trans_eq
      (by ring : (4 * (α₀ ^ (nSeq k)) ^ 2) * (4 * (α₁ ^ (nSeq k)) ^ 2) =
        16 * (α₀ ^ (nSeq k)) ^ 2 * (α₁ ^ (nSeq k)) ^ 2)
    refine (div_lt_div_of_pos_left (lurothCylinderLength_pos hd₀_two) (mul_pos hp0 hp1)
      hprod_lt).trans_eq ?_
    change lurothCylinderLength d₀ / _ = _
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, one_div, one_div]
  have hnorm1 : ∀ j ≥ 1, n + 2 + 1 ≠ nSeq j := fun j hj heq ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · have := admissibleJumpSeq_add_three_le_of_lt hn hj hlt; omega
    · omega
    · have := admissibleJumpSeq_add_three_le_of_lt hn hk hgt; omega
  have hnorm2 : ∀ j ≥ 1, n + 2 + 1 ≠ nSeq j + 1 := fun j hj heq ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · have := admissibleJumpSeq_add_three_le_of_lt hn hj hlt; omega
    · omega
    · have := admissibleJumpSeq_add_three_le_of_lt hn hk hgt; omega
  have hJ_ge := (diam_fundamentalInterval_normal_bounds hn hM hnorm1 hnorm2 hd_two).1
  have hJ₀_lt : Metric.diam (fundamentalInterval α₀ α₁ M nSeq d₀) <
      1 / (α₀ ^ (nSeq k)) * lurothCylinderLength d₀ := by
    have hn_eq : n = nSeq k - 1 := by omega
    subst hn_eq; exact (diam_fundamentalInterval_pred_jump_bounds hn hM hk hd₀_two).2
  have hα₀_pos : 0 < α₀ := zero_lt_one.trans hn.1
  have hα₁_pos : 0 < α₁ := zero_lt_one.trans hn.2.1
  calc
    1 / (2 ^ 6 * α₀ ^ (nSeq k) * α₁ ^ (2 * nSeq k)) *
        Metric.diam (fundamentalInterval α₀ α₁ M nSeq d₀)
      < 1 / (2 ^ 6 * α₀ ^ (nSeq k) * α₁ ^ (2 * nSeq k)) *
          (1 / (α₀ ^ (nSeq k)) * lurothCylinderLength d₀) :=
        mul_lt_mul_of_pos_left hJ₀_lt (by positivity)
    _ ≤ (1 / 2 : ℝ) *
          (lurothCylinderLength d₀ / (16 * (α₀ ^ (nSeq k)) ^ 2 * (α₁ ^ (nSeq k)) ^ 2)) := by
        have : 0 < lurothCylinderLength d₀ := lurothCylinderLength_pos hd₀_two
        rw [two_mul, pow_add]
        have heq : 1 / (2 ^ 6 * α₀ ^ (nSeq k) * (α₁ ^ (nSeq k) * α₁ ^ (nSeq k))) *
            (1 / α₀ ^ (nSeq k) * lurothCylinderLength d₀) =
            (1 / 4 : ℝ) *
              (lurothCylinderLength d₀ / (16 * (α₀ ^ (nSeq k)) ^ 2 * (α₁ ^ (nSeq k)) ^ 2)) := by
          field_simp; ring
        rw [heq]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ < (1 / 2 : ℝ) * lurothCylinderLength d := mul_lt_mul_of_pos_left hL_gt (by norm_num)
    _ ≤ Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) := hJ_ge

/-! ### 4. Gap Estimates -/

/-- Level-$n$ fundamental gap $G_n(\mathbf{d}) = \inf_{\mathbf{e} \in D_n \setminus \{\mathbf{d}\}}
\mathrm{dist}(J_n(\mathbf{d}), J_n(\mathbf{e}))$. -/
noncomputable def fundamentalGap (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) {n : ℕ}
    (d : Fin n → ℕ) : ℝ :=
  sInf ((fun e ↦ sInf (Set.image2 dist (fundamentalInterval α₀ α₁ M nSeq d)
      (fundamentalInterval α₀ α₁ M nSeq e))) ''
    {e ∈ cantorPrefixSet α₀ α₁ M nSeq n | e ≠ d})

theorem fundamentalGap_def (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) {n : ℕ} (d : Fin n → ℕ) :
    fundamentalGap α₀ α₁ M nSeq d =
      sInf ((fun e ↦ sInf (Set.image2 dist (fundamentalInterval α₀ α₁ M nSeq d)
          (fundamentalInterval α₀ α₁ M nSeq e))) ''
        {e ∈ cantorPrefixSet α₀ α₁ M nSeq n | e ≠ d}) := by rfl

private lemma exists_mem_ne_of_one_lt_card {s : Finset ℕ} (hs : 1 < s.card) (a : ℕ) :
    ∃ b ∈ s, b ≠ a := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hs
  by_cases hxa : x = a
  · exact ⟨y, hy, fun hya ↦ hxy (hxa.trans hya.symm)⟩
  · exact ⟨x, hx, hxa⟩

private lemma exists_other_cantorPrefix {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} (hn1 : 1 ≤ n)
    (d : Fin n → ℕ) (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n) :
    {e ∈ cantorPrefixSet α₀ α₁ M nSeq n | e ≠ d}.Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hcard := four_le_card_cantorDigitFinset hn hM (m + 1)
  obtain ⟨a', ha'_mem, ha'_ne⟩ :=
    exists_mem_ne_of_one_lt_card (lt_of_lt_of_le (by omega) hcard) (d (Fin.last m))
  exact ⟨Fin.snoc (Fin.init d) a',
    ⟨(mem_cantorPrefixSet_snoc_iff).2 ⟨init_mem_cantorPrefixSet hd, ha'_mem⟩,
      fun heq ↦ ha'_ne (by simpa using congr_fun heq (Fin.last m))⟩⟩

private lemma jump_or_normal_bounds {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (m : ℕ) :
    let S := cantorDigitFinset α₀ α₁ M nSeq m
    let hS := cantorDigitFinset_nonempty hn hM m
    4 ≤ S.min' hS ∨ (S.min' hS = 2 ∧ S.max' hS = M) := by
  let S := cantorDigitFinset α₀ α₁ M nSeq m
  let hS := cantorDigitFinset_nonempty hn hM m
  change 4 ≤ S.min' hS ∨ (S.min' hS = 2 ∧ S.max' hS = M)
  have hdef : S = cantorDigitFinset α₀ α₁ M nSeq m := rfl
  by_cases h1 : ∃ k ≥ 1, m = nSeq k
  · obtain ⟨k, hk, rfl⟩ := h1
    have h4 := (four_le_pow_admissibleJumpSeq hn hk).1
    have hle := ceil_add_three_le_floor_two_mul h4
    have heq := hdef.trans (cantorDigitFinset_jump_first M hn hk)
    exact Or.inl (by simp_rw [heq]; rw [min'_Icc (by omega)]; exact four_le_ceil_of_four_le h4)
  · by_cases h2 : ∃ k ≥ 1, m = nSeq k + 1
    · obtain ⟨k, hk, rfl⟩ := h2
      have h4 := (four_le_pow_admissibleJumpSeq hn hk).2
      have hle := ceil_add_three_le_floor_two_mul h4
      have heq := hdef.trans (cantorDigitFinset_jump_second M hn hk)
      exact Or.inl (by
        simp_rw [heq]; rw [min'_Icc (by omega)]; exact four_le_ceil_of_four_le h4)
    · have heq : S = Finset.Icc 2 M := by
        rw [hdef, cantorDigitFinset_def, ite_eq_right h1, ite_eq_right h2]
      exact Or.inr ⟨by simp_rw [heq]; exact min'_Icc (by omega),
        by simp_rw [heq]; exact max'_Icc (by omega)⟩

private lemma abs_sub_ge_of_mem_fundamentalInterval {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {d e : Fin n → ℕ},
      d ∈ cantorPrefixSet α₀ α₁ M nSeq n →
      e ∈ cantorPrefixSet α₀ α₁ M nSeq n → e ≠ d →
      ∀ {x y : ℝ}, x ∈ fundamentalInterval α₀ α₁ M nSeq d →
      y ∈ fundamentalInterval α₀ α₁ M nSeq e →
      (1 / (M : ℝ)) * lurothCylinderLength d ≤ |x - y|
  | 0, hn1, _, _, _, _, _, _, _, _, _ => by omega
  | m + 1, _, d, e, hd, he, hne, x, y, hx, hy => by
    have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    let d₀ : Fin m → ℕ := Fin.init d
    let e₀ : Fin m → ℕ := Fin.init e
    let a : ℕ := d (Fin.last m)
    let b : ℕ := e (Fin.last m)
    have hsnoc_d : d = Fin.snoc d₀ a := (Fin.snoc_init_self d).symm
    have hsnoc_e : e = Fin.snoc e₀ b := (Fin.snoc_init_self e).symm
    have hd_two : ∀ j, 2 ≤ d j := two_le_of_mem_cantorPrefixSet hn hd
    have he_two : ∀ j, 2 ≤ e j := two_le_of_mem_cantorPrefixSet hn he
    have hd₀_two : ∀ j, 2 ≤ d₀ j := fun j ↦ hd_two j.castSucc
    by_cases hinit : e₀ ≠ d₀
    · have hm1 : 1 ≤ m := by
        rcases m with _ | m'
        · exact (hinit (Subsingleton.elim _ _)).elim
        · omega
      have hih := abs_sub_ge_of_mem_fundamentalInterval hn hM hm1
        (init_mem_cantorPrefixSet hd) (init_mem_cantorPrefixSet he) hinit
        (fundamentalInterval_snoc_subset hn hM hd₀_two (hd (Fin.last m)) (hsnoc_d ▸ hx))
        (fundamentalInterval_snoc_subset hn hM (fun j ↦ he_two j.castSucc) (he (Fin.last m))
          (hsnoc_e ▸ hy))
      have ha_two : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hd_two (Fin.last m)
      have hL_le : lurothCylinderLength d ≤ lurothCylinderLength d₀ := by
        rw [hsnoc_d, lurothCylinderLength_snoc]
        exact mul_le_of_le_one_right (lurothCylinderLength_pos hd₀_two).le
          (div_le_one_of_le₀ (by nlinarith) (by nlinarith))
      exact (mul_le_mul_of_nonneg_left hL_le (by positivity)).trans hih
    · push Not at hinit
      have hab_ne : b ≠ a := fun hab ↦ hne (by rw [hsnoc_e, hsnoc_d, hinit, hab])
      let S := cantorDigitFinset α₀ α₁ M nSeq (m + 2)
      let hS := cantorDigitFinset_nonempty hn hM (m + 2)
      let cMin : ℝ := (S.min' hS : ℝ)
      let cMax : ℝ := (S.max' hS : ℝ)
      have hcMin_two : (2 : ℝ) ≤ cMin := by
        dsimp only [cMin]; exact_mod_cast two_le_of_mem_cantorDigitFinset hn (Finset.min'_mem S hS)
      have hcMax_two : (2 : ℝ) ≤ cMax := by
        dsimp only [cMax]; exact_mod_cast two_le_of_mem_cantorDigitFinset hn (Finset.max'_mem S hS)
      have hx_Icc : x ∈ Set.Icc (lurothConvergent d + lurothCylinderLength d / cMax)
          (lurothConvergent d + lurothCylinderLength d / (cMin - 1)) := by
        rw [fundamentalInterval_eq_Icc hn hM hd_two] at hx; exact hx
      have hy_Icc : y ∈ Set.Icc (lurothConvergent e + lurothCylinderLength e / cMax)
          (lurothConvergent e + lurothCylinderLength e / (cMin - 1)) := by
        rw [fundamentalInterval_eq_Icc hn hM he_two] at hy; exact hy
      let α : ℝ := lurothConvergent d₀
      let L₀ : ℝ := lurothCylinderLength d₀
      have hL₀_pos : 0 < L₀ := lurothCylinderLength_pos hd₀_two
      have ha_two : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hd_two (Fin.last m)
      have hb_two : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast he_two (Fin.last m)
      have hconv_d : lurothConvergent d = α + L₀ / (a : ℝ) := by rw [hsnoc_d, lurothConvergent_snoc]
      have hconv_e : lurothConvergent e = α + L₀ / (b : ℝ) := by
        rw [hsnoc_e, hinit, lurothConvergent_snoc]
      have hlen_d : lurothCylinderLength d = L₀ / ((a : ℝ) * ((a : ℝ) - 1)) := by
        rw [hsnoc_d, lurothCylinderLength_snoc]; ring
      have hlen_e : lurothCylinderLength e = L₀ / ((b : ℝ) * ((b : ℝ) - 1)) := by
        rw [hsnoc_e, hinit, lurothCylinderLength_snoc]; ring
      have hLd_pos : 0 < lurothCylinderLength d := lurothCylinderLength_pos hd_two
      have hLe_pos : 0 < lurothCylinderLength e := lurothCylinderLength_pos he_two
      have hup_d : lurothConvergent d + lurothCylinderLength d = α + L₀ / ((a : ℝ) - 1) := by
        rw [hconv_d, hlen_d]; have : (a : ℝ) - 1 ≠ 0 := by linarith
        have : (a : ℝ) ≠ 0 := by linarith
        field_simp; ring
      have hup_e : lurothConvergent e + lurothCylinderLength e = α + L₀ / ((b : ℝ) - 1) := by
        rw [hconv_e, hlen_e]; have : (b : ℝ) - 1 ≠ 0 := by linarith
        have : (b : ℝ) ≠ 0 := by linarith
        field_simp; ring
      have h1_nonneg : 0 ≤ 1 - 1 / (cMin - 1) := by
        linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ cMin - 1) (by linarith)]
      have hM_inv5 : 1 / (M : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hM5
      have ha3 : (a : ℝ) * ((a : ℝ) + 1) ≤ 3 * ((a : ℝ) * ((a : ℝ) - 1)) := by
        nlinarith only [ha_two]
      rcases lt_or_gt_of_ne hab_ne with hba | hab
      · have hb_le_a1 : (b : ℝ) ≤ (a : ℝ) - 1 := by
          have : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
          push_cast at this; linarith
        have hmid : lurothConvergent d + lurothCylinderLength d ≤ lurothConvergent e := by
          rw [hup_d, hconv_e]
          exact add_le_add_right (div_le_div_of_nonneg_left hL₀_pos.le (by linarith) hb_le_a1) α
        have hgap_yx : lurothCylinderLength e / cMax +
            (1 - 1 / (cMin - 1)) * lurothCylinderLength d ≤ y - x := by
          have : (1 - 1 / (cMin - 1)) * lurothCylinderLength d =
              lurothCylinderLength d - lurothCylinderLength d / (cMin - 1) := by ring
          linarith [hx_Icc.2, hy_Icc.1, hmid]
        have : 0 ≤ lurothCylinderLength e / cMax := by positivity
        have : 0 ≤ (1 - 1 / (cMin - 1)) * lurothCylinderLength d := mul_nonneg h1_nonneg hLd_pos.le
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rcases jump_or_normal_bounds hn hM (m + 2) with hjump | ⟨_, hcMax_M⟩
        · have hcMin4 : (4 : ℝ) ≤ cMin := by dsimp only [cMin]; exact_mod_cast hjump
          have h23 : 1 / (M : ℝ) ≤ 1 - 1 / (cMin - 1) := by
            linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3)
              (by linarith : (3 : ℝ) ≤ cMin - 1)]
          linarith [mul_le_mul_of_nonneg_right h23 hLd_pos.le]
        · have hcMax_eq : cMax = (M : ℝ) := by dsimp only [cMax]; exact_mod_cast hcMax_M
          have hLd_le_Le : lurothCylinderLength d ≤ lurothCylinderLength e := by
            rw [hlen_d, hlen_e]
            exact div_le_div_of_nonneg_left hL₀_pos.le
              (by nlinarith only [hb_two]) (by nlinarith only [hb_two, hb_le_a1])
          rw [hcMax_eq] at hgap_yx
          linarith [div_le_div_of_nonneg_right hLd_le_Le (by positivity : (0 : ℝ) ≤ (M : ℝ)),
            show lurothCylinderLength d / (M : ℝ) = (1 / (M : ℝ)) * lurothCylinderLength d by ring]
      · have ha_le_b1 : (a : ℝ) ≤ (b : ℝ) - 1 := by
          have : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
          push_cast at this; linarith
        have hmid : lurothConvergent e + lurothCylinderLength e ≤ lurothConvergent d := by
          rw [hup_e, hconv_d]
          exact add_le_add_right (div_le_div_of_nonneg_left hL₀_pos.le (by linarith) ha_le_b1) α
        have hgap_xy : lurothCylinderLength d / cMax +
            (lurothConvergent d - (lurothConvergent e + lurothCylinderLength e)) +
            (1 - 1 / (cMin - 1)) * lurothCylinderLength e ≤ x - y := by
          have : (1 - 1 / (cMin - 1)) * lurothCylinderLength e =
              lurothCylinderLength e - lurothCylinderLength e / (cMin - 1) := by ring
          linarith [hx_Icc.1, hy_Icc.2]
        have : 0 ≤ lurothCylinderLength d / cMax := by positivity
        have : 0 ≤ (1 - 1 / (cMin - 1)) * lurothCylinderLength e := mul_nonneg h1_nonneg hLe_pos.le
        rw [abs_of_nonneg (by linarith)]
        rcases jump_or_normal_bounds hn hM (m + 2) with hjump | ⟨_, hcMax_M⟩
        · have hcMin4 : (4 : ℝ) ≤ cMin := by dsimp only [cMin]; exact_mod_cast hjump
          rcases eq_or_lt_of_le (show a + 1 ≤ b from hab) with hb_eq | hab2
          · have hb_real : (b : ℝ) = (a : ℝ) + 1 := by exact_mod_cast hb_eq.symm
            have h23 : (2 / 3 : ℝ) ≤ 1 - 1 / (cMin - 1) := by
              linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3)
                (by linarith : (3 : ℝ) ≤ cMin - 1)]
            have hratio : (1 / 3 : ℝ) * lurothCylinderLength d ≤ lurothCylinderLength e := by
              rw [hlen_d, hlen_e, hb_real, one_div_mul_eq_div, div_div,
                show (a : ℝ) + 1 - 1 = (a : ℝ) by ring,
                div_le_div_iff₀ (by nlinarith only [ha_two]) (by nlinarith only [ha_two])]
              exact mul_le_mul_of_nonneg_left (by nlinarith only [ha3]) hL₀_pos.le
            have hprod : (2 / 9 : ℝ) * lurothCylinderLength d ≤
                (1 - 1 / (cMin - 1)) * lurothCylinderLength e :=
              (by ring : (2 / 9 : ℝ) * lurothCylinderLength d =
                (2 / 3) * ((1 / 3) * lurothCylinderLength d)).le.trans
                (mul_le_mul h23 hratio (by positivity) h1_nonneg)
            linarith [mul_le_mul_of_nonneg_right (hM_inv5.trans (by norm_num : (1 / 5 : ℝ) ≤ 2 / 9))
              hLd_pos.le]
          · have hb1_ge : (a : ℝ) + 1 ≤ (b : ℝ) - 1 := by
              have : ((a + 2 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab2
              push_cast at this; linarith
            have hcyl_gap : (1 / 3 : ℝ) * lurothCylinderLength d ≤
                lurothConvergent d - (lurothConvergent e + lurothCylinderLength e) := by
              rw [hconv_d, hup_e, hlen_d]
              have hsub_ge := sub_le_sub_left
                (div_le_div_of_nonneg_left hL₀_pos.le (by linarith) hb1_ge) (L₀ / (a : ℝ))
              refine le_trans (b := L₀ / (a : ℝ) - L₀ / ((a : ℝ) + 1)) ?_ (by linarith)
              rw [div_sub_div _ _ (by linarith : (a : ℝ) ≠ 0) (by linarith : (a : ℝ) + 1 ≠ 0),
                show L₀ * ((a : ℝ) + 1) - (a : ℝ) * L₀ = L₀ by ring,
                one_div_mul_eq_div, div_div,
                div_le_div_iff₀ (by nlinarith only [ha_two]) (by nlinarith only [ha_two])]
              exact mul_le_mul_of_nonneg_left (by nlinarith only [ha3]) hL₀_pos.le
            linarith [mul_le_mul_of_nonneg_right (hM_inv5.trans (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3))
              hLd_pos.le]
        · have hcMax_eq : cMax = (M : ℝ) := by dsimp only [cMax]; exact_mod_cast hcMax_M
          rw [hcMax_eq] at hgap_xy
          linarith [show lurothCylinderLength d / (M : ℝ) =
            (1 / (M : ℝ)) * lurothCylinderLength d by ring]

/-- Lower bound on the fundamental gap: for every $n \ge 1$ and $\mathbf{d} \in D_n$,
$\frac{1}{M}|I_n(\mathbf{d})| \le G_n(\mathbf{d})$. -/
theorem fundamentalGap_ge {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} (hn1 : 1 ≤ n)
    {d : Fin n → ℕ} (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n) :
    (1 / (M : ℝ)) * lurothCylinderLength d ≤ fundamentalGap α₀ α₁ M nSeq d := by
  rw [fundamentalGap_def]
  obtain ⟨e₀, he₀⟩ := exists_other_cantorPrefix hn hM hn1 d hd
  refine le_csInf ⟨_, e₀, he₀, rfl⟩ ?_
  rintro _ ⟨e, ⟨he, hne⟩, rfl⟩
  obtain ⟨x₀, hx₀⟩ := fundamentalInterval_nonempty hn hM (two_le_of_mem_cantorPrefixSet hn hd)
  obtain ⟨y₀, hy₀⟩ := fundamentalInterval_nonempty hn hM (two_le_of_mem_cantorPrefixSet hn he)
  refine le_csInf ⟨dist x₀ y₀, x₀, hx₀, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [Real.dist_eq]
  exact abs_sub_ge_of_mem_fundamentalInterval hn hM hn1 hd he hne hx hy

/-- Pointwise separation by `fundamentalGap`: for $x \in J_n(\mathbf{d})$, $\mathbf{e} \in D_n$
with $\mathbf{e} \ne \mathbf{d}$, and $y \in J_n(\mathbf{e})$, one has
$G_n(\mathbf{d}) \le |x - y|$. -/
theorem fundamentalGap_le_abs_sub {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ} {n : ℕ}
    {d e : Fin n → ℕ} (hne : e ≠ d) (he : e ∈ cantorPrefixSet α₀ α₁ M nSeq n)
    {x y : ℝ} (hx : x ∈ fundamentalInterval α₀ α₁ M nSeq d)
    (hy : y ∈ fundamentalInterval α₀ α₁ M nSeq e) :
    fundamentalGap α₀ α₁ M nSeq d ≤ |x - y| := by
  rw [fundamentalGap_def]
  have hbdd_in : BddBelow (Set.image2 dist (fundamentalInterval α₀ α₁ M nSeq d)
      (fundamentalInterval α₀ α₁ M nSeq e)) :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact dist_nonneg⟩
  have hbdd_out : BddBelow ((fun e' ↦ sInf (Set.image2 dist (fundamentalInterval α₀ α₁ M nSeq d)
      (fundamentalInterval α₀ α₁ M nSeq e'))) ''
        {e' ∈ cantorPrefixSet α₀ α₁ M nSeq n | e' ≠ d}) := by
    refine ⟨0, ?_⟩; rintro _ ⟨e', _, rfl⟩
    by_cases hne_s : (Set.image2 dist (fundamentalInterval α₀ α₁ M nSeq d)
        (fundamentalInterval α₀ α₁ M nSeq e')).Nonempty
    · exact le_csInf hne_s (by rintro _ ⟨_, _, _, _, rfl⟩; exact dist_nonneg)
    · dsimp only; rw [Set.not_nonempty_iff_eq_empty.1 hne_s, Real.sInf_empty]
  exact (csInf_le hbdd_out ⟨e, ⟨he, hne⟩, rfl⟩).trans
    ((csInf_le hbdd_in ⟨x, hx, y, hy, rfl⟩).trans_eq (Real.dist_eq x y))

/-- Distinct words in $D_n$ ($n \ge 1$) have disjoint fundamental intervals. -/
theorem disjoint_fundamentalInterval {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} (hn1 : 1 ≤ n)
    {d e : Fin n → ℕ} (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n)
    (he : e ∈ cantorPrefixSet α₀ α₁ M nSeq n) (hne : d ≠ e) :
    Disjoint (fundamentalInterval α₀ α₁ M nSeq d) (fundamentalInterval α₀ α₁ M nSeq e) := by
  refine Set.disjoint_left.2 fun x hxd hxe ↦ ?_
  have hL := lurothCylinderLength_pos (two_le_of_mem_cantorPrefixSet hn hd)
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hge := abs_sub_ge_of_mem_fundamentalInterval hn hM hn1 hd he hne.symm hxd hxe
  rw [sub_self, abs_zero] at hge
  linarith [show 0 < (1 / (M : ℝ)) * lurothCylinderLength d by positivity]

/-- Geometric upper bound $|I_n(\mathbf{c})| \le (1 / 2)^n$ for every word with $c_j \ge 2$. -/
theorem lurothCylinderLength_le_half_pow {n : ℕ} {c : Fin n → ℕ} (hc : ∀ j, 2 ≤ c j) :
    lurothCylinderLength c ≤ (1 / 2 : ℝ) ^ n := by
  rw [lurothCylinderLength_def]
  refine (Finset.prod_le_prod₀ (g := fun _ : Fin n ↦ (1 / 2 : ℝ)) (fun j _ ↦ ?_)
    (fun j _ ↦ ?_)).trans_eq (by simp)
  · have hj : (2 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc j
    have : 0 < (c j : ℝ) * ((c j : ℝ) - 1) := by nlinarith
    positivity
  · have hj : (2 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc j
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

/-- Geometric upper bound $G_n(\mathbf{d}) \le (1 / 2)^{n - 1}$ for $n \ge 1$ and
$\mathbf{d} \in D_n$. -/
theorem fundamentalGap_le_half_pow {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} (hn1 : 1 ≤ n)
    {d : Fin n → ℕ} (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n) :
    fundamentalGap α₀ α₁ M nSeq d ≤ (1 / 2 : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [Nat.add_sub_cancel]
  have hcard := four_le_card_cantorDigitFinset hn hM (m + 1)
  obtain ⟨a', ha'_mem, ha'_ne⟩ :=
    exists_mem_ne_of_one_lt_card (lt_of_lt_of_le (by omega) hcard) (d (Fin.last m))
  let e' : Fin (m + 1) → ℕ := Fin.snoc (Fin.init d) a'
  have he'_mem : e' ∈ cantorPrefixSet α₀ α₁ M nSeq (m + 1) :=
    (mem_cantorPrefixSet_snoc_iff).2 ⟨init_mem_cantorPrefixSet hd, ha'_mem⟩
  have hne' : e' ≠ d := fun heq ↦ ha'_ne (by simpa [e'] using congr_fun heq (Fin.last m))
  obtain ⟨x, hx⟩ := fundamentalInterval_nonempty hn hM (two_le_of_mem_cantorPrefixSet hn hd)
  obtain ⟨y, hy⟩ := fundamentalInterval_nonempty hn hM (two_le_of_mem_cantorPrefixSet hn he'_mem)
  have hgap := fundamentalGap_le_abs_sub hne' he'_mem hx hy
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · simp only [pow_zero]
    have hd2 := two_le_of_mem_cantorPrefixSet hn hd
    have he2 := two_le_of_mem_cantorPrefixSet hn he'_mem
    have hx_sub := (closure_lurothCylinder_eq_Icc le_rfl hd2) ▸
      fundamentalInterval_subset_closure_lurothCylinder hn hM le_rfl hd2 hx
    have hy_sub := (closure_lurothCylinder_eq_Icc le_rfl he2) ▸
      fundamentalInterval_subset_closure_lurothCylinder hn hM le_rfl he2 hy
    exact hgap.trans (abs_le.2 ⟨by
      linarith [lurothConvergent_pos le_rfl hd2, hx_sub.1, hy_sub.2,
        lurothUpperEndpoint_le_one le_rfl he2], by
      linarith [lurothConvergent_pos le_rfl he2, hy_sub.1, hx_sub.2,
        lurothUpperEndpoint_le_one le_rfl hd2]⟩)
  · have hd₀_two := two_le_of_mem_cantorPrefixSet hn (init_mem_cantorPrefixSet hd)
    have hx₀ := fundamentalInterval_subset_closure_lurothCylinder hn hM hm_pos hd₀_two
      (fundamentalInterval_snoc_subset hn hM hd₀_two (hd (Fin.last m))
        ((Fin.snoc_init_self d).symm ▸ hx))
    have hy₀ := fundamentalInterval_subset_closure_lurothCylinder hn hM hm_pos hd₀_two
      (fundamentalInterval_snoc_subset hn hM hd₀_two ha'_mem hy)
    have hdist : |x - y| ≤ lurothCylinderLength (Fin.init d) := by
      rw [← Real.dist_eq, ← diam_closure_lurothCylinder hm_pos hd₀_two]
      have hbdd : Bornology.IsBounded (closure (lurothCylinder (Fin.init d))) := by
        rw [closure_lurothCylinder_eq_Icc hm_pos hd₀_two]; exact Metric.isBounded_Icc _ _
      exact Metric.dist_le_diam_of_mem hbdd hx₀ hy₀
    exact (hgap.trans hdist).trans (lurothCylinderLength_le_half_pow hd₀_two)

/-- Along any sequence $\omega \in D$, $G_{n+1}(\omega_0, \dots, \omega_n) \to 0$ as
$n \to \infty$. -/
theorem tendsto_fundamentalGap_atTop {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {ω : ℕ → LurothDigit}
    (hω : ω ∈ cantorSymSet α₀ α₁ M nSeq) :
    Filter.Tendsto
      (fun n : ℕ ↦ fundamentalGap α₀ α₁ M nSeq (fun j : Fin (n + 1) ↦ (ω j.1).1))
      Filter.atTop (𝓝 0) := by
  rw [mem_cantorSymSet_iff_zero_idx] at hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun n ↦ ?_) (Filter.Eventually.of_forall fun n ↦ ?_)
  · have hd : (fun j : Fin (n + 1) ↦ (ω j.1).1) ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1) :=
      fun j ↦ hω j.1
    have hL := lurothCylinderLength_pos (two_le_of_mem_cantorPrefixSet hn hd)
    exact (by positivity : (0 : ℝ) ≤ (1 / (M : ℝ)) * lurothCylinderLength _).trans
      (fundamentalGap_ge hn hM (Nat.succ_pos n) hd)
  · simpa using fundamentalGap_le_half_pow hn hM (Nat.succ_pos n) (fun j ↦ hω j.1)

end Papers.arxiv_2306_06886
end
