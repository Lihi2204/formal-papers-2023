module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Minh Nguyen, Iain Weissburg, Haewon
   Jeong, "Coded Computing for Fault-Tolerant Parallel QR Decomposition", arXiv:2311.11943 (v1),
   https://arxiv.org/abs/2311.11943. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MPI Communication-Computation Cost Model and PBMGS Lower Bounds

Formalizes the distributed $\alpha$-$\beta$-$\gamma$ communication and computation cost model,
collective broadcast/reduce/all-reduce/linear-combination costs, Classical Gram-Schmidt (CGS) and
parallel blocked Modified Gram-Schmidt (PBMGS) lower bounds, and proportional row-augmentation
overhead bounds for Quang Minh Nguyen, Iain Weissburg, and Haewon Jeong, *Coded Computing for
Fault-Tolerant Parallel QR Decomposition* (`arXiv:2311.11943v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2311_11943.mpiCost`, `mpiBroadcastCost`, `mpiReduceCost`, `mpiAllreduceCost`,
  `mpiLinCombCost`: the $\alpha$-$\beta$-$\gamma$ distributed cost model and MPI collective costs.
* `Papers.arxiv_2311_11943.cgsStepSum`, `cgsLowerBound`, `cgsLowerBound_le_cgsStepSum`,
  `pbmgsStepSum`, `qrLowerBound`, `qrLowerBound_le_pbmgsStepSum`,
  `qrLowerBound_le_pbmgsRectStepSum`: CGS and PBMGS step sums and closed-form lower bounds.
* `Papers.arxiv_2311_11943.asymQRCost`, `affineRowCost_diff_le`, `obs_overhead2`,
  `pbmgsRectStepSum`, `pbmgsRectStepSum_le_of_le_rows`, `obs_overhead2_pbmgsRect`,
  `rem_no_latency1`, `rem_no_latency1_pbmgsRect`, `rem_no_latency1_isBigO`,
  `rem_no_latency1_pbmgsRect_isBigO`: monotonicity, proportional row-height overhead bounds, and
  latency invariance under row augmentation.

## Source correspondence

* Section 6.1 (`\label{MPI_oper}`, `\eqref{eq:alpha_beta_gamma}`,
  Table `\ref{tab:overhead_analysis}`): `mpiCost`, `mpiBroadcastCost`, `mpiReduceCost`,
  `mpiAllreduceCost`, `mpiLinCombCost`.
* Appendix A (`\label{pbmgs_appen}`, `\eqref{CGSbound1}`, `\eqref{QR_bound1}`,
  Observation `\ref{overhead2}`, `\eqref{asym1}`, Remark `\ref{no_latency1}`):
  `cgsLowerBound_le_cgsStepSum`, `qrLowerBound_le_pbmgsStepSum`,
  `qrLowerBound_le_pbmgsRectStepSum`, `pbmgsRectStepSum_le_of_le_rows`, `obs_overhead2`,
  `obs_overhead2_pbmgsRect`, `rem_no_latency1`, `rem_no_latency1_pbmgsRect`,
  `rem_no_latency1_isBigO`, `rem_no_latency1_pbmgsRect_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11943

open scoped BigOperators Asymptotics

/-! ### MPI $\alpha$-$\beta$-$\gamma$ Cost Model and Collective Operations -/

/-- Linear $\alpha$-$\beta$-$\gamma$ execution time model combining communication rounds $c_1$,
critical-path communication volume $c_2$, and floating-point operation count $c_3$. -/
def mpiCost (α β γ c₁ c₂ c₃ : ℝ) : ℝ := α * c₁ + β * c₂ + γ * c₃

@[simp, grind =]
theorem mpiCost_apply (α β γ c₁ c₂ c₃ : ℝ) :
    mpiCost α β γ c₁ c₂ c₃ = α * c₁ + β * c₂ + γ * c₃ := by rfl

/-- Pipelined broadcast cost $(\sqrt{\alpha (\lceil \log p \rceil - 1)} + \sqrt{\beta w})^2$ for
transferring $w$ words across $p$ processors. -/
noncomputable def mpiBroadcastCost (α β : ℝ) (p : ℕ) (w : ℝ) : ℝ :=
  (Real.sqrt (α * ((⌈Real.log (p : ℝ)⌉ : ℝ) - 1)) + Real.sqrt (β * w)) ^ 2

@[simp, grind =]
theorem mpiBroadcastCost_apply (α β : ℝ) (p : ℕ) (w : ℝ) :
    mpiBroadcastCost α β p w =
      (Real.sqrt (α * ((⌈Real.log (p : ℝ)⌉ : ℝ) - 1)) + Real.sqrt (β * w)) ^ 2 := by rfl

/-- Reduce cost $2 \alpha \log p + 2 \beta \frac{p - 1}{p} w + \gamma \frac{p - 1}{p} w$ for
aggregating $w$ words across $p$ processors. -/
noncomputable def mpiReduceCost (α β γ : ℝ) (p : ℕ) (w : ℝ) : ℝ :=
  2 * α * Real.log (p : ℝ) + 2 * β * (((p : ℝ) - 1) / (p : ℝ)) * w +
    γ * (((p : ℝ) - 1) / (p : ℝ)) * w

@[simp, grind =]
theorem mpiReduceCost_apply (α β γ : ℝ) (p : ℕ) (w : ℝ) :
    mpiReduceCost α β γ p w =
      2 * α * Real.log (p : ℝ) + 2 * β * (((p : ℝ) - 1) / (p : ℝ)) * w +
        γ * (((p : ℝ) - 1) / (p : ℝ)) * w := by rfl

/-- Expresses `mpiReduceCost` as an instance of `mpiCost`. -/
theorem mpiReduceCost_eq_mpiCost (α β γ : ℝ) (p : ℕ) (w : ℝ) :
    mpiReduceCost α β γ p w =
      mpiCost α β γ (2 * Real.log (p : ℝ)) (2 * (((p : ℝ) - 1) / (p : ℝ)) * w)
        ((((p : ℝ) - 1) / (p : ℝ)) * w) := by
  simp only [mpiReduceCost_apply, mpiCost_apply]; ring

/-- All-reduce cost for $w$ words across $p$ processors under long-message reduce-scatter plus
all-gather. -/
noncomputable def mpiAllreduceCost (α β γ : ℝ) (p : ℕ) (w : ℝ) : ℝ :=
  2 * α * Real.log (p : ℝ) + 2 * β * (((p : ℝ) - 1) / (p : ℝ)) * w +
    γ * (((p : ℝ) - 1) / (p : ℝ)) * w

@[simp, grind =]
theorem mpiAllreduceCost_apply (α β γ : ℝ) (p : ℕ) (w : ℝ) :
    mpiAllreduceCost α β γ p w =
      2 * α * Real.log (p : ℝ) + 2 * β * (((p : ℝ) - 1) / (p : ℝ)) * w +
        γ * (((p : ℝ) - 1) / (p : ℝ)) * w := by rfl

/-- Long-message all-reduce and reduce share the same $\alpha$-$\beta$-$\gamma$ cost
expression. -/
theorem mpiAllreduceCost_eq_mpiReduceCost (α β γ : ℝ) (p : ℕ) (w : ℝ) :
    mpiAllreduceCost α β γ p w = mpiReduceCost α β γ p w := by rfl

/-- Distributed linear-combination reduce cost $T_{\mathrm{reduce}}(p + 1, w) + \gamma w$ sending
$\sum_{i=1}^p \alpha_i D_i$ of word size $w$ from $p$ source processors to a destination node. -/
noncomputable def mpiLinCombCost (α β γ : ℝ) (p : ℕ) (w : ℝ) : ℝ :=
  mpiReduceCost α β γ (p + 1) w + γ * w

@[simp, grind =]
theorem mpiLinCombCost_apply (α β γ : ℝ) (p : ℕ) (w : ℝ) :
    mpiLinCombCost α β γ p w = mpiReduceCost α β γ (p + 1) w + γ * w := by rfl

/-- For $p \ge 2$, $\lceil \log p \rceil - 1 \ge 0$, guarding the latency square root in
`mpiBroadcastCost`. -/
theorem ceil_log_sub_one_nonneg {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ (⌈Real.log (p : ℝ)⌉ : ℝ) - 1 := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
    linarith
  have hceil : (1 : ℤ) ≤ ⌈Real.log (p : ℝ)⌉ := by
    have := Int.ceil_pos.mpr (Real.log_pos hp_gt); omega
  have hcast : (1 : ℝ) ≤ (⌈Real.log (p : ℝ)⌉ : ℝ) := by exact_mod_cast hceil
  linarith

private lemma ceil_log_sub_one_le_log (p : ℕ) :
    (⌈Real.log (p : ℝ)⌉ : ℝ) - 1 ≤ Real.log (p : ℝ) := by
  linarith [Int.ceil_lt_add_one (Real.log (p : ℝ))]

/-- Nonnegativity of the latency square-root argument in `mpiBroadcastCost` for $p \ge 2$. -/
theorem mpiBroadcastCost_sqrt_arg_nonneg {α : ℝ} {p : ℕ} (hα : 0 ≤ α) (hp : 2 ≤ p) :
    0 ≤ α * ((⌈Real.log (p : ℝ)⌉ : ℝ) - 1) :=
  mul_nonneg hα (ceil_log_sub_one_nonneg hp)

/-- Broadcast cost is always nonnegative. -/
theorem mpiBroadcastCost_nonneg (α β : ℝ) (p : ℕ) (w : ℝ) : 0 ≤ mpiBroadcastCost α β p w := by
  rw [mpiBroadcastCost_apply]; positivity

/-- Bandwidth lower bound $\beta w \le T_{\mathrm{broadcast}}(p, w)$ for $p \ge 2$ and
$\alpha, \beta, w \ge 0$. -/
theorem bw_le_mpiBroadcastCost {α β w : ℝ} {p : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : 2 ≤ p) (hw : 0 ≤ w) :
    β * w ≤ mpiBroadcastCost α β p w := by
  rw [mpiBroadcastCost_apply]
  have hlat := mpiBroadcastCost_sqrt_arg_nonneg hα hp
  have hsq1 := Real.sq_sqrt hlat
  have hsq2 := Real.sq_sqrt (mul_nonneg hβ hw)
  have hcross : 0 ≤ 2 * Real.sqrt (α * ((⌈Real.log (p : ℝ)⌉ : ℝ) - 1)) * Real.sqrt (β * w) := by
    positivity
  nlinarith

/-- Upper bound $T_{\mathrm{broadcast}}(p, w) \le 2 \alpha \log p + 2 \beta w$ for $p \ge 2$. -/
theorem mpiBroadcastCost_le {α β w : ℝ} {p : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : 2 ≤ p) (hw : 0 ≤ w) :
    mpiBroadcastCost α β p w ≤ 2 * α * Real.log (p : ℝ) + 2 * β * w := by
  rw [mpiBroadcastCost_apply]
  set u := Real.sqrt (α * ((⌈Real.log (p : ℝ)⌉ : ℝ) - 1))
  set v := Real.sqrt (β * w)
  have hu2 : u ^ 2 = α * ((⌈Real.log (p : ℝ)⌉ : ℝ) - 1) :=
    Real.sq_sqrt (mpiBroadcastCost_sqrt_arg_nonneg hα hp)
  have hv2 : v ^ 2 = β * w := Real.sq_sqrt (mul_nonneg hβ hw)
  have hlog : α * ((⌈Real.log (p : ℝ)⌉ : ℝ) - 1) ≤ α * Real.log (p : ℝ) := by
    gcongr; exact ceil_log_sub_one_le_log p
  nlinarith [sq_nonneg (u - v)]

/-- Latency-only ($\beta = 0$) broadcast bound $T_{\mathrm{broadcast}}(p, w)\big|_{\beta=0} \le
\alpha \log p$ for $p \ge 2$ and $\alpha \ge 0$. -/
theorem mpiBroadcastCost_alpha_le {α w : ℝ} {p : ℕ} (hα : 0 ≤ α) (hp : 2 ≤ p) :
    mpiBroadcastCost α 0 p w ≤ α * Real.log (p : ℝ) := by
  rw [mpiBroadcastCost_apply, zero_mul, Real.sqrt_zero, add_zero,
    Real.sq_sqrt (mpiBroadcastCost_sqrt_arg_nonneg hα hp)]
  gcongr; exact ceil_log_sub_one_le_log p

private lemma sub_one_div_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ ((p : ℝ) - 1) / (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  exact div_nonneg (by linarith) (by linarith)

/-- Nonnegativity of `mpiReduceCost` for $p \ge 1$ and nonnegative parameters. -/
theorem mpiReduceCost_nonneg {α β γ w : ℝ} {p : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hp : 1 ≤ p) (hw : 0 ≤ w) :
    0 ≤ mpiReduceCost α β γ p w := by
  rw [mpiReduceCost_apply]
  have := Real.log_nonneg (Nat.one_le_cast.mpr hp)
  have := sub_one_div_nonneg hp
  positivity

/-- Upper bound $T_{\mathrm{reduce}}(p, w) \le 2 \alpha \log p + 2 \beta w + \gamma w$ for
$p \ge 1$. -/
theorem mpiReduceCost_le {α β γ w : ℝ} {p : ℕ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hp : 1 ≤ p) (hw : 0 ≤ w) :
    mpiReduceCost α β γ p w ≤ 2 * α * Real.log (p : ℝ) + 2 * β * w + γ * w := by
  rw [mpiReduceCost_apply]
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac : ((p : ℝ) - 1) / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr (by linarith)
  have hb : 2 * β * (((p : ℝ) - 1) / (p : ℝ)) * w ≤ 2 * β * 1 * w := by gcongr
  have hg : γ * (((p : ℝ) - 1) / (p : ℝ)) * w ≤ γ * 1 * w := by gcongr
  linarith

/-- Nonnegativity of `mpiLinCombCost` for nonnegative parameters and word count. -/
theorem mpiLinCombCost_nonneg {α β γ w : ℝ} {p : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hw : 0 ≤ w) :
    0 ≤ mpiLinCombCost α β γ p w := by
  rw [mpiLinCombCost_apply]
  exact add_nonneg (mpiReduceCost_nonneg hα hβ hγ (by omega) hw) (mul_nonneg hγ hw)

/-! ### Classical Gram-Schmidt and PBMGS Lower Bounds, Row-Augmentation Overhead -/

/-- Per-iteration sum of reduce and local matrix-vector product costs in Classical Gram-Schmidt on
an $n \times b$ block-column distributed across $p_r$ row processors. -/
noncomputable def cgsStepSum (α β γ : ℝ) (n b p_r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 b,
    (mpiReduceCost α β γ p_r ((b - i + 1 : ℕ) : ℝ) +
      γ * 2 * ((n : ℝ) / (p_r : ℝ)) * ((b - i + 1 : ℕ) : ℝ))

@[simp, grind =]
theorem cgsStepSum_apply (α β γ : ℝ) (n b p_r : ℕ) :
    cgsStepSum α β γ n b p_r =
      ∑ i ∈ Finset.Icc 1 b,
        (mpiReduceCost α β γ p_r ((b - i + 1 : ℕ) : ℝ) +
          γ * 2 * ((n : ℝ) / (p_r : ℝ)) * ((b - i + 1 : ℕ) : ℝ)) := by rfl

/-- Closed-form lower bound $2 \alpha b \log p_r + \gamma \frac{n b (b + 1)}{p_r}$ for block-column
Classical Gram-Schmidt. -/
noncomputable def cgsLowerBound (α γ : ℝ) (n b p_r : ℕ) : ℝ :=
  2 * α * (b : ℝ) * Real.log (p_r : ℝ) + γ * ((n : ℝ) * (b : ℝ) * ((b : ℝ) + 1) / (p_r : ℝ))

@[simp, grind =]
theorem cgsLowerBound_apply (α γ : ℝ) (n b p_r : ℕ) :
    cgsLowerBound α γ n b p_r =
      2 * α * (b : ℝ) * Real.log (p_r : ℝ) +
        γ * ((n : ℝ) * (b : ℝ) * ((b : ℝ) + 1) / (p_r : ℝ)) := by rfl

private lemma sum_Icc_rev_id (b : ℕ) :
    (∑ i ∈ Finset.Icc 1 b, ((b - i + 1 : ℕ) : ℝ)) = (b : ℝ) * ((b : ℝ) + 1) / 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ b + 1)]
    have hcongr :
        (∑ i ∈ Finset.Icc 1 b, ((b + 1 - i + 1 : ℕ) : ℝ)) =
          ∑ i ∈ Finset.Icc 1 b, (((b - i + 1 : ℕ) : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hib : i ≤ b := (Finset.mem_Icc.mp hi).2
      exact_mod_cast congrArg (Nat.cast (R := ℝ)) (show b + 1 - i + 1 = (b - i + 1) + 1 by omega)
    rw [hcongr, Finset.sum_add_distrib, ih, Finset.sum_const,
      show (Finset.Icc 1 b).card = b by simp, show ((b + 1 - (b + 1) + 1 : ℕ) : ℝ) = 1 by simp]
    push_cast; ring

/-- The per-iteration CGS communication-and-computation sum is bounded below by
`cgsLowerBound`. -/
theorem cgsLowerBound_le_cgsStepSum {α β γ : ℝ} {n b p_r : ℕ}
    (hp_r : 1 ≤ p_r) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    cgsLowerBound α γ n b p_r ≤ cgsStepSum α β γ n b p_r := by
  rw [cgsStepSum_apply, cgsLowerBound_apply]
  have hfrac := sub_one_div_nonneg hp_r
  have hle :
      (∑ i ∈ Finset.Icc 1 b,
        (2 * α * Real.log (p_r : ℝ) +
          γ * 2 * ((n : ℝ) / (p_r : ℝ)) * ((b - i + 1 : ℕ) : ℝ))) ≤
      ∑ i ∈ Finset.Icc 1 b,
        (mpiReduceCost α β γ p_r ((b - i + 1 : ℕ) : ℝ) +
          γ * 2 * ((n : ℝ) / (p_r : ℝ)) * ((b - i + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mpiReduceCost_apply]
    have h1 : 0 ≤ 2 * β * (((p_r : ℝ) - 1) / (p_r : ℝ)) * ((b - i + 1 : ℕ) : ℝ) := by positivity
    have h2 : 0 ≤ γ * (((p_r : ℝ) - 1) / (p_r : ℝ)) * ((b - i + 1 : ℕ) : ℝ) := by positivity
    linarith
  refine le_trans ?_ hle
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show b + 1 - 1 = b by omega, ← Finset.mul_sum, sum_Icc_rev_id]
  exact le_of_eq (by ring)

/-- Total step sum of parallel blocked Modified Gram-Schmidt (PBMGS) on an $n \times n$ matrix
distributed block-cyclically across a $p_r \times p_c$ processor grid with block width $b$. -/
noncomputable def pbmgsStepSum (α β γ : ℝ) (n b p_r p_c : ℕ) (tCGS : ℝ) : ℝ :=
  ((n / b : ℕ) : ℝ) * tCGS +
    ((n / b : ℕ) : ℝ) * mpiBroadcastCost α β p_c (((n : ℝ) / (p_r : ℝ)) * (b : ℝ)) +
    ∑ j ∈ Finset.range (n / b),
      (mpiReduceCost α β γ p_r ((b * (n - b * (j + 1)) : ℕ) : ℝ) +
        γ * 2 * ((n : ℝ) / ((p_r * p_c : ℕ) : ℝ)) * ((b * (n - b * (j + 1)) : ℕ) : ℝ))

@[simp, grind =]
theorem pbmgsStepSum_apply (α β γ : ℝ) (n b p_r p_c : ℕ) (tCGS : ℝ) :
    pbmgsStepSum α β γ n b p_r p_c tCGS =
      ((n / b : ℕ) : ℝ) * tCGS +
        ((n / b : ℕ) : ℝ) * mpiBroadcastCost α β p_c (((n : ℝ) / (p_r : ℝ)) * (b : ℝ)) +
        ∑ j ∈ Finset.range (n / b),
          (mpiReduceCost α β γ p_r ((b * (n - b * (j + 1)) : ℕ) : ℝ) +
            γ * 2 * ((n : ℝ) / ((p_r * p_c : ℕ) : ℝ)) *
              ((b * (n - b * (j + 1)) : ℕ) : ℝ)) := by rfl

/-- Closed-form lower bound $2 \alpha n \log p_r + \frac{1}{2} \beta \frac{p_c n (n + 1)}{p_r p_c}
+ \gamma \frac{n^2 (n + 1)}{p_r p_c}$ on $T_{\mathrm{QR}}$. -/
noncomputable def qrLowerBound (α β γ : ℝ) (n p_r p_c : ℕ) : ℝ :=
  2 * α * (n : ℝ) * Real.log (p_r : ℝ) +
    β * (1 / 2) * ((p_c : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / ((p_r * p_c : ℕ) : ℝ)) +
    γ * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / ((p_r * p_c : ℕ) : ℝ))

@[simp, grind =]
theorem qrLowerBound_apply (α β γ : ℝ) (n p_r p_c : ℕ) :
    qrLowerBound α β γ n p_r p_c =
      2 * α * (n : ℝ) * Real.log (p_r : ℝ) +
        β * (1 / 2) * ((p_c : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / ((p_r * p_c : ℕ) : ℝ)) +
        γ * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / ((p_r * p_c : ℕ) : ℝ)) := by rfl

/-- Nonnegativity of `qrLowerBound` when $p_r \ge 1$ and $\alpha, \beta, \gamma \ge 0$. -/
theorem qrLowerBound_nonneg {α β γ : ℝ} {n p_r p_c : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hp_r : 1 ≤ p_r) :
    0 ≤ qrLowerBound α β γ n p_r p_c := by
  rw [qrLowerBound_apply]
  have := Real.log_nonneg (Nat.one_le_cast.mpr hp_r)
  positivity

private lemma sum_range_trailing_blocks (b p_c : ℕ) :
    (∑ j ∈ Finset.range p_c, ((b * (b * p_c - b * (j + 1)) : ℕ) : ℝ)) =
      (b : ℝ) ^ 2 * (p_c : ℝ) * ((p_c : ℝ) - 1) / 2 := by
  induction p_c with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', add_comm]
    have hcongr :
        (∑ j ∈ Finset.range k, ((b * (b * (k + 1) - b * (j + 1 + 1)) : ℕ) : ℝ)) =
          ∑ j ∈ Finset.range k, ((b * (b * k - b * (j + 1)) : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : b * (k + 1) - b * (j + 1 + 1) = b * k - b * (j + 1) := by
        rw [Nat.mul_succ, Nat.mul_succ, Nat.add_sub_add_right]
      rw [this]
    have hhead : b * (k + 1) - b * 1 = b * k := by rw [Nat.mul_succ, mul_one, Nat.add_sub_cancel]
    rw [hcongr, ih, hhead]
    push_cast; ring

/-- Lower bound `qrLowerBound` for PBMGS on an $n \times n$ matrix with $n = b p_c$, $p_r \ge 1$,
and $p_c \ge 2$. -/
theorem qrLowerBound_le_pbmgsStepSum {α β γ tCGS : ℝ} {n b p_r p_c : ℕ}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hp_r : 1 ≤ p_r) (hp_c : 2 ≤ p_c) (hnb : n = b * p_c)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (htCGS : cgsLowerBound α γ n b p_r ≤ tCGS) :
    qrLowerBound α β γ n p_r p_c ≤ pbmgsStepSum α β γ n b p_r p_c tCGS := by
  rw [pbmgsStepSum_apply, qrLowerBound_apply,
    show n / b = p_c by rw [hnb, Nat.mul_div_right _ (by omega)]]
  have hn_cast : (n : ℝ) = (b : ℝ) * (p_c : ℝ) := by exact_mod_cast hnb
  have hp_r_pos : (0 : ℝ) < (p_r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_c_pos : (0 : ℝ) < (p_c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_cast : ((p_r * p_c : ℕ) : ℝ) = (p_r : ℝ) * (p_c : ℝ) := Nat.cast_mul p_r p_c
  have hP_pos : (0 : ℝ) < ((p_r * p_c : ℕ) : ℝ) := by rw [hP_cast]; positivity
  have ht1 : (p_c : ℝ) * cgsLowerBound α γ n b p_r ≤ (p_c : ℝ) * tCGS := by gcongr
  have ht2 : (p_c : ℝ) * (β * (((n : ℝ) / (p_r : ℝ)) * (b : ℝ))) ≤
      (p_c : ℝ) * mpiBroadcastCost α β p_c (((n : ℝ) / (p_r : ℝ)) * (b : ℝ)) := by
    gcongr; exact bw_le_mpiBroadcastCost hα hβ hp_c (by positivity)
  have ht3 :
      (∑ j ∈ Finset.range p_c,
        γ * 2 * ((n : ℝ) / ((p_r * p_c : ℕ) : ℝ)) * ((b * (n - b * (j + 1)) : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.range p_c,
        (mpiReduceCost α β γ p_r ((b * (n - b * (j + 1)) : ℕ) : ℝ) +
          γ * 2 * ((n : ℝ) / ((p_r * p_c : ℕ) : ℝ)) * ((b * (n - b * (j + 1)) : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun j _ ↦ by
      linarith [mpiReduceCost_nonneg hα hβ hγ hp_r (Nat.cast_nonneg (b * (n - b * (j + 1))))]
  have hsum_eval :
      (∑ j ∈ Finset.range p_c,
        γ * 2 * ((n : ℝ) / ((p_r * p_c : ℕ) : ℝ)) * ((b * (n - b * (j + 1)) : ℕ) : ℝ)) =
      γ * (((n : ℝ) ^ 3 - (n : ℝ) ^ 2 * (b : ℝ)) / ((p_r * p_c : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum]; subst hnb; rw [sum_range_trailing_blocks]
    push_cast; field_simp [hp_r_pos.ne', hp_c_pos.ne']
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hbeta_cmp :
      β * (1 / 2) * ((p_c : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / ((p_r * p_c : ℕ) : ℝ)) ≤
        (p_c : ℝ) * (β * (((n : ℝ) / (p_r : ℝ)) * (b : ℝ))) := by
    have hrw1 : β * (1 / 2) * ((p_c : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / ((p_r * p_c : ℕ) : ℝ)) =
        β * ((p_c : ℝ) * ((n : ℝ) * ((n : ℝ) + 1)) / (2 * ((p_r * p_c : ℕ) : ℝ))) := by ring
    have hrw2 : (p_c : ℝ) * (β * (((n : ℝ) / (p_r : ℝ)) * (b : ℝ))) =
        β * ((p_c : ℝ) * (2 * (n : ℝ) ^ 2) / (2 * ((p_r * p_c : ℕ) : ℝ))) := by
      rw [hP_cast, hn_cast]; field_simp [hp_r_pos.ne', hp_c_pos.ne']
    rw [hrw1, hrw2]
    have hnn : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    gcongr
  have hgamma_cmp :
      γ * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / ((p_r * p_c : ℕ) : ℝ)) ≤
        (p_c : ℝ) * (γ * ((n : ℝ) * (b : ℝ) * ((b : ℝ) + 1) / (p_r : ℝ))) +
          γ * (((n : ℝ) ^ 3 - (n : ℝ) ^ 2 * (b : ℝ)) / ((p_r * p_c : ℕ) : ℝ)) := by
    have hcombine :
        (p_c : ℝ) * (γ * ((n : ℝ) * (b : ℝ) * ((b : ℝ) + 1) / (p_r : ℝ))) +
          γ * (((n : ℝ) ^ 3 - (n : ℝ) ^ 2 * (b : ℝ)) / ((p_r * p_c : ℕ) : ℝ)) =
        γ * (((n : ℝ) ^ 2 * ((n : ℝ) + 1) +
          (n : ℝ) ^ 2 * ((b : ℝ) + 1) * ((p_c : ℝ) - 1)) / ((p_r * p_c : ℕ) : ℝ)) := by
      rw [hP_cast, hn_cast]; field_simp [hp_r_pos.ne', hp_c_pos.ne']; ring
    rw [hcombine]
    have hp_c2 : (2 : ℝ) ≤ (p_c : ℝ) := Nat.ofNat_le_cast.mpr hp_c
    have hextra : 0 ≤ (n : ℝ) ^ 2 * ((b : ℝ) + 1) * ((p_c : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by linarith)
    gcongr; linarith
  have halpha_eq : 2 * α * (n : ℝ) * Real.log (p_r : ℝ) =
      (p_c : ℝ) * (2 * α * (b : ℝ) * Real.log (p_r : ℝ)) := by rw [hn_cast]; ring
  rw [cgsLowerBound_apply] at ht1
  linarith

/-- Model QR cost $c_1 \alpha n \log P + c_2 \beta \frac{m n^2}{P} + c_3 \gamma \frac{m n^2}{P}$
for an $m \times n$ matrix distributed across $P$ processors. -/
noncomputable def asymQRCost (α β γ c₁ c₂ c₃ : ℝ) (m n P : ℕ) : ℝ :=
  c₁ * α * (n : ℝ) * Real.log (P : ℝ) +
    c₂ * β * ((m : ℝ) * (n : ℝ) ^ 2 / (P : ℝ)) +
    c₃ * γ * ((m : ℝ) * (n : ℝ) ^ 2 / (P : ℝ))

@[simp, grind =]
theorem asymQRCost_apply (α β γ c₁ c₂ c₃ : ℝ) (m n P : ℕ) :
    asymQRCost α β γ c₁ c₂ c₃ m n P =
      c₁ * α * (n : ℝ) * Real.log (P : ℝ) +
        c₂ * β * ((m : ℝ) * (n : ℝ) ^ 2 / (P : ℝ)) +
        c₃ * γ * ((m : ℝ) * (n : ℝ) ^ 2 / (P : ℝ)) := by rfl

/-- Any affine-in-$m$ cost $t_0 + m t_1$ with $t_0 \ge 0$ increases by at most $\frac{c}{m}$ times
its base value when $m > 0$ increases to $m + c$. -/
theorem affineRowCost_diff_le {t₀ t₁ : ℝ} {m c : ℕ} (hm : 0 < m) (ht₀ : 0 ≤ t₀) :
    (t₀ + ((m + c : ℕ) : ℝ) * t₁) - (t₀ + (m : ℝ) * t₁) ≤
      ((c : ℝ) / (m : ℝ)) * (t₀ + (m : ℝ) * t₁) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexpand : ((c : ℝ) / (m : ℝ)) * (t₀ + (m : ℝ) * t₁) =
      ((c : ℝ) / (m : ℝ)) * t₀ + (c : ℝ) * t₁ := by field_simp [hm_pos.ne']
  have hdiff : (t₀ + ((m + c : ℕ) : ℝ) * t₁) - (t₀ + (m : ℝ) * t₁) = (c : ℝ) * t₁ := by
    push_cast; ring
  have hnn : 0 ≤ ((c : ℝ) / (m : ℝ)) * t₀ := by positivity
  linarith

/-- Increasing row count from $m$ to $m + c$ in `asymQRCost` increases cost by at most
$\frac{c}{m} \cdot T_{\mathrm{QR}}$. -/
theorem obs_overhead2 {α β γ c₁ c₂ c₃ : ℝ} {m c n P : ℕ}
    (hm : 0 < m) (hP : 1 ≤ P) (hα : 0 ≤ α) (hc₁ : 0 ≤ c₁) :
    asymQRCost α β γ c₁ c₂ c₃ (m + c) n P - asymQRCost α β γ c₁ c₂ c₃ m n P ≤
      ((c : ℝ) / (m : ℝ)) * asymQRCost α β γ c₁ c₂ c₃ m n P := by
  have hlog : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hP)
  have hrew (k : ℕ) : asymQRCost α β γ c₁ c₂ c₃ k n P =
      c₁ * α * (n : ℝ) * Real.log (P : ℝ) +
        (k : ℝ) * ((c₂ * β + c₃ * γ) * ((n : ℝ) ^ 2 / (P : ℝ))) := by
    rw [asymQRCost_apply]; ring
  rw [hrew (m + c), hrew m]
  exact affineRowCost_diff_le hm (by positivity)

/-- Rectangular PBMGS step sum on an $m \times n$ matrix over $p_r \times p_c$ processors. -/
noncomputable def pbmgsRectStepSum (α β γ : ℝ) (m n b p_r p_c : ℕ) : ℝ :=
  ((n / b : ℕ) : ℝ) * cgsStepSum α β γ m b p_r +
    ((n / b : ℕ) : ℝ) * mpiBroadcastCost α β p_c (((m : ℝ) / (p_r : ℝ)) * (b : ℝ)) +
    ∑ j ∈ Finset.range (n / b),
      (mpiReduceCost α β γ p_r ((b * (n - b * (j + 1)) : ℕ) : ℝ) +
        γ * 2 * ((m : ℝ) / ((p_r * p_c : ℕ) : ℝ)) * ((b * (n - b * (j + 1)) : ℕ) : ℝ))

@[simp, grind =]
theorem pbmgsRectStepSum_apply (α β γ : ℝ) (m n b p_r p_c : ℕ) :
    pbmgsRectStepSum α β γ m n b p_r p_c =
      ((n / b : ℕ) : ℝ) * cgsStepSum α β γ m b p_r +
        ((n / b : ℕ) : ℝ) * mpiBroadcastCost α β p_c (((m : ℝ) / (p_r : ℝ)) * (b : ℝ)) +
        ∑ j ∈ Finset.range (n / b),
          (mpiReduceCost α β γ p_r ((b * (n - b * (j + 1)) : ℕ) : ℝ) +
            γ * 2 * ((m : ℝ) / ((p_r * p_c : ℕ) : ℝ)) *
              ((b * (n - b * (j + 1)) : ℕ) : ℝ)) := by rfl

theorem pbmgsRectStepSum_diag (α β γ : ℝ) (n b p_r p_c : ℕ) :
    pbmgsRectStepSum α β γ n n b p_r p_c =
      pbmgsStepSum α β γ n b p_r p_c (cgsStepSum α β γ n b p_r) := by rfl

/-- Closed-form lower bound `qrLowerBound` for the concrete $n \times n$ rectangular PBMGS step sum
when $n = b p_c$, $p_r \ge 1$, and $p_c \ge 2$. -/
theorem qrLowerBound_le_pbmgsRectStepSum {α β γ : ℝ} {n b p_r p_c : ℕ}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hp_r : 1 ≤ p_r) (hp_c : 2 ≤ p_c) (hnb : n = b * p_c)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    qrLowerBound α β γ n p_r p_c ≤ pbmgsRectStepSum α β γ n n b p_r p_c := by
  rw [pbmgsRectStepSum_diag]
  exact qrLowerBound_le_pbmgsStepSum hn hb hp_r hp_c hnb hα hβ hγ
    (cgsLowerBound_le_cgsStepSum hp_r hβ hγ)

/-- Monotonicity of `pbmgsRectStepSum` in the row dimension $m$ when $\beta, \gamma \ge 0$. -/
theorem pbmgsRectStepSum_le_of_le_rows {α β γ : ℝ} {m₁ m₂ n b p_r p_c : ℕ}
    (hm : m₁ ≤ m₂) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    pbmgsRectStepSum α β γ m₁ n b p_r p_c ≤ pbmgsRectStepSum α β γ m₂ n b p_r p_c := by
  rw [pbmgsRectStepSum_apply, pbmgsRectStepSum_apply]
  have hm_cast : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  have hcgs : cgsStepSum α β γ m₁ b p_r ≤ cgsStepSum α β γ m₂ b p_r := by
    rw [cgsStepSum_apply, cgsStepSum_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    gcongr
  have hbcast :
      mpiBroadcastCost α β p_c (((m₁ : ℝ) / (p_r : ℝ)) * (b : ℝ)) ≤
        mpiBroadcastCost α β p_c (((m₂ : ℝ) / (p_r : ℝ)) * (b : ℝ)) := by
    rw [mpiBroadcastCost_apply, mpiBroadcastCost_apply]
    gcongr
  have htrail :
      (∑ j ∈ Finset.range (n / b),
        (mpiReduceCost α β γ p_r ((b * (n - b * (j + 1)) : ℕ) : ℝ) +
          γ * 2 * ((m₁ : ℝ) / ((p_r * p_c : ℕ) : ℝ)) *
            ((b * (n - b * (j + 1)) : ℕ) : ℝ))) ≤
      ∑ j ∈ Finset.range (n / b),
        (mpiReduceCost α β γ p_r ((b * (n - b * (j + 1)) : ℕ) : ℝ) +
          γ * 2 * ((m₂ : ℝ) / ((p_r * p_c : ℕ) : ℝ)) *
            ((b * (n - b * (j + 1)) : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    gcongr
  gcongr

private lemma broadcast_row_aug_diff_le {α β s : ℝ} {m c p_c : ℕ}
    (hm : 0 < m) (hp_c : 2 ≤ p_c) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    mpiBroadcastCost α β p_c (((m + c : ℕ) : ℝ) * s) -
      mpiBroadcastCost α β p_c ((m : ℝ) * s) ≤
      ((c : ℝ) / (m : ℝ)) * mpiBroadcastCost α β p_c ((m : ℝ) * s) := by
  rw [mpiBroadcastCost_apply, mpiBroadcastCost_apply]
  have hlat := mpiBroadcastCost_sqrt_arg_nonneg hα hp_c
  set u := Real.sqrt (α * ((⌈Real.log (p_c : ℝ)⌉ : ℝ) - 1))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = α * ((⌈Real.log (p_c : ℝ)⌉ : ℝ) - 1) := Real.sq_sqrt hlat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set vm := Real.sqrt (β * ((m : ℝ) * s))
  set vmc := Real.sqrt (β * (((m + c : ℕ) : ℝ) * s))
  have hvm : 0 ≤ vm := Real.sqrt_nonneg _
  have hvmc : 0 ≤ vmc := Real.sqrt_nonneg _
  have hvm_sq : vm ^ 2 = β * ((m : ℝ) * s) := Real.sq_sqrt (by positivity)
  have hvmc_sq : vmc ^ 2 = β * (((m + c : ℕ) : ℝ) * s) := Real.sq_sqrt (by positivity)
  have hsqrt_inc : (m : ℝ) * vmc ≤ ((m : ℝ) + (c : ℝ)) * vm := by
    have hsq_le : ((m : ℝ) * vmc) ^ 2 ≤ (((m : ℝ) + (c : ℝ)) * vm) ^ 2 := by
      rw [mul_pow, mul_pow, hvmc_sq, hvm_sq]; push_cast
      have hmc : (m : ℝ) ^ 2 * ((m : ℝ) + (c : ℝ)) ≤ ((m : ℝ) + (c : ℝ)) ^ 2 * (m : ℝ) := by
        have : 0 ≤ (m : ℝ) * (c : ℝ) * ((m : ℝ) + (c : ℝ)) := by positivity
        nlinarith
      have hbs : 0 ≤ β * s := mul_nonneg hβ hs
      nlinarith
    by_contra! hlt
    have hsum_pos : 0 < (m : ℝ) * vmc + ((m : ℝ) + (c : ℝ)) * vm := by
      have : 0 ≤ ((m : ℝ) + (c : ℝ)) * vm := by positivity
      linarith
    nlinarith
  have hcross : 2 * u * (vmc - vm) ≤ ((c : ℝ) / (m : ℝ)) * (2 * u * vm) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    nlinarith
  have hlin : vmc ^ 2 - vm ^ 2 = ((c : ℝ) / (m : ℝ)) * vm ^ 2 := by
    rw [hvmc_sq, hvm_sq]; push_cast; field_simp [hm_pos.ne']; ring
  have hu_term : 0 ≤ ((c : ℝ) / (m : ℝ)) * (α * ((⌈Real.log (p_c : ℝ)⌉ : ℝ) - 1)) :=
    mul_nonneg (by positivity) hlat
  have hexp1 : (u + vmc) ^ 2 - (u + vm) ^ 2 = 2 * u * (vmc - vm) + (vmc ^ 2 - vm ^ 2) := by ring
  have hexp2 : ((c : ℝ) / (m : ℝ)) * (u + vm) ^ 2 =
      ((c : ℝ) / (m : ℝ)) * (α * ((⌈Real.log (p_c : ℝ)⌉ : ℝ) - 1)) +
        ((c : ℝ) / (m : ℝ)) * (2 * u * vm) + ((c : ℝ) / (m : ℝ)) * vm ^ 2 := by
    rw [← hu_sq]; ring
  linarith

/-- Augmenting row height from $m$ to $m + c$ increases `pbmgsRectStepSum` by at most
$\frac{c}{m}$ times the $m \times n$ step sum. -/
theorem obs_overhead2_pbmgsRect {α β γ : ℝ} {m c n b p_r p_c : ℕ}
    (hm : 0 < m) (hp_r : 1 ≤ p_r) (hp_c : 2 ≤ p_c)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    pbmgsRectStepSum α β γ (m + c) n b p_r p_c - pbmgsRectStepSum α β γ m n b p_r p_c ≤
      ((c : ℝ) / (m : ℝ)) * pbmgsRectStepSum α β γ m n b p_r p_c := by
  rw [pbmgsRectStepSum_apply, pbmgsRectStepSum_apply]
  have hcgs_aff (k : ℕ) : cgsStepSum α β γ k b p_r =
      (∑ i ∈ Finset.Icc 1 b, mpiReduceCost α β γ p_r ((b - i + 1 : ℕ) : ℝ)) +
        (k : ℝ) * ∑ i ∈ Finset.Icc 1 b, γ * 2 * (1 / (p_r : ℝ)) * ((b - i + 1 : ℕ) : ℝ) := by
    rw [cgsStepSum_apply, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hcgs0 : 0 ≤ ∑ i ∈ Finset.Icc 1 b, mpiReduceCost α β γ p_r ((b - i + 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ mpiReduceCost_nonneg hα hβ hγ hp_r (Nat.cast_nonneg _)
  have hcgs_le : ((n / b : ℕ) : ℝ) * cgsStepSum α β γ (m + c) b p_r -
      ((n / b : ℕ) : ℝ) * cgsStepSum α β γ m b p_r ≤
      ((c : ℝ) / (m : ℝ)) * (((n / b : ℕ) : ℝ) * cgsStepSum α β γ m b p_r) := by
    have h1 := affineRowCost_diff_le (c := c)
      (t₁ := ∑ i ∈ Finset.Icc 1 b, γ * 2 * (1 / (p_r : ℝ)) * ((b - i + 1 : ℕ) : ℝ)) hm hcgs0
    rw [← hcgs_aff (m + c), ← hcgs_aff m] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n / b))]
  have hbcast_le :
      ((n / b : ℕ) : ℝ) * mpiBroadcastCost α β p_c ((((m + c : ℕ) : ℝ) / (p_r : ℝ)) * (b : ℝ)) -
        ((n / b : ℕ) : ℝ) * mpiBroadcastCost α β p_c (((m : ℝ) / (p_r : ℝ)) * (b : ℝ)) ≤
        ((c : ℝ) / (m : ℝ)) *
          (((n / b : ℕ) : ℝ) * mpiBroadcastCost α β p_c (((m : ℝ) / (p_r : ℝ)) * (b : ℝ))) := by
    have hrw (k : ℕ) : ((k : ℝ) / (p_r : ℝ)) * (b : ℝ) = (k : ℝ) * ((b : ℝ) / (p_r : ℝ)) := by
      ring
    rw [hrw (m + c), hrw m]
    have h1 := broadcast_row_aug_diff_le (c := c) (s := (b : ℝ) / (p_r : ℝ))
      hm hp_c hα hβ (by positivity)
    linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n / b))]
  have htrail_aff (k : ℕ) :
      (∑ j ∈ Finset.range (n / b),
        (mpiReduceCost α β γ p_r ((b * (n - b * (j + 1)) : ℕ) : ℝ) +
          γ * 2 * ((k : ℝ) / ((p_r * p_c : ℕ) : ℝ)) * ((b * (n - b * (j + 1)) : ℕ) : ℝ))) =
        (∑ j ∈ Finset.range (n / b), mpiReduceCost α β γ p_r ((b * (n - b * (j + 1)) : ℕ) : ℝ)) +
        (k : ℝ) * ∑ j ∈ Finset.range (n / b),
          γ * 2 * (1 / ((p_r * p_c : ℕ) : ℝ)) * ((b * (n - b * (j + 1)) : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have htrail0 : 0 ≤ ∑ j ∈ Finset.range (n / b),
      mpiReduceCost α β γ p_r ((b * (n - b * (j + 1)) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ mpiReduceCost_nonneg hα hβ hγ hp_r (Nat.cast_nonneg _)
  have htrail_le := affineRowCost_diff_le (c := c)
    (t₁ := ∑ j ∈ Finset.range (n / b),
      γ * 2 * (1 / ((p_r * p_c : ℕ) : ℝ)) * ((b * (n - b * (j + 1)) : ℕ) : ℝ)) hm htrail0
  rw [← htrail_aff (m + c), ← htrail_aff m] at htrail_le
  linarith

/-- Augmenting row height from $m$ to $m + c$ leaves the latency ($\beta = \gamma = 0$) component
of `asymQRCost` unchanged. -/
theorem rem_no_latency1 (α c₁ c₂ c₃ : ℝ) (m c n P : ℕ) :
    asymQRCost α 0 0 c₁ c₂ c₃ (m + c) n P - asymQRCost α 0 0 c₁ c₂ c₃ m n P = 0 := by
  simp

/-- Augmenting row height from $m$ to $m + c$ leaves the latency ($\beta = \gamma = 0$) component
of `pbmgsRectStepSum` unchanged. -/
theorem rem_no_latency1_pbmgsRect (α : ℝ) (m c n b p_r p_c : ℕ) :
    pbmgsRectStepSum α 0 0 (m + c) n b p_r p_c - pbmgsRectStepSum α 0 0 m n b p_r p_c = 0 := by
  simp

/-- Incremental latency overhead of row augmentation in `asymQRCost` is $O(1)$ along
`Filter.atTop`. -/
theorem rem_no_latency1_isBigO (α c₁ c₂ c₃ : ℝ) (m c n P : ℕ → ℕ) :
    (fun k ↦ asymQRCost α 0 0 c₁ c₂ c₃ (m k + c k) (n k) (P k) -
      asymQRCost α 0 0 c₁ c₂ c₃ (m k) (n k) (P k)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Incremental latency overhead of row augmentation in `pbmgsRectStepSum` is $O(1)$ along
`Filter.atTop`. -/
theorem rem_no_latency1_pbmgsRect_isBigO (α : ℝ) (m c n b p_r p_c : ℕ → ℕ) :
    (fun k ↦ pbmgsRectStepSum α 0 0 (m k + c k) (n k) (b k) (p_r k) (p_c k) -
      pbmgsRectStepSum α 0 0 (m k) (n k) (b k) (p_r k) (p_c k)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun _ ↦ by simp)

end Papers.arxiv_2311_11943
