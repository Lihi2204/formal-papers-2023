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

public import Papers.arxiv_2306_06886.ExtremeGrowthDimension
public import Papers.arxiv_2306_06886.LebesgueDichotomy
public import Papers.arxiv_2306_06886.PairUpperBound

import Mathlib.Analysis.PSeries
import Papers.arxiv_2306_06886.CantorBallMeasure

/-!
# Two-Weight Hausdorff Dimension Theorem, Tan–Zhou Comparison, and Joint Benchmarks

This module completes the formalization of Brown-Sarre, González Robert, and Hussain
(`arXiv:2306.06886v1`) under standard Lean axioms:

1. **Case-2 Lower Bound and Complete Proof of Theorems 5.1 and 1.6**: proves the second-case
   lower bound $s_0(B) \le \dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi)$ via the
   parameterized Cantor set (`CantorBallMeasure`), establishes **Theorem 5.1**, and proves
   **Theorem 1.6** for all
   $\mathbf{t} \in \mathbb{R}_{>0}^2$ and $1 < B < \infty$.
2. **Theorem 1.3 (`\label{TEO:QZ:L}`, Tan–Zhou)**: defines $\mathcal{E}_{(1, 1)}(\Psi)$, proves
   the repaired dimension formula across $B = 1$, $1 < B < \infty$ (with $B^{s^2}$), and
   $B = \infty$, and disproves the literal printed $B^{2s}$ pressure equation
   (`not_literalTanZhouTheorem`).
3. **Section 6 (`m = 1, 2`) Specializations**: verifies that the repaired scaling-homogeneous BHKW
   recurrence `bhkwWeightExp` matches Theorem 1.2 at $m = 1$ and Theorem 1.6 at $m = 2$.
4. **Source Display Refutations & Joint Non-Vacuity Benchmarks**: supplies compiling witnesses for
   Section 5.2.1 (lines 1023 & 1051–1055), Section 5.2 (line 1185), and Section 5.2.4
   (line 1225), and instantiates Theorems 1.4, 1.5, and 1.6 (both Case 1 and Case 2) on concrete
   non-degenerate parameter tuples and growth functions.

## Main declarations

* `Papers.arxiv_2306_06886.pairDimRoot_le_dimH_weightedLurothSet_of_case2`,
  `Papers.arxiv_2306_06886.pairDimRoot_le_dimH_weightedLurothSet`: full lower bound for
  $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi)$ when $1 < B < \infty$.
* `Papers.arxiv_2306_06886.dimH_pairExpLurothSet_eq_pairDimRoot`,
  `Papers.arxiv_2306_06886.theorem_5_1`: **Theorem 5.1**.
* `Papers.arxiv_2306_06886.dimH_weightedLurothSet_pair_eq`,
  `Papers.arxiv_2306_06886.dimH_weightedLurothSet_pair_eq_unique`: **Theorem 1.6**.
* `Papers.arxiv_2306_06886.pairOneOneLurothSet`,
  `Papers.arxiv_2306_06886.twoWeightExp_one_one_eq_sq`,
  `Papers.arxiv_2306_06886.dimH_pairOneOneLurothSet_eq_of_lowerGrowthRate_eq_ofReal`,
  `Papers.arxiv_2306_06886.singlePressureRoot_sq_lt_pairDimRoot_one_one`,
  `not_literalTanZhouTheorem`: repaired **Theorem 1.3** and disproof of the literal $B^{2s}$
  equation.
* `Papers.arxiv_2306_06886.dimH_weightedLurothSet_bhkw_fin_one`,
  `Papers.arxiv_2306_06886.dimH_weightedLurothSet_bhkw_fin_two`: $m = 1, 2$ specializations of
  the repaired Section 6 recurrence.

## Source correspondence

* Section 1 (`\label{TEO:QZ:L}`, lines 114–135): `pairOneOneLurothSet`,
  `dimH_pairOneOneLurothSet_eq_one_of_lowerGrowthRate_eq_one`,
  `dimH_pairOneOneLurothSet_eq_of_lowerGrowthRate_eq_ofReal`,
  `dimH_pairOneOneLurothSet_eq_of_lowerGrowthRate_eq_top`.
* Section 1 (`\label{TEO:03}`, lines 179–188) and Section 5.3 (`\label{SUBSEC:PROOF:TEO:03}`,
  lines 1962–2105): `dimH_weightedLurothSet_pair_eq`, `dimH_weightedLurothSet_pair_eq_unique`.
* Section 5 (`\label{LEM:TEO:Aux}`, lines 815–827) and Section 5.2.4 (lines 1149–1961):
  `pairDimRoot_le_dimH_weightedLurothSet_of_case2`, `dimH_pairExpLurothSet_eq_pairDimRoot`,
  `theorem_5_1`.

## Formalization Notes

* In Section 1 (`\label{TEO:QZ:L}`, lines 120–135 of `arXiv:2306.06886v1`), Theorem 1.3 prints
  the denominator $B^{2 s} d^s (d - 1)^s$ instead of $B^{s^2} d^s (d - 1)^s$, uses the unlabelled
  symbol $\phi$ in place of $\Psi$, and writes $\frac{1}{1 + b}$ for $B = \infty$ without explicitly
  separating $b = \infty \mapsto 0$. Since $s^2 < s < 2 s$ for $s \in (1/2, 1)$, the literal
  $B^{2 s}$ root equals $s(B^2) < s_0(B) = \dim_{\mathrm{H}} \mathcal{E}_{(1, 1)}(B)$ for every
  $B > 1$ (`singlePressureRoot_sq_lt_pairDimRoot_one_one`, `not_literalTanZhouTheorem`).
* In Section 5.2.1 (line 1023), the ceiling displays $B^n / d_n^{t_0 / t_1}$ in place of
  $(B^n / d_n^{t_0})^{1 / t_1}$ (`ceiled_quotient_exponent_ne`), and lines 1051–1055 omit a
  factor $O(n)$ when $s (2 - t_0 / t_1) = 1$ (`not_bounded_upper_cover_critical_sum`).
* In Section 5.2 (line 1185), the balance equation prints
  $f_{t_0, t_1}(s) \log A = f_{t_0}(s) \log B$ in place of $f_{t_0, t_1}(s) \log B =
  f_{t_0}(s) \log A$ (`lt_of_transposed_balance_eq`), and in Section 5.2.4 (line 1225), the first
  digit range duplicates $A^{n_k / t_0}$ into $\alpha_0^{n_k} A^{n_k / t_0} \le d_{n_k} \le
  2 \alpha_0^{n_k}$ (`empty_cantorDigit_of_duplicated_alpha0_pow`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Second-Case Lower Bound and Complete Proof of Theorems 5.1 and 1.6 -/

/-- **Second-case lower bound** (Sections 5.2.4 & 5.3): in the Case-2 regime
$0 < \frac{s_0(B)}{t_1} - \frac{2 s_0(B) - 1}{t_0}$, every $\Psi$ with $B(\Psi) = B \in (1, \infty)$
satisfies $s_0(B) \le \dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi)$. -/
theorem pairDimRoot_le_dimH_weightedLurothSet_of_case2 {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) {Ψ : ℕ → ℝ} (hΨ : lowerGrowthRate Ψ = ENNReal.ofReal B)
    (hcase : 0 < pairDimRoot t B / t 1 - (2 * pairDimRoot t B - 1) / t 0) :
    ENNReal.ofReal (pairDimRoot t B) ≤ dimH (weightedLurothSet t Ψ) := by
  let φ : ℝ → ℝ := fun s ↦ s / t 1 - (2 * s - 1) / t 0
  have hφ_cont : Continuous φ :=
    (continuous_id.div_const (t 1)).sub
      (((continuous_const.mul continuous_id).sub continuous_const).div_const (t 0))
  have hcont_dim : ContinuousAt (pairDimRoot t) B :=
    (continuousOn_pairDimRoot ht).continuousAt (Ioi_mem_nhds hB)
  have hcont_comp : ContinuousAt (fun B' : ℝ ↦ φ (pairDimRoot t B')) B :=
    hφ_cont.continuousAt.comp hcont_dim
  have hle_near : ∀ᶠ B' : ℝ in 𝓝[>] B,
      ENNReal.ofReal (pairDimRoot t B') ≤ dimH (weightedLurothSet t Ψ) := by
    filter_upwards [self_mem_nhdsWithin,
      hcont_comp.continuousWithinAt.tendsto.eventually (lt_mem_nhds hcase)] with B' hBB' hcase'
    have hB' : 1 < B' := hB.trans hBB'
    have hB'0 : 0 < B' := zero_lt_one.trans hB'
    let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ Ψ n ≤ B' ^ n}
    have hS_inf : S.Infinite := infinite_le_pow_of_lowerGrowthRate_lt hB'0
      (by rw [hΨ]; exact (ENNReal.ofReal_lt_ofReal_iff hB'0).mpr hBB')
    have hs'_half : 1 / 2 < pairDimRoot t B' := (half_lt_pairDimRoot_and_lt_one ht hB').1
    have htend_M := tendsto_truncPairDimRoot ht hB'
    have hev_M : ∀ᶠ M : ℕ in atTop,
        ENNReal.ofReal (truncPairDimRoot t B' M) ≤ dimH (weightedLurothSet t Ψ) := by
      filter_upwards [eventually_ge_atTop 5, htend_M.eventually (lt_mem_nhds hs'_half),
        (hφ_cont.continuousAt.tendsto.comp htend_M).eventually (lt_mem_nhds hcase')]
        with M hM5 hs_half hcase_M
      have hs_lt1 : truncPairDimRoot t B' M < 1 := by
        have hlt := truncPairDimRoot_strictMono_and_lt ht hB' (by omega : 3 ≤ M) (lt_add_one M)
        exact (hlt.1.trans hlt.2).trans (half_lt_pairDimRoot_and_lt_one ht hB').2
      obtain ⟨hα₀, hα₁, _, _⟩ :=
        cantorBase_bounds_and_identities ht hB' ⟨hs_half, hs_lt1⟩ hcase_M
      obtain ⟨nSeq, hn, hnS⟩ := exists_admissibleJumpSeq_of_infinite hα₀ hα₁ hS_inf
      have hsub := cantorSet_subset_weightedLurothSet ht hB' ⟨hs_half, hs_lt1⟩ (M := M) hn
        fun k hk ↦ (hnS k hk).2
      exact (truncPairDimRoot_le_dimH_cantorSet ht hB' hM5 hs_half hcase_M hn).trans
        (dimH_mono hsub)
    exact le_of_tendsto (ENNReal.tendsto_ofReal htend_M) hev_M
  have htend_B : Tendsto (fun B' : ℝ ↦ ENNReal.ofReal (pairDimRoot t B'))
      (𝓝[>] B) (𝓝 (ENNReal.ofReal (pairDimRoot t B))) :=
    (ENNReal.continuous_ofReal.continuousAt.comp hcont_dim).continuousWithinAt.tendsto
  exact le_of_tendsto htend_B hle_near

/-- **Second-case lower bound for $\mathcal{E}_{\mathbf{t}}(B)$**: in Case 2,
$s_0(B) \le \dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(B)$. -/
theorem pairDimRoot_le_dimH_pairExpLurothSet_of_case2 {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B)
    (hcase : 0 < pairDimRoot t B / t 1 - (2 * pairDimRoot t B - 1) / t 0) :
    ENNReal.ofReal (pairDimRoot t B) ≤ dimH (pairExpLurothSet t B) := by
  rw [pairExpLurothSet_def]
  exact pairDimRoot_le_dimH_weightedLurothSet_of_case2 ht hB
    (lowerGrowthRate_pow (zero_lt_one.trans hB)) hcase

/-- Combined lower bound $s_0(B) \le \dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi)$ across
both cases for $\mathbf{t} \in \mathbb{R}_{>0}^2$ and $B(\Psi) = B \in (1, \infty)$. -/
theorem pairDimRoot_le_dimH_weightedLurothSet {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) {Ψ : ℕ → ℝ} (hΨ : lowerGrowthRate Ψ = ENNReal.ofReal B) :
    ENNReal.ofReal (pairDimRoot t B) ≤ dimH (weightedLurothSet t Ψ) := by
  rcases le_or_gt (pairDimRoot t B / t 1 - (2 * pairDimRoot t B - 1) / t 0) 0 with h1 | h2
  · exact pairDimRoot_le_dimH_weightedLurothSet_of_case1 ht hB hΨ h1
  · exact pairDimRoot_le_dimH_weightedLurothSet_of_case2 ht hB hΨ h2

private lemma existsUnique_tsum_genInfPressureRoot {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) :
    ∃! s : ℝ, 0 < s ∧
      (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) * B ^ (f s))) = 1 := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  obtain ⟨hhalf, _, _⟩ := genInfPressureRoot_spec hB hf_mono hf_cont hf_pos
  refine ⟨genInfPressureRoot B f,
    ⟨by linarith, tsum_genInfPressureRoot_eq_one hB hf_mono hf_cont hf_pos⟩,
    fun s ⟨_, hs_tsum⟩ ↦ ?_⟩
  have hs_half : 1 / 2 < s := by
    by_contra hle; push Not at hle
    have hnot : ¬ Summable (fun d : ℕ ↦
        1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) * B ^ (f s))) := by
      intro hsum
      have hfin : genInfinitePressure B f s < ⊤ := by
        rw [genInfinitePressure_def,
          ← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ by
            have : 0 < B ^ (f s) := Real.rpow_pos_of_pos hB0 (f s)
            have : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
            have : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
            positivity) hsum]
        exact ENNReal.ofReal_lt_top
      rw [genInfinitePressure_eq_top_of_le_half hB0 f hle] at hfin
      exact lt_irrefl ⊤ hfin
    rw [tsum_eq_zero_of_not_summable hnot] at hs_tsum
    norm_num at hs_tsum
  have hinf : genInfinitePressure B f s = 1 := by
    rw [genInfinitePressure_eq_ofReal_tsum hB0 f hs_half, hs_tsum, ENNReal.ofReal_one]
  exact genInfPressureRoot_eq_of_eq_one hB hf_mono hf_cont hf_pos hinf

/-- **Theorem 5.1** (Hausdorff dimension equality): for
$\mathbf{t} \in \mathbb{R}_{>0}^2$ and $B > 1$,
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(B) = s_0(B)$. -/
theorem dimH_pairExpLurothSet_eq_pairDimRoot {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) :
    dimH (pairExpLurothSet t B) = ENNReal.ofReal (pairDimRoot t B) := by
  refine le_antisymm (dimH_pairExpLurothSet_le_pairDimRoot ht hB) ?_
  rw [pairExpLurothSet_def]
  exact pairDimRoot_le_dimH_weightedLurothSet ht hB (lowerGrowthRate_pow (zero_lt_one.trans hB))

/-- **Theorem 5.1 (`\label{LEM:TEO:Aux}`, full statement)**: for $\mathbf{t} \in \mathbb{R}_{>0}^2$
and $B > 1$, $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(B)$ equals the unique positive solution
$s_0(B)$ of the pressure equation, and $B \mapsto s_0(B)$ is continuous on $(1, \infty)$. -/
theorem theorem_5_1 {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B) :
    dimH (pairExpLurothSet t B) = ENNReal.ofReal (pairDimRoot t B) ∧
    (∃! s : ℝ, 0 < s ∧ infinitePressure t B s = 1) ∧
    (∃! s : ℝ, 0 < s ∧
      (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) *
        B ^ (twoWeightExp (t 0) (t 1) s))) = 1) ∧
    ContinuousOn (pairDimRoot t) (Set.Ioi 1) := by
  refine ⟨dimH_pairExpLurothSet_eq_pairDimRoot ht hB,
    (existsUnique_pairDimRoot ht hB).1, ?_, continuousOn_pairDimRoot ht⟩
  exact existsUnique_tsum_genInfPressureRoot hB
    ((strictMonoOn_twoWeightExp (ht 0) (ht 1)).mono Set.Ioi_subset_Ici_self)
    ((continuousOn_twoWeightExp (ht 0) (ht 1)).mono Set.Ioi_subset_Ici_self)
    fun _ hs ↦ twoWeightExp_pos (ht 0) (ht 1) hs

/-- **Theorem 1.6**: for $\mathbf{t} \in \mathbb{R}_{>0}^2$ and any $\Psi$ with
$B(\Psi) = B \in (1, \infty)$, $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) = s_0(B)$. -/
theorem dimH_weightedLurothSet_pair_eq {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) {Ψ : ℕ → ℝ} (hΨ : lowerGrowthRate Ψ = ENNReal.ofReal B) :
    dimH (weightedLurothSet t Ψ) = ENNReal.ofReal (pairDimRoot t B) :=
  le_antisymm (dimH_weightedLurothSet_pair_le ht hB hΨ)
    (pairDimRoot_le_dimH_weightedLurothSet ht hB hΨ)

/-- **Theorem 1.6 (`\label{TEO:03}`, unique-root characterization)**: for
$\mathbf{t} \in \mathbb{R}_{>0}^2$ and any $\Psi$ with $B(\Psi) = B \in (1, \infty)$,
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi)$ equals the unique positive solution of
$\sum_{d=2}^{\infty} \frac{1}{d^s (d - 1)^s B^{f_{t_0, t_1}(s)}} = 1$ (in both
$\mathbb{R}_{\ge 0}^\infty$ and real `tsum` forms). -/
theorem dimH_weightedLurothSet_pair_eq_unique {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) {Ψ : ℕ → ℝ} (hΨ : lowerGrowthRate Ψ = ENNReal.ofReal B) :
    (∃! s : ℝ, 0 < s ∧ infinitePressure t B s = 1) ∧
    (∀ s : ℝ, 0 < s → infinitePressure t B s = 1 →
      dimH (weightedLurothSet t Ψ) = ENNReal.ofReal s) ∧
    (∃! s : ℝ, 0 < s ∧
      (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) *
        B ^ (twoWeightExp (t 0) (t 1) s))) = 1) ∧
    (∀ s : ℝ, 0 < s →
      (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) *
        B ^ (twoWeightExp (t 0) (t 1) s))) = 1 →
      dimH (weightedLurothSet t Ψ) = ENNReal.ofReal s) := by
  have huniq_enn := (existsUnique_pairDimRoot ht hB).1
  have huniq_real : ∃! s : ℝ, 0 < s ∧
      (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) *
        B ^ (twoWeightExp (t 0) (t 1) s))) = 1 :=
    existsUnique_tsum_genInfPressureRoot hB
      ((strictMonoOn_twoWeightExp (ht 0) (ht 1)).mono Set.Ioi_subset_Ici_self)
      ((continuousOn_twoWeightExp (ht 0) (ht 1)).mono Set.Ioi_subset_Ici_self)
      fun _ hs ↦ twoWeightExp_pos (ht 0) (ht 1) hs
  have hdim := dimH_weightedLurothSet_pair_eq ht hB hΨ
  refine ⟨huniq_enn, fun s hs_pos hs_eq ↦ ?_, huniq_real, fun s hs_pos hs_eq ↦ ?_⟩
  · have hr := huniq_enn.unique ⟨hs_pos, hs_eq⟩
      ⟨by linarith [(half_lt_pairDimRoot_and_lt_one ht hB).1], infinitePressure_pairDimRoot ht hB⟩
    rwa [hr]
  · have hr := huniq_real.unique ⟨hs_pos, hs_eq⟩
      ⟨by linarith [(half_lt_pairDimRoot_and_lt_one ht hB).1], tsum_pairDimRoot_eq_one ht hB⟩
    rwa [hr]

/-! ### 2. Theorem 1.3 (`\label{TEO:QZ:L}`, Tan–Zhou): Repaired Formula and $B^{2s}$ Refutation -/

/-- The unweighted consecutive-product Lüroth limsup set
$\mathcal{E}_{(1, 1)}(\Psi) = \{x \in (0, 1] \mid d_n(x) d_{n+1}(x) \ge \Psi(n)
\text{ for infinitely many } n \ge 1\}$. -/
def pairOneOneLurothSet (Ψ : ℕ → ℝ) : Set ℝ :=
  weightedLurothSet ![1, 1] Ψ

theorem pairOneOneLurothSet_def (Ψ : ℕ → ℝ) :
    pairOneOneLurothSet Ψ = weightedLurothSet ![1, 1] Ψ := by rfl

@[simp, grind =] theorem mem_pairOneOneLurothSet_iff {Ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ pairOneOneLurothSet Ψ ↔
      x ∈ Set.Ioc 0 1 ∧
        {n : ℕ | 1 ≤ n ∧
          Ψ n ≤ (lurothDigit n x : ℝ) * (lurothDigit (n + 1) x : ℝ)}.Infinite := by
  simp [pairOneOneLurothSet_def, mem_weightedLurothSet_iff, Fin.prod_univ_two]

/-- On $[0, 1]$, the symmetric two-weight exponent satisfies $f_{1, 1}(s) = s^2$. -/
theorem twoWeightExp_one_one_eq_sq {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    twoWeightExp 1 1 s = s ^ 2 := by
  rw [twoWeightExp_def, div_one, div_one, show s + (1 - s) = 1 by ring, max_eq_left hs.2]
  ring

private lemma sq_strictMono_Ioi : StrictMonoOn (fun s : ℝ ↦ s ^ 2) (Set.Ioi 0) :=
  fun _ hx _ _ hxy ↦ sq_lt_sq' (by linarith [Set.mem_Ioi.mp hx]) hxy

private lemma sq_cont_Ioi : ContinuousOn (fun s : ℝ ↦ s ^ 2) (Set.Ioi 0) :=
  (continuous_pow 2).continuousOn

private lemma sq_pos_Ioi : ∀ s : ℝ, 0 < s → 0 < s ^ 2 := fun _ hs ↦ sq_pos_of_pos hs

private lemma twoMul_strictMono_Ioi : StrictMonoOn (fun s : ℝ ↦ 2 * s) (Set.Ioi 0) :=
  fun _ _ _ _ hxy ↦ by linarith

private lemma twoMul_cont_Ioi : ContinuousOn (fun s : ℝ ↦ 2 * s) (Set.Ioi 0) :=
  (continuous_const.mul continuous_id).continuousOn

private lemma twoMul_pos_Ioi : ∀ s : ℝ, 0 < s → 0 < 2 * s := fun _ hs ↦ by linarith

/-- The unique positive solution of $\sum_{d=2}^{\infty} \frac{1}{d^s (d - 1)^s B^{s^2}} = 1$
coincides with `pairDimRoot ![1, 1] B` for every $B > 1$. -/
theorem genInfPressureRoot_sq_eq_pairDimRoot_one_one {B : ℝ} (hB : 1 < B) :
    genInfPressureRoot B (fun s ↦ s ^ 2) = pairDimRoot ![1, 1] B := by
  have ht : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨h1, h2⟩ := half_lt_pairDimRoot_and_lt_one ht hB
  have heq : genInfinitePressure B (fun s ↦ s ^ 2) (pairDimRoot ![1, 1] B) = 1 := by
    have hinf := infinitePressure_pairDimRoot ht hB
    rw [infinitePressure_def, genInfinitePressure_def] at hinf
    rw [genInfinitePressure_def]
    simpa [twoWeightExp_one_one_eq_sq ⟨by linarith, h2.le⟩] using hinf
  exact (genInfPressureRoot_eq_of_eq_one hB sq_strictMono_Ioi sq_cont_Ioi sq_pos_Ioi heq).symm

/-- Existence and uniqueness of the positive root of the repaired Tan–Zhou pressure equation
$\sum_{d=2}^{\infty} \frac{1}{B^{s^2} d^s (d - 1)^s} = 1$ for $B > 1$, agreeing with
`pairDimRoot ![1, 1] B`. -/
theorem existsUnique_tanZhou_repaired_root {B : ℝ} (hB : 1 < B) :
    (∃! s : ℝ, 0 < s ∧ genInfinitePressure B (fun ρ ↦ ρ ^ 2) s = 1) ∧
    (∃! s : ℝ, 0 < s ∧
      (∑' d : ℕ, 1 / (B ^ (s ^ 2) * ((d + 2 : ℕ) : ℝ) ^ s * ((d + 1 : ℕ) : ℝ) ^ s)) = 1) ∧
    (∑' d : ℕ, 1 / (B ^ ((pairDimRoot ![1, 1] B) ^ 2) *
      ((d + 2 : ℕ) : ℝ) ^ (pairDimRoot ![1, 1] B) *
      ((d + 1 : ℕ) : ℝ) ^ (pairDimRoot ![1, 1] B))) = 1 := by
  have h1 := existsUnique_genInfPressureRoot hB sq_strictMono_Ioi sq_cont_Ioi sq_pos_Ioi
  have h2 := existsUnique_tsum_genInfPressureRoot hB sq_strictMono_Ioi sq_cont_Ioi sq_pos_Ioi
  have hroot := genInfPressureRoot_sq_eq_pairDimRoot_one_one hB
  have hcomm : ∀ s : ℝ,
      (∑' d : ℕ, 1 / (B ^ (s ^ 2) * ((d + 2 : ℕ) : ℝ) ^ s * ((d + 1 : ℕ) : ℝ) ^ s)) =
      (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) * B ^ (s ^ 2))) :=
    fun s ↦ tsum_congr fun _ ↦ by ring
  refine ⟨h1, ?_, ?_⟩
  · simp_rw [hcomm]
    exact h2
  · rw [hcomm, ← hroot]
    exact tsum_genInfPressureRoot_eq_one hB sq_strictMono_Ioi sq_cont_Ioi sq_pos_Ioi

/-- **Repaired Theorem 1.3 (`\label{TEO:QZ:L}`, $B = 1$)**: if $B(\Psi) = 1$, then
$\dim_{\mathrm{H}} \mathcal{E}_{(1, 1)}(\Psi) = 1$. -/
theorem dimH_pairOneOneLurothSet_eq_one_of_lowerGrowthRate_eq_one {Ψ : ℕ → ℝ}
    (hB : lowerGrowthRate Ψ = 1) :
    dimH (pairOneOneLurothSet Ψ) = 1 :=
  dimH_weightedLurothSet_eq_one_of_lowerGrowthRate_eq_one
    (fun i ↦ by fin_cases i <;> norm_num) hB

/-- **Repaired Theorem 1.3 (`\label{TEO:QZ:L}`, $1 < B < \infty$)**: if
$B(\Psi) = B \in (1, \infty)$, then $\dim_{\mathrm{H}} \mathcal{E}_{(1, 1)}(\Psi)$ equals the
unique positive solution `pairDimRoot ![1, 1] B` of
$\sum_{d=2}^{\infty} \frac{1}{B^{s^2} d^s (d - 1)^s} = 1$. -/
theorem dimH_pairOneOneLurothSet_eq_of_lowerGrowthRate_eq_ofReal {Ψ : ℕ → ℝ} {B : ℝ}
    (hB1 : 1 < B) (hB : lowerGrowthRate Ψ = ENNReal.ofReal B) :
    dimH (pairOneOneLurothSet Ψ) = ENNReal.ofReal (pairDimRoot ![1, 1] B) :=
  dimH_weightedLurothSet_pair_eq (fun i ↦ by fin_cases i <;> norm_num) hB1 hB

/-- **Repaired Theorem 1.3 (`\label{TEO:QZ:L}`, $B = \infty$, unified form)**: if
$B(\Psi) = \infty$, then $\dim_{\mathrm{H}} \mathcal{E}_{(1, 1)}(\Psi) = (b(\Psi) + 1)^{-1}$. -/
theorem dimH_pairOneOneLurothSet_eq_of_lowerGrowthRate_eq_top {Ψ : ℕ → ℝ}
    (hB : lowerGrowthRate Ψ = ⊤) :
    dimH (pairOneOneLurothSet Ψ) = (lowerIteratedGrowthRate Ψ + 1)⁻¹ :=
  dimH_weightedLurothSet_eq_of_lowerGrowthRate_eq_top (fun i ↦ by fin_cases i <;> norm_num) hB

/-- **Repaired Theorem 1.3 (`\label{TEO:QZ:L}`, $B = \infty$, $b = 1$)**:
$\dim_{\mathrm{H}} \mathcal{E}_{(1, 1)}(\Psi) = \frac{1}{2}$. -/
theorem dimH_pairOneOneLurothSet_eq_half_of_top_one {Ψ : ℕ → ℝ}
    (hB : lowerGrowthRate Ψ = ⊤) (hb : lowerIteratedGrowthRate Ψ = 1) :
    dimH (pairOneOneLurothSet Ψ) = ENNReal.ofReal (1 / 2) :=
  dimH_weightedLurothSet_eq_half_of_top_one (fun i ↦ by fin_cases i <;> norm_num) hB hb

/-- **Repaired Theorem 1.3 (`\label{TEO:QZ:L}`, $B = \infty$, $1 < b < \infty$)**:
$\dim_{\mathrm{H}} \mathcal{E}_{(1, 1)}(\Psi) = \frac{1}{b + 1}$. -/
theorem dimH_pairOneOneLurothSet_eq_of_top_ofReal {Ψ : ℕ → ℝ} {b : ℝ}
    (hB : lowerGrowthRate Ψ = ⊤) (hb1 : 1 < b) (hb : lowerIteratedGrowthRate Ψ = ENNReal.ofReal b) :
    dimH (pairOneOneLurothSet Ψ) = ENNReal.ofReal (1 / (b + 1)) :=
  dimH_weightedLurothSet_eq_of_top_ofReal (fun i ↦ by fin_cases i <;> norm_num) hB hb1 hb

/-- **Repaired Theorem 1.3 (`\label{TEO:QZ:L}`, $B = \infty$, $b = \infty$)**:
$\dim_{\mathrm{H}} \mathcal{E}_{(1, 1)}(\Psi) = 0$. -/
theorem dimH_pairOneOneLurothSet_eq_zero_of_top_top {Ψ : ℕ → ℝ}
    (hB : lowerGrowthRate Ψ = ⊤) (hb : lowerIteratedGrowthRate Ψ = ⊤) :
    dimH (pairOneOneLurothSet Ψ) = 0 :=
  dimH_weightedLurothSet_eq_zero_of_top_top (fun i ↦ by fin_cases i <;> norm_num) hB hb

private lemma singlePressureRoot_sq_eq_genInfPressureRoot_twoMul {B : ℝ} (hB : 1 < B) :
    singlePressureRoot (B ^ 2) = genInfPressureRoot B (fun s ↦ 2 * s) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have heq : ∀ s : ℝ,
      genInfinitePressure B (fun ρ ↦ 2 * ρ) s = genInfinitePressure (B ^ 2) id s := fun s ↦ by
    rw [genInfinitePressure_def, genInfinitePressure_def]
    congr 1 with d
    have hpow : B ^ (2 * s) = (B ^ 2) ^ (id s) := by
      rw [id_eq, show (B ^ 2 : ℝ) = B ^ ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← Real.rpow_natCast B 2, ← Real.rpow_mul hB0.le]
      norm_cast
    rw [hpow]
  rw [singlePressureRoot_def]
  have hB2 : 1 < B ^ 2 := by nlinarith
  have hsol : genInfinitePressure B (fun ρ ↦ 2 * ρ) (genInfPressureRoot (B ^ 2) id) = 1 := by
    rw [heq]
    exact (genInfPressureRoot_spec hB2 (fun _ _ _ _ h ↦ h) continuous_id.continuousOn
      fun _ hs ↦ hs).2.2
  exact genInfPressureRoot_eq_of_eq_one hB twoMul_strictMono_Ioi twoMul_cont_Ioi twoMul_pos_Ioi
    hsol

/-- For every $B > 1$, the unique positive solution `singlePressureRoot (B ^ 2)` of the literal
$B^{2s}$ equation in Theorem 1.3 is strictly smaller than the true dimension
root `pairDimRoot ![1, 1] B`. -/
theorem singlePressureRoot_sq_lt_pairDimRoot_one_one {B : ℝ} (hB : 1 < B) :
    singlePressureRoot (B ^ 2) < pairDimRoot ![1, 1] B := by
  have ht : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hB0 : 0 < B := zero_lt_one.trans hB
  let s₀ : ℝ := pairDimRoot ![1, 1] B
  obtain ⟨hs₀_half, hs₀_lt1⟩ := half_lt_pairDimRoot_and_lt_one ht hB
  have hs₀_pos : 0 < s₀ := by linarith
  have hsq_lt : s₀ ^ 2 < 2 * s₀ := by nlinarith
  have hP_lt1 : genInfinitePressure B (fun s ↦ 2 * s) s₀ < 1 := by
    have hlt_pow : B ^ (s₀ ^ 2) < B ^ (2 * s₀) := Real.rpow_lt_rpow_of_exponent_lt hB hsq_lt
    have hP0 := (existsUnique_tanZhou_repaired_root hB).2.2
    have hZ_eq : (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s₀ * (((d + 1 : ℕ) : ℝ) ^ s₀) *
        B ^ (s₀ ^ 2))) = 1 :=
      (tsum_congr fun _ ↦ by dsimp [s₀]; ring).trans hP0
    have hterm_le : ∀ d : ℕ,
        1 / (((d + 2 : ℕ) : ℝ) ^ s₀ * (((d + 1 : ℕ) : ℝ) ^ s₀) * B ^ (2 * s₀)) ≤
          1 / (((d + 2 : ℕ) : ℝ) ^ s₀ * (((d + 1 : ℕ) : ℝ) ^ s₀) * B ^ (s₀ ^ 2)) := fun d ↦
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hlt_pow.le (by positivity))
    have hsum1 := summable_genInfinitePressureTerm hB0 (fun s ↦ 2 * s) hs₀_half
    have hsum2 := summable_genInfinitePressureTerm hB0 (fun s ↦ s ^ 2) hs₀_half
    have hlt_tsum : (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s₀ * (((d + 1 : ℕ) : ℝ) ^ s₀) *
        B ^ (2 * s₀))) < 1 := by
      refine lt_of_lt_of_eq (hsum1.tsum_lt_tsum (i := 0) hterm_le ?_ hsum2) hZ_eq
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      exact mul_lt_mul_of_pos_left hlt_pow (by positivity)
    rw [genInfinitePressure_eq_ofReal_tsum hB0 (fun s ↦ 2 * s) hs₀_half]
    exact ENNReal.ofReal_lt_one.2 hlt_tsum
  rw [singlePressureRoot_sq_eq_genInfPressureRoot_twoMul hB]
  exact (genInfPressureRoot_lt_iff hB twoMul_strictMono_Ioi twoMul_cont_Ioi twoMul_pos_Ioi).2 hP_lt1

/-- **Refutation of literal Theorem 1.3 (`\label{TEO:QZ:L}`, lines 120–134 of
`arXiv:2306.06886v1`)**: at $B = 2$ and $\Psi(n) = 2^n$, we have $B(\Psi) = 2$, and the unique
positive solution $t$ of the literal $B^{2s}$ equation satisfies
`ENNReal.ofReal t < dimH (pairOneOneLurothSet Ψ)`, so `dimH (pairOneOneLurothSet Ψ) ≠
ENNReal.ofReal t`. -/
theorem not_literalTanZhouTheorem :
    let Ψ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    lowerGrowthRate Ψ = ENNReal.ofReal 2 ∧
    (∃! s : ℝ, 0 < s ∧
      (∑' d : ℕ, 1 / ((2 : ℝ) ^ (2 * s) * ((d + 2 : ℕ) : ℝ) ^ s *
        ((d + 1 : ℕ) : ℝ) ^ s)) = 1) ∧
    ∀ s : ℝ, 0 < s →
      (∑' d : ℕ, 1 / ((2 : ℝ) ^ (2 * s) * ((d + 2 : ℕ) : ℝ) ^ s *
        ((d + 1 : ℕ) : ℝ) ^ s)) = 1 →
      ENNReal.ofReal s < dimH (pairOneOneLurothSet Ψ) ∧
        dimH (pairOneOneLurothSet Ψ) ≠ ENNReal.ofReal s := by
  intro Ψ
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hΨ : lowerGrowthRate Ψ = ENNReal.ofReal 2 := lowerGrowthRate_pow two_pos
  have hcomm : ∀ s : ℝ,
      (∑' d : ℕ, 1 / ((2 : ℝ) ^ (2 * s) * ((d + 2 : ℕ) : ℝ) ^ s * ((d + 1 : ℕ) : ℝ) ^ s)) =
      (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) * (2 : ℝ) ^ (2 * s))) :=
    fun s ↦ tsum_congr fun _ ↦ by ring
  have huniq := existsUnique_tsum_genInfPressureRoot h2 twoMul_strictMono_Ioi twoMul_cont_Ioi
    twoMul_pos_Ioi
  have huniq' : ∃! s : ℝ, 0 < s ∧
      (∑' d : ℕ, 1 / ((2 : ℝ) ^ (2 * s) * ((d + 2 : ℕ) : ℝ) ^ s *
        ((d + 1 : ℕ) : ℝ) ^ s)) = 1 := by
    simp_rw [hcomm]
    exact huniq
  refine ⟨hΨ, huniq', fun s hs_pos hs_eq ↦ ?_⟩
  have hs_root : s = genInfPressureRoot 2 (fun ρ ↦ 2 * ρ) := by
    refine huniq.unique ⟨hs_pos, by rwa [← hcomm]⟩ ⟨?_, ?_⟩
    · linarith [(genInfPressureRoot_spec h2 twoMul_strictMono_Ioi twoMul_cont_Ioi twoMul_pos_Ioi).1]
    · exact tsum_genInfPressureRoot_eq_one h2 twoMul_strictMono_Ioi twoMul_cont_Ioi twoMul_pos_Ioi
  have hlt : s < pairDimRoot ![1, 1] 2 := by
    rw [hs_root, ← singlePressureRoot_sq_eq_genInfPressureRoot_twoMul h2]
    exact singlePressureRoot_sq_lt_pairDimRoot_one_one h2
  have hdim := dimH_pairOneOneLurothSet_eq_of_lowerGrowthRate_eq_ofReal h2 hΨ
  have ht11 : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hpos_pair : 0 < pairDimRoot ![1, 1] 2 := by
    linarith [(half_lt_pairDimRoot_and_lt_one ht11 h2).1]
  have henn : ENNReal.ofReal s < dimH (pairOneOneLurothSet Ψ) := by
    rw [hdim]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_pair).2 hlt
  exact ⟨henn, henn.ne'⟩

/-! ### 3. Section 6 (`m = 1, 2`) Specializations of Repaired Conjecture 6.1 -/

private lemma lowerGrowthRate_congr' {Ψ₁ Ψ₂ : ℕ → ℝ} (h : Ψ₁ =ᶠ[atTop] Ψ₂) :
    lowerGrowthRate Ψ₁ = lowerGrowthRate Ψ₂ := by
  rw [lowerGrowthRate_def, lowerGrowthRate_def, lowerGrowthLog_def, lowerGrowthLog_def]
  congr 1
  refine Filter.liminf_congr ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with k hk
  rw [hk]

private lemma weightedLurothSet_congr' {m : ℕ} (t : Fin m → ℝ) {Ψ₁ Ψ₂ : ℕ → ℝ}
    (h : Ψ₁ =ᶠ[atTop] Ψ₂) : weightedLurothSet t Ψ₁ = weightedLurothSet t Ψ₂ := by
  ext x
  simp only [mem_weightedLurothSet_iff_frequently]
  exact and_congr_right fun _ ↦ Filter.frequently_congr (h.mono fun _ hn ↦ by rw [hn])

/-- Specialization of the repaired Section 6 BHKW pressure equation to $m = 1$ (`Fin 1`):
for $t \in \mathbb{R}_{>0}^1$, $B > 1$, and $B(\Psi) = B$,
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi)$ equals the unique positive root of
`genInfinitePressure B (bhkwWeightExp t) s = 1`. -/
theorem dimH_weightedLurothSet_bhkw_fin_one (t : Fin 1 → ℝ) (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) {Ψ : ℕ → ℝ} (hΨ : lowerGrowthRate Ψ = ENNReal.ofReal B) :
    (∃! s : ℝ, 0 < s ∧ genInfinitePressure B (bhkwWeightExp t) s = 1) ∧
      ∀ s : ℝ, 0 < s → genInfinitePressure B (bhkwWeightExp t) s = 1 →
        dimH (weightedLurothSet t Ψ) = ENNReal.ofReal s := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hf_eq : bhkwWeightExp t = fun s : ℝ ↦ s / t 0 := by ext s; exact bhkwWeightExp_one t s
  have hf_mono : StrictMonoOn (bhkwWeightExp t) (Set.Ioi 0) := by
    rw [hf_eq]; exact fun _ _ _ _ hxy ↦ div_lt_div_of_pos_right hxy (ht 0)
  have hf_cont : ContinuousOn (bhkwWeightExp t) (Set.Ioi 0) := by
    rw [hf_eq]; exact continuousOn_id.div_const (t 0)
  have hf_pos : ∀ s > 0, 0 < bhkwWeightExp t s := by
    rw [hf_eq]; exact fun _ hs ↦ div_pos hs (ht 0)
  have huniq := existsUnique_genInfPressureRoot hB hf_mono hf_cont hf_pos
  have hev_pos : ∀ᶠ n in atTop, 0 < Ψ n := by
    have hlt : ENNReal.ofReal 1 < lowerGrowthRate Ψ := by
      rw [hΨ, ENNReal.ofReal_lt_ofReal_iff hB0]; exact hB
    exact (eventually_pow_lt_of_lt_lowerGrowthRate zero_lt_one hlt).mono fun n hn ↦
      zero_lt_one.trans (by simpa using hn)
  let Ψ' : ℕ → ℝ := fun n ↦ if 0 < Ψ n then Ψ n else 1
  have hΨ'_pos : ∀ n ≥ 1, 0 < Ψ' n := fun n _ ↦ by
    dsimp [Ψ']; split_ifs with h <;> [exact h; exact zero_lt_one]
  have hΨ'_eq : Ψ' =ᶠ[atTop] Ψ := hev_pos.mono fun n hn ↦ by simp [Ψ', hn]
  have hB' : lowerGrowthRate Ψ' = ENNReal.ofReal B := (lowerGrowthRate_congr' hΨ'_eq).trans hΨ
  have hB1_gt : 1 < B ^ (1 / t 0) := Real.one_lt_rpow hB (div_pos zero_lt_one (ht 0))
  have hB_rpow : lowerGrowthRate (fun n ↦ (Ψ' n) ^ (1 / t 0)) = ENNReal.ofReal (B ^ (1 / t 0)) := by
    rw [lowerGrowthRate_rpow hΨ'_pos (div_pos zero_lt_one (ht 0)), hB',
      ENNReal.ofReal_rpow_of_pos hB0]
  have hset_eq : weightedLurothSet t Ψ' = lurothLimsupSet (fun n ↦ (Ψ' n) ^ (1 / t 0)) := by
    ext x
    rw [mem_weightedLurothSet_iff, mem_lurothLimsupSet_iff]
    refine and_congr_right fun _ ↦ ?_
    have hs_eq : {n : ℕ | 1 ≤ n ∧ Ψ' n ≤ ∏ i : Fin 1, (lurothDigit (n + i.1) x : ℝ) ^ (t i)} =
        {n : ℕ | 1 ≤ n ∧ (Ψ' n) ^ (1 / t 0) ≤ (lurothDigit n x : ℝ)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Fin.prod_univ_one, Fin.val_zero, add_zero]
      refine and_congr_right fun hn1 ↦ ?_
      have hΨn : 0 < Ψ' n := hΨ'_pos n hn1
      have hdn : 0 ≤ (lurothDigit n x : ℝ) := Nat.cast_nonneg _
      constructor
      · intro hle
        have h1 := Real.rpow_le_rpow hΨn.le hle (div_nonneg zero_le_one (ht 0).le)
        rwa [← Real.rpow_mul hdn, mul_one_div_cancel (ht 0).ne', Real.rpow_one] at h1
      · intro hle
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hΨn.le _) hle (ht 0).le
        rwa [← Real.rpow_mul hΨn.le, one_div_mul_cancel (ht 0).ne', Real.rpow_one] at h1
    rw [hs_eq]
  have hdim_eq :
      dimH (weightedLurothSet t Ψ) = ENNReal.ofReal (singlePressureRoot (B ^ (1 / t 0))) := by
    rw [← weightedLurothSet_congr' t hΨ'_eq, hset_eq]
    exact dimH_lurothLimsupSet_eq_singlePressureRoot_of_ofReal hB1_gt hB_rpow
  refine ⟨huniq, fun s hs_pos hs_eq ↦ ?_⟩
  have hP_eq : genInfinitePressure (B ^ (1 / t 0)) id s = 1 := by
    rw [← hs_eq, genInfinitePressure_def, genInfinitePressure_def]
    congr 1 with d
    rw [hf_eq, id_eq, ← Real.rpow_mul hB0.le, one_div_mul_eq_div]
  have hs_eq_root : s = singlePressureRoot (B ^ (1 / t 0)) := by
    rw [singlePressureRoot_def]
    exact genInfPressureRoot_eq_of_eq_one hB1_gt (fun _ _ _ _ h ↦ h) continuous_id.continuousOn
      (fun _ hr ↦ hr) hP_eq
  rw [hs_eq_root, hdim_eq]

/-- Specialization of the repaired Section 6 BHKW pressure equation to $m = 2$ (`Fin 2`):
for $\mathbf{t} \in \mathbb{R}_{>0}^2$, $B > 1$, and $B(\Psi) = B$,
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi)$ equals the unique positive root of
`genInfinitePressure B (bhkwWeightExp t) s = 1`. -/
theorem dimH_weightedLurothSet_bhkw_fin_two (t : Fin 2 → ℝ) (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) {Ψ : ℕ → ℝ} (hΨ : lowerGrowthRate Ψ = ENNReal.ofReal B) :
    (∃! s : ℝ, 0 < s ∧ genInfinitePressure B (bhkwWeightExp t) s = 1) ∧
      ∀ s : ℝ, 0 < s → genInfinitePressure B (bhkwWeightExp t) s = 1 →
        dimH (weightedLurothSet t Ψ) = ENNReal.ofReal s := by
  have hcongr : ∀ s : ℝ, 0 < s →
      genInfinitePressure B (bhkwWeightExp t) s = infinitePressure t B s := fun s hs ↦ by
    rw [infinitePressure_def, genInfinitePressure_def, genInfinitePressure_def,
      bhkwWeightExp_two ht hs]
  obtain ⟨huniq, hdim, _, _⟩ := dimH_weightedLurothSet_pair_eq_unique ht hB hΨ
  refine ⟨?_, fun s hs_pos hs_eq ↦ hdim s hs_pos ((hcongr s hs_pos).symm.trans hs_eq)⟩
  obtain ⟨r, ⟨hr_pos, hr_eq⟩, hr_uniq⟩ := huniq
  refine ⟨r, ⟨hr_pos, (hcongr r hr_pos).trans hr_eq⟩, fun s ⟨hs_pos, hs_eq⟩ ↦ ?_⟩
  exact hr_uniq s ⟨hs_pos, (hcongr s hs_pos).symm.trans hs_eq⟩

/-! ### 4. Source Display Refutations (Sections 5.2 & 5.2.4) -/

/-- Refutation of the transposed balance equation $f_{t_0, t_1}(s) \log A = f_{t_0}(s) \log B$ in
Section 5.2 (line 1185 of `arXiv:2306.06886v1`): for $t_0, t_1 > 0$, $B > 1$, and $s \in (0, 1)$,
solving $f_{t_0, t_1}(s) \log A = \frac{s}{t_0} \log B$ forces $B < A$, contradicting
$1 < A < B$. -/
theorem lt_of_transposed_balance_eq {t₀ t₁ s B A : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hB : 1 < B) (hA : 0 < A)
    (heq : twoWeightExp t₀ t₁ s * Real.log A = (s / t₀) * Real.log B) :
    B < A := by
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have hf_pos : 0 < twoWeightExp t₀ t₁ s := twoWeightExp_pos ht₀ ht₁ hs₀
  have hf_lt : twoWeightExp t₀ t₁ s < s / t₀ := twoWeightExp_lt_div_left ht₀ ht₁ hs₀ hs₁
  have hlog_lt : Real.log B < Real.log A := by
    by_contra hle; push Not at hle
    have hmul_le : twoWeightExp t₀ t₁ s * Real.log A ≤ twoWeightExp t₀ t₁ s * Real.log B :=
      mul_le_mul_of_nonneg_left hle hf_pos.le
    have hmul_lt : twoWeightExp t₀ t₁ s * Real.log B < (s / t₀) * Real.log B :=
      mul_lt_mul_of_pos_right hf_lt hlogB
    linarith
  exact (Real.log_lt_log_iff (zero_lt_one.trans hB) hA).1 hlog_lt

/-- Refutation of the duplicated left endpoint $\alpha_0^{n_k} A^{n_k / t_0} \le d_{n_k} \le
2 \alpha_0^{n_k}$ in Section 5.2.4 (line 1225 of `arXiv:2306.06886v1`): whenever
$\alpha_0 = A^{1 / t_0}$ and $2 < \alpha_0^{n_k}$, no real number $d$ satisfies
$\alpha_0^{n_k} A^{n_k / t_0} \le d \le 2 \alpha_0^{n_k}$. -/
theorem empty_cantorDigit_of_duplicated_alpha0_pow {A t₀ : ℝ} (hA : 0 < A) (_ht₀ : t₀ ≠ 0)
    {n : ℕ} (hgt : 2 < (A ^ (1 / t₀)) ^ n) :
    ¬ ∃ d : ℝ, (A ^ (1 / t₀)) ^ n * A ^ ((n : ℝ) / t₀) ≤ d ∧ d ≤ 2 * (A ^ (1 / t₀)) ^ n := by
  rintro ⟨d, hlo, hhi⟩
  have hpow : A ^ ((n : ℝ) / t₀) = (A ^ (1 / t₀)) ^ n := by
    rw [← Real.rpow_natCast (A ^ (1 / t₀)) n, ← Real.rpow_mul hA.le, one_div_mul_eq_div]
  have hpos : 0 < (A ^ (1 / t₀)) ^ n := by linarith
  rw [hpow] at hlo
  nlinarith

/-- Refutation of the Section 5.2.1 display (line 1023 of `arXiv:2306.06886v1`) writing
$B^n / d_n^{t_0 / t_1}$ inside the ceiling instead of $(B^n / d_n^{t_0})^{1 / t_1}$: at
$B = 2, n = 1, d_n = 2, t_0 = 1, t_1 = 2$, the two expressions differ ($2 / \sqrt{2} \ne 1$). -/
theorem ceiled_quotient_exponent_ne :
    (2 : ℝ) ^ (1 : ℕ) / (2 : ℝ) ^ ((1 : ℝ) / 2) ≠
      ((2 : ℝ) ^ (1 : ℕ) / (2 : ℝ) ^ (1 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have h2 : ((2 : ℝ) ^ (1 : ℕ) / (2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 2 := by
    rw [pow_one, div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul zero_le_two]
    norm_num
  intro heq
  rw [pow_one, Real.rpow_one, div_self two_ne_zero, Real.one_rpow] at heq
  rw [pow_one] at h2
  rw [heq, one_pow] at h2
  norm_num at h2

private lemma harmonic_two_pow_ge (k : ℕ) :
    (k : ℝ) / 2 ≤ ∑ d ∈ Finset.Icc (2 : ℕ) (2 ^ k), (1 : ℝ) / (d : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (2 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (2 : ℕ) (2 ^ k) ∪ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    have hdisj :
        Disjoint (Finset.Icc (2 : ℕ) (2 ^ k)) (Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1))) :=
      Finset.disjoint_left.2 fun d hd1 hd2 ↦ by
        rw [Finset.mem_Icc] at hd1 hd2; omega
    have htail :
        (1 / 2 : ℝ) ≤ ∑ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ) := by
      have hle : ∀ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)),
          (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (d : ℝ) := fun d hd ↦ by
        have hmem := Finset.mem_Icc.1 hd
        exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < d))
          (by exact_mod_cast hmem.2)
      have hcard : (Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
        rw [Nat.card_Icc]
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      calc (1 / 2 : ℝ) = (2 ^ k : ℝ) * ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
            push_cast; rw [pow_succ]; field_simp
        _ = ∑ _d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)),
              (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_cast
        _ ≤ ∑ d ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum hle
    rw [hsplit, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_one]
    linarith

/-- Refutation of the Section 5.2.1 upper bound (lines 1051–1055 of `arXiv:2306.06886v1`)
when $s (2 - t_0 / t_1) = 1$: for $A = 2, t_0 = 1, t_1 = 2, s = 2/3 \in (1/2, 1)$, the right-hand
factor $\max\{1, A^{n(1 - s(2 - t_0/t_1))/t_0}\}$ equals $1$ for all $n$, whereas
$\sum_{d=2}^{\lfloor A^{n/t_0} \rfloor} d^{-s(2 - t_0/t_1)}$ diverges linearly in $n$. -/
theorem not_bounded_upper_cover_critical_sum :
    let A : ℝ := 2
    let t₀ : ℝ := 1
    let t₁ : ℝ := 2
    let s : ℝ := 2 / 3
    ¬ ∃ C : ℝ, ∀ n : ℕ,
      (∑ d ∈ Finset.Icc 2 ⌊A ^ ((n : ℝ) / t₀)⌋₊,
        (d : ℝ) ^ (-(s * (2 - t₀ / t₁)))) ≤
        C * max 1 (A ^ ((n : ℝ) / t₀ * (1 - s * (2 - t₀ / t₁)))) := by
  intro A t₀ t₁ s ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max C 0)
  have hspec := hC k
  have hexp : s * (2 - t₀ / t₁) = 1 := by dsimp [s, t₀, t₁]; norm_num
  have hfloor : ⌊A ^ ((k : ℝ) / t₀)⌋₊ = 2 ^ k := by
    dsimp [A, t₀]
    rw [div_one, Real.rpow_natCast, show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by norm_cast,
      Nat.floor_natCast]
  have hsum : (∑ d ∈ Finset.Icc (2 : ℕ) (2 ^ k), (d : ℝ) ^ (-(1 : ℝ))) =
      ∑ d ∈ Finset.Icc (2 : ℕ) (2 ^ k), (1 : ℝ) / (d : ℝ) :=
    Finset.sum_congr rfl fun d _ ↦ by rw [Real.rpow_neg_one, one_div]
  rw [hexp, sub_self, mul_zero, Real.rpow_zero, max_self, mul_one, hfloor, hsum] at hspec
  have hge := harmonic_two_pow_ge k
  linarith [le_max_left C 0]

/-! ### 5. Joint Non-Vacuity Benchmarks (Theorems 1.4, 1.5, and 1.6) -/

/-- Joint non-vacuity benchmark for **Theorem 1.4** (convergence half): for
$\mathbf{t} = (1, 1)$ and $\Psi(n) = 2^n$, every hypothesis holds and
$\lambda(\mathcal{E}_{\mathbf{t}}(\Psi)) = 0$. -/
theorem benchmark_theorem_1_4_convergent :
    let t : Fin 2 → ℝ := ![1, 1]
    let Ψ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    (∀ i, 0 < t i) ∧ (∀ n ≥ 1, 0 < Ψ n) ∧
    (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop ∧
    Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1)) ∧
    MeasureTheory.volume (weightedLurothSet t Ψ) = 0 := by
  intro t Ψ
  have ht : ∀ i, 0 < t i := fun i ↦ by fin_cases i <;> dsimp [t] <;> norm_num
  have hΨ_pos : ∀ n ≥ 1, 0 < Ψ n := fun _ _ ↦ by positivity
  have htwo_le : ∀ k : ℕ, (2 : ℝ) ≤ Ψ (k + 1) := fun k ↦ by
    dsimp [Ψ]
    exact_mod_cast (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_pos k) :
      2 ^ 1 ≤ 2 ^ (k + 1))
  have hlim : (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop := by
    rw [one_lt_liminf_ereal_iff_exists_eventually_le]
    refine ⟨2, by norm_num, Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact htwo_le k
  have hmaxT : maxWeight t = 1 := by
    refine le_antisymm ?_ (le_maxWeight t 0)
    obtain ⟨i, hi⟩ := exists_eq_maxWeight t; fin_cases i <;> simp [← hi, t]
  have hcount : maxWeightCount t = 2 := by
    rw [maxWeightCount_eq_iff_forall_eq]; intro i; fin_cases i <;> simp [hmaxT, t]
  have hsum : Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1)) := by
    have hgeom : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
      have h := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).comp_injective Nat.succ_injective
      exact h.congr fun k ↦ by simp [one_div]
    have hbase : Summable (fun k : ℕ ↦ Real.log 2 * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1))) :=
      hgeom.mul_left (Real.log 2)
    refine Summable.of_nonneg_of_le
      (fun k ↦ weightedPsiSeriesTerm_nonneg t (by linarith [htwo_le k])) (fun k ↦ ?_) hbase
    rw [weightedPsiSeriesTerm_def, hcount, hmaxT, show (2 - 1 : ℕ) = 1 from rfl, pow_one, div_one,
      Real.rpow_one]
    have hlog_pow : Real.log ((2 : ℝ) ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) * Real.log 2 :=
      Real.log_pow 2 _
    have hinv : 1 / (2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by simp
    dsimp [Ψ]; rw [hlog_pow, div_eq_mul_inv, ← one_div, hinv]; ring_nf; exact le_rfl
  exact ⟨ht, hΨ_pos, hlim, hsum, volume_weightedLurothSet_eq_zero ht hΨ_pos hlim hsum⟩

/-- Joint non-vacuity benchmark for **Theorem 1.4** (divergence half): for
$\mathbf{t} = (1, 1)$ and $\Psi(n) = n + 2$, every hypothesis holds and
$\lambda(\mathcal{E}_{\mathbf{t}}(\Psi)) = 1$. -/
theorem benchmark_theorem_1_4_divergent :
    let t : Fin 2 → ℝ := ![1, 1]
    let Ψ : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    (∀ i, 0 < t i) ∧ (∀ n ≥ 1, 0 < Ψ n) ∧
    (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop ∧
    ¬ Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1)) ∧
    MeasureTheory.volume (weightedLurothSet t Ψ) = 1 := by
  intro t Ψ
  have ht : ∀ i, 0 < t i := fun i ↦ by fin_cases i <;> dsimp [t] <;> norm_num
  have hΨ_pos : ∀ n ≥ 1, 0 < Ψ n := fun n _ ↦ by dsimp [Ψ]; positivity
  have hlim : (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop := by
    rw [one_lt_liminf_ereal_iff_exists_eventually_le]
    exact ⟨2, by norm_num, Filter.Eventually.of_forall fun n ↦ by dsimp [Ψ]; linarith⟩
  have hmaxT : maxWeight t = 1 := by
    refine le_antisymm ?_ (le_maxWeight t 0)
    obtain ⟨i, hi⟩ := exists_eq_maxWeight t; fin_cases i <;> simp [← hi, t]
  have hcount : maxWeightCount t = 2 := by
    rw [maxWeightCount_eq_iff_forall_eq]; intro i; fin_cases i <;> simp [hmaxT, t]
  have hdiv : ¬ Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1)) := by
    intro hsum
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hharm : Summable (fun k : ℕ ↦ Real.log 2 / ((k + 3 : ℕ) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum
      rw [weightedPsiSeriesTerm_def, hcount, hmaxT, show (2 - 1 : ℕ) = 1 from rfl, pow_one, div_one,
        Real.rpow_one]
      have hge2 : (2 : ℝ) ≤ Ψ (k + 1) := by dsimp [Ψ]; push_cast; linarith
      have hcast : Ψ (k + 1) = ((k + 3 : ℕ) : ℝ) := by dsimp [Ψ]; push_cast; ring
      rw [hcast]
      exact div_le_div_of_nonneg_right (Real.log_le_log two_pos (hcast ▸ hge2)) (by positivity)
    have h2 : Summable (fun n : ℕ ↦ 1 / ((n + 3 : ℕ) : ℝ)) := by
      simpa [div_eq_mul_inv] using (summable_mul_left_iff hlog2.ne').1 hharm
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 3).1 (by simpa using h2))
  exact ⟨ht, hΨ_pos, hlim, hdiv, volume_weightedLurothSet_eq_one ht hΨ_pos hdiv⟩

private lemma lowerGrowthRate_add_two :
    lowerGrowthRate (fun n : ℕ ↦ (n : ℝ) + 2) = 1 := by
  let Ψ : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have hΨ_pos : ∀ n ≥ 1, 0 < Ψ n := fun n _ ↦ by dsimp [Ψ]; positivity
  rw [lowerGrowthRate_eq_one_iff, lowerGrowthLog_eq_liminf_log_div hΨ_pos]
  have hu_tend : Tendsto (fun k : ℕ ↦ Real.log (Ψ (k + 1)) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hhi : Tendsto (fun k : ℕ ↦ 2 * Real.sqrt 3 / Real.sqrt ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop (tendsto_atTop_atTop.mpr fun b ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt (b ^ 2)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hk1 : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k + 1)
      have hsq : b ^ 2 < ((k + 1 : ℕ) : ℝ) := hN.trans_le hk1
      by_cases hb : b ≤ 0
      · exact hb.trans (Real.sqrt_nonneg _)
      · push Not at hb
        exact (Real.lt_sqrt_of_sq_lt hsq).le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Eventually.of_forall fun k ↦ div_nonneg (Real.log_nonneg (by dsimp [Ψ]; linarith))
        (by positivity)) (Eventually.of_forall fun k ↦ ?_)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hΨk_pos : (0 : ℝ) < Ψ (k + 1) := hΨ_pos (k + 1) (Nat.succ_pos k)
    have hsqrt_pos : 0 < Real.sqrt (Ψ (k + 1)) := Real.sqrt_pos.mpr hΨk_pos
    have hlog_eq : Real.log (Ψ (k + 1)) = 2 * Real.log (Real.sqrt (Ψ (k + 1))) := by
      conv_lhs => rw [← Real.sq_sqrt hΨk_pos.le]
      rw [Real.log_pow]; norm_num
    have hlog_le : Real.log (Ψ (k + 1)) ≤ 2 * Real.sqrt (Ψ (k + 1)) := by
      rw [hlog_eq]; linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have h3 : Ψ (k + 1) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
      dsimp [Ψ]; push_cast; linarith
    have hsqrt_le : Real.sqrt (Ψ (k + 1)) ≤ Real.sqrt 3 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt h3
    have hs_ne : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk1_pos).ne'
    calc Real.log (Ψ (k + 1)) / ((k + 1 : ℕ) : ℝ)
        ≤ 2 * (Real.sqrt 3 * Real.sqrt ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hk1_pos.le
      _ = 2 * (Real.sqrt 3 * Real.sqrt ((k + 1 : ℕ) : ℝ)) /
            (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.mul_self_sqrt hk1_pos.le]
      _ = 2 * Real.sqrt 3 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by field_simp [hs_ne]
  have hereal : Tendsto (fun k : ℕ ↦ ((Real.log (Ψ (k + 1)) / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal))
      atTop (𝓝 (0 : EReal)) := by
    have hcomp := (continuous_coe_real_ereal.continuousAt.tendsto (x := (0 : ℝ))).comp hu_tend
    simpa only [EReal.coe_zero, Function.comp_def] using hcomp
  exact hereal.liminf_eq

private lemma sq_le_two_pow_of_four_le {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero => norm_num
  | succ r ih =>
    have h4 : 2 * (4 + r) + 1 ≤ 4 * (4 + r) := by omega
    have hmul : 4 * (4 + r) ≤ (4 + r) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right (4 + r) (by omega)
    have h_step : (4 + (r + 1)) ^ 2 ≤ 2 * (4 + r) ^ 2 := by
      calc (4 + (r + 1)) ^ 2 = (4 + r) ^ 2 + (2 * (4 + r) + 1) := by ring
        _ ≤ (4 + r) ^ 2 + (4 + r) ^ 2 := Nat.add_le_add_left (h4.trans hmul) _
        _ = 2 * (4 + r) ^ 2 := by ring
    calc (4 + (r + 1)) ^ 2 ≤ 2 * (4 + r) ^ 2 := h_step
      _ ≤ 2 * 2 ^ (4 + r) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (4 + (r + 1)) := by ring

private lemma lowerGrowthRate_exp_two_pow :
    lowerGrowthRate (fun n : ℕ ↦ Real.exp ((2 : ℝ) ^ n)) = ⊤ := by
  let Ψ : ℕ → ℝ := fun n ↦ Real.exp ((2 : ℝ) ^ n)
  have hΨ_pos : ∀ n ≥ 1, 0 < Ψ n := fun _ _ ↦ Real.exp_pos _
  rw [lowerGrowthRate_eq_top_iff, lowerGrowthLog_eq_liminf_log_div hΨ_pos]
  have hu_tend : Tendsto (fun k : ℕ ↦ Real.log (Ψ (k + 1)) / ((k + 1 : ℕ) : ℝ))
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine ⟨max 3 N, fun k hk ↦ ?_⟩
    have hk3 : 4 ≤ k + 1 := by have := le_max_left 3 N; omega
    have hkN : N ≤ k + 1 := by have := le_max_right 3 N; omega
    have hsq : (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast sq_le_two_pow_of_four_le hk3
    have hdiv : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      simpa [sq] using hsq
    have hlog_eq : Real.log (Ψ (k + 1)) = (2 : ℝ) ^ (k + 1) := by dsimp [Ψ]; rw [Real.log_exp]
    rw [hlog_eq]
    exact (hN.le.trans (by exact_mod_cast hkN)).trans hdiv
  have hereal : Tendsto (fun k : ℕ ↦ ((Real.log (Ψ (k + 1)) / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal))
      atTop (𝓝 (⊤ : EReal)) :=
    EReal.tendsto_coe_atTop.comp hu_tend
  exact hereal.liminf_eq

/-- Joint non-vacuity benchmark for **Theorem 1.5** ($B = 1$ and $B = \infty$, $b = 2$): for
$\mathbf{t} = (1, 2)$, $\Psi_1(n) = n + 2$ satisfies $B(\Psi_1) = 1$ and
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi_1) = 1$, while $\Psi_2(n) = \exp(2^n)$ satisfies
$B(\Psi_2) = \infty$, $b(\Psi_2) = 2$, and $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi_2)
= 1 / 3$. -/
theorem benchmark_theorem_1_5 :
    let t : Fin 2 → ℝ := ![1, 2]
    let Ψ₁ : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    let Ψ₂ : ℕ → ℝ := fun n ↦ Real.exp ((2 : ℝ) ^ n)
    (∀ i, 0 < t i) ∧
    lowerGrowthRate Ψ₁ = 1 ∧ dimH (weightedLurothSet t Ψ₁) = 1 ∧
    lowerGrowthRate Ψ₂ = ⊤ ∧ lowerIteratedGrowthRate Ψ₂ = ENNReal.ofReal 2 ∧
    dimH (weightedLurothSet t Ψ₂) = ENNReal.ofReal (1 / 3) := by
  intro t Ψ₁ Ψ₂
  have ht : ∀ i, 0 < t i := fun i ↦ by fin_cases i <;> dsimp [t] <;> norm_num
  have hB₁ : lowerGrowthRate Ψ₁ = 1 := lowerGrowthRate_add_two
  have hB₂ : lowerGrowthRate Ψ₂ = ⊤ := lowerGrowthRate_exp_two_pow
  have hb₂ : lowerIteratedGrowthRate Ψ₂ = ENNReal.ofReal 2 := by
    rw [lowerIteratedGrowthRate_eq_ofReal_iff two_pos,
      lowerIteratedGrowthLog_eq_liminf_log_log_div hB₂]
    have hconst : (fun k : ℕ ↦
        ((Real.log (Real.log (Ψ₂ (k + 1))) / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal)) =
        fun _ ↦ (Real.log 2 : EReal) := by
      ext k
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [Ψ₂]
      rw [Real.log_exp, Real.log_pow, mul_div_cancel_left₀ _ hk]
    rw [hconst, Filter.liminf_const]
  refine ⟨ht, hB₁, dimH_weightedLurothSet_eq_one_of_lowerGrowthRate_eq_one ht hB₁, hB₂, hb₂, ?_⟩
  simpa [show (1 : ℝ) / (2 + 1) = 1 / 3 by norm_num] using
    dimH_weightedLurothSet_eq_of_top_ofReal ht hB₂ one_lt_two hb₂

/-- Joint non-vacuity benchmark for **Theorem 1.6** across both lower-bound regimes:
(1) Case 1 holds for $\mathbf{t} = (1, 100)$, $B = 2$, $\Psi(n) = 2^n$;
(2) Case 2 holds for $\mathbf{t} = (1, 1)$, $B = 2$, $\Psi(n) = 2^n$. -/
theorem benchmark_theorem_1_6_cases :
    let t₁ : Fin 2 → ℝ := ![1, 100]
    let t₂ : Fin 2 → ℝ := ![1, 1]
    let Ψ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    ((∀ i, 0 < t₁ i) ∧ lowerGrowthRate Ψ = ENNReal.ofReal 2 ∧
      pairDimRoot t₁ 2 / t₁ 1 - (2 * pairDimRoot t₁ 2 - 1) / t₁ 0 ≤ 0 ∧
      dimH (weightedLurothSet t₁ Ψ) = ENNReal.ofReal (pairDimRoot t₁ 2)) ∧
    ((∀ i, 0 < t₂ i) ∧ lowerGrowthRate Ψ = ENNReal.ofReal 2 ∧
      0 < pairDimRoot t₂ 2 / t₂ 1 - (2 * pairDimRoot t₂ 2 - 1) / t₂ 0 ∧
      dimH (weightedLurothSet t₂ Ψ) = ENNReal.ofReal (pairDimRoot t₂ 2)) := by
  intro t₁ t₂ Ψ
  have ht₁ : ∀ i, 0 < t₁ i := fun i ↦ by fin_cases i <;> dsimp [t₁] <;> norm_num
  have ht₂ : ∀ i, 0 < t₂ i := fun i ↦ by fin_cases i <;> dsimp [t₂] <;> norm_num
  have hΨ : lowerGrowthRate Ψ = ENNReal.ofReal 2 := lowerGrowthRate_pow two_pos
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hlt1_root : 3 / 5 < pairDimRoot t₁ 2 := by
    rw [lt_pairDimRoot_iff ht₁ h2, infinitePressure_def,
      genInfinitePressure_eq_ofReal_tsum two_pos _ (by norm_num : (1 / 2 : ℝ) < 3 / 5),
      ENNReal.one_lt_ofReal]
    have hcase_35 : (3 / 5 : ℝ) / t₁ 1 - (2 * (3 / 5) - 1) / t₁ 0 ≤ 0 := by
      dsimp [t₁]; norm_num
    have hexp : twoWeightExp (t₁ 0) (t₁ 1) (3 / 5) = 3 / 500 := by
      rw [twoWeightExp_eq_div_right_of_nonpos (ht₁ 0) (ht₁ 1) (by norm_num) hcase_35]
      dsimp [t₁]; norm_num
    have hB_pow : (2 : ℝ) ^ (3 / 500 : ℝ) ≤ 101 / 100 := by
      have h1 : (2 : ℝ) ^ (3 / 500 : ℝ) ≤ (2 : ℝ) ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hbern : (2 : ℝ) ≤ (101 / 100 : ℝ) ^ (100 : ℕ) := by
        have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 100) 100
        linarith [show (1 + 1 / 100 : ℝ) = 101 / 100 by norm_num]
      have h2_pow : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 101 / 100 := by
        have h := Real.rpow_le_rpow zero_le_two hbern (by norm_num : (0 : ℝ) ≤ 1 / 100)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((100 : ℕ) : ℝ) * (1 / 100 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      exact h1.trans h2_pow
    have hrpow_lb : ∀ {m : ℕ} {q : ℝ}, 0 < m → 0 < q → (m : ℝ) ^ 3 * q ^ 5 ≤ 1 →
        q ≤ 1 / (m : ℝ) ^ (3 / 5 : ℝ) := by
      intro m q hm hq hle
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hm3 : ((m : ℝ) ^ (3 / 5 : ℝ)) ^ 5 = (m : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have hpow5 : ((m : ℝ) ^ (3 / 5 : ℝ)) ^ 5 ≤ (q⁻¹) ^ 5 := by
        rw [hm3, inv_pow, inv_eq_one_div, le_div_iff₀ (pow_pos hq 5)]
        exact hle
      have h_inv : (m : ℝ) ^ (3 / 5 : ℝ) ≤ q⁻¹ :=
        le_of_pow_le_pow_left₀ (by norm_num) (inv_nonneg.2 hq.le) hpow5
      rw [one_div]
      exact (le_inv_comm₀ (Real.rpow_pos_of_pos hm_pos _) hq).1 h_inv
    have hsum_35 := summable_genInfinitePressureTerm two_pos (twoWeightExp (t₁ 0) (t₁ 1))
      (by norm_num : (1 / 2 : ℝ) < 3 / 5)
    have hpart_le :
        (∑ d ∈ Finset.range 3,
          1 / (((d + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ) * (((d + 1 : ℕ) : ℝ) ^ (3 / 5 : ℝ)) *
            (2 : ℝ) ^ (twoWeightExp (t₁ 0) (t₁ 1) (3 / 5)))) ≤
        (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ) * (((d + 1 : ℕ) : ℝ) ^ (3 / 5 : ℝ)) *
          (2 : ℝ) ^ (twoWeightExp (t₁ 0) (t₁ 1) (3 / 5)))) :=
      hsum_35.sum_le_tsum (Finset.range 3) fun _ _ ↦ by positivity
    have hterm_ge : ∀ {d : ℕ} {q : ℝ}, 0 < q → (((d + 2) * (d + 1) : ℕ) : ℝ) ^ 3 * q ^ 5 ≤ 1 →
        q / (101 / 100 : ℝ) ≤
          1 / (((d + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ) * (((d + 1 : ℕ) : ℝ) ^ (3 / 5 : ℝ)) *
            (2 : ℝ) ^ (twoWeightExp (t₁ 0) (t₁ 1) (3 / 5))) := by
      intro d q hq hle
      have hm_pos : 0 < (d + 2) * (d + 1) := by positivity
      have hq_le := hrpow_lb hm_pos hq hle
      have hprod : ((d + 2 : ℕ) : ℝ) ^ (3 / 5 : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (3 / 5 : ℝ) =
          (((d + 2) * (d + 1) : ℕ) : ℝ) ^ (3 / 5 : ℝ) := by
        push_cast; rw [← Real.mul_rpow (by positivity) (by positivity)]
      rw [hprod, hexp]
      rw [one_div] at hq_le ⊢
      have hden_le : (((d + 2) * (d + 1) : ℕ) : ℝ) ^ (3 / 5 : ℝ) * (2 : ℝ) ^ (3 / 500 : ℝ) ≤
          q⁻¹ * (101 / 100 : ℝ) :=
        mul_le_mul ((le_inv_comm₀ hq (by positivity)).1 hq_le) hB_pow (by positivity)
          (inv_nonneg.2 hq.le)
      have hdiv_eq : q / (101 / 100 : ℝ) = (q⁻¹ * (101 / 100 : ℝ))⁻¹ := by
        field_simp [hq.ne']
      rw [hdiv_eq]
      exact inv_anti₀ (by positivity) hden_le
    have h0 := hterm_ge (d := 0) (q := 3 / 5) (by norm_num) (by norm_num)
    have h1 := hterm_ge (d := 1) (q := 1 / 3) (by norm_num) (by norm_num)
    have h2 := hterm_ge (d := 2) (q := 1 / 5) (by norm_num) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hpart_le
    linarith
  refine ⟨⟨ht₁, hΨ, ?_, dimH_weightedLurothSet_pair_eq ht₁ h2 hΨ⟩,
    ⟨ht₂, hΨ, ?_, dimH_weightedLurothSet_pair_eq ht₂ h2 hΨ⟩⟩
  · dsimp [t₁]; linarith
  · dsimp [t₂]
    linarith [(half_lt_pairDimRoot_and_lt_one ht₂ h2).2]

end Papers.arxiv_2306_06886
end
