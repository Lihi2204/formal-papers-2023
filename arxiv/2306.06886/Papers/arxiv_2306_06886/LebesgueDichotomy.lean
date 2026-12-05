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

public import Papers.arxiv_2306_06886.WeightedTailSums

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Weighted Lüroth Lebesgue Zero–One Dichotomy

This module establishes the Lebesgue measure zero–one dichotomy for weighted products of
consecutive Lüroth digits $\mathcal{E}_{\mathbf{t}}(\Psi)$ under $\liminf_{n \to \infty} \Psi(n)
> 1$ (Theorem 1.4), together with the sharpness construction showing that
$\liminf_{n \to \infty} \Psi(n) > 1$ cannot be dropped for $m \ge 2$, following Section 1 and
Section 3 of Brown-Sarre, González Robert, and Hussain (`arXiv:2306.06886v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06886.weightedPsiSeriesTerm`,
  `Papers.arxiv_2306_06886.liminf_ereal_add_one`,
  `Papers.arxiv_2306_06886.one_lt_liminf_ereal_iff_exists_eventually_le`,
  `Papers.arxiv_2306_06886.tsum_ofReal_weightedPsiSeriesTerm_lt_top_iff`: the series term
  $\frac{(\log \Psi(n))^{\ell(\mathbf{t}) - 1}}{\Psi(n)^{1 / T}}$, shift invariance and eventual
  lower-bound characterization of $\liminf_{n \to \infty} \Psi(n) > 1$ in `EReal`, and equivalence
  between `ℝ≥0∞`-summability and real `Summable`.
* `Papers.arxiv_2306_06886.volume_weightedLurothSet_eq_zero`,
  `Papers.arxiv_2306_06886.volume_weightedLurothSet_eq_one`,
  `Papers.arxiv_2306_06886.volume_weightedLurothSet_dichotomy`,
  `Papers.arxiv_2306_06886.volume_weightedLurothSet_eq_zero_of_tsum_lt_top`,
  `Papers.arxiv_2306_06886.volume_weightedLurothSet_eq_one_of_tsum_eq_top`,
  `Papers.arxiv_2306_06886.volume_weightedLurothSet_dichotomy_tsum`: convergence, divergence,
  and combined zero–one Lebesgue measure laws for $\mathcal{E}_{\mathbf{t}}(\Psi)$ in both
  `Summable` and `ℝ≥0∞` `∑'` forms.
* `Papers.arxiv_2306_06886.sharpnessPsi`,
  `Papers.arxiv_2306_06886.liminf_sharpnessPsi_eq_one`,
  `Papers.arxiv_2306_06886.sharpness_liminf_gt_one_weightedLurothSet`,
  `Papers.arxiv_2306_06886.not_summable_weightedPsiSeriesTerm_sharpnessPsi_fin_one`,
  `Papers.arxiv_2306_06886.not_summable_weightedPsiSeriesTerm_sharpnessPsi_fin_one_witness`,
  `Papers.arxiv_2306_06886.sharpnessPsi_one_gt_two_rpow_half`: the threshold function
  $\Psi_t(n) = \exp(r^n)$ showing sharpness of $\liminf_{n \to \infty} \Psi(n) > 1$ for $m \ge 2$,
  divergence of the series at $m = 1$, and a counterexample to the intermediate pointwise bound
  $\exp(r^n) < 2^t$ under $0 < r < \min\{1, (\log 2)/t\}$.

## Source correspondence

* Section 1 (`\label{TEO:01}`,
  lines 136–166): series term (`weightedPsiSeriesTerm`), liminf condition
  (`one_lt_liminf_ereal_iff_exists_eventually_le`), and Theorem 1.4
  (`volume_weightedLurothSet_eq_zero`, `volume_weightedLurothSet_eq_one`,
  `volume_weightedLurothSet_dichotomy`, `volume_weightedLurothSet_dichotomy_tsum`).
* Section 3 (lines 605–690): proof of Theorem 1.4 from Lemma 3.2 and Lemma 3.4, and sharpness of
  $\liminf_{n \to \infty} \Psi(n) > 1$ (`sharpnessPsi`,
  `sharpness_liminf_gt_one_weightedLurothSet`).

## Formalization Notes

* In Section 3 (lines 666–683 of `arXiv:2306.06886v1`), the sharpness remark lets $m \in \mathbb{N}$
  and $t > 0$ be arbitrary with $0 < r < \min\{1, (\log 2)/t\}$ and claims
  $\sum_{n=0}^{\infty} \frac{(\log \Psi_t(n))^{m-1}}{\Psi_t(n)^{1/t}} < \infty$ for
  $\Psi_t(n) = \exp(r^n)$. For $m = 1$, $(\log \Psi_t(n))^0 = 1$ and $\Psi_t(n)^{1/t} \to 1$, so
  the series diverges (`not_summable_weightedPsiSeriesTerm_sharpnessPsi_fin_one`, with explicit
  parameter witness $t = 1$, $r = 1/2$ in
  `not_summable_weightedPsiSeriesTerm_sharpnessPsi_fin_one_witness`). For every $m \ge 2$,
  $0 < r^{m-1} < 1$ makes the series converge while $\mathcal{E}_{(t,\dots,t)}(\Psi_t) = (0, 1]$
  (`sharpness_liminf_gt_one_weightedLurothSet`).
* In Section 3 (lines 668 and 684 of `arXiv:2306.06886v1`), the condition
  $0 < r < \min\{1, (\log 2)/t\}$ does not guarantee $\exp(r^n) < 2^t$ for all $n \ge 1$ when $t$
  is small (for $t = 1/2$, $r = 4/5$, $n = 1$ one has $r < \min\{1, 2 \log 2\}$ yet
  $2^{1/2} < \exp(4/5)$, proved in `sharpnessPsi_one_gt_two_rpow_half`). Nevertheless,
  $\Psi_t(n) \to 1 < 2^{mt}$ ensures $\Psi_t(n) < 2^{mt}$ eventually for every $0 < r < 1$, so the
  sharpness conclusion $\mathcal{E}_{(t,\dots,t)}(\Psi_t) = (0, 1]$ holds for all $m \ge 2$,
  $t > 0$, and $0 < r < 1$.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Series Term and `liminf` Characterization -/

/-- The $n$-th term $\frac{(\log \Psi(n))^{\ell(\mathbf{t}) - 1}}{\Psi(n)^{1 / T}}$ of the
convergence series in Theorem 1.4. -/
noncomputable def weightedPsiSeriesTerm {m : ℕ} [NeZero m] (t : Fin m → ℝ) (Ψ : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  (Real.log (Ψ n)) ^ (maxWeightCount t - 1) / (Ψ n) ^ (1 / maxWeight t)

/-- Definitional equation for `weightedPsiSeriesTerm`. -/
theorem weightedPsiSeriesTerm_def {m : ℕ} [NeZero m] (t : Fin m → ℝ) (Ψ : ℕ → ℝ) (n : ℕ) :
    weightedPsiSeriesTerm t Ψ n =
      (Real.log (Ψ n)) ^ (maxWeightCount t - 1) / (Ψ n) ^ (1 / maxWeight t) := by rfl

/-- Whenever $1 \le \Psi(n)$, the $n$-th series term is non-negative. -/
theorem weightedPsiSeriesTerm_nonneg {m : ℕ} [NeZero m] (t : Fin m → ℝ) {Ψ : ℕ → ℝ} {n : ℕ}
    (hΨ : 1 ≤ Ψ n) : 0 ≤ weightedPsiSeriesTerm t Ψ n := by
  rw [weightedPsiSeriesTerm_def]
  exact div_nonneg (pow_nonneg (Real.log_nonneg hΨ) _) (Real.rpow_nonneg (zero_le_one.trans hΨ) _)

/-- Whenever $1 < \Psi(n)$, the $n$-th series term is strictly positive. -/
theorem weightedPsiSeriesTerm_pos {m : ℕ} [NeZero m] (t : Fin m → ℝ) {Ψ : ℕ → ℝ} {n : ℕ}
    (hΨ : 1 < Ψ n) : 0 < weightedPsiSeriesTerm t Ψ n := by
  rw [weightedPsiSeriesTerm_def]
  exact div_pos (pow_pos (Real.log_pos hΨ) _) (Real.rpow_pos_of_pos (zero_lt_one.trans hΨ) _)

/-- Shifting a real sequence by $1$ preserves its `EReal` `liminf` along `Filter.atTop`. -/
theorem liminf_ereal_add_one (Ψ : ℕ → ℝ) :
    Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop =
      Filter.liminf (fun n : ℕ ↦ (Ψ n : EReal)) Filter.atTop := by
  simp only [Filter.liminf_eq]
  congr 1; ext a
  simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, fun n hn ↦ by
      have h := hN (n - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at h⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ hN (k + 1) (by omega)⟩⟩

/-- The condition $\liminf_{n \to \infty} \Psi(n) > 1$ holds if and only if $\Psi(n)$ is
eventually bounded below by some constant $c > 1$. -/
theorem one_lt_liminf_ereal_iff_exists_eventually_le (Ψ : ℕ → ℝ) :
    (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop ↔
      ∃ c : ℝ, 1 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ Ψ n := by
  constructor
  · intro hlim
    obtain ⟨c, h1c, hclim⟩ := EReal.exists_between_coe_real hlim
    have hc : 1 < c := EReal.coe_lt_coe_iff.1 (by simpa using h1c)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_lt_liminf hclim)
    refine ⟨c, hc, Filter.eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩⟩
    have hlt := hN (n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hlt
    exact (EReal.coe_lt_coe_iff.1 hlt).le
  · rintro ⟨c, hc, hev⟩
    have h1c : (1 : EReal) < (c : EReal) := by
      rw [← EReal.coe_one, EReal.coe_lt_coe_iff]; exact hc
    refine h1c.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hev] with k hk
    exact EReal.coe_le_coe_iff.2 hk

/-- Under $\liminf_{n \to \infty} \Psi(n) > 1$, finiteness of the `ℝ≥0∞` sum
$\sum_{k=0}^{\infty} \mathrm{ofReal}(\mathrm{term}(k + 1))$ is equivalent to real summability of
`weightedPsiSeriesTerm t Ψ (k + 1)`. -/
theorem tsum_ofReal_weightedPsiSeriesTerm_lt_top_iff {m : ℕ} [NeZero m] (t : Fin m → ℝ)
    {Ψ : ℕ → ℝ}
    (hlim : (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop) :
    (∑' k : ℕ, ENNReal.ofReal (weightedPsiSeriesTerm t Ψ (k + 1))) < ∞ ↔
      Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1)) := by
  obtain ⟨c, hc, hev⟩ := (one_lt_liminf_ereal_iff_exists_eventually_le Ψ).1 hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  set f : ℕ → ℝ := fun k ↦ weightedPsiSeriesTerm t Ψ (k + 1)
  have hnn : ∀ k : ℕ, 0 ≤ f (k + N) := fun k ↦
    weightedPsiSeriesTerm_nonneg t (hc.le.trans (hN (k + N + 1) (by omega)))
  have hsplit : (∑ k ∈ Finset.range N, ENNReal.ofReal (f k)) +
      (∑' k : ℕ, ENNReal.ofReal (f (k + N))) = ∑' k : ℕ, ENNReal.ofReal (f k) := by
    have hs : HasSum (fun k : ℕ ↦ ENNReal.ofReal (f (k + N)))
        (∑' k : ℕ, ENNReal.ofReal (f (k + N))) := CompleteLattice.summable.hasSum
    exact (hs.sum_range_add (f := fun k ↦ ENNReal.ofReal (f k))).tsum_eq.symm
  have hfin_pref : (∑ k ∈ Finset.range N, ENNReal.ofReal (f k)) < ∞ :=
    ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top
  rw [← hsplit, ENNReal.add_lt_top, and_iff_right hfin_pref, lt_top_iff_ne_top,
    ← summable_nat_add_iff N]
  constructor
  · intro hne
    exact (ENNReal.summable_toReal hne).congr fun k ↦ ENNReal.toReal_ofReal (hnn k)
  · intro hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact ENNReal.ofReal_ne_top

/-! ### 2. Weighted Lüroth Lebesgue Zero–One Dichotomy (Theorem 1.4) -/

section DichotomyAux

private lemma two_pow_mul_minWeight_le_prod_lurothDigit {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((m : ℝ) * minWeight t) ≤
      ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i) := by
  have hpow_eq : (2 : ℝ) ^ ((m : ℝ) * minWeight t) = ∏ _i : Fin m, (2 : ℝ) ^ (minWeight t) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, mul_comm]
  rw [hpow_eq]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg zero_le_two _) fun i _ ↦ ?_
  have hd2 : (2 : ℝ) ≤ (lurothDigit (n + i.1) x : ℝ) := by
    exact_mod_cast two_le_lurothDigit hx (by omega)
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two (minWeight_le t i)).trans
    (Real.rpow_le_rpow zero_le_two hd2 (ht i).le)

private lemma mem_weightedThresholdUnion_iff {m : ℕ} (t : Fin m → ℝ) (g : ℝ) {y : ℝ} :
    y ∈ weightedThresholdUnion t g ↔
      y ∈ Set.Ioc 0 1 ∧ g ≤ ∏ i : Fin m, (lurothDigit (i.1 + 1) y : ℝ) ^ (t i) := by
  simp only [weightedThresholdUnion_def, Set.mem_iUnion, Set.mem_ofPred_eq,
    mem_lurothCylinder_iff]
  constructor
  · rintro ⟨c, ⟨_, hgc⟩, hy, hdig⟩
    refine ⟨hy, hgc.trans_eq ?_⟩
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hdig i]
  · rintro ⟨hy, hg⟩
    exact ⟨fun i ↦ lurothDigit (i.1 + 1) y,
      ⟨fun i ↦ two_le_lurothDigit hy (Nat.succ_pos i.1), hg⟩, hy, fun _ ↦ rfl⟩

private lemma weightedLurothSet_eq_limsup_weightedThresholdUnion {m : ℕ} (t : Fin m → ℝ)
    (Ψ : ℕ → ℝ) :
    weightedLurothSet t Ψ =
      Filter.limsup (fun k : ℕ ↦ lurothMap^[k] ⁻¹' weightedThresholdUnion t (Ψ (k + 1)))
        Filter.atTop := by
  ext x
  rw [mem_weightedLurothSet_iff_frequently, Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    Set.mem_preimage, mem_weightedThresholdUnion_iff, Filter.frequently_atTop]
  have hprod_eq : ∀ (k : ℕ),
      (∏ i : Fin m, (lurothDigit (i.1 + 1) (lurothMap^[k] x) : ℝ) ^ (t i)) =
        ∏ i : Fin m, (lurothDigit ((k + 1) + i.1) x : ℝ) ^ (t i) := fun k ↦
    Finset.prod_congr rfl fun i _ ↦ by
      rw [← lurothDigit_add_of_one_le (Nat.succ_pos i.1) k x,
        show (i.1 + 1) + k = (k + 1) + i.1 by omega]
  constructor
  · rintro ⟨hx, hfreq⟩ N
    obtain ⟨n, hn, hΨn⟩ := hfreq (N + 1)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    refine ⟨k, by omega, lurothMap_iterate_mem_Ioc hx k, ?_⟩
    rwa [hprod_eq k]
  · intro hall
    have hx : x ∈ Set.Ioc 0 1 := by
      obtain ⟨k, hk1, hmem, _⟩ := hall 1
      by_contra hnot
      exact lt_irrefl (0 : ℝ) (lurothMap_iterate_of_notMem_Ioc hnot hk1 ▸ hmem).1
    refine ⟨hx, fun N ↦ ?_⟩
    obtain ⟨k, hkN, _, hle⟩ := hall N
    rw [hprod_eq k] at hle
    exact ⟨k + 1, by omega, hle⟩

private lemma weightedLurothSet_eq_Ioc_of_infinite_le {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ}
    (hinf : {n : ℕ | 1 ≤ n ∧ Ψ n ≤ (2 : ℝ) ^ ((m : ℝ) * minWeight t)}.Infinite) :
    weightedLurothSet t Ψ = Set.Ioc 0 1 := by
  refine Set.Subset.antisymm (weightedLurothSet_subset_Ioc t Ψ) fun x hx ↦ ?_
  rw [mem_weightedLurothSet_iff]
  refine ⟨hx, hinf.mono ?_⟩
  rintro n ⟨hn1, hn2⟩
  exact ⟨hn1, hn2.trans (two_pow_mul_minWeight_le_prod_lurothDigit ht hx hn1)⟩

private lemma not_summable_weightedPsiSeriesTerm_of_infinite_le {m : ℕ} [NeZero m]
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n)
    (hlim : (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop)
    (hinf : {n : ℕ | 1 ≤ n ∧ Ψ n ≤ (2 : ℝ) ^ ((m : ℝ) * minWeight t)}.Infinite) :
    ¬ Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1)) := by
  intro hsum
  obtain ⟨c, hc, hev⟩ := (one_lt_liminf_ereal_iff_exists_eventually_le Ψ).1 hlim
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  let B₀ : ℝ := (2 : ℝ) ^ ((m : ℝ) * minWeight t)
  have hB₀_pos : 0 < B₀ := Real.rpow_pos_of_pos zero_lt_two _
  have hT_pos : 0 < maxWeight t := maxWeight_pos ht
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc
  let δ : ℝ := (Real.log c) ^ (maxWeightCount t - 1) / B₀ ^ (1 / maxWeight t)
  have hδ_pos : 0 < δ := div_pos (pow_pos hlogc_pos _) (Real.rpow_pos_of_pos hB₀_pos _)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hδ_pos))
  obtain ⟨n, ⟨hn1, hn_le⟩, hn_gt⟩ := hinf.exists_gt (max N₀ (N₁ + 1))
  have hn_ge_N₀ : N₀ ≤ n := (le_max_left N₀ (N₁ + 1)).trans hn_gt.le
  have hk_ge_N₁ : N₁ ≤ n - 1 := by
    have : N₁ + 1 < n := (le_max_right N₀ (N₁ + 1)).trans_lt hn_gt
    omega
  have hc_le : c ≤ Ψ n := hN₀ n hn_ge_N₀
  have hlt_δ : weightedPsiSeriesTerm t Ψ n < δ := by
    have hlt := hN₁ (n - 1) hk_ge_N₁
    rwa [Nat.sub_add_cancel hn1] at hlt
  have hδ_le : δ ≤ weightedPsiSeriesTerm t Ψ n := by
    rw [weightedPsiSeriesTerm_def]
    refine div_le_div₀ (pow_nonneg (Real.log_nonneg (hc.le.trans hc_le)) _) ?_
      (Real.rpow_pos_of_pos (hΨ n hn1) _) ?_
    · exact pow_le_pow_left₀ hlogc_pos.le (Real.log_le_log (zero_lt_one.trans hc) hc_le) _
    · exact Real.rpow_le_rpow (hΨ n hn1).le hn_le (by positivity)
  linarith

private lemma summable_weightedThresholdUnion_iff_of_eventually_ge {m : ℕ} [NeZero m]
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n) {N₀ : ℕ}
    (hge : ∀ n ≥ N₀, (2 : ℝ) ^ ((m : ℝ) * minWeight t) ≤ Ψ n) :
    Summable (fun k : ℕ ↦ MeasureTheory.volume.real (weightedThresholdUnion t (Ψ (k + 1)))) ↔
      Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1)) := by
  obtain ⟨c₁, c₂, hc₁_pos, _, hbounds⟩ := exists_weightedTailSum_bounds ht
  have hB₀_gt1 : (1 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * minWeight t) :=
    Real.one_lt_rpow one_lt_two (mul_pos (Nat.cast_pos.2 (NeZero.pos m)) (minWeight_pos ht))
  have hterm_nn : ∀ k : ℕ, 0 ≤ weightedPsiSeriesTerm t Ψ (k + N₀ + 1) := fun k ↦ by
    rw [weightedPsiSeriesTerm_def]
    exact div_nonneg
      (pow_nonneg (Real.log_nonneg (hB₀_gt1.le.trans (hge (k + N₀ + 1) (by omega)))) _)
      (Real.rpow_nonneg (hΨ (k + N₀ + 1) (Nat.succ_pos _)).le _)
  conv_lhs => rw [← summable_nat_add_iff N₀]
  conv_rhs => rw [← summable_nat_add_iff N₀]
  constructor
  · intro hsum
    have hmul : Summable (fun k : ℕ ↦ c₁ * weightedPsiSeriesTerm t Ψ (k + N₀ + 1)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hc₁_pos.le (hterm_nn k)) (fun k ↦ ?_) hsum
      rw [volumeReal_weightedThresholdUnion (NeZero.one_le (n := m)), weightedPsiSeriesTerm_def]
      exact (hbounds (Ψ (k + N₀ + 1)) (hge (k + N₀ + 1) (by omega))).1
    exact (summable_mul_left_iff hc₁_pos.ne').1 hmul
  · intro hsum
    refine Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.measureReal_nonneg) (fun k ↦ ?_)
      (hsum.mul_left c₂)
    rw [volumeReal_weightedThresholdUnion (NeZero.one_le (n := m)), weightedPsiSeriesTerm_def]
    exact (hbounds (Ψ (k + N₀ + 1)) (hge (k + N₀ + 1) (by omega))).2

end DichotomyAux

/-- Convergence half of Theorem 1.4: for $m \ge 1$, $\mathbf{t} \in
\mathbb{R}_{>0}^m$, and $\Psi : \mathbb{N} \to \mathbb{R}_{>0}$ with
$\liminf_{n \to \infty} \Psi(n) > 1$, if
$\sum_{n=1}^{\infty} \frac{(\log \Psi(n))^{\ell(\mathbf{t}) - 1}}{\Psi(n)^{1 / T}} < \infty$, then
$\lambda(\mathcal{E}_{\mathbf{t}}(\Psi)) = 0$. -/
theorem volume_weightedLurothSet_eq_zero {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n)
    (hlim : (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop)
    (hsum : Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1))) :
    MeasureTheory.volume (weightedLurothSet t Ψ) = 0 := by
  by_cases hinf : {n : ℕ | 1 ≤ n ∧ Ψ n ≤ (2 : ℝ) ^ ((m : ℝ) * minWeight t)}.Infinite
  · exact (not_summable_weightedPsiSeriesTerm_of_infinite_le ht hΨ hlim hinf hsum).elim
  · obtain ⟨M, hM⟩ := (Set.not_infinite.1 hinf).bddAbove
    have hge : ∀ n ≥ M + 1, (2 : ℝ) ^ ((m : ℝ) * minWeight t) ≤ Ψ n := fun n hn ↦ by
      by_contra hlt
      have hle : n ≤ M := hM ⟨by omega, le_of_not_ge hlt⟩
      omega
    rw [weightedLurothSet_eq_limsup_weightedThresholdUnion]
    exact volume_limsup_preimage_lurothMap_pred_eq_zero
      (fun n _ ↦ isLevelCylinderUnion_weightedThresholdUnion t (Ψ n))
      ((summable_weightedThresholdUnion_iff_of_eventually_ge ht hΨ hge).2 hsum)

/-- Divergence half of Theorem 1.4: for $m \ge 1$, $\mathbf{t} \in
\mathbb{R}_{>0}^m$, and $\Psi : \mathbb{N} \to \mathbb{R}_{>0}$, if
$\sum_{n=1}^{\infty} \frac{(\log \Psi(n))^{\ell(\mathbf{t}) - 1}}{\Psi(n)^{1 / T}}$ diverges, then
$\lambda(\mathcal{E}_{\mathbf{t}}(\Psi)) = 1$. The divergence direction holds without requiring
$\liminf_{n \to \infty} \Psi(n) > 1$. -/
theorem volume_weightedLurothSet_eq_one {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n)
    (hdiv : ¬ Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1))) :
    MeasureTheory.volume (weightedLurothSet t Ψ) = 1 := by
  by_cases hinf : {n : ℕ | 1 ≤ n ∧ Ψ n ≤ (2 : ℝ) ^ ((m : ℝ) * minWeight t)}.Infinite
  · rw [weightedLurothSet_eq_Ioc_of_infinite_le ht hinf, Real.volume_Ioc]
    norm_num
  · obtain ⟨M, hM⟩ := (Set.not_infinite.1 hinf).bddAbove
    have hge : ∀ n ≥ M + 1, (2 : ℝ) ^ ((m : ℝ) * minWeight t) ≤ Ψ n := fun n hn ↦ by
      by_contra hlt
      have hle : n ≤ M := hM ⟨by omega, le_of_not_ge hlt⟩
      omega
    rw [weightedLurothSet_eq_limsup_weightedThresholdUnion]
    exact volume_limsup_preimage_lurothMap_pred_eq_one (NeZero.one_le (n := m))
      (fun n _ ↦ isLevelCylinderUnion_weightedThresholdUnion t (Ψ n))
      (mt (summable_weightedThresholdUnion_iff_of_eventually_ge ht hΨ hge).1 hdiv)

/-- Complete Lebesgue measure zero–one dichotomy (Theorem 1.4) in `Summable`
form. -/
theorem volume_weightedLurothSet_dichotomy {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n)
    (hlim : (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop)
    [Decidable (Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1)))] :
    MeasureTheory.volume (weightedLurothSet t Ψ) =
      if Summable (fun k : ℕ ↦ weightedPsiSeriesTerm t Ψ (k + 1)) then 0 else 1 := by
  split_ifs with hsum
  · exact volume_weightedLurothSet_eq_zero ht hΨ hlim hsum
  · exact volume_weightedLurothSet_eq_one ht hΨ hsum

/-- Convergence half of Theorem 1.4 stated directly via the `ℝ≥0∞` sum
$\sum_{k=0}^{\infty} \mathrm{ofReal}(\mathrm{term}(k + 1)) < \infty$. -/
theorem volume_weightedLurothSet_eq_zero_of_tsum_lt_top {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n)
    (hlim : (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop)
    (hsum : (∑' k : ℕ, ENNReal.ofReal (weightedPsiSeriesTerm t Ψ (k + 1))) < ∞) :
    MeasureTheory.volume (weightedLurothSet t Ψ) = 0 :=
  volume_weightedLurothSet_eq_zero ht hΨ hlim
    ((tsum_ofReal_weightedPsiSeriesTerm_lt_top_iff t hlim).1 hsum)

/-- Divergence half of Theorem 1.4 stated directly via the `ℝ≥0∞` sum
$\sum_{k=0}^{\infty} \mathrm{ofReal}(\mathrm{term}(k + 1)) = \infty$. -/
theorem volume_weightedLurothSet_eq_one_of_tsum_eq_top {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n)
    (hlim : (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop)
    (hdiv : (∑' k : ℕ, ENNReal.ofReal (weightedPsiSeriesTerm t Ψ (k + 1))) = ∞) :
    MeasureTheory.volume (weightedLurothSet t Ψ) = 1 :=
  volume_weightedLurothSet_eq_one ht hΨ fun hsum ↦
    (lt_irrefl ∞) (hdiv ▸ (tsum_ofReal_weightedPsiSeriesTerm_lt_top_iff t hlim).2 hsum)

/-- Complete Lebesgue measure zero–one dichotomy (Theorem 1.4) stated directly
via the `ℝ≥0∞` series $\sum_{k=0}^{\infty} \mathrm{ofReal}(\mathrm{term}(k + 1))$. -/
theorem volume_weightedLurothSet_dichotomy_tsum {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n)
    (hlim : (1 : EReal) < Filter.liminf (fun k : ℕ ↦ (Ψ (k + 1) : EReal)) Filter.atTop)
    [Decidable ((∑' k : ℕ, ENNReal.ofReal (weightedPsiSeriesTerm t Ψ (k + 1))) < ∞)] :
    MeasureTheory.volume (weightedLurothSet t Ψ) =
      if (∑' k : ℕ, ENNReal.ofReal (weightedPsiSeriesTerm t Ψ (k + 1))) < ∞ then 0 else 1 := by
  split_ifs with hsum
  · exact volume_weightedLurothSet_eq_zero_of_tsum_lt_top ht hΨ hlim hsum
  · exact volume_weightedLurothSet_eq_one_of_tsum_eq_top ht hΨ hlim
      (by rwa [lt_top_iff_ne_top, not_ne_iff] at hsum)

/-! ### 3. Sharpness of $\liminf_{n \to \infty} \Psi(n) > 1$ and the $m = 1$ Boundary -/

/-- The threshold function $\Psi_r(n) = \exp(r^n)$ used in Section 3 (lines 666–689) to test the
necessity of $\liminf_{n \to \infty} \Psi(n) > 1$ in Theorem 1.4. -/
noncomputable def sharpnessPsi (r : ℝ) (n : ℕ) : ℝ := Real.exp (r ^ n)

/-- Definitional equation for `sharpnessPsi`. -/
theorem sharpnessPsi_def (r : ℝ) (n : ℕ) : sharpnessPsi r n = Real.exp (r ^ n) := by rfl

/-- For every $r > 0$ and every $n \in \mathbb{N}$, $1 < \exp(r^n)$. -/
theorem one_lt_sharpnessPsi {r : ℝ} (hr0 : 0 < r) (n : ℕ) : 1 < sharpnessPsi r n := by
  rw [sharpnessPsi_def, Real.one_lt_exp_iff]
  exact pow_pos hr0 n

/-- For every $0 < r < 1$, $\Psi_r(n) = \exp(r^n) \to 1$ as $n \to \infty$. -/
theorem tendsto_sharpnessPsi_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Filter.Tendsto (sharpnessPsi r) Filter.atTop (𝓝 1) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ r ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  have hcomp : Filter.Tendsto (Real.exp ∘ fun n : ℕ ↦ r ^ n) Filter.atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hpow
  simpa only [Real.exp_zero, Function.comp_def, ← sharpnessPsi_def] using hcomp

/-- For every $0 < r < 1$, $\liminf_{n \to \infty} \Psi_r(n) = 1$ in `EReal`, violating
`\label{EQ:TEO:01:liminf}`. -/
theorem liminf_sharpnessPsi_eq_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Filter.liminf (fun k : ℕ ↦ (sharpnessPsi r (k + 1) : EReal)) Filter.atTop = 1 := by
  have htend_shift : Filter.Tendsto (fun k : ℕ ↦ sharpnessPsi r (k + 1)) Filter.atTop (𝓝 1) :=
    (tendsto_sharpnessPsi_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1)
  have htend_ereal : Filter.Tendsto (fun k : ℕ ↦ (sharpnessPsi r (k + 1) : EReal))
      Filter.atTop (𝓝 (1 : EReal)) := by
    have hcomp := (continuous_coe_real_ereal.continuousAt.tendsto (x := (1 : ℝ))).comp htend_shift
    simpa only [EReal.coe_one, Function.comp_def] using hcomp
  exact htend_ereal.liminf_eq

private lemma minWeight_const {m : ℕ} [NeZero m] (t : ℝ) :
    minWeight (fun _ : Fin m ↦ t) = t := by
  rw [minWeight_def]; exact Finset.inf'_const Finset.univ_nonempty t

private lemma maxWeight_const {m : ℕ} [NeZero m] (t : ℝ) :
    maxWeight (fun _ : Fin m ↦ t) = t := by
  rw [maxWeight_def]; exact Finset.sup'_const Finset.univ_nonempty t

private lemma maxWeightCount_const {m : ℕ} [NeZero m] (t : ℝ) :
    maxWeightCount (fun _ : Fin m ↦ t) = m :=
  (maxWeightCount_eq_iff_forall_eq _).2 fun _ ↦ (maxWeight_const t).symm

/-- Sharpness of $\liminf_{n \to \infty} \Psi(n) > 1$ in Theorem 1.4 (Section 3, lines 666–689):
for every $m \ge 2$, $t > 0$, and $0 < r < 1$, the constant tuple $\mathbf{t} = (t, \dots, t)$
and threshold $\Psi_r(n) = \exp(r^n)$ satisfy $\Psi_r(n) > 1$, $\Psi_r(n) \to 1$, convergence of
the Theorem 1.4 series (both $0$-indexed and $1$-indexed), and full measure
$\mathcal{E}_{\mathbf{t}}(\Psi_r) = (0, 1]$ with
$\lambda(\mathcal{E}_{\mathbf{t}}(\Psi_r)) = 1$. -/
theorem sharpness_liminf_gt_one_weightedLurothSet {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {t r : ℝ} (ht : 0 < t) (hr0 : 0 < r) (hr1 : r < 1) :
    let tVec : Fin m → ℝ := fun _ ↦ t
    (∀ n : ℕ, 1 < sharpnessPsi r n) ∧
    Filter.Tendsto (sharpnessPsi r) Filter.atTop (𝓝 1) ∧
    Summable (fun n : ℕ ↦ weightedPsiSeriesTerm tVec (sharpnessPsi r) n) ∧
    Summable (fun k : ℕ ↦ weightedPsiSeriesTerm tVec (sharpnessPsi r) (k + 1)) ∧
    weightedLurothSet tVec (sharpnessPsi r) = Set.Ioc 0 1 ∧
    MeasureTheory.volume (weightedLurothSet tVec (sharpnessPsi r)) = 1 := by
  intro tVec
  have hgt1 : ∀ n : ℕ, 1 < sharpnessPsi r n := one_lt_sharpnessPsi hr0
  have htend : Filter.Tendsto (sharpnessPsi r) Filter.atTop (𝓝 1) :=
    tendsto_sharpnessPsi_one hr0 hr1
  have hsum0 : Summable (fun n : ℕ ↦ weightedPsiSeriesTerm tVec (sharpnessPsi r) n) := by
    have hgeom : Summable (fun n : ℕ ↦ (r ^ (m - 1)) ^ n) :=
      summable_geometric_of_lt_one (pow_nonneg hr0.le _) (pow_lt_one₀ hr0.le hr1 (by omega))
    refine Summable.of_nonneg_of_le
      (fun n ↦ weightedPsiSeriesTerm_nonneg tVec (hgt1 n).le) (fun n ↦ ?_) hgeom
    rw [weightedPsiSeriesTerm_def, maxWeightCount_const, maxWeight_const, sharpnessPsi_def,
      Real.log_exp, ← pow_mul, mul_comm, pow_mul]
    have hden_ge1 : 1 ≤ (Real.exp (r ^ n)) ^ (1 / t) :=
      Real.one_le_rpow (hgt1 n).le (by positivity)
    exact div_le_self (pow_nonneg (pow_nonneg hr0.le _) _) hden_ge1
  have hsum1 : Summable (fun k : ℕ ↦ weightedPsiSeriesTerm tVec (sharpnessPsi r) (k + 1)) :=
    (summable_nat_add_iff 1).2 hsum0
  have hset : weightedLurothSet tVec (sharpnessPsi r) = Set.Ioc 0 1 := by
    have hB₀_gt1 : (1 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * minWeight tVec) :=
      Real.one_lt_rpow one_lt_two
        (mul_pos (Nat.cast_pos.2 (NeZero.pos m)) (minWeight_pos fun _ ↦ ht))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htend.eventually (gt_mem_nhds hB₀_gt1))
    refine weightedLurothSet_eq_Ioc_of_infinite_le (fun _ ↦ ht) ?_
    exact (Set.Ici_infinite (max N 1)).mono fun n hn ↦
      ⟨(le_max_right N 1).trans hn, (hN n ((le_max_left N 1).trans hn)).le⟩
  have hvol : MeasureTheory.volume (weightedLurothSet tVec (sharpnessPsi r)) = 1 := by
    rw [hset, Real.volume_Ioc]; norm_num
  exact ⟨hgt1, htend, hsum0, hsum1, hset, hvol⟩

/-- Erratum witness for Section 3 (lines 666–683): when $m = 1$, for every $t > 0$ and
$0 < r < 1$, every term of the series for $\Psi_r(n) = \exp(r^n)$ is bounded below by
$\exp(1)^{-1/t} > 0$, so the claimed convergence
$\sum_{n=0}^{\infty} \frac{(\log \Psi_t(n))^{m-1}}{\Psi_t(n)^{1/t}} < \infty$ fails for
$m = 1$. -/
theorem not_summable_weightedPsiSeriesTerm_sharpnessPsi_fin_one {t r : ℝ} (ht : 0 < t)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ Summable (fun n : ℕ ↦ weightedPsiSeriesTerm (fun _ : Fin 1 ↦ t) (sharpnessPsi r) n) := by
  intro hsum
  let δ : ℝ := 1 / (Real.exp 1) ^ (1 / t)
  have hδ_pos : 0 < δ := div_pos zero_lt_one (Real.rpow_pos_of_pos (Real.exp_pos 1) _)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hδ_pos))
  have hlt : weightedPsiSeriesTerm (fun _ : Fin 1 ↦ t) (sharpnessPsi r) N < δ := hN N le_rfl
  have hle : δ ≤ weightedPsiSeriesTerm (fun _ : Fin 1 ↦ t) (sharpnessPsi r) N := by
    rw [weightedPsiSeriesTerm_def, maxWeightCount_const, maxWeight_const, Nat.sub_self, pow_zero,
      sharpnessPsi_def]
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (Real.exp_pos _) _) ?_
    refine Real.rpow_le_rpow (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) (by positivity)
    exact pow_le_one₀ hr0.le hr1.le
  linarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1]
    linarith [Real.exp_one_lt_d9]
  have hexp_lt2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt2

/-- Concrete parameter witness $(t, r) = (1, 1/2)$ satisfying the exact paper constraint
$0 < r < \min\{1, (\log 2) / t\}$ of Section 3 (line 668) for which the $m = 1$ series diverges. -/
theorem not_summable_weightedPsiSeriesTerm_sharpnessPsi_fin_one_witness :
    let t : ℝ := 1
    let r : ℝ := 1 / 2
    0 < t ∧ 0 < r ∧ r < 1 ∧ r < Real.log 2 / t ∧
      ¬ Summable (fun n : ℕ ↦ weightedPsiSeriesTerm (fun _ : Fin 1 ↦ t) (sharpnessPsi r) n) :=
  ⟨zero_lt_one, by norm_num, by norm_num, by simpa using half_lt_log_two,
    not_summable_weightedPsiSeriesTerm_sharpnessPsi_fin_one zero_lt_one (by norm_num)
      (by norm_num)⟩

/-- Concrete witness $(t, r) = (1/2, 4/5)$ satisfying $0 < r < \min\{1, (\log 2) / t\}$ while
$2^t < \exp(r^1) = \Psi_r(1)$, refuting the intermediate pointwise bound $\Psi_t(n) < 2^t$ in
Section 3 (line 684). -/
theorem sharpnessPsi_one_gt_two_rpow_half :
    let t : ℝ := 1 / 2
    let r : ℝ := 4 / 5
    0 < t ∧ 0 < r ∧ r < 1 ∧ r < Real.log 2 / t ∧ (2 : ℝ) ^ t < sharpnessPsi r 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hdiv : Real.log 2 / (1 / 2 : ℝ) = 2 * Real.log 2 := by ring
    linarith [half_lt_log_two]
  · rw [sharpnessPsi_def, pow_one]
    have hsq_lt : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < (Real.exp (4 / 5 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two,
        ← Real.exp_nat_mul]
      have h1 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
      have h2 : (2 : ℕ) * (4 / 5 : ℝ) = 8 / 5 := by norm_num
      rw [h1, Real.rpow_one, h2]
      linarith [Real.add_one_le_exp (8 / 5 : ℝ)]
    nlinarith [Real.rpow_pos_of_pos zero_lt_two (1 / 2 : ℝ), Real.exp_pos (4 / 5 : ℝ)]

end Papers.arxiv_2306_06886
end
