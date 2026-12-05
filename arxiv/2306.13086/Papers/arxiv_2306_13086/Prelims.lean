module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, "Convergence results for
   gradient flow and gradient descent systems in the artificial neural network training",
   arXiv:2306.13086, https://arxiv.org/abs/2306.13086v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2306_13086/README.md.
-/

public import PaperLib.Optimization.FirstOrder.OneSidedHolder.Basic

/-!
# Analytical Preliminaries for Gradient Flow and Gradient Descent Convergence

Shared finite-dimensional norm-equivalence, regularity and boundedness characterizations for
definite seminorms, `EReal`-guarded and real `limsup` equivalences, nonnegative series and monotone
limit helpers, and the discrete descent-convergence, sublinear-remainder, and Young-coupled
summability lemmas used in the formalization of Arzu Ahmadova's *Convergence results for gradient
flow and gradient descent systems in the artificial neural network training* (`arXiv:2306.13086`).

## Main declarations

- Definite seminorms on finite-dimensional real normed spaces:
  `Papers.arxiv_2306_13086.exists_pos_norm_equiv`,
  `Papers.arxiv_2306_13086.lipschitzWith_seminorm_of_isDefinite`,
  `Papers.arxiv_2306_13086.uniformContinuous_seminorm_of_isDefinite`,
  `Papers.arxiv_2306_13086.continuous_seminorm_of_isDefinite`, and
  `Papers.arxiv_2306_13086.isBounded_iff_bddAbove_seminorm_image`.
- `EReal` and real `limsup` criteria for convergence to `0`:
  `Papers.arxiv_2306_13086.ereal_limsup_eq_zero_iff_tendsto_zero`,
  `Papers.arxiv_2306_13086.ereal_limsup_eq_zero_iff_isBoundedUnder_and_limsup`, and
  `Papers.arxiv_2306_13086.tendsto_zero_iff_isBoundedUnder_le_and_limsup_eq_zero`.
- Nonnegative series, monotone limits, and discrete descent helpers:
  `Papers.arxiv_2306_13086.not_summable_iff_tendsto_sum_range_atTop`,
  `Papers.arxiv_2306_13086.summable_indicator_Ioo_iff`,
  `Papers.arxiv_2306_13086.exists_tendsto_of_antitoneOn_Ici_bddBelow`,
  `Papers.arxiv_2306_13086.exists_tendsto_and_summable_abs_sub_of_sub_le`,
  `Papers.arxiv_2306_13086.summable_of_partial_sum_sub_pow_le`, and
  `Papers.arxiv_2306_13086.summable_rpow_mul_of_summable_sq`.

## Source correspondence

Supporting analytic infrastructure for `arXiv:2306.13086`
(`main.tex`, Sections 2--3, --).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_13086

open Filter Set
open scoped NNReal Topology

section FiniteDimSeminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any definite real seminorm on a finite-dimensional real normed space is equivalent to `‖·‖`. -/
theorem exists_pos_norm_equiv {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ v : E, c₁ * ‖v‖ ≤ N v ∧ N v ≤ c₂ * ‖v‖ :=
  hN.exists_pos_norm_equiv

/-- Any definite real seminorm on a finite-dimensional real normed space is globally Lipschitz. -/
theorem lipschitzWith_seminorm_of_isDefinite {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    ∃ K : ℝ≥0, LipschitzWith K N :=
  hN.lipschitzWith

/-- Any definite real seminorm on a finite-dimensional real normed space is uniformly continuous. -/
theorem uniformContinuous_seminorm_of_isDefinite {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    UniformContinuous N :=
  hN.uniformContinuous

/-- Any definite real seminorm on a finite-dimensional real normed space is continuous. -/
theorem continuous_seminorm_of_isDefinite {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    Continuous N :=
  hN.continuous

/-- A subset of a finite-dimensional real normed space is bounded iff its seminorm image is. -/
theorem isBounded_iff_bddAbove_seminorm_image {N : Seminorm ℝ E} (hN : N.IsDefinite) {s : Set E} :
    Bornology.IsBounded s ↔ BddAbove (N '' s) :=
  hN.isBounded_iff_bddAbove_image s

end FiniteDimSeminorm

/-- For an eventually nonnegative real-valued function along a nontrivial filter `l`, having
`EReal`-valued `limsup` equal to `0` is equivalent to converging to `0`. -/
theorem ereal_limsup_eq_zero_iff_tendsto_zero {α : Type*} {l : Filter α} [Filter.NeBot l]
    {f : α → ℝ} (hf : ∀ᶠ a in l, 0 ≤ f a) :
    Filter.limsup (fun a ↦ (f a : EReal)) l = 0 ↔ Filter.Tendsto f l (𝓝 0) := by
  constructor
  · intro hsup
    rw [← EReal.tendsto_coe, EReal.coe_zero]
    refine tendsto_of_le_liminf_of_limsup_le ?_ hsup.le
    exact Filter.le_liminf_of_le (by isBoundedDefault)
      (hf.mono fun a ha ↦ EReal.coe_nonneg.mpr ha)
  · intro hlim
    simpa [EReal.coe_zero] using (EReal.tendsto_coe.mpr hlim).limsup_eq

/-- For an eventually nonnegative real-valued function along a nontrivial filter `l`, having
`EReal`-valued `limsup` equal to `0` is equivalent to being eventually bounded above together with
having real `limsup` equal to `0`. -/
theorem ereal_limsup_eq_zero_iff_isBoundedUnder_and_limsup {α : Type*} {l : Filter α}
    [Filter.NeBot l] {f : α → ℝ} (hf : ∀ᶠ a in l, 0 ≤ f a) :
    Filter.limsup (fun a ↦ (f a : EReal)) l = 0 ↔
      Filter.IsBoundedUnder (· ≤ ·) l f ∧ Filter.limsup f l = 0 := by
  rw [ereal_limsup_eq_zero_iff_tendsto_zero hf]
  constructor
  · intro hlim
    exact ⟨hlim.isBoundedUnder_le, hlim.limsup_eq⟩
  · rintro ⟨hbdd, hlim⟩
    have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) l f := Filter.isBoundedUnder_of_eventually_ge hf
    refine tendsto_of_le_liminf_of_limsup_le ?_ hlim.le hbdd hbdd_ge
    exact Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge hf

/-- Real `limsup` characterization of convergence to `0` for eventually nonnegative functions. -/
theorem tendsto_zero_iff_isBoundedUnder_le_and_limsup_eq_zero {α : Type*} {l : Filter α}
    [Filter.NeBot l] {f : α → ℝ} (hf : 0 ≤ᶠ[l] f) :
    Filter.Tendsto f l (𝓝 0) ↔ Filter.IsBoundedUnder (· ≤ ·) l f ∧ Filter.limsup f l = 0 :=
  Optimization.tendsto_zero_iff_isBoundedUnder_le_and_limsup_eq_zero hf

/-- A nonnegative real sequence is not summable if and only if its partial sums diverge to `+∞`. -/
theorem not_summable_iff_tendsto_sum_range_atTop {γ : ℕ → ℝ} (hγ : ∀ n, 0 ≤ γ n) :
    ¬ Summable γ ↔
      Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, γ n) Filter.atTop Filter.atTop :=
  Optimization.not_summable_iff_tendsto_sum_range_atTop hγ

/-- For `α ∈ (0, 1]`, summability of the `(0, 1)`-indicator of `γ n ^ ((1 + α) / (1 - α))` holds
if and only if `α < 1` implies `Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α)))`. -/
theorem summable_indicator_Ioo_iff {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {γ : ℕ → ℝ} :
    Summable (fun n ↦ Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ γ n ^ ((1 + α) / (1 - α))) α) ↔
      (α < 1 → Summable (fun n ↦ γ n ^ ((1 + α) / (1 - α)))) := by
  rcases hα.2.eq_or_lt with rfl | hlt
  · simp
  · have hmem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hlt⟩
    simp [Set.indicator_of_mem hmem, hlt]

/-- Any real function antitone and bounded below on `[0, ∞)` has a finite limit at `+∞`. -/
theorem exists_tendsto_of_antitoneOn_Ici_bddBelow {g : ℝ → ℝ}
    (hanti : AntitoneOn g (Set.Ici (0 : ℝ))) (hbdd : BddBelow (g '' Set.Ici (0 : ℝ))) :
    ∃ L : ℝ, Filter.Tendsto g Filter.atTop (𝓝 L) :=
  Optimization.exists_tendsto_of_antitoneOn_Ici_bddBelow hanti hbdd

/-- If `f` is bounded below and `f (n + 1) - f n ≤ ε n` for a nonnegative summable `ε`, then `f`
converges and `∑' n, |f (n + 1) - f n| ≤ 2 * (∑' n, ε n) + f 0 - sInf (Set.range f)`. -/
theorem exists_tendsto_and_summable_abs_sub_of_sub_le {f ε : ℕ → ℝ}
    (hf_bdd : BddBelow (Set.range f)) (hε_nn : ∀ n, 0 ≤ ε n) (hε_sum : Summable ε)
    (hstep : ∀ n, f (n + 1) - f n ≤ ε n) :
    ∃ L : ℝ, Filter.Tendsto f Filter.atTop (𝓝 L) ∧
      Summable (fun n ↦ |f (n + 1) - f n|) ∧
      (∑' n, |f (n + 1) - f n|) ≤ 2 * (∑' n, ε n) + f 0 - sInf (Set.range f) := by
  have hpoint (n : ℕ) : |f (n + 1) - f n| ≤ 2 * ε n - (f (n + 1) - f n) :=
    abs_le.mpr ⟨by linarith [hε_nn n], by linarith [hstep n]⟩
  have hpartial (N : ℕ) :
      ∑ n ∈ Finset.range N, |f (n + 1) - f n| ≤ 2 * (∑' n, ε n) + f 0 - sInf (Set.range f) := by
    have hsum_le : ∑ n ∈ Finset.range N, |f (n + 1) - f n| ≤
        ∑ n ∈ Finset.range N, (2 * ε n - (f (n + 1) - f n)) :=
      Finset.sum_le_sum fun n _ ↦ hpoint n
    have htele : ∑ n ∈ Finset.range N, (f (n + 1) - f n) = f N - f 0 := Finset.sum_range_sub f N
    have hε_part : ∑ n ∈ Finset.range N, ε n ≤ ∑' n, ε n :=
      hε_sum.sum_le_tsum (Finset.range N) fun n _ ↦ hε_nn n
    have hinf_le : sInf (Set.range f) ≤ f N := csInf_le hf_bdd (Set.mem_range_self N)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htele] at hsum_le
    linarith
  have hsum_abs : Summable (fun n ↦ |f (n + 1) - f n|) :=
    summable_of_sum_range_le (fun n ↦ abs_nonneg _) hpartial
  have htsum_le : (∑' n, |f (n + 1) - f n|) ≤ 2 * (∑' n, ε n) + f 0 - sInf (Set.range f) :=
    Real.tsum_le_of_sum_range_le (fun n ↦ abs_nonneg _) hpartial
  have hcauchy : CauchySeq f := cauchySeq_of_summable_dist (by
    simpa [Real.dist_eq, abs_sub_comm] using hsum_abs)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨L, hL, hsum_abs, htsum_le⟩

/-- If partial sums `S n` of nonnegative `a` satisfy `S n - C * S n ^ θ ≤ B` (`θ < 1`),
then `a` is summable. -/
theorem summable_of_partial_sum_sub_pow_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {C B θ : ℝ} (hθ1 : θ < 1)
    (hbound : ∀ n, (∑ k ∈ Finset.range n, a k) - C * (∑ k ∈ Finset.range n, a k) ^ θ ≤ B) :
    Summable a :=
  Optimization.summable_of_partial_sum_sub_pow_le ha hθ1 hbound

/-- Young-coupled summability: `γ n * u n ^ 2` and `γ n ^ ((1 + ν) / (1 - ν))` summable
(`0 ≤ ν < 1`) implies `γ n ^ (1 + ν) * u n ^ (1 + ν)` is summable. -/
theorem summable_rpow_mul_of_summable_sq {γ u : ℕ → ℝ} {ν : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hγ : ∀ n, 0 ≤ γ n) (hu : ∀ n, 0 ≤ u n)
    (h1 : Summable (fun n ↦ γ n * u n ^ 2))
    (h2 : Summable (fun n ↦ γ n ^ ((1 + ν) / (1 - ν)))) :
    Summable (fun n ↦ γ n ^ (1 + ν) * u n ^ (1 + ν)) :=
  Optimization.summable_rpow_mul_of_summable_sq hν0 hν1 hγ hu h1 h2

end Papers.arxiv_2306_13086
