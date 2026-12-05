module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.InfiniteLUpperCore

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.ContigIntervals
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Infinite L-Shaped Young Diagrams: Upper Bound and Range-Condition Counterexample

This module completes the upper bound `\label{lemma-L-inf-ub}` for infinite L-shaped zero-sets
`infiniteLZeroSet r s₁ s₂` with minimal counts `(0, r)` and `(s₁, s₂)`, and establishes the
necessity of the horizontal range condition `s₁ ≤ ρ`:

1. **Good-cell composition bound**: `probReal_compl_hasGoodCellsEvent_le` bounding the probability
   that the column-wise first good cell indices sum to at least `A`.
2. **Probabilistic upper bound**:
   `stochLe_crossOriginHitTime_infiniteLZeroSet` and `isUpperPower_infiniteLZeroSet` showing
   $T \lesssim p^{-\gamma}$ under `1 ≤ s₁`, `1 ≤ s₂ < r`, `r ≤ ρ`, and `s₁ ≤ ρ`.
3. **Necessity of the horizontal range bound**: `not_isUpperPower_infiniteLZeroSet_of_two_mul_lt`
   and the concrete counterexample `not_isPureCriticalPower_infiniteLZeroSet_2_5_1` showing that
   when `2 * ρ < s₁` (still satisfying `IsSupercriticalCrossRange`), `(s₁, s₂)` can never fire and
   $T \lesssim p^{-\gamma}$ fails.

## Main declarations

- `Papers.arxiv_2305_04378.stochLe_crossOriginHitTime_infiniteLZeroSet`,
  `Papers.arxiv_2305_04378.isUpperPower_infiniteLZeroSet`,
  `Papers.arxiv_2305_04378.not_isUpperPower_infiniteLZeroSet_of_two_mul_lt`,
  `Papers.arxiv_2305_04378.not_isPureCriticalPower_infiniteLZeroSet_2_5_1`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-L-infinite}`, `\label{lemma-L-inf-ub}` (lines 2907–3012).

## Formalization Notes

1. `lng2.tex` (`arXiv:2305.04378v1`), `\label{thm-L-infinite}`
   (lines 546–552) and `\label{lemma-L-inf-ub}` (lines 2909–3012): the standing range condition
   for infinite-width zero-sets only requires `r ≤ ρ` and omits an upper bound on `s₁`. When
   `2 * ρ < s₁` (for example `r = 2, s₁ = 5, s₂ = 1, ρ = 2`), `crossHorizCount ρ x A ≤ 2 * ρ < s₁`
   for every `x ∉ A`, so the dynamics collapses to 1D vertical threshold-`r` growth with
   $T \gtrsim p^{-r}$ while $\gamma = (r s_1 + s_2)/(1 + s_1) < r$, falsifying `lemma-L-inf-ub`
   and `thm-L-infinite` (`not_isPureCriticalPower_infiniteLZeroSet_2_5_1`). Adding `s₁ ≤ ρ`
   (used implicitly in `fig-Linf-super` when advancing from an `s₁`-column strip) repairs the
   upper bound (`stochLe_crossOriginHitTime_infiniteLZeroSet`).
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset unitInterval

/-! ### 1. Good-cell event and `\label{lemma-L-inf-ub}` -/

section ProbabilisticUpper

/-- Event `G_good`: every column `c < A` contains a good cell `j_c < A` with `∑ c < A, j_c < A`. -/
private def hasGoodCellsEvent (s₂ A h : ℕ) : Set (Set (ℤ × ℤ)) :=
  {ξ₀ | ∃ goodRow : ℕ → ℕ, (∀ c < A, goodRow c < A ∧
    HasContigIntervalIn (vertLineMap (c : ℤ) ((goodRow c * h : ℕ) : ℤ)) s₂ h ξ₀) ∧
    (∑ c ∈ Finset.range A, goodRow c) < A}

private lemma measurableSet_hasGoodCellsEvent (s₂ A h : ℕ) :
    MeasurableSet (hasGoodCellsEvent s₂ A h) := by
  classical
  let G : Finset (Fin A → ℕ) :=
    (Fintype.piFinset fun _ : Fin A ↦ Finset.range A).filter
      (fun g : Fin A → ℕ ↦ (∑ c : Fin A, g c) < A)
  have heq : hasGoodCellsEvent s₂ A h =
      ⋃ g ∈ G, ⋂ c : Fin A,
        {ξ₀ | HasContigIntervalIn (vertLineMap (c.1 : ℤ) ((g c * h : ℕ) : ℤ)) s₂ h ξ₀} := by
    ext ξ₀
    simp only [hasGoodCellsEvent, Set.mem_ofPred_eq, Set.mem_iUnion, G, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_range, Set.mem_iInter, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨goodRow, hgr, hsum⟩
      refine ⟨fun c ↦ goodRow c.1, ⟨fun c ↦ (hgr c.1 c.2).1, ?_⟩, fun c ↦ (hgr c.1 c.2).2⟩
      rwa [Fin.sum_univ_eq_sum_range]
    · rintro ⟨g, ⟨hg_lt, hg_sum⟩, hcell⟩
      refine ⟨fun c ↦ if hc : c < A then g ⟨c, hc⟩ else 0, fun c hc ↦ ?_, ?_⟩
      · simp only [hc, ↓reduceDIte]
        exact ⟨hg_lt ⟨c, hc⟩, hcell ⟨c, hc⟩⟩
      · have hseq : ∑ c ∈ Finset.range A, (if hc : c < A then g ⟨c, hc⟩ else 0) =
            ∑ c : Fin A, g c := by
          rw [← Fin.sum_univ_eq_sum_range (fun c ↦ if hc : c < A then g ⟨c, hc⟩ else 0)]
          exact Finset.sum_congr rfl fun c _ ↦ by simp [c.2]
        rwa [hseq]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_hasContigIntervalIn _ _ _

/-- Complement probability bound for `hasGoodCellsEvent`: if each cell fails to be good with
probability at most `q`, then `P((hasGoodCellsEvent s₂ A h)ᶜ) ≤ (4 * q) ^ A`. -/
private lemma probReal_compl_hasGoodCellsEvent_le {s₂ A h : ℕ} (p : unitInterval)
    {q : ℝ} (hq0 : 0 ≤ q)
    (hbad : ∀ c j : ℕ, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | HasContigIntervalIn (vertLineMap (c : ℤ) ((j * h : ℕ) : ℤ)) s₂ h ξ₀}ᶜ ≤ q) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (hasGoodCellsEvent s₂ A h)ᶜ ≤ (4 * q) ^ A := by
  classical
  let Comps : Finset (Fin A → ℕ) :=
    (Fintype.piFinset fun _ : Fin A ↦ Finset.range (A + 1)).filter
      (fun k : Fin A → ℕ ↦ ∑ c : Fin A, k c = A)
  let badCell : ℕ × ℕ → Set (Set (ℤ × ℤ)) := fun cj ↦
    {ξ₀ | HasContigIntervalIn (vertLineMap (cj.1 : ℤ) ((cj.2 * h : ℕ) : ℤ)) s₂ h ξ₀}ᶜ
  let idxSet : (Fin A → ℕ) → Finset (ℕ × ℕ) := fun k ↦
    Finset.univ.biUnion fun c : Fin A ↦ (Finset.range (k c)).image fun j ↦ (c.1, j)
  let badComp : (Fin A → ℕ) → Set (Set (ℤ × ℤ)) := fun k ↦
    ⋂ cj ∈ idxSet k, badCell cj
  have hsub : (hasGoodCellsEvent s₂ A h)ᶜ ⊆ ⋃ k ∈ Comps, badComp k := by
    intro ξ₀ hnot
    let m : Fin A → ℕ := fun c ↦
      if hex : ∃ j < A, HasContigIntervalIn (vertLineMap (c.1 : ℤ) ((j * h : ℕ) : ℤ)) s₂ h ξ₀
      then Nat.find hex else A
    have hm_le : ∀ c : Fin A, m c ≤ A := fun c ↦ by
      dsimp only [m]; split_ifs with hex
      · exact (Nat.find_spec hex).1.le
      · exact le_rfl
    have hm_bad : ∀ c : Fin A, ∀ j < m c, ξ₀ ∈ badCell (c.1, j) := fun c j hj ↦ by
      dsimp only [m] at hj; split_ifs at hj with hex
      · intro hgood
        exact Nat.find_min hex hj ⟨lt_trans hj (Nat.find_spec hex).1, hgood⟩
      · intro hgood; exact hex ⟨j, hj, hgood⟩
    have hsum_ge : A ≤ ∑ c : Fin A, m c := by
      by_contra hlt; push Not at hlt
      apply hnot
      have hall : ∀ c : Fin A, ∃ j < A,
          HasContigIntervalIn (vertLineMap (c.1 : ℤ) ((j * h : ℕ) : ℤ)) s₂ h ξ₀ := fun c ↦ by
        by_contra hnone
        have hmA : m c = A := by simp only [m, hnone, ↓reduceDIte]
        have hle : m c ≤ ∑ i : Fin A, m i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
        omega
      refine ⟨fun c ↦ if hc : c < A then m ⟨c, hc⟩ else 0, fun c hc ↦ ?_, ?_⟩
      · simp only [hc, ↓reduceDIte]
        have hex := hall ⟨c, hc⟩
        have hm_eq : m ⟨c, hc⟩ = Nat.find hex := by simp only [m, hex, ↓reduceDIte]
        rw [hm_eq]; exact Nat.find_spec hex
      · have hseq : ∑ c ∈ Finset.range A, (if hc : c < A then m ⟨c, hc⟩ else 0) =
            ∑ c : Fin A, m c := by
          rw [← Fin.sum_univ_eq_sum_range (fun c ↦ if hc : c < A then m ⟨c, hc⟩ else 0)]
          exact Finset.sum_congr rfl fun c _ ↦ by simp [c.2]
        rwa [hseq]
    let pref : ℕ → ℕ := fun i ↦
      ∑ c ∈ Finset.univ.filter (fun c : Fin A ↦ c.1 < i), m c
    let k : Fin A → ℕ := fun c ↦ min (m c) (A - pref c.1)
    have hpref_succ : ∀ (i : ℕ) (hi : i < A), pref (i + 1) = pref i + m ⟨i, hi⟩ := fun i hi ↦ by
      dsimp only [pref]
      have hins : Finset.univ.filter (fun c : Fin A ↦ c.1 < i + 1) =
          insert ⟨i, hi⟩ (Finset.univ.filter (fun c : Fin A ↦ c.1 < i)) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hins, Finset.sum_insert (by simp), add_comm]
    have hksum_pref : ∀ i ≤ A,
        ∑ c ∈ Finset.univ.filter (fun c : Fin A ↦ c.1 < i), k c = min (pref i) A := by
      intro i
      induction i with
      | zero =>
        intro _; simp [pref]
      | succ i ih =>
        intro hi
        have hins : Finset.univ.filter (fun c : Fin A ↦ c.1 < i + 1) =
            insert ⟨i, hi⟩ (Finset.univ.filter (fun c : Fin A ↦ c.1 < i)) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hins, Finset.sum_insert (by simp), ih (by omega), hpref_succ i hi]
        dsimp only [k]; omega
    have hk_sum : ∑ c : Fin A, k c = A := by
      have h1 := hksum_pref A le_rfl
      have hfilt : Finset.univ.filter (fun c : Fin A ↦ c.1 < A) = Finset.univ := by
        ext c; simp
      rw [hfilt] at h1
      have hpA : pref A = ∑ c : Fin A, m c := by dsimp only [pref]; rw [hfilt]
      rw [hpA] at h1; omega
    have hk_mem : k ∈ Comps := by
      refine Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun c ↦ Finset.mem_range.mpr ?_, hk_sum⟩
      have : k c ≤ m c := min_le_left _ _
      have := hm_le c; omega
    refine Set.mem_iUnion₂.mpr ⟨k, hk_mem, Set.mem_iInter₂.mpr fun cj hcj ↦ ?_⟩
    rw [Finset.mem_biUnion] at hcj
    obtain ⟨c, _, hcj'⟩ := hcj
    rw [Finset.mem_image] at hcj'
    obtain ⟨j, hj, rfl⟩ := hcj'
    rw [Finset.mem_range] at hj
    exact hm_bad c j (lt_of_lt_of_le hj (min_le_left _ _))
  have hcomp_prob : ∀ k ∈ Comps,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (badComp k) ≤ q ^ A := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hdisj : (idxSet k : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun cj ↦ ({(cj.1 : ℤ)} : Set ℤ) ×ˢ
          {y : ℤ | ((cj.2 * h : ℕ) : ℤ) ≤ y ∧ y < (((cj.2 + 1) * h : ℕ) : ℤ)}) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx1, hy1a, hy1b⟩ ⟨hx2, hy2a, hy2b⟩
      rw [Set.mem_singleton_iff] at hx1 hx2
      have h1 : a.1 = b.1 := by omega
      have h2 : a.2 ≠ b.2 := fun h2 ↦ hab (Prod.ext h1 h2)
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · have : (a.2 + 1) * h ≤ b.2 * h := Nat.mul_le_mul_right h hlt
        omega
      · have : (b.2 + 1) * h ≤ a.2 * h := Nat.mul_le_mul_right h hgt
        omega
    have hfact := setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p (idxSet k)
      (A := badCell) hdisj
      (fun cj _ ↦ (measurableSet_hasContigIntervalIn _ _ _).compl)
      (fun cj _ ξ₀ ↦ by
        refine not_congr ?_
        simp only [Set.mem_ofPred_eq, hasContigIntervalIn_def, vertLineMap_def]
        refine exists_congr fun i ↦ and_congr_right fun hi ↦ forall₂_congr fun u hu ↦ ?_
        have hrange : ((cj.2 * h : ℕ) : ℤ) ≤ ((cj.2 * h : ℕ) : ℤ) + ((i + u : ℕ) : ℤ) ∧
            ((cj.2 * h : ℕ) : ℤ) + ((i + u : ℕ) : ℤ) < (((cj.2 + 1) * h : ℕ) : ℤ) := by
          have : (cj.2 + 1) * h = cj.2 * h + h := by ring
          omega
        exact ⟨fun h ↦ ⟨h, rfl, hrange⟩, fun h ↦ h.1⟩)
    have hcard : #(idxSet k) = A := by
      dsimp only [idxSet]
      rw [Finset.card_biUnion]
      · simp_rw [Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.inj hab).2),
          Finset.card_range]
        exact hk.2
      · intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro cj h1 h2
        rw [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        obtain ⟨_, _, heq⟩ := h2
        have hc := (Prod.mk.inj heq).1
        exact hne (Fin.ext hc.symm)
    rw [show badComp k = ⋂ cj ∈ idxSet k, badCell cj from rfl, hfact]
    calc
      ∏ cj ∈ idxSet k, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (badCell cj)
        ≤ ∏ _cj ∈ idxSet k, q :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun cj _ ↦ hbad cj.1 cj.2
      _ = q ^ #(idxSet k) := Finset.prod_const q
      _ = q ^ A := by rw [hcard]
  have hm_union : (setBer((Set.univ : Set (ℤ × ℤ)), p)) (⋃ k ∈ Comps, badComp k) ≤
      ∑ k ∈ Comps, (setBer((Set.univ : Set (ℤ × ℤ)), p)) (badComp k) :=
    measure_biUnion_finset_le Comps badComp
  have hfin : ∑ k ∈ Comps, (setBer((Set.univ : Set (ℤ × ℤ)), p)) (badComp k) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (hasGoodCellsEvent s₂ A h)ᶜ
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋃ k ∈ Comps, badComp k) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (∑ k ∈ Comps, (setBer((Set.univ : Set (ℤ × ℤ)), p)) (badComp k)).toReal :=
        ENNReal.toReal_mono hfin hm_union
    _ = ∑ k ∈ Comps, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (badComp k) :=
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    _ ≤ ∑ _k ∈ Comps, q ^ A := Finset.sum_le_sum hcomp_prob
    _ = (#Comps : ℝ) * q ^ A := by simp [nsmul_eq_mul]
    _ ≤ ((4 ^ A : ℕ) : ℝ) * q ^ A :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_compositions_le_four_pow A)
          (pow_nonneg hq0 A)
    _ = (4 * q) ^ A := by push_cast; rw [mul_pow]

/-- **`\label{lemma-L-inf-ub}` (stochastic upper bound)**: for `1 ≤ s₁`, `1 ≤ s₂ < r`, `r ≤ ρ`,
and `s₁ ≤ ρ`, the origin hitting time satisfies $T \lesssim p^{-\gamma}$ with
$\gamma = \frac{r s_1 + s_2}{1 + s_1}$. -/
theorem stochLe_crossOriginHitTime_infiniteLZeroSet {r s₁ s₂ ρ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) (hρ : r ≤ ρ) (hs₁ρ : s₁ ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-infiniteLGamma r s₁ s₂)) := by
  have hr : 1 ≤ r := by omega
  let γ := infiniteLGamma r s₁ s₂
  have hgs_pos : 0 < γ - (s₂ : ℝ) := infiniteLGamma_sub_s2_pos hs₁ hs₂r
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-γ) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp (-γ)
  have hmT : ∀ p : unitInterval,
      Measurable (fun ξ₀ ↦ (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞)) :=
    fun _ ↦ (measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)
  rw [stochLe_iff_withHighProb_le hmT ha_pos]
  intro t ht_pos ho
  let h : unitInterval → ℕ := fun p ↦
    max r (Nat.ceil (4 * (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ))))
  let A : unitInterval → ℕ := fun p ↦ Nat.floor (t p / (6 * (h p : ℝ)))
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := by exact_mod_cast hs₂
  have hh_ge_r : ∀ p, r ≤ h p := fun p ↦ le_max_left _ _
  have hh_pos : ∀ p, 1 ≤ h p := fun p ↦ le_trans hr (hh_ge_r p)
  have hp_neg_s2 : Tendsto (fun p : unitInterval ↦ (p : ℝ) ^ (-(s₂ : ℝ))) smallProbFilter atTop :=
    tendsto_rpow_neg_atTop_smallProbFilter hs₂_pos
  have hh_bounds : ∀ᶠ p : unitInterval in smallProbFilter,
      4 * (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) ≤ (h p : ℝ) ∧
        (h p : ℝ) ≤ 5 * (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) := by
    have hbig := hp_neg_s2.eventually (Filter.eventually_ge_atTop (max ((r : ℝ) / (4 * (s₂ : ℝ)))
      (1 / (s₂ : ℝ))))
    filter_upwards [hbig] with p hp
    have h1 : (r : ℝ) ≤ 4 * (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) := by
      have := (le_max_left _ _).trans hp
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (s₂ : ℝ))).mp this
      linarith
    have h2 : 1 ≤ (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) := by
      have := (le_max_right _ _).trans hp
      have := (div_le_iff₀ hs₂_pos).mp this
      linarith
    have hceil_ge : 4 * (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) ≤
        (Nat.ceil (4 * (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ))) : ℝ) := Nat.le_ceil _
    have hceil_lt : (Nat.ceil (4 * (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ))) : ℝ) <
        4 * (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) + 1 :=
      Nat.ceil_lt_add_one ((Nat.cast_nonneg r).trans h1)
    have hmax_eq : h p = Nat.ceil (4 * (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ))) := by
      dsimp only [h]; exact max_eq_right (by exact_mod_cast h1.trans hceil_ge)
    rw [hmax_eq]
    exact ⟨hceil_ge, by linarith⟩
  have hA_ratio : Tendsto (fun p : unitInterval ↦ (A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ)))
      smallProbFilter atTop := by
    rw [tendsto_atTop]
    intro M
    let δ : ℝ := 1 / (60 * (s₂ : ℝ) * (max M 1 + 1))
    have hδ : 0 < δ := by positivity
    filter_upwards [eventually_pos_smallProbFilter, ht_pos, hh_bounds, ho.bound hδ,
      (tendsto_rpow_pos_zero_smallProbFilter hgs_pos).eventually (gt_mem_nhds zero_lt_one)]
      with p hp hpt ⟨_, hh_hi⟩ hbound hpgs
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp (-γ)).le,
      Real.norm_of_nonneg hpt.le] at hbound
    have htp_ge : (60 * (s₂ : ℝ) * (max M 1 + 1)) * (p : ℝ) ^ (-γ) ≤ t p := by
      have hpos : (0 : ℝ) < 60 * (s₂ : ℝ) * (max M 1 + 1) := by positivity
      have h1 : (p : ℝ) ^ (-γ) ≤ t p / (60 * (s₂ : ℝ) * (max M 1 + 1)) := by
        simpa only [δ, one_div, inv_mul_eq_div] using hbound
      have h2 := (le_div_iff₀ hpos).mp h1
      linarith
    have hdiv_ge : 2 * (max M 1 + 1) * (p : ℝ) ^ (-(γ - (s₂ : ℝ))) ≤ t p / (6 * (h p : ℝ)) := by
      have hden_pos : (0 : ℝ) < 6 * (h p : ℝ) := by
        have : (0 : ℝ) < (h p : ℝ) := by exact_mod_cast hh_pos p
        positivity
      rw [le_div_iff₀ hden_pos]
      have hexp : (p : ℝ) ^ (-(γ - (s₂ : ℝ))) * (p : ℝ) ^ (-(s₂ : ℝ)) = (p : ℝ) ^ (-γ) := by
        rw [← Real.rpow_add hp]; congr 1; ring
      calc
        2 * (max M 1 + 1) * (p : ℝ) ^ (-(γ - (s₂ : ℝ))) * (6 * (h p : ℝ))
          ≤ 2 * (max M 1 + 1) * (p : ℝ) ^ (-(γ - (s₂ : ℝ))) *
              (6 * (5 * (s₂ : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
        _ = 60 * (s₂ : ℝ) * (max M 1 + 1) *
              ((p : ℝ) ^ (-(γ - (s₂ : ℝ))) * (p : ℝ) ^ (-(s₂ : ℝ))) := by ring
        _ = 60 * (s₂ : ℝ) * (max M 1 + 1) * (p : ℝ) ^ (-γ) := by rw [hexp]
        _ ≤ t p := htp_ge
    have hfloor : t p / (6 * (h p : ℝ)) - 1 < (A p : ℝ) := by
      have := Nat.lt_floor_add_one (t p / (6 * (h p : ℝ)))
      linarith
    have hA_ge : (max M 1 + 1) * (p : ℝ) ^ (-(γ - (s₂ : ℝ))) - 1 ≤ (A p : ℝ) := by
      have : (0 : ℝ) < (p : ℝ) ^ (-(γ - (s₂ : ℝ))) := Real.rpow_pos_of_pos hp _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hA_ge (Real.rpow_pos_of_pos hp (γ - (s₂ : ℝ))).le
    have hcancel : (p : ℝ) ^ (-(γ - (s₂ : ℝ))) * (p : ℝ) ^ (γ - (s₂ : ℝ)) = 1 := by
      rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
    have hlhs : ((max M 1 + 1) * (p : ℝ) ^ (-(γ - (s₂ : ℝ))) - 1) * (p : ℝ) ^ (γ - (s₂ : ℝ)) =
        max M 1 + 1 - (p : ℝ) ^ (γ - (s₂ : ℝ)) := by
      rw [sub_mul, mul_assoc, hcancel, mul_one, one_mul]
    rw [hlhs] at hmul
    linarith [le_max_left M 1]
  have hA_atTop : Tendsto (fun p : unitInterval ↦ (A p : ℝ)) smallProbFilter atTop := by
    rw [tendsto_atTop] at hA_ratio ⊢
    intro M
    filter_upwards [eventually_pos_smallProbFilter, hA_ratio M] with p hp hM
    have hle1 : (p : ℝ) ^ (γ - (s₂ : ℝ)) ≤ 1 :=
      Real.rpow_le_one hp.le (unitInterval.le_one p) hgs_pos.le
    nlinarith [Nat.cast_nonneg (α := ℝ) (A p)]
  have hG1 : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ infiniteLHasStripEvent r s₁ (A p) (A p * h p)) := by
    rw [withHighProb_iff_tendsto_compl_zero
      (Eventually.of_forall fun p ↦ measurableSet_infiniteLHasStripEvent r s₁ (A p) (A p * h p))]
    have hexp_arg : Tendsto (fun p : unitInterval ↦
        ((A p / s₁ : ℕ) : ℝ) *
          (min (((A p * h p : ℕ) : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ))) ^ s₁)
        smallProbFilter atTop := by
      rw [tendsto_atTop]
      intro M
      let K : ℝ := (2 * (s₁ : ℝ)) * (4 * (r : ℝ)) ^ s₁ * max M 1
      have hA_big := hA_atTop.eventually (Filter.eventually_ge_atTop (max (2 * (s₁ : ℝ)) K))
      have hrat_big := hA_ratio.eventually (Filter.eventually_ge_atTop (K + 1))
      filter_upwards [eventually_pos_smallProbFilter, hh_bounds, hA_big, hrat_big]
        with p hp ⟨hh_lo, _⟩ hAb hrb
      have hAs₁ : s₁ ≤ A p := by
        have h1 : (2 * (s₁ : ℝ)) ≤ (A p : ℝ) := (le_max_left _ _).trans hAb
        have h2 : (s₁ : ℝ) ≤ (A p : ℝ) := by linarith
        exact_mod_cast h2
      have hdiv_ge : (A p : ℝ) / (2 * (s₁ : ℝ)) ≤ ((A p / s₁ : ℕ) : ℝ) := by
        have hmod : s₁ * (A p / s₁) + A p % s₁ = A p := Nat.div_add_mod (A p) s₁
        have hlt : A p % s₁ < s₁ := Nat.mod_lt (A p) hs₁
        have h1 : s₁ ≤ s₁ * (A p / s₁) := Nat.le_mul_of_pos_right s₁ (Nat.div_pos hAs₁ hs₁)
        have hnat : A p ≤ (A p / s₁) * (2 * s₁) := by nlinarith
        exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (s₁ : ℝ))).mpr
          (by exact_mod_cast hnat)
      by_cases hmin1 : 1 ≤ ((A p * h p : ℕ) : ℝ) * (p : ℝ) ^ r
      · rw [min_eq_right hmin1]
        have hAK : K ≤ (A p : ℝ) := (le_max_right _ _).trans hAb
        have h1 : max M 1 ≤ (A p : ℝ) / (2 * (s₁ : ℝ)) * (1 / (4 * (r : ℝ))) ^ s₁ := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_div]
          rw [le_div_iff₀ (by positivity)]
          dsimp only [K] at hAK; linarith
        have h2 : (A p : ℝ) / (2 * (s₁ : ℝ)) * (1 / (4 * (r : ℝ))) ^ s₁ ≤
            ((A p / s₁ : ℕ) : ℝ) * (1 / (4 * (r : ℝ))) ^ s₁ :=
          mul_le_mul_of_nonneg_right hdiv_ge (by positivity)
        exact (le_max_left M 1).trans (h1.trans h2)
      · have hmin_lt := lt_of_not_ge hmin1
        rw [min_eq_left hmin_lt.le]
        have hAhp : (A p : ℝ) * (p : ℝ) ^ ((r : ℝ) - (s₂ : ℝ)) ≤
            ((A p * h p : ℕ) : ℝ) * (p : ℝ) ^ r := by
          push_cast
          have h1 : (p : ℝ) ^ (-(s₂ : ℝ)) * (p : ℝ) ^ (r : ℝ) =
              (p : ℝ) ^ ((r : ℝ) - (s₂ : ℝ)) := by
            rw [← Real.rpow_add hp]; congr 1; ring
          have h2 : (p : ℝ) ^ (-(s₂ : ℝ)) ≤ (h p : ℝ) := by
            have : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂
            have : 0 ≤ (p : ℝ) ^ (-(s₂ : ℝ)) := (Real.rpow_pos_of_pos hp _).le
            nlinarith
          have hpr : (p : ℝ) ^ r = (p : ℝ) ^ (r : ℝ) := (Real.rpow_natCast (p : ℝ) r).symm
          rw [hpr, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hp _).le).trans_eq' h1)
            (Nat.cast_nonneg _)
        have hpow_ge : ((A p : ℝ) * (p : ℝ) ^ ((r : ℝ) - (s₂ : ℝ))) ^ s₁ / (4 * (r : ℝ)) ^ s₁ ≤
            (((A p * h p : ℕ) : ℝ) * (p : ℝ) ^ r / (4 * (r : ℝ))) ^ s₁ := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hAhp s₁) (by positivity)
        have hexp_s1 : (A p : ℝ) * ((A p : ℝ) * (p : ℝ) ^ ((r : ℝ) - (s₂ : ℝ))) ^ s₁ =
            ((A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ))) ^ (1 + s₁) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ', add_comm 1 s₁, mul_pow,
            ← Real.rpow_natCast ((p : ℝ) ^ ((r : ℝ) - (s₂ : ℝ))) s₁,
            ← Real.rpow_mul hp.le,
            ← Real.rpow_natCast ((p : ℝ) ^ (γ - (s₂ : ℝ))) (s₁ + 1),
            ← Real.rpow_mul hp.le]
          congr 2
          dsimp only [γ]; rw [infiniteLGamma_sub_s2]
          have hden : ((1 + s₁ : ℕ) : ℝ) ≠ 0 := by positivity
          have hcast : ((s₁ + 1 : ℕ) : ℝ) = ((1 + s₁ : ℕ) : ℝ) := by push_cast; ring
          rw [hcast, div_mul_cancel₀ _ hden]
        have hpow1 : K ≤ ((A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ))) ^ (1 + s₁) := by
          have hK_pos : 0 < K := by positivity
          have hge1 : 1 ≤ (A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ)) := by linarith
          calc
            K ≤ (A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ)) := by linarith
            _ = ((A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ))) ^ 1 := (pow_one _).symm
            _ ≤ ((A p : ℝ) * (p : ℝ) ^ (γ - (s₂ : ℝ))) ^ (1 + s₁) :=
                pow_le_pow_right₀ hge1 (by omega)
        have hcalc : max M 1 ≤
            (A p : ℝ) / (2 * (s₁ : ℝ)) *
              (((A p : ℝ) * (p : ℝ) ^ ((r : ℝ) - (s₂ : ℝ))) ^ s₁ / (4 * (r : ℝ)) ^ s₁) := by
          rw [div_mul_div_comm, hexp_s1, le_div_iff₀ (by positivity)]
          dsimp only [K] at hpow1; linarith
        exact (le_max_left M 1).trans (hcalc.trans
          ((mul_le_mul_of_nonneg_left hpow_ge (by positivity)).trans
            (mul_le_mul_of_nonneg_right hdiv_ge (by positivity))))
    have hexp0 : Tendsto (fun p : unitInterval ↦
        Real.exp (-((A p / s₁ : ℕ) : ℝ) *
          (min (((A p * h p : ℕ) : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ))) ^ s₁))
        smallProbFilter (nhds 0) := by
      have hneg : Tendsto (fun p : unitInterval ↦
          -((A p / s₁ : ℕ) : ℝ) *
            (min (((A p * h p : ℕ) : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ))) ^ s₁)
          smallProbFilter atBot := by
        simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hexp_arg
      exact Real.tendsto_exp_atBot.comp hneg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hA_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with p hA1
    have hA1' : 1 ≤ A p := by exact_mod_cast hA1
    have hrH : r ≤ A p * h p := le_trans (hh_ge_r p) (Nat.le_mul_of_pos_left (h p) hA1')
    exact probReal_compl_infiniteLHasStripEvent_le hr hrH p
  have hGgood : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ hasGoodCellsEvent s₂ (A p) (h p)) := by
    rw [withHighProb_iff_tendsto_compl_zero
      (Eventually.of_forall fun p ↦ measurableSet_hasGoodCellsEvent s₂ (A p) (h p))]
    have hhalf_pow : Tendsto (fun p : unitInterval ↦ ((1 / 2 : ℝ) ^ (A p)))
        smallProbFilter (nhds 0) := by
      have hnat : Tendsto A smallProbFilter atTop := by
        rw [tendsto_atTop] at hA_atTop ⊢
        intro N
        filter_upwards [hA_atTop (N : ℝ)] with p hp
        exact_mod_cast hp
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hnat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf_pow
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_pos_smallProbFilter, hh_bounds,
      (tendsto_rpow_pos_zero_smallProbFilter hs₂_pos).eventually (gt_mem_nhds zero_lt_one)]
      with p hp ⟨hh_lo, _⟩ hp_lt1
    have hcell_bad : ∀ c j : ℕ, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | HasContigIntervalIn (vertLineMap (c : ℤ) ((j * h p : ℕ) : ℤ)) s₂ (h p) ξ₀}ᶜ ≤
          1 / 8 := by
      intro c j
      rw [probReal_compl_eq_one_sub (measurableSet_hasContigIntervalIn _ _ _)]
      have hexp := hasContigIntervalIn_prob_ge_exp (k := s₂) (n := h p)
        ((vertLineMap_injective (c : ℤ) ((j * h p : ℕ) : ℤ)).injOn) p
      have hdiv_ge : 3 ≤ ((h p / s₂ : ℕ) : ℝ) * (p : ℝ) ^ s₂ := by
        have h1 : (h p : ℝ) / (s₂ : ℝ) - 1 ≤ ((h p / s₂ : ℕ) : ℝ) := by
          have hmod : s₂ * (h p / s₂) + h p % s₂ = h p := Nat.div_add_mod (h p) s₂
          have hlt : h p % s₂ < s₂ := Nat.mod_lt (h p) hs₂
          have hnat : h p < (h p / s₂ + 1) * s₂ := by nlinarith
          have hr1 : (h p : ℝ) < (((h p / s₂ : ℕ) : ℝ) + 1) * (s₂ : ℝ) := by exact_mod_cast hnat
          have hr2 := (div_lt_iff₀ hs₂_pos).mpr hr1
          linarith
        have h2 : 4 * (p : ℝ) ^ (-(s₂ : ℝ)) ≤ (h p : ℝ) / (s₂ : ℝ) := by
          rw [le_div_iff₀ hs₂_pos]; linarith
        have h3 : 4 * (p : ℝ) ^ (-(s₂ : ℝ)) - 1 ≤ ((h p / s₂ : ℕ) : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_right h3 (pow_nonneg hp.le s₂)
        have hps2 : (p : ℝ) ^ s₂ = (p : ℝ) ^ (s₂ : ℝ) := (Real.rpow_natCast (p : ℝ) s₂).symm
        have hcancel : (p : ℝ) ^ (-(s₂ : ℝ)) * (p : ℝ) ^ s₂ = 1 := by
          rw [hps2, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
        have hlhs : (4 * (p : ℝ) ^ (-(s₂ : ℝ)) - 1) * (p : ℝ) ^ s₂ = 4 - (p : ℝ) ^ s₂ := by
          rw [sub_mul, mul_assoc, hcancel, mul_one, one_mul]
        rw [hlhs] at hmul; linarith [hmul, hps2, hp_lt1]
      have hexp3 : Real.exp (-((h p / s₂ : ℕ) : ℝ) * (p : ℝ) ^ s₂) ≤ 1 / 8 := by
        have h1 : Real.exp (-((h p / s₂ : ℕ) : ℝ) * (p : ℝ) ^ s₂) ≤ Real.exp (-3) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 : (8 : ℝ) ≤ Real.exp 3 := by
          have : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
          have hpow : (Real.exp 1) ^ 3 = Real.exp 3 := by
            rw [← Real.exp_nat_mul]; norm_num
          linarith
        have h4 : Real.exp (-3) ≤ 1 / 8 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) h3
        exact h1.trans h4
      linarith
    have hbound := probReal_compl_hasGoodCellsEvent_le (s₂ := s₂) (A := A p) (h := h p) p
      (by norm_num : (0 : ℝ) ≤ 1 / 8) hcell_bad
    rw [show (4 : ℝ) * (1 / 8 : ℝ) = 1 / 2 by norm_num] at hbound
    exact hbound
  have hinter := hG1.inter hGgood
    (Eventually.of_forall fun p ↦ measurableSet_infiniteLHasStripEvent r s₁ (A p) (A p * h p))
    (Eventually.of_forall fun p ↦ measurableSet_hasGoodCellsEvent s₂ (A p) (h p))
  refine hinter.mono ?_
  filter_upwards [ht_pos, hA_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))]
    with p hpt hA1 ξ₀ ⟨h1, h2⟩
  have hA1' : 1 ≤ A p := by exact_mod_cast hA1
  rw [infiniteLHasStripEvent_def] at h1
  have hocc := infiniteL_box_occupied_of_strip_and_goodCells hs₁ hs₂ hs₂r hρ hs₁ρ (hh_ge_r p) h1 h2
    0 hA1' 0 (mul_pos hA1' (hh_pos p))
  have hhit : crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ ≤ ((5 * A p * h p : ℕ) : ℕ∞) :=
    crossOriginHitTime_le_coe_iff.mpr (by simpa using hocc)
  have htime_le : ((5 * A p * h p : ℕ) : ℝ) ≤ t p := by
    have hfloor_le : (A p : ℝ) ≤ t p / (6 * (h p : ℝ)) :=
      Nat.floor_le (div_nonneg hpt.le (by positivity))
    have hden_pos : (0 : ℝ) < 6 * (h p : ℝ) := by
      have : (0 : ℝ) < (h p : ℝ) := by exact_mod_cast hh_pos p
      positivity
    have h6 : (A p : ℝ) * (6 * (h p : ℝ)) ≤ t p := (le_div_iff₀ hden_pos).mp hfloor_le
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (A p), Nat.cast_nonneg (α := ℝ) (h p)]
  refine (ennrealLeReal_of_nonneg hpt.le).mpr ?_
  calc
    (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞)
      ≤ (((5 * A p * h p : ℕ) : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hhit
    _ = ((5 * A p * h p : ℕ) : ℝ≥0∞) := ENat.toENNReal_coe _
    _ = ENNReal.ofReal ((5 * A p * h p : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (t p) := ENNReal.ofReal_le_ofReal htime_le

/-- **`\label{lemma-L-inf-ub}` (`IsUpperPower` form)**: under `1 ≤ s₁`, `1 ≤ s₂ < r`, `r ≤ ρ`,
and `s₁ ≤ ρ`, $\gamma = \frac{r s_1 + s_2}{1 + s_1}$ is an upper power for
`infiniteLZeroSet r s₁ s₂`. -/
theorem isUpperPower_infiniteLZeroSet {r s₁ s₂ ρ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) (hρ : r ≤ ρ) (hs₁ρ : s₁ ≤ ρ) :
    IsUpperPower (infiniteLZeroSet r s₁ s₂) ρ (infiniteLGamma r s₁ s₂) := by
  have hle := stochLe_crossOriginHitTime_infiniteLZeroSet hs₁ hs₂ hs₂r hρ hs₁ρ
  rw [isUpperPower_def]
  refine ⟨infiniteLGamma_pos hs₂, fun ε hε ↦ ?_⟩
  rw [stochLe_def] at hle ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hle
    (Eventually.of_forall fun _ ↦ limsup_measureReal_nonneg_smallProbFilter _) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
  refine limsup_measureReal_mono_smallProbFilter
    (eventually_pos_smallProbFilter.mono fun p hp _ hω ↦ hω.mono le_rfl ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)) hc.le

end ProbabilisticUpper

/-! ### 2. Counterexample when `2 * ρ < s₁` (missing range hypothesis) -/

section RangeCounterexample

/-- If `2 * ρ < s₁`, then for every `x ∉ A`, `crossHorizCount ρ x A ≤ 2 * ρ < s₁`, so
`infiniteLZeroSet r s₁ s₂` reduces to pure vertical threshold-`r` dynamics: a site `(0, y)` can
only become occupied if some vertical window of length `2 * ρ + 1` in column `0` within distance
`t * ρ` of `y` initially contains at least `r` sites of `ξ₀`. -/
private lemma infiniteL_collapses_to_vert_of_two_mul_lt {r s₁ s₂ ρ : ℕ} (hs₁ : 2 * ρ < s₁)
    (ξ₀ : Set (ℤ × ℤ)) :
    ∀ t : ℕ, ∀ x ∈ crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t,
      x ∈ ξ₀ ∨ ∃ y : ℤ, |y - x.2| ≤ ((t * ρ : ℕ) : ℤ) ∧
        r ≤ ((crossVertNhd ρ (x.1, y) : Set (ℤ × ℤ)) ∩ ξ₀).ncard := by
  intro t
  induction t with
  | zero => intro x hx; rw [crossGrowth_zero] at hx; exact Or.inl hx
  | succ t ih =>
    intro x hx
    rw [crossGrowth_succ, mem_crossStep] at hx
    rcases hx with hx_prev | hx_new
    · rcases ih x hx_prev with hx0 | ⟨y, hy, hcard⟩
      · exact Or.inl hx0
      · exact Or.inr ⟨y, hy.trans (by push_cast; nlinarith), hcard⟩
    · by_cases hxA : x ∈ crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t
      · rcases ih x hxA with hx0 | ⟨y, hy, hcard⟩
        · exact Or.inl hx0
        · exact Or.inr ⟨y, hy.trans (by push_cast; nlinarith), hcard⟩
      · have hh_le : crossHorizCount ρ x (crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t) ≤
            2 * ρ := by
          rw [crossHorizCount_def]
          have hsub : ((crossHorizNhd ρ x : Set (ℤ × ℤ)) ∩
              crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t) ⊆
              (((crossHorizNhd ρ x).erase x : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
            intro z ⟨hz1, hz2⟩
            rw [Finset.mem_coe, Finset.mem_erase]
            exact ⟨fun heq ↦ hxA (heq ▸ hz2), hz1⟩
          have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (by simp [mem_crossHorizNhd]),
            card_crossHorizNhd] at hle
          omega
        rw [mem_infiniteLZeroSet_not_iff] at hx_new
        have hv_ge : r ≤ crossVertCount ρ x (crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t) := by
          omega
        by_cases hall : ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩
            crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t) ⊆ ξ₀
        · refine Or.inr ⟨x.2, by simp, ?_⟩
          rw [crossVertCount_def] at hv_ge
          have hsub : ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩
              crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t) ⊆
              ((crossVertNhd ρ (x.1, x.2) : Set (ℤ × ℤ)) ∩ ξ₀) :=
            fun z hz ↦ ⟨hz.1, hall hz⟩
          exact hv_ge.trans (Set.ncard_le_ncard hsub
            ((crossVertNhd ρ _).finite_toSet.inter_of_left _))
        · rw [Set.not_subset] at hall
          obtain ⟨z, ⟨hzv, hzA⟩, hz0⟩ := hall
          rcases ih z hzA with hz_in | ⟨y, hy, hcard⟩
          · exact absurd hz_in hz0
          · rw [Finset.mem_coe, mem_crossVertNhd] at hzv
            refine Or.inr ⟨y, ?_, hzv.1 ▸ hcard⟩
            rw [abs_le] at hy ⊢; rw [abs_le] at hzv
            have h1 := hzv.2
            have hmul : ((t + 1) * ρ : ℕ) = t * ρ + ρ := by ring
            rw [hmul]; push_cast; omega

/-- Upper bound on the probability that a single vertical cross-neighborhood has at least `r`
occupied sites: `≤ (2 * ρ + 1) ^ r * p ^ r`. -/
private lemma probReal_vertNhd_ge_r_le (ρ r : ℕ) (x : ℤ × ℤ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | r ≤ ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ ξ₀).ncard} ≤
        ((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ r := by
  classical
  let Sub : Finset (Finset (ℤ × ℤ)) := (crossVertNhd ρ x).powersetCard r
  have hsub : {ξ₀ : Set (ℤ × ℤ) | r ≤ ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ ξ₀).ncard} ⊆
      ⋃ K ∈ Sub, {ξ₀ : Set (ℤ × ℤ) | (K : Set (ℤ × ℤ)) ⊆ ξ₀} := by
    intro ξ₀ hξ
    change r ≤ ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ ξ₀).ncard at hξ
    have hfin := (crossVertNhd ρ x).finite_toSet.inter_of_left ξ₀
    have hcard : r ≤ #hfin.toFinset := by
      rwa [Set.ncard_eq_toFinset_card _ hfin] at hξ
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hcard
    refine Set.mem_iUnion₂.mpr ⟨K, Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, hKcard⟩,
      fun z hz ↦ ?_⟩
    · exact ((Set.Finite.mem_toFinset hfin).mp (hKsub hz)).1
    · exact ((Set.Finite.mem_toFinset hfin).mp (hKsub hz)).2
  have hm := measure_biUnion_finset_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p)) Sub
    (fun K ↦ {ξ₀ : Set (ℤ × ℤ) | (K : Set (ℤ × ℤ)) ⊆ ξ₀})
  have hfin_sum : ∑ K ∈ Sub, (setBer((Set.univ : Set (ℤ × ℤ)), p))
      {ξ₀ : Set (ℤ × ℤ) | (K : Set (ℤ × ℤ)) ⊆ ξ₀} ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
  have hcard_Sub : (#Sub : ℝ) ≤ (2 * ρ + 1 : ℝ) ^ r := by
    dsimp only [Sub]
    rw [Finset.card_powersetCard, card_crossVertNhd]
    exact_mod_cast Nat.choose_le_pow (2 * ρ + 1) r
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | r ≤ ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ ξ₀).ncard}
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (⋃ K ∈ Sub, {ξ₀ : Set (ℤ × ℤ) | (K : Set (ℤ × ℤ)) ⊆ ξ₀}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (∑ K ∈ Sub, (setBer((Set.univ : Set (ℤ × ℤ)), p))
          {ξ₀ : Set (ℤ × ℤ) | (K : Set (ℤ × ℤ)) ⊆ ξ₀}).toReal :=
        ENNReal.toReal_mono hfin_sum hm
    _ = ∑ K ∈ Sub, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ : Set (ℤ × ℤ) | (K : Set (ℤ × ℤ)) ⊆ ξ₀} :=
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    _ = ∑ _K ∈ Sub, (p : ℝ) ^ r := by
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        rw [setBernoulli_real_subset_finset p (Set.subset_univ _),
          (Finset.mem_powersetCard.mp hK).2]
    _ = (#Sub : ℝ) * (p : ℝ) ^ r := by simp [nsmul_eq_mul]
    _ ≤ ((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right hcard_Sub (pow_nonneg (unitInterval.nonneg p) r)

/-- **Erratum counterexample (general)**: whenever `1 ≤ s₂ < r`, `r ≤ ρ`, and `2 * ρ < s₁`,
`infiniteLZeroSet r s₁ s₂` still satisfies `IsSupercriticalCrossRange`, yet its hitting time
scales at least as `p^{-r}` rather than `p^{-γ}` (`γ < r`), so `IsUpperPower` fails at `γ`. -/
theorem not_isUpperPower_infiniteLZeroSet_of_two_mul_lt {r s₁ s₂ ρ : ℕ}
    (hs₂r : s₂ < r) (hs₁ : 2 * ρ < s₁) :
    ¬ IsUpperPower (infiniteLZeroSet r s₁ s₂) ρ (infiniteLGamma r s₁ s₂) := by
  intro hup
  have hlt : infiniteLGamma r s₁ s₂ < (r : ℝ) := infiniteLGamma_lt_r hs₂r
  let ε : ℝ := ((r : ℝ) - infiniteLGamma r s₁ s₂) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hle := ((isUpperPower_def _ _ _).mp hup).2 ε hε
  let α : ℝ := infiniteLGamma r s₁ s₂ + (3 / 2 : ℝ) * ε
  have hα_lt_r : α < (r : ℝ) := by dsimp only [α, ε]; linarith
  have hα_gt : infiniteLGamma r s₁ s₂ + ε < α := by dsimp only [α]; linarith
  have hwhp : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | ennrealLeReal
        (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞) ((p : ℝ) ^ (-α))}) := by
    have ha : ∀ᶠ p : unitInterval in smallProbFilter,
        0 < (p : ℝ) ^ (-(infiniteLGamma r s₁ s₂ + ε)) :=
      eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
    have ht : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-α) :=
      eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
    have ho : (fun p : unitInterval ↦ (p : ℝ) ^ (-(infiniteLGamma r s₁ s₂ + ε))) =o[smallProbFilter]
        (fun p : unitInterval ↦ (p : ℝ) ^ (-α)) := by
      refine Asymptotics.IsLittleO.of_bound fun δ hδ ↦ ?_
      have hpos_diff : 0 < α - (infiniteLGamma r s₁ s₂ + ε) := by linarith
      filter_upwards [eventually_pos_smallProbFilter,
        (tendsto_rpow_pos_zero_smallProbFilter hpos_diff).eventually (gt_mem_nhds hδ)]
        with p hp hlt_δ
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le]
      have hexp : -(infiniteLGamma r s₁ s₂ + ε) =
          (α - (infiniteLGamma r s₁ s₂ + ε)) + (-α) := by ring
      rw [hexp, Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_right hlt_δ.le (Real.rpow_pos_of_pos hp _).le
    have hmT : ∀ p : unitInterval,
        Measurable (fun ξ₀ ↦ (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞)) :=
      fun _ ↦ (measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)
    exact (stochLe_iff_withHighProb_le hmT ha).mp hle _ ht ho
  have htend0 : Tendsto (fun p : unitInterval ↦
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ennrealLeReal
          (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞) ((p : ℝ) ^ (-α))})
      smallProbFilter (nhds 0) := by
    have hupper : Tendsto (fun p : unitInterval ↦
        (p : ℝ) + (2 * ((p : ℝ) ^ (-α)) * (ρ : ℝ) + 1) * ((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ r)
        smallProbFilter (nhds 0) := by
      have hp0 : Tendsto (fun p : unitInterval ↦ (p : ℝ)) smallProbFilter (nhds 0) :=
        tendsto_coe_smallProbFilter.mono_right nhdsWithin_le_nhds
      have hrα : 0 < (r : ℝ) - α := by linarith
      have hterm1 : Tendsto (fun p : unitInterval ↦
          2 * (ρ : ℝ) * ((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ ((r : ℝ) - α))
          smallProbFilter (nhds 0) := by
        simpa using (tendsto_rpow_pos_zero_smallProbFilter hrα).const_mul _
      have hr_pos : (0 : ℝ) < (r : ℝ) := by
        have : 1 ≤ r := by omega
        exact_mod_cast this
      have hterm2 : Tendsto (fun p : unitInterval ↦
          ((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ (r : ℝ)) smallProbFilter (nhds 0) := by
        simpa using (tendsto_rpow_pos_zero_smallProbFilter hr_pos).const_mul _
      have hsum : Tendsto (fun p : unitInterval ↦
          (p : ℝ) + (2 * (ρ : ℝ) * ((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ ((r : ℝ) - α) +
            ((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ (r : ℝ))) smallProbFilter (nhds 0) := by
        simpa using hp0.add (hterm1.add hterm2)
      refine hsum.congr' ?_
      filter_upwards [eventually_pos_smallProbFilter] with p hp
      have hpr : (p : ℝ) ^ r = (p : ℝ) ^ (r : ℝ) := (Real.rpow_natCast (p : ℝ) r).symm
      have hmul : (p : ℝ) ^ (-α) * (p : ℝ) ^ (r : ℝ) = (p : ℝ) ^ ((r : ℝ) - α) := by
        rw [← Real.rpow_add hp]; congr 1; ring
      rw [hpr]; linear_combination -2 * (ρ : ℝ) * ((2 * ρ + 1 : ℝ) ^ r) * hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    let tN : ℕ := Nat.floor ((p : ℝ) ^ (-α))
    have htN_le : (tN : ℝ) ≤ (p : ℝ) ^ (-α) :=
      Nat.floor_le (Real.rpow_pos_of_pos hp _).le
    let yRange : Finset ℤ := Finset.Icc (-((tN * ρ : ℕ) : ℤ)) ((tN * ρ : ℕ) : ℤ)
    have hsub : {ξ₀ : Set (ℤ × ℤ) | ennrealLeReal
        (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞) ((p : ℝ) ^ (-α))} ⊆
        {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} ∪
          ⋃ y ∈ yRange, {ξ₀ | r ≤ ((crossVertNhd ρ (0, y) : Set (ℤ × ℤ)) ∩ ξ₀).ncard} := by
      intro ξ₀ hξ
      have hle_tN : crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ ≤ (tN : ℕ∞) := by
        have h2 := ((ennrealLeReal_of_nonneg (Real.rpow_pos_of_pos hp _).le).mp hξ)
        cases hT : crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ using ENat.recTopCoe with
        | top =>
          rw [hT, ENat.toENNReal_top] at h2
          exact absurd (top_le_iff.mp h2) ENNReal.ofReal_ne_top
        | coe k =>
          rw [hT, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_le_ofReal_iff (Real.rpow_pos_of_pos hp _).le] at h2
          exact Nat.cast_le.mpr (Nat.le_floor h2)
      have hmem := crossOriginHitTime_le_coe_iff.mp hle_tN
      rcases infiniteL_collapses_to_vert_of_two_mul_lt hs₁ ξ₀ tN (0, 0) hmem with h0 | ⟨y, hy, hc⟩
      · exact Or.inl h0
      · refine Or.inr (Set.mem_iUnion₂.mpr ⟨y, Finset.mem_Icc.mpr ?_, hc⟩)
        rw [sub_zero, abs_le] at hy; exact hy
    have hcard_yRange : (#yRange : ℝ) ≤ 2 * ((p : ℝ) ^ (-α)) * (ρ : ℝ) + 1 := by
      dsimp only [yRange]
      rw [Int.card_Icc]
      have h2 : (((tN * ρ : ℕ) : ℤ) + 1 - -((tN * ρ : ℕ) : ℤ)).toNat = 2 * tN * ρ + 1 := by
        have : 2 * tN * ρ = 2 * (tN * ρ) := by ring
        omega
      rw [h2]; push_cast; nlinarith
    have h1 := measureReal_union_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p))
      {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀}
      (⋃ y ∈ yRange, {ξ₀ | r ≤ ((crossVertNhd ρ (0, y) : Set (ℤ × ℤ)) ∩ ξ₀).ncard})
    have h0_prob : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} =
        (p : ℝ) := by
      have heq : {ξ₀ : Set (ℤ × ℤ) | ((0 : ℤ), (0 : ℤ)) ∈ ξ₀} =
          {ξ₀ | (({((0 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} := by
        ext ξ₀; simp
      rw [heq, setBernoulli_real_subset_finset p (Set.subset_univ _)]; simp
    have hbi := measure_biUnion_finset_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p)) yRange
      (fun y ↦ {ξ₀ | r ≤ ((crossVertNhd ρ (0, y) : Set (ℤ × ℤ)) ∩ ξ₀).ncard})
    have hfinI : ∑ y ∈ yRange, (setBer((Set.univ : Set (ℤ × ℤ)), p))
        {ξ₀ | r ≤ ((crossVertNhd ρ (0, y) : Set (ℤ × ℤ)) ∩ ξ₀).ncard} ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
    have h2 : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        (⋃ y ∈ yRange, {ξ₀ | r ≤ ((crossVertNhd ρ (0, y) : Set (ℤ × ℤ)) ∩ ξ₀).ncard}) ≤
        (#yRange : ℝ) * (((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ r) := by
      calc
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            (⋃ y ∈ yRange, {ξ₀ | r ≤ ((crossVertNhd ρ (0, y) : Set (ℤ × ℤ)) ∩ ξ₀).ncard})
          ≤ (∑ y ∈ yRange, (setBer((Set.univ : Set (ℤ × ℤ)), p))
              {ξ₀ | r ≤ ((crossVertNhd ρ (0, y) : Set (ℤ × ℤ)) ∩ ξ₀).ncard}).toReal :=
            ENNReal.toReal_mono hfinI hbi
        _ = ∑ y ∈ yRange, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
              {ξ₀ | r ≤ ((crossVertNhd ρ (0, y) : Set (ℤ × ℤ)) ∩ ξ₀).ncard} :=
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
        _ ≤ ∑ _y ∈ yRange, (((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ r) :=
            Finset.sum_le_sum fun y _ ↦ probReal_vertNhd_ge_r_le ρ r (0, y) p
        _ = (#yRange : ℝ) * (((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ r) := by simp [nsmul_eq_mul]
    have h3 : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ennrealLeReal
          (crossOriginHitTime (infiniteLZeroSet r s₁ s₂) ρ ξ₀ : ℝ≥0∞) ((p : ℝ) ^ (-α))} ≤
        (p : ℝ) + (#yRange : ℝ) * (((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ r) := by
      have hmono := measureReal_mono (μ := setBer((Set.univ : Set (ℤ × ℤ)), p)) hsub
      linarith
    have h4 : (#yRange : ℝ) * (((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ r) ≤
        (2 * ((p : ℝ) ^ (-α)) * (ρ : ℝ) + 1) * ((2 * ρ + 1 : ℝ) ^ r) * (p : ℝ) ^ r := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard_yRange (by positivity)
    linarith
  rw [withHighProb_def] at hwhp
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hwhp htend0
  norm_num at h10

/-- Concrete erratum counterexample: `(r, s₁, s₂, ρ) = (2, 5, 1, 2)` satisfies `1 ≤ s₁`,
`1 ≤ s₂ < r`, and `IsSupercriticalCrossRange (infiniteLZeroSet 2 5 1) 2`, yet `γ = 11 / 6` is
neither an upper power nor a pure critical power. -/
theorem not_isPureCriticalPower_infiniteLZeroSet_2_5_1 :
    IsSupercriticalCrossRange (infiniteLZeroSet 2 5 1) 2 ∧
      ¬ IsUpperPower (infiniteLZeroSet 2 5 1) 2 (11 / 6 : ℝ) ∧
      ¬ IsPureCriticalPower (infiniteLZeroSet 2 5 1) 2 (11 / 6 : ℝ) := by
  have hγ : infiniteLGamma 2 5 1 = (11 / 6 : ℝ) := by
    rw [infiniteLGamma_def]; norm_num
  have hnot_up : ¬ IsUpperPower (infiniteLZeroSet 2 5 1) 2 (11 / 6 : ℝ) :=
    hγ ▸ not_isUpperPower_infiniteLZeroSet_of_two_mul_lt (r := 2) (s₁ := 5) (s₂ := 1) (ρ := 2)
      (by omega) (by omega)
  refine ⟨(isSupercriticalCrossRange_infiniteLZeroSet (by omega) (by omega)).mpr le_rfl,
    hnot_up, fun hpure ↦ hnot_up ((isCriticalPower_def _ _ _).mp
      ((isPureCriticalPower_def _ _ _).mp hpure).1).2⟩

end RangeCounterexample

end Papers.arxiv_2305_04378
