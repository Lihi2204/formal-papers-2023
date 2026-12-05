module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhou Sun, Lehan Wang, Zhaojun Nan,
   Yuxuan Sun, Sheng Zhou, Zhisheng Niu, "Optimizing Task-Specific Timeliness With Edge-Assisted
   Scheduling for Status Update", arXiv:2310.18895 (v1), https://arxiv.org/abs/2310.18895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18895.Defs
public import Papers.arxiv_2310_18895.MaxWeight
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Combination

/-! # Randomized Policy Achievability and Unit-Delay Lyapunov Drift

Formalizes Parts E.1 and E.2 of Appendix E (`Appendix.tex:194-303`) of Sun et al.,
`arXiv:2310.18895v1`:

1. Valid binary slot action set `actionSet` (`\mathcal{A}`), LP-feasible probability polytope
   `lpPolicyFeasible`, and constructive convex-hull equivalence `probAchievable = lpPolicyFeasible`
   (Neely Lemma 4.17 on non-preemptive multi-device channel-constrained actions), plus existence of
   an explicit finite randomized policy realization (`exists_finite_distribution_achieving`).
2. Linear weight dominance of `maxWeightSchedule` over every `p ∈ lpPolicyFeasible M` and over
   every randomized policy supported on `actionSet M` (`theorem_thm_MW_ge_lpFeasible`).
3. Translation from P4 energy allocations `(ρ_l, ρ_t) ∈ p4ActiveFeasible` to
   `lpPolicyFeasible` when `E_bar n ≤ min (E_l n) (E_t n)` (`p4ActiveFeasible_to_lpPolicyFeasible`).
4. Unit-delay age Lyapunov potential `agePotential`, one-step age drift bound (`drift-2`), and
   combined Max-Weight drift-plus-penalty inequality (`drift_sum_random`).

All results are proved under standard Lean axioms (`0 sorry`, `0 axiom`, `0 megatheorem`).

## Main declarations

* `Papers.«arxiv-2310.18895».actionSet`, `lpPolicyFeasible`, `probAchievable`
* `Papers.«arxiv-2310.18895».probAchievable_eq_lpPolicyFeasible`
* `Papers.«arxiv-2310.18895».exists_finite_distribution_achieving`
* `Papers.«arxiv-2310.18895».theorem_thm_MW_ge_lpFeasible`
* `Papers.«arxiv-2310.18895».p4ActiveFeasible_to_lpPolicyFeasible`
* `Papers.«arxiv-2310.18895».agePotential`, `unitDelay_age_drift_step`,
  `combined_drift_maxWeight_unitDelay`

## Source correspondence

* `Appendix.tex` (`\label{drift-1}`, `\label{drift-2}`, `\label{drift_sum}`,
  `\label{drift_sum_random}`, `\label{app-prop-2}`): quadratic virtual-queue drift, age Lyapunov
  potential, randomized-policy characterization via Neely Lemma 4.17, and combined slot drift.
-/

namespace Papers.arxiv_2310_18895

open Filter Set
open scoped BigOperators

public section
noncomputable section

/-! ### 1. Action Set, LP-Feasible Polytope, and Randomized Achievability -/

/-- Valid binary scheduling actions `(u_l, u_t)` in `ℝ` satisfying single-device exclusivity
`u_l n + u_t n ≤ 1` and total channel capacity `∑ n, u_t n ≤ M`. -/
def actionSet {ι : Type*} [Fintype ι] (M : ℕ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {u | (∀ n, (u.1 n = 0 ∨ u.1 n = 1) ∧ (u.2 n = 0 ∨ u.2 n = 1) ∧ u.1 n + u.2 n ≤ 1) ∧
    ∑ n : ι, u.2 n ≤ (M : ℝ)}

/-- Membership characterization for `actionSet`. -/
@[simp]
theorem mem_actionSet_iff {ι : Type*} [Fintype ι] {M : ℕ} {u : (ι → ℝ) × (ι → ℝ)} :
    u ∈ actionSet M ↔
      (∀ n, (u.1 n = 0 ∨ u.1 n = 1) ∧ (u.2 n = 0 ∨ u.2 n = 1) ∧ u.1 n + u.2 n ≤ 1) ∧
      ∑ n : ι, u.2 n ≤ (M : ℝ) := by rfl

/-- Marginal scheduling probability polytope `lpPolicyFeasible M` defined by nonnegativity,
`p_l n + p_t n ≤ 1`, and channel capacity `∑ n, p_t n ≤ M`. -/
def lpPolicyFeasible {ι : Type*} [Fintype ι] (M : ℕ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | (∑ n : ι, p.2 n ≤ (M : ℝ)) ∧ (∀ n, p.1 n + p.2 n ≤ 1) ∧
    (∀ n, 0 ≤ p.1 n) ∧ (∀ n, 0 ≤ p.2 n)}

/-- Membership characterization for `lpPolicyFeasible`. -/
@[simp]
theorem mem_lpPolicyFeasible_iff {ι : Type*} [Fintype ι] {M : ℕ} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ lpPolicyFeasible M ↔
      (∑ n : ι, p.2 n ≤ (M : ℝ)) ∧ (∀ n, p.1 n + p.2 n ≤ 1) ∧
      (∀ n, 0 ≤ p.1 n) ∧ (∀ n, 0 ≤ p.2 n) := by rfl

/-- Set of expected action pairs achievable by stationary randomized policies over `actionSet M`,
namely `convexHull ℝ (actionSet M)`. -/
def probAchievable {ι : Type*} [Fintype ι] (M : ℕ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  convexHull ℝ (actionSet M)

/-- Definition of `probAchievable`. -/
theorem probAchievable_def {ι : Type*} [Fintype ι] (M : ℕ) :
    probAchievable (ι := ι) M = convexHull ℝ (actionSet M) := by rfl

/-- Convexity of the marginal scheduling polytope `lpPolicyFeasible M`. -/
theorem convex_lpPolicyFeasible {ι : Type*} [Fintype ι] (M : ℕ) :
    Convex ℝ (lpPolicyFeasible (ι := ι) M) := by
  rw [convex_iff_forall_pos]
  intro p hp q hq a b ha hb hab
  rw [mem_lpPolicyFeasible_iff] at hp hq ⊢
  refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hp.1 ha.le
    have h2 := mul_le_mul_of_nonneg_left hq.1 hb.le
    linarith [show a * (M : ℝ) + b * (M : ℝ) = (M : ℝ) by rw [← add_mul, hab, one_mul]]
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hp.2.1 n) ha.le
    have h2 := mul_le_mul_of_nonneg_left (hq.2.1 n) hb.le
    linarith
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha.le (hp.2.2.1 n)) (mul_nonneg hb.le (hq.2.2.1 n))
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha.le (hp.2.2.2 n)) (mul_nonneg hb.le (hq.2.2.2 n))

private def edgeActionSet {ι : Type*} [Fintype ι] (M : ℕ) : Set (ι → ℝ) :=
  {u | (∀ n, u n = 0 ∨ u n = 1) ∧ ∑ n : ι, u n ≤ (M : ℝ)}

private def edgeLPFeasible {ι : Type*} [Fintype ι] (M : ℕ) : Set (ι → ℝ) :=
  {p | (∀ n, 0 ≤ p n ∧ p n ≤ 1) ∧ ∑ n : ι, p n ≤ (M : ℝ)}

private def fracCount {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun n ↦ p n ≠ 0 ∧ p n ≠ 1).card

private lemma edgeLPFeasible_subset_convexHull_edgeActionSet {ι : Type*} [Fintype ι] (M : ℕ) :
    edgeLPFeasible (ι := ι) M ⊆ convexHull ℝ (edgeActionSet M) := by
  classical
  have hgen : ∀ k (p : ι → ℝ), fracCount p = k → p ∈ edgeLPFeasible M →
      p ∈ convexHull ℝ (edgeActionSet M) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hcard ⟨hp_bnd, hp_sum⟩
      let S : Finset ι := Finset.univ.filter fun n ↦ p n ≠ 0 ∧ p n ≠ 1
      have hScard : S.card = k := by simpa [fracCount, S] using hcard
      rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
      · have hk_zero : S.card = 0 := by omega
        rw [Finset.card_eq_zero] at hk_zero
        have hbin : ∀ n, p n = 0 ∨ p n = 1 := by
          intro n
          by_contra hnot
          push Not at hnot
          have hmem : n ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ n, hnot⟩
          rw [hk_zero] at hmem
          simp at hmem
        exact subset_convexHull ℝ (edgeActionSet M) ⟨hbin, hp_sum⟩
      · obtain ⟨n₀, hS_eq⟩ := Finset.card_eq_one.1 (hScard.trans hk1)
        have hn₀_mem : n₀ ∈ S := by rw [hS_eq]; simp
        have hn₀_ne : p n₀ ≠ 0 ∧ p n₀ ≠ 1 := (Finset.mem_filter.1 hn₀_mem).2
        have hn₀_lt : 0 < p n₀ ∧ p n₀ < 1 :=
          ⟨lt_of_le_of_ne (hp_bnd n₀).1 hn₀_ne.1.symm, lt_of_le_of_ne (hp_bnd n₀).2 hn₀_ne.2⟩
        have hrest : ∀ n, n ≠ n₀ → p n = 0 ∨ p n = 1 := by
          intro n hne
          by_contra hnot
          push Not at hnot
          have hmem : n ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ n, hnot⟩
          rw [hS_eq, Finset.mem_singleton] at hmem
          exact hne hmem
        let T : Finset ι := (Finset.univ.erase n₀).filter fun n ↦ p n = 1
        have hsum_erase : ∑ n ∈ Finset.univ.erase n₀, p n = (T.card : ℝ) := by
          have hsplit : Finset.univ.erase n₀ =
              T ∪ (Finset.univ.erase n₀).filter (fun n ↦ p n ≠ 1) :=
            (Finset.filter_union_filter_not_eq (fun n ↦ p n = 1) (Finset.univ.erase n₀)).symm
          have hdisj : Disjoint T ((Finset.univ.erase n₀).filter fun n ↦ p n ≠ 1) :=
            Finset.disjoint_filter_filter_not _ _ _
          rw [hsplit, Finset.sum_union hdisj]
          have hT : ∑ n ∈ T, p n = (T.card : ℝ) := by
            have h1 : ∀ n ∈ T, p n = (1 : ℝ) := fun n hn ↦ (Finset.mem_filter.1 hn).2
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hZ : ∑ n ∈ (Finset.univ.erase n₀).filter (fun n ↦ p n ≠ 1), p n = 0 := by
            refine Finset.sum_eq_zero fun n hn ↦ ?_
            have hmem := Finset.mem_filter.1 hn
            rcases hrest n (Finset.mem_erase.1 hmem.1).1 with h0 | h1
            · exact h0
            · exact absurd h1 hmem.2
          rw [hT, hZ, add_zero]
        have hsum_tot : ∑ n : ι, p n = p n₀ + (T.card : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ n₀), hsum_erase]
        have hTM_lt : (T.card : ℝ) < (M : ℝ) := by linarith
        have hTM_nat : T.card + 1 ≤ M := by
          have : T.card < M := by exact_mod_cast hTM_lt
          omega
        let u₁ : ι → ℝ := Function.update p n₀ 1
        let u₀ : ι → ℝ := Function.update p n₀ 0
        have hu₁_mem : u₁ ∈ edgeActionSet M := by
          refine ⟨fun n ↦ ?_, ?_⟩
          · by_cases hn : n = n₀
            · subst hn; right; simp [u₁]
            · simp only [u₁, Function.update_of_ne hn]; exact hrest n hn
          · rw [← Finset.add_sum_erase Finset.univ u₁ (Finset.mem_univ n₀)]
            have hsub : ∑ n ∈ Finset.univ.erase n₀, u₁ n = ∑ n ∈ Finset.univ.erase n₀, p n :=
              Finset.sum_congr rfl fun n hn ↦ Function.update_of_ne (Finset.mem_erase.1 hn).1 1 p
            rw [hsub, hsum_erase]
            simp only [u₁, Function.update_self]
            have hcast : ((T.card + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 hTM_nat
            push_cast at hcast
            linarith
        have hu₀_mem : u₀ ∈ edgeActionSet M := by
          refine ⟨fun n ↦ ?_, ?_⟩
          · by_cases hn : n = n₀
            · subst hn; left; simp [u₀]
            · simp only [u₀, Function.update_of_ne hn]; exact hrest n hn
          · rw [← Finset.add_sum_erase Finset.univ u₀ (Finset.mem_univ n₀)]
            have hsub : ∑ n ∈ Finset.univ.erase n₀, u₀ n = ∑ n ∈ Finset.univ.erase n₀, p n :=
              Finset.sum_congr rfl fun n hn ↦ Function.update_of_ne (Finset.mem_erase.1 hn).1 0 p
            rw [hsub, hsum_erase]
            simp only [u₀, Function.update_self, zero_add]
            linarith
        have hcomb : p = p n₀ • u₁ + (1 - p n₀) • u₀ := by
          ext n
          by_cases hn : n = n₀
          · subst hn; simp [u₁, u₀]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₀,
              Function.update_of_ne hn]
            ring
        rw [hcomb]
        exact (convex_convexHull ℝ (edgeActionSet M))
          (subset_convexHull ℝ (edgeActionSet M) hu₁_mem)
          (subset_convexHull ℝ (edgeActionSet M) hu₀_mem)
          hn₀_lt.1.le (sub_nonneg.2 hn₀_lt.2.le) (by ring)
      · have hS_gt : 1 < S.card := by omega
        obtain ⟨n₁, hn₁, n₂, hn₂, hne⟩ := Finset.one_lt_card.1 hS_gt
        have hp1 := (Finset.mem_filter.1 hn₁).2
        have hp2 := (Finset.mem_filter.1 hn₂).2
        have h1_lt : 0 < p n₁ ∧ p n₁ < 1 :=
          ⟨lt_of_le_of_ne (hp_bnd n₁).1 hp1.1.symm, lt_of_le_of_ne (hp_bnd n₁).2 hp1.2⟩
        have h2_lt : 0 < p n₂ ∧ p n₂ < 1 :=
          ⟨lt_of_le_of_ne (hp_bnd n₂).1 hp2.1.symm, lt_of_le_of_ne (hp_bnd n₂).2 hp2.2⟩
        let ε₁ : ℝ := min (1 - p n₁) (p n₂)
        let ε₂ : ℝ := min (p n₁) (1 - p n₂)
        have hε₁_pos : 0 < ε₁ := lt_min (sub_pos.2 h1_lt.2) h2_lt.1
        have hε₂_pos : 0 < ε₂ := lt_min h1_lt.1 (sub_pos.2 h2_lt.2)
        let q₁ : ι → ℝ := fun n ↦
          if n = n₁ then p n₁ + ε₁ else if n = n₂ then p n₂ - ε₁ else p n
        let q₂ : ι → ℝ := fun n ↦
          if n = n₁ then p n₁ - ε₂ else if n = n₂ then p n₂ + ε₂ else p n
        have hq₁_feas : q₁ ∈ edgeLPFeasible M := by
          refine ⟨fun n ↦ ?_, ?_⟩
          · dsimp only [q₁]
            split_ifs with h1 h2
            · exact ⟨by linarith, by linarith [min_le_left (1 - p n₁) (p n₂)]⟩
            · exact ⟨by linarith [min_le_right (1 - p n₁) (p n₂)], by linarith⟩
            · exact hp_bnd n
          · have hsum_eq : ∑ n : ι, q₁ n = ∑ n : ι, p n := by
              have hdiff : ∑ n : ι, (q₁ n - p n) = 0 := by
                rw [← Finset.sum_subset (Finset.subset_univ ({n₁, n₂} : Finset ι))]
                · rw [Finset.sum_pair hne]
                  simp [q₁, hne.symm]
                · intro n _ hn
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
                  simp [q₁, hn.1, hn.2]
              rw [Finset.sum_sub_distrib] at hdiff
              linarith
            linarith
        have hq₂_feas : q₂ ∈ edgeLPFeasible M := by
          refine ⟨fun n ↦ ?_, ?_⟩
          · dsimp only [q₂]
            split_ifs with h1 h2
            · exact ⟨by linarith [min_le_left (p n₁) (1 - p n₂)], by linarith⟩
            · exact ⟨by linarith, by linarith [min_le_right (p n₁) (1 - p n₂)]⟩
            · exact hp_bnd n
          · have hsum_eq : ∑ n : ι, q₂ n = ∑ n : ι, p n := by
              have hdiff : ∑ n : ι, (q₂ n - p n) = 0 := by
                rw [← Finset.sum_subset (Finset.subset_univ ({n₁, n₂} : Finset ι))]
                · rw [Finset.sum_pair hne]
                  simp [q₂, hne.symm]
                · intro n _ hn
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
                  simp [q₂, hn.1, hn.2]
              rw [Finset.sum_sub_distrib] at hdiff
              linarith
            linarith
        have hsub₁ : Finset.univ.filter (fun n ↦ q₁ n ≠ 0 ∧ q₁ n ≠ 1) ⊂ S := by
          rw [Finset.ssubset_iff_of_subset]
          · rcases min_cases (1 - p n₁) (p n₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · refine ⟨n₁, hn₁, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, q₁, ↓reduceIte]
              dsimp only [ε₁]
              rw [hmin]
              intro hcon
              exact hcon.2 (by ring)
            · refine ⟨n₂, hn₂, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, q₁, hne.symm, ↓reduceIte]
              dsimp only [ε₁]
              rw [hmin]
              intro hcon
              exact hcon.1 (by ring)
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
            refine Finset.mem_filter.2 ⟨Finset.mem_univ n, ?_⟩
            by_cases h1 : n = n₁
            · subst h1; exact hp1
            · by_cases h2 : n = n₂
              · subst h2; exact hp2
              · simpa [q₁, h1, h2] using hn
        have hsub₂ : Finset.univ.filter (fun n ↦ q₂ n ≠ 0 ∧ q₂ n ≠ 1) ⊂ S := by
          rw [Finset.ssubset_iff_of_subset]
          · rcases min_cases (p n₁) (1 - p n₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · refine ⟨n₁, hn₁, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, q₂, ↓reduceIte]
              dsimp only [ε₂]
              rw [hmin]
              intro hcon
              exact hcon.1 (by ring)
            · refine ⟨n₂, hn₂, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, q₂, hne.symm, ↓reduceIte]
              dsimp only [ε₂]
              rw [hmin]
              intro hcon
              exact hcon.2 (by ring)
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
            refine Finset.mem_filter.2 ⟨Finset.mem_univ n, ?_⟩
            by_cases h1 : n = n₁
            · subst h1; exact hp1
            · by_cases h2 : n = n₂
              · subst h2; exact hp2
              · simpa [q₂, h1, h2] using hn
        have hcard₁ : fracCount q₁ < k := by
          simpa [fracCount, hScard] using Finset.card_lt_card hsub₁
        have hcard₂ : fracCount q₂ < k := by
          simpa [fracCount, hScard] using Finset.card_lt_card hsub₂
        have hq₁_mem := ih (fracCount q₁) hcard₁ q₁ rfl hq₁_feas
        have hq₂_mem := ih (fracCount q₂) hcard₂ q₂ rfl hq₂_feas
        let θ : ℝ := ε₂ / (ε₁ + ε₂)
        have hden : 0 < ε₁ + ε₂ := add_pos hε₁_pos hε₂_pos
        have hθ_nn : 0 ≤ θ := div_nonneg hε₂_pos.le hden.le
        have hθ_le : 0 ≤ 1 - θ := by
          rw [sub_nonneg, div_le_one hden]
          linarith
        have hcomb : p = θ • q₁ + (1 - θ) • q₂ := by
          ext n
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q₁, q₂]
          by_cases h1 : n = n₁
          · subst h1
            simp only [↓reduceIte, θ]
            field_simp [hden.ne']
            ring
          · by_cases h2 : n = n₂
            · subst h2
              simp only [h1, ↓reduceIte, θ]
              field_simp [hden.ne']
              ring
            · simp only [h1, h2, ↓reduceIte, θ]
              ring
        rw [hcomb]
        exact (convex_convexHull ℝ (edgeActionSet M)) hq₁_mem hq₂_mem hθ_nn hθ_le (by ring)
  intro p hp
  exact hgen (fracCount p) p rfl hp

private lemma local_update_mem_convexHull_actionSet {ι : Type*} [Fintype ι] (M : ℕ)
    {u_t : ι → ℝ} (hu : u_t ∈ edgeActionSet M) :
    ∀ k (p_l : ι → ℝ), fracCount p_l = k → (∀ n, 0 ≤ p_l n ∧ p_l n + u_t n ≤ 1) →
      (p_l, u_t) ∈ convexHull ℝ (actionSet M) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p_l hcard hp_bnd
    let S : Finset ι := Finset.univ.filter fun n ↦ p_l n ≠ 0 ∧ p_l n ≠ 1
    have hScard : S.card = k := by simpa [fracCount, S] using hcard
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [Finset.card_eq_zero] at hScard
      have hbin : ∀ n, p_l n = 0 ∨ p_l n = 1 := by
        intro n
        by_contra hnot
        push Not at hnot
        have hmem : n ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ n, hnot⟩
        rw [hScard] at hmem
        simp at hmem
      refine subset_convexHull ℝ (actionSet M) ?_
      rw [mem_actionSet_iff]
      exact ⟨fun n ↦ ⟨hbin n, hu.1 n, (hp_bnd n).2⟩, hu.2⟩
    · have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨n₀, hn₀⟩ := hS_ne
      have hp_ne : p_l n₀ ≠ 0 ∧ p_l n₀ ≠ 1 := (Finset.mem_filter.1 hn₀).2
      have hut_zero : u_t n₀ = 0 := by
        rcases hu.1 n₀ with h0 | h1
        · exact h0
        · exfalso
          have hle := (hp_bnd n₀).2
          have hge := (hp_bnd n₀).1
          rw [h1] at hle
          exact hp_ne.1 (by linarith)
      have hn₀_lt : 0 < p_l n₀ ∧ p_l n₀ < 1 := by
        have hle : p_l n₀ ≤ 1 := by linarith [(hp_bnd n₀).2, hut_zero]
        exact ⟨lt_of_le_of_ne (hp_bnd n₀).1 hp_ne.1.symm, lt_of_le_of_ne hle hp_ne.2⟩
      let q₁ : ι → ℝ := Function.update p_l n₀ 1
      let q₀ : ι → ℝ := Function.update p_l n₀ 0
      have hq₁_bnd : ∀ n, 0 ≤ q₁ n ∧ q₁ n + u_t n ≤ 1 := fun n ↦ by
        by_cases hn : n = n₀
        · subst hn; simp [q₁, hut_zero]
        · simp only [q₁, Function.update_of_ne hn]; exact hp_bnd n
      have hq₀_bnd : ∀ n, 0 ≤ q₀ n ∧ q₀ n + u_t n ≤ 1 := fun n ↦ by
        by_cases hn : n = n₀
        · subst hn
          simp only [q₀, Function.update_self, le_refl, zero_add, true_and]
          rcases hu.1 n with h0 | h1 <;> linarith
        · simp only [q₀, Function.update_of_ne hn]; exact hp_bnd n
      have hsub₁ : Finset.univ.filter (fun n ↦ q₁ n ≠ 0 ∧ q₁ n ≠ 1) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨n₀, hn₀, ?_⟩
          simp [q₁]
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
          refine Finset.mem_filter.2 ⟨Finset.mem_univ n, ?_⟩
          by_cases h1 : n = n₀
          · subst h1; simp [q₁] at hn
          · simpa [q₁, h1] using hn
      have hsub₀ : Finset.univ.filter (fun n ↦ q₀ n ≠ 0 ∧ q₀ n ≠ 1) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨n₀, hn₀, ?_⟩
          simp [q₀]
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
          refine Finset.mem_filter.2 ⟨Finset.mem_univ n, ?_⟩
          by_cases h1 : n = n₀
          · subst h1; simp [q₀] at hn
          · simpa [q₀, h1] using hn
      have hcard₁ : fracCount q₁ < k := by
        simpa [fracCount, hScard] using Finset.card_lt_card hsub₁
      have hcard₀ : fracCount q₀ < k := by
        simpa [fracCount, hScard] using Finset.card_lt_card hsub₀
      have hmem₁ := ih (fracCount q₁) hcard₁ q₁ rfl hq₁_bnd
      have hmem₀ := ih (fracCount q₀) hcard₀ q₀ rfl hq₀_bnd
      have hcomb : (p_l, u_t) = p_l n₀ • (q₁, u_t) + (1 - p_l n₀) • (q₀, u_t) := by
        ext n
        · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            q₁, q₀]
          by_cases hn : n = n₀
          · subst hn; simp
          · simp only [Function.update_of_ne hn]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      rw [hcomb]
      exact (convex_convexHull ℝ (actionSet M)) hmem₁ hmem₀
        hn₀_lt.1.le (sub_nonneg.2 hn₀_lt.2.le) (by ring)

/-- **Neely Lemma 4.17 (`Appendix.tex:280`):** a marginal probability vector `(p_l, p_t)` is
achievable as a convex combination of valid binary slot actions (`probAchievable M`) if and only
if it lies in the LP-feasible polytope `lpPolicyFeasible M`. -/
theorem probAchievable_eq_lpPolicyFeasible {ι : Type*} [Fintype ι] (M : ℕ) :
    probAchievable (ι := ι) M = lpPolicyFeasible (ι := ι) M := by
  classical
  refine Subset.antisymm ?_ ?_
  · rw [probAchievable_def]
    refine convexHull_min ?_ (convex_lpPolicyFeasible M)
    intro u hu
    rw [mem_actionSet_iff] at hu
    rw [mem_lpPolicyFeasible_iff]
    refine ⟨hu.2, fun n ↦ (hu.1 n).2.2, fun n ↦ ?_, fun n ↦ ?_⟩
    · rcases (hu.1 n).1 with h0 | h1 <;> linarith
    · rcases (hu.1 n).2.1 with h0 | h1 <;> linarith
  · rintro ⟨p_l, p_t⟩ ⟨hp_chan, hp_sum, hp_l0, hp_t0⟩
    have hp_t_feas : p_t ∈ edgeLPFeasible M := by
      refine ⟨fun n ↦ ⟨hp_t0 n, by linarith [hp_l0 n, hp_sum n]⟩, hp_chan⟩
    have hp_t_hull : p_t ∈ convexHull ℝ (edgeActionSet M) :=
      edgeLPFeasible_subset_convexHull_edgeActionSet M hp_t_feas
    let c : ι → ℝ := fun n ↦ if p_t n < 1 then p_l n / (1 - p_t n) else 0
    have hc_bnd : ∀ n, 0 ≤ c n ∧ c n ≤ 1 := fun n ↦ by
      dsimp only [c]
      split_ifs with hlt
      · have hpos : 0 < 1 - p_t n := sub_pos.2 hlt
        exact ⟨div_nonneg (hp_l0 n) hpos.le, (div_le_one hpos).2 (by linarith [hp_sum n])⟩
      · exact ⟨le_rfl, zero_le_one⟩
    let φ : (ι → ℝ) →ᵃ[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
      { toFun := fun v ↦ (fun n ↦ c n * (1 - v n), v)
        linear :=
          { toFun := fun v ↦ (fun n ↦ -c n * v n, v)
            map_add' := fun x y ↦ by
              ext n
              · simp only [Pi.add_apply, Prod.fst_add]
                ring
              · simp only [Pi.add_apply, Prod.snd_add]
            map_smul' := fun r x ↦ by
              ext n
              · simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]
                ring
              · simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] }
        map_vadd' := fun p v ↦ by
          ext n
          · simp only [vadd_eq_add, Pi.add_apply, Prod.fst_add,
              LinearMap.coe_mk, AddHom.coe_mk]
            ring
          · simp only [vadd_eq_add, Pi.add_apply, Prod.snd_add,
              LinearMap.coe_mk, AddHom.coe_mk] }
    have hφ_pt : φ p_t = (p_l, p_t) := by
      ext n
      · change c n * (1 - p_t n) = p_l n
        dsimp only [c]
        split_ifs with hlt
        · exact div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')
        · have hge : 1 ≤ p_t n := not_lt.1 hlt
          have h1 : p_t n = 1 := le_antisymm (by linarith [hp_l0 n, hp_sum n]) hge
          have hl0 : p_l n = 0 := le_antisymm (by linarith [hp_sum n, h1]) (hp_l0 n)
          simp [h1, hl0]
      · rfl
    have hmem_img : (p_l, p_t) ∈ convexHull ℝ (φ '' edgeActionSet M) := by
      rw [← hφ_pt, ← AffineMap.image_convexHull]
      exact ⟨p_t, hp_t_hull, rfl⟩
    have himg_sub : φ '' edgeActionSet M ⊆ convexHull ℝ (actionSet M) := by
      rintro _ ⟨u_t, hu_t, rfl⟩
      refine local_update_mem_convexHull_actionSet M hu_t (fracCount fun n ↦ c n * (1 - u_t n))
        (fun n ↦ c n * (1 - u_t n)) rfl fun n ↦ ?_
      rcases hu_t.1 n with h0 | h1
      · simp [h0, (hc_bnd n).1, (hc_bnd n).2]
      · simp [h1]
    exact convexHull_min himg_sub (convex_convexHull ℝ (actionSet M)) hmem_img

/-- Constructive extraction of a finite randomized policy distribution over `actionSet M`
realizing any given LP-feasible probability vector `p ∈ lpPolicyFeasible M`. -/
theorem exists_finite_distribution_achieving {ι : Type*} [Fintype ι] {M : ℕ}
    {p : (ι → ℝ) × (ι → ℝ)} (hp : p ∈ lpPolicyFeasible M) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (a : κ → (ι → ℝ) × (ι → ℝ)),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, a k ∈ actionSet M) ∧ ∑ k, w k • a k = p := by
  have hp_hull : p ∈ convexHull ℝ (actionSet M) := by
    rwa [← probAchievable_def, probAchievable_eq_lpPolicyFeasible]
  exact mem_convexHull_iff_exists_fintype.1 hp_hull

/-! ### 2. Max-Weight Dominance over LP-Feasible & Randomized Policies -/

/-- **Max-Weight dominance over `lpPolicyFeasible M`:** at every slot, `maxWeightSchedule` over
all devices maximizes the linear weight sum against every `p ∈ lpPolicyFeasible M`. -/
theorem theorem_thm_MW_ge_lpFeasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) (w_l w_t : ι → ℝ) {p : (ι → ℝ) × (ι → ℝ)} (hp : p ∈ lpPolicyFeasible M) :
    ∑ n : ι, (w_l n * p.1 n + w_t n * p.2 n) ≤
      ∑ n : ι, (w_l n * ((maxWeightSchedule Finset.univ w_l w_t M).1 n : ℝ) +
        w_t n * ((maxWeightSchedule Finset.univ w_l w_t M).2 n : ℝ)) := by
  classical
  let u := maxWeightSchedule Finset.univ w_l w_t M
  let L : ℝ := ∑ n : ι, (w_l n * (u.1 n : ℝ) + w_t n * (u.2 n : ℝ))
  let H : Set ((ι → ℝ) × (ι → ℝ)) := {q | ∑ n : ι, (w_l n * q.1 n + w_t n * q.2 n) ≤ L}
  have hH_conv : Convex ℝ H := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    calc ∑ n : ι, (w_l n * (a * x.1 n + b * y.1 n) + w_t n * (a * x.2 n + b * y.2 n))
        = a * ∑ n : ι, (w_l n * x.1 n + w_t n * x.2 n) +
          b * ∑ n : ι, (w_l n * y.1 n + w_t n * y.2 n) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            ring
      _ ≤ a * L + b * L := add_le_add (mul_le_mul_of_nonneg_left hx ha.le)
          (mul_le_mul_of_nonneg_left hy hb.le)
      _ = L := by rw [← add_mul, hab, one_mul]
  have hact_sub : actionSet (ι := ι) M ⊆ H := by
    intro q hq
    rw [mem_actionSet_iff] at hq
    let u_l' : ι → ℕ := fun n ↦ if q.1 n = 1 then 1 else 0
    let u_t' : ι → ℕ := fun n ↦ if q.2 n = 1 then 1 else 0
    have hu_l' : ∀ n, (u_l' n : ℝ) = q.1 n := fun n ↦ by
      rcases (hq.1 n).1 with h0 | h1
      · simp [u_l', h0]
      · simp [u_l', h1]
    have hu_t' : ∀ n, (u_t' n : ℝ) = q.2 n := fun n ↦ by
      rcases (hq.1 n).2.1 with h0 | h1
      · simp [u_t', h0]
      · simp [u_t', h1]
    have hbin : ∀ n, u_l' n + u_t' n ≤ 1 := fun n ↦ by
      have : ((u_l' n + u_t' n : ℕ) : ℝ) ≤ (1 : ℝ) := by
        rw [Nat.cast_add, hu_l', hu_t']; exact (hq.1 n).2.2
      exact_mod_cast this
    have hchan : ∑ n : ι, u_t' n ≤ M := by
      have : ((∑ n : ι, u_t' n : ℕ) : ℝ) ≤ (M : ℝ) := by
        rw [Nat.cast_sum]
        simpa [hu_t'] using hq.2
      exact_mod_cast this
    have hmw := theorem_thm_MW_univ Finset.univ w_l w_t M u_l' u_t' hbin
      (fun n hn ↦ absurd (Finset.mem_univ n) hn) hchan
    simp only [H, Set.mem_ofPred_eq, L]
    simpa [hu_l', hu_t'] using hmw
  have hp_hull : p ∈ convexHull ℝ (actionSet M) := by
    rwa [← probAchievable_def, probAchievable_eq_lpPolicyFeasible]
  exact convexHull_min hact_sub hH_conv hp_hull

/-- Conversion of a P4 active feasible energy allocation `(ρ_l, ρ_t)` into an LP-feasible
unit-delay probability pair `(p_l, p_t)` (`Appendix.tex:270-296`) when `E_bar n ≤ min E_l E_t`. -/
theorem p4ActiveFeasible_to_lpPolicyFeasible {ι : Type*} [Fintype ι] {M : ℕ}
    {E_l E_t E_bar ρ_l ρ_t : ι → ℝ}
    (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n) (hEbar_nn : ∀ n, 0 ≤ E_bar n)
    (hEbar_le : ∀ n, E_bar n ≤ min (E_l n) (E_t n))
    (hfeas : (ρ_l, ρ_t) ∈ p4ActiveFeasible M E_t E_bar) :
    let p_l : ι → ℝ := fun n ↦ ρ_l n * E_bar n / E_l n
    let p_t : ι → ℝ := fun n ↦ ρ_t n * E_bar n / E_t n
    (p_l, p_t) ∈ lpPolicyFeasible M ∧
    (∀ n, p_l n * E_l n + p_t n * E_t n ≤ E_bar n) ∧
    (∀ n, 0 < E_bar n → 0 < p_l n + p_t n) ∧
    (∀ n, 0 < E_bar n →
      singleOptAge (E_l n) (E_t n) (E_bar n) 1 1 0 (ρ_l n) (ρ_t n) = 1 / (p_l n + p_t n)) := by
  intro p_l p_t
  rw [mem_p4ActiveFeasible_iff, mem_p4Feasible_iff] at hfeas
  rcases hfeas with ⟨⟨hchan, henergy, hρl_nn, hρt_nn⟩, hρ_pos⟩
  have hp_chan : ∑ n : ι, p_t n ≤ (M : ℝ) := hchan
  have hp_l_nn : ∀ n, 0 ≤ p_l n := fun n ↦
    div_nonneg (mul_nonneg (hρl_nn n) (hEbar_nn n)) (hEl n).le
  have hp_t_nn : ∀ n, 0 ≤ p_t n := fun n ↦
    div_nonneg (mul_nonneg (hρt_nn n) (hEbar_nn n)) (hEt n).le
  have hp_sum_le : ∀ n, p_l n + p_t n ≤ 1 := fun n ↦ by
    have hl_le : E_bar n / E_l n ≤ 1 :=
      (div_le_one (hEl n)).2 ((hEbar_le n).trans (min_le_left _ _))
    have ht_le : E_bar n / E_t n ≤ 1 :=
      (div_le_one (hEt n)).2 ((hEbar_le n).trans (min_le_right _ _))
    calc p_l n + p_t n = ρ_l n * (E_bar n / E_l n) + ρ_t n * (E_bar n / E_t n) := by
          dsimp [p_l, p_t]; ring
      _ ≤ ρ_l n * 1 + ρ_t n * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hl_le (hρl_nn n))
          (mul_le_mul_of_nonneg_left ht_le (hρt_nn n))
      _ ≤ 1 := by linarith [henergy n]
  refine ⟨⟨hp_chan, hp_sum_le, hp_l_nn, hp_t_nn⟩, fun n ↦ ?_, fun n hEpos ↦ ?_, fun n hEpos ↦ ?_⟩
  · calc p_l n * E_l n + p_t n * E_t n
        = ρ_l n * E_bar n + ρ_t n * E_bar n := by
          dsimp [p_l, p_t]; rw [div_mul_cancel₀ _ (hEl n).ne', div_mul_cancel₀ _ (hEt n).ne']
      _ = (ρ_l n + ρ_t n) * E_bar n := by ring
      _ ≤ 1 * E_bar n := mul_le_mul_of_nonneg_right (henergy n) (hEbar_nn n)
      _ = E_bar n := one_mul _
  · have hpos_sum : 0 < ρ_l n * (E_bar n / E_l n) + ρ_t n * (E_bar n / E_t n) := by
      have ha : 0 < E_bar n / E_l n := div_pos hEpos (hEl n)
      have hb : 0 < E_bar n / E_t n := div_pos hEpos (hEt n)
      rcases lt_or_eq_of_le (hρl_nn n) with hl | hl
      · have h1 : 0 < ρ_l n * (E_bar n / E_l n) := mul_pos hl ha
        have h2 : 0 ≤ ρ_t n * (E_bar n / E_t n) := mul_nonneg (hρt_nn n) hb.le
        linarith
      · have ht : 0 < ρ_t n := by linarith [hρ_pos n]
        have h1 : 0 ≤ ρ_l n * (E_bar n / E_l n) := mul_nonneg (hρl_nn n) ha.le
        have h2 : 0 < ρ_t n * (E_bar n / E_t n) := mul_pos ht hb
        linarith
    simpa [p_l, p_t, mul_div_assoc] using hpos_sum
  · rw [singleOptAge_unit_delay]
    congr 1
    dsimp [p_l, p_t]
    ring

/-! ### 3. Unit-Delay Age Lyapunov Potential and Combined Drift (`Appendix.tex` §E.1–E.2) -/

/-- Age Lyapunov potential `P(k) = ∑_n ((h_n(k) - 1) f_n(h_n(k) - 1) - F̃_n(h_n(k) - 1))`
from `Appendix.tex:213`. -/
def agePotential {ι : Type*} [Fintype ι] (f_tilde : ι → ℝ → ℝ) (h : ι → ℕ) : ℝ :=
  ∑ n : ι, priorityUnit (f_tilde n) ((h n - 1 : ℕ) : ℝ)

/-- Definition of `agePotential`. -/
theorem agePotential_def {ι : Type*} [Fintype ι] (f_tilde : ι → ℝ → ℝ) (h : ι → ℕ) :
    agePotential f_tilde h = ∑ n : ι, priorityUnit (f_tilde n) ((h n - 1 : ℕ) : ℝ) := by rfl

/-- Nonnegativity of `priorityUnit f_tilde x` for `x ≥ 0` when `f_tilde` is monotone on
`[0, ∞)`. -/
theorem priorityUnit_nonneg {f_tilde : ℝ → ℝ} (hf : MonotoneOn f_tilde (Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ priorityUnit f_tilde x := by
  rw [priorityUnit_def, extCumPenalty_def]
  have hint_f : IntervalIntegrable f_tilde MeasureTheory.volume 0 x :=
    (hf.mono (fun t ht ↦ (Set.uIcc_of_le hx ▸ ht).1)).intervalIntegrable
  have hle : ∫ t in (0 : ℝ)..x, f_tilde t ≤ ∫ _t in (0 : ℝ)..x, f_tilde x := by
    refine intervalIntegral.integral_mono_on hx hint_f intervalIntegrable_const fun t ht ↦ ?_
    exact hf ht.1 hx ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  linarith

/-- Nonnegativity of `agePotential f_tilde h` when each `f_tilde n` is monotone on `[0, ∞)`. -/
theorem agePotential_nonneg {ι : Type*} [Fintype ι] {f_tilde : ι → ℝ → ℝ}
    (hf : ∀ n, MonotoneOn (f_tilde n) (Set.Ici 0)) (h : ι → ℕ) :
    0 ≤ agePotential f_tilde h :=
  Finset.sum_nonneg fun n _ ↦ priorityUnit_nonneg (hf n) (Nat.cast_nonneg _)

/-- One-step difference bound for `priorityUnit` (`Appendix.tex:228-242`): for `h ≥ 1`,
`W(h) - W(h - 1) ≤ h * (f(h) - f(h - 1))`. -/
theorem priorityUnit_step_sub_le {f_tilde : ℝ → ℝ} (hf : MonotoneOn f_tilde (Set.Ici 0))
    {f : ℕ → ℝ} (hagree : ∀ m : ℕ, f_tilde m = f m) {h : ℕ} (hh : 1 ≤ h) :
    priorityUnit f_tilde (h : ℝ) - priorityUnit f_tilde ((h - 1 : ℕ) : ℝ) ≤
      (h : ℝ) * (f h - f (h - 1)) := by
  have h0_sub : (0 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := Nat.cast_nonneg (h - 1)
  have hsub_le : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := Nat.cast_le.2 (Nat.sub_le h 1)
  have hsub_eq : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub hh, Nat.cast_one]
  have hint0_sub : IntervalIntegrable f_tilde MeasureTheory.volume 0 ((h - 1 : ℕ) : ℝ) :=
    (hf.mono (fun t ht ↦ (Set.uIcc_of_le h0_sub ▸ ht).1)).intervalIntegrable
  have hint0_h : IntervalIntegrable f_tilde MeasureTheory.volume 0 (h : ℝ) :=
    (hf.mono fun t ht ↦
      (Set.uIcc_of_le (Nat.cast_nonneg h : (0 : ℝ) ≤ h) ▸ ht).1).intervalIntegrable
  have hint_sub_h : IntervalIntegrable f_tilde MeasureTheory.volume ((h - 1 : ℕ) : ℝ) (h : ℝ) :=
    (hf.mono (fun t ht ↦ h0_sub.trans (Set.uIcc_of_le hsub_le ▸ ht).1)).intervalIntegrable
  have hF_diff : extCumPenalty f_tilde (h : ℝ) - extCumPenalty f_tilde ((h - 1 : ℕ) : ℝ) =
      ∫ t in ((h - 1 : ℕ) : ℝ)..(h : ℝ), f_tilde t := by
    rw [extCumPenalty_def, extCumPenalty_def]
    exact intervalIntegral.integral_interval_sub_left hint0_h hint0_sub
  have hF_ge : f (h - 1) ≤ extCumPenalty f_tilde (h : ℝ) -
      extCumPenalty f_tilde ((h - 1 : ℕ) : ℝ) := by
    rw [hF_diff]
    have hconst : ∫ _t in ((h - 1 : ℕ) : ℝ)..(h : ℝ), f (h - 1) = f (h - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hsub_eq]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hsub_le intervalIntegrable_const hint_sub_h ?_
    intro t ht
    rw [← hagree (h - 1)]
    exact hf h0_sub (h0_sub.trans ht.1) ht.1
  rw [priorityUnit_def, priorityUnit_def, hagree h, hagree (h - 1)]
  rw [hsub_eq] at hF_ge ⊢
  linarith

/-- **One-step unit-delay age Lyapunov drift (`Appendix.tex:225-244`, `\label{drift-2}`):**
when unit delays hold (`D_l = D_t = 1, D_e = 0`) and AoI evolves via `aoiStep`, the change in
`agePotential` satisfies `P(k + 1) - P(k) ≤ ∑_n h_n (f_n(h_n) - f_n(h_n - 1)) - ∑_n W_n(h_n)
(u_{l,n} + u_{t,n})`. -/
theorem unitDelay_age_drift_step {ι : Type*} [Fintype ι]
    {f : ι → ℕ → ℝ} {f_tilde : ι → ℝ → ℝ}
    (hf : ∀ n, MonotoneOn (f_tilde n) (Set.Ici 0))
    (hagree : ∀ n (m : ℕ), f_tilde n m = f n m)
    {h h_next u_l u_t : ι → ℕ}
    (hh : ∀ n, 1 ≤ h n) (hu : ∀ n, u_l n + u_t n ≤ 1)
    (hstep : ∀ n, h_next n = aoiStep (h n) 1 (decide (u_l n + u_t n = 1))) :
    agePotential f_tilde h_next - agePotential f_tilde h ≤
      ∑ n : ι, (h n : ℝ) * (f n (h n) - f n (h n - 1)) -
      ∑ n : ι, priorityUnit (f_tilde n) (h n) * ((u_l n : ℝ) + (u_t n : ℝ)) := by
  rw [agePotential_def, agePotential_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hstep_b := priorityUnit_step_sub_le (hf n) (hagree n) (hh n)
  have h0_pu : priorityUnit (f_tilde n) (0 : ℝ) = 0 := by simp [priorityUnit_def]
  have hun := hu n
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hun with h0 | h1
  · have hnext_eq : h_next n = h n + 1 := by
      simp [hstep n, h0]
    have hu_real : (u_l n : ℝ) + (u_t n : ℝ) = 0 := by exact_mod_cast h0
    rw [hnext_eq, Nat.add_sub_cancel, hu_real, mul_zero, sub_zero]
    exact hstep_b
  · have hnext_eq : h_next n = 1 := by
      simp [hstep n, h1]
    have hu_real : (u_l n : ℝ) + (u_t n : ℝ) = 1 := by exact_mod_cast h1
    rw [hnext_eq, Nat.sub_self, Nat.cast_zero, h0_pu, zero_sub, hu_real, mul_one]
    linarith [priorityUnit_nonneg (hf n) (Nat.cast_nonneg (h n - 1))]

/-- **Combined Lyapunov drift-plus-penalty bound (`Appendix.tex:297-303`,
`\label{drift_sum_random}`)** comparing the unit-delay Max-Weight schedule directly against any
LP-feasible pair `(p_l, p_t) ∈ lpPolicyFeasible M` satisfying
`p_l n * E_l n + p_t n * E_t n ≤ E_bar n`, using the corrected drift constant `driftConstant`. -/
theorem combined_drift_maxWeight_unitDelay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) {V : ℝ} (hV : 0 ≤ V) {E_l E_t E_bar : ι → ℝ}
    (hEl : ∀ n, 0 ≤ E_l n) (hEt : ∀ n, 0 ≤ E_t n)
    {f : ι → ℕ → ℝ} {f_tilde : ι → ℝ → ℝ}
    (hf : ∀ n, MonotoneOn (f_tilde n) (Set.Ici 0))
    (hagree : ∀ n (m : ℕ), f_tilde n m = f n m)
    {h h_next : ι → ℕ} {Q Q_next : ι → ℝ}
    (hh : ∀ n, 1 ≤ h n) (hQ : ∀ n, 0 ≤ Q n)
    (w_l : ι → ℝ := fun n ↦ priorityUnit (f_tilde n) (h n) - V * E_l n * Q n)
    (w_t : ι → ℝ := fun n ↦ priorityUnit (f_tilde n) (h n) - V * E_t n * Q n)
    (hw_l : ∀ n, w_l n = priorityUnit (f_tilde n) (h n) - V * E_l n * Q n)
    (hw_t : ∀ n, w_t n = priorityUnit (f_tilde n) (h n) - V * E_t n * Q n)
    (hstep_h : ∀ n,
      h_next n = aoiStep (h n) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t M).1 n +
          (maxWeightSchedule Finset.univ w_l w_t M).2 n = 1)))
    (hstep_Q : ∀ n,
      Q_next n = virtualQueueNext (Q n) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t M).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t M).2 n)))
    {p_l p_t : ι → ℝ} (hp : (p_l, p_t) ∈ lpPolicyFeasible M)
    (hpE : ∀ n, p_l n * E_l n + p_t n * E_t n ≤ E_bar n) :
    (agePotential f_tilde h_next - agePotential f_tilde h) +
        (V / 2) * ∑ n : ι, (Q_next n ^ 2 - Q n ^ 2) ≤
      driftConstant V E_l E_t E_bar +
        ∑ n : ι, (h n : ℝ) * (f n (h n) - f n (h n - 1)) -
        ∑ n : ι, (p_l n + p_t n) * priorityUnit (f_tilde n) (h n) := by
  let u := maxWeightSchedule Finset.univ w_l w_t M
  have hu_bin : ∀ n, u.1 n + u.2 n ≤ 1 := fun n ↦
    (maxWeightSchedule_binary Finset.univ w_l w_t M n).2.2
  have hage := unitDelay_age_drift_step hf hagree hh hu_bin hstep_h
  have hQ_drift : (V / 2) * ∑ n : ι, (Q_next n ^ 2 - Q n ^ 2) ≤
      driftConstant V E_l E_t E_bar +
        ∑ n : ι, V * Q n * (slotEnergy (E_l n) (E_t n) (u.1 n) (u.2 n) - E_bar n) := by
    have hpt : ∀ n, Q_next n ^ 2 - Q n ^ 2 ≤
        max (E_bar n ^ 2) ((max (E_l n) (E_t n) - E_bar n) ^ 2) +
          2 * Q n * (slotEnergy (E_l n) (E_t n) (u.1 n) (u.2 n) - E_bar n) := fun n ↦ by
      rw [hstep_Q n]
      exact (virtualQueueNext_sq_sub_sq_le _ _ _).trans
        (add_le_add (slotEnergy_sub_sq_le (hEl n) (hEt n) (hu_bin n)) le_rfl)
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ hpt n) (by positivity : 0 ≤ V / 2)
    rw [Finset.sum_add_distrib, mul_add, ← driftConstant_def] at hsum
    refine hsum.trans_eq ?_
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hmw := theorem_thm_MW_ge_lpFeasible M w_l w_t hp
  have hmw_exp : ∑ n : ι, (w_l n * p_l n + w_t n * p_t n) ≤
      ∑ n : ι, (w_l n * (u.1 n : ℝ) + w_t n * (u.2 n : ℝ)) := hmw
  have hcomb_eq :
      (∑ n : ι, (h n : ℝ) * (f n (h n) - f n (h n - 1)) -
          ∑ n : ι, priorityUnit (f_tilde n) (h n) * ((u.1 n : ℝ) + (u.2 n : ℝ))) +
        (driftConstant V E_l E_t E_bar +
          ∑ n : ι, V * Q n * (slotEnergy (E_l n) (E_t n) (u.1 n) (u.2 n) - E_bar n)) =
      driftConstant V E_l E_t E_bar +
        ∑ n : ι, (h n : ℝ) * (f n (h n) - f n (h n - 1)) -
        ∑ n : ι, (w_l n * (u.1 n : ℝ) + w_t n * (u.2 n : ℝ)) -
        ∑ n : ι, V * Q n * E_bar n := by
    have hpair :
        -(∑ n : ι, priorityUnit (f_tilde n) (h n) * ((u.1 n : ℝ) + (u.2 n : ℝ))) +
          ∑ n : ι, V * Q n * (slotEnergy (E_l n) (E_t n) (u.1 n) (u.2 n) - E_bar n) =
        -(∑ n : ι, (w_l n * (u.1 n : ℝ) + w_t n * (u.2 n : ℝ))) -
          ∑ n : ι, V * Q n * E_bar n := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hw_l n, hw_t n, slotEnergy_def]
      ring
    linarith
  have hp_bound :
      -(∑ n : ι, (w_l n * p_l n + w_t n * p_t n)) - ∑ n : ι, V * Q n * E_bar n ≤
        - ∑ n : ι, (p_l n + p_t n) * priorityUnit (f_tilde n) (h n) := by
    have hrew : -(∑ n : ι, (w_l n * p_l n + w_t n * p_t n)) - ∑ n : ι, V * Q n * E_bar n =
        - ∑ n : ι, (p_l n + p_t n) * priorityUnit (f_tilde n) (h n) +
          ∑ n : ι, V * Q n * (p_l n * E_l n + p_t n * E_t n - E_bar n) := by
      have hterm : ∀ n, -(w_l n * p_l n + w_t n * p_t n) - V * Q n * E_bar n =
          -(p_l n + p_t n) * priorityUnit (f_tilde n) (h n) +
            V * Q n * (p_l n * E_l n + p_t n * E_t n - E_bar n) := fun n ↦ by
        rw [hw_l n, hw_t n]; ring
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by linarith [hterm n]
    rw [hrew]
    have hnonpos : ∑ n : ι, V * Q n * (p_l n * E_l n + p_t n * E_t n - E_bar n) ≤ 0 :=
      Finset.sum_nonpos fun n _ ↦
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hV (hQ n)) (sub_nonpos.2 (hpE n))
    linarith
  linarith

/-- Specialization of `combined_drift_maxWeight_unitDelay` using `driftConstantPaper` under
the sharp condition `E_bar n ≤ (1/2) * max (E_l n) (E_t n)`. -/
theorem combined_drift_maxWeight_unitDelay_paperB {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) {V : ℝ} (hV : 0 ≤ V) {E_l E_t E_bar : ι → ℝ}
    (hEl : ∀ n, 0 ≤ E_l n) (hEt : ∀ n, 0 ≤ E_t n) (hEbar_nn : ∀ n, 0 ≤ E_bar n)
    (hEbar_half : ∀ n, E_bar n ≤ (1 / 2 : ℝ) * max (E_l n) (E_t n))
    {f : ι → ℕ → ℝ} {f_tilde : ι → ℝ → ℝ}
    (hf : ∀ n, MonotoneOn (f_tilde n) (Set.Ici 0))
    (hagree : ∀ n (m : ℕ), f_tilde n m = f n m)
    {h h_next : ι → ℕ} {Q Q_next : ι → ℝ}
    (hh : ∀ n, 1 ≤ h n) (hQ : ∀ n, 0 ≤ Q n)
    (w_l : ι → ℝ := fun n ↦ priorityUnit (f_tilde n) (h n) - V * E_l n * Q n)
    (w_t : ι → ℝ := fun n ↦ priorityUnit (f_tilde n) (h n) - V * E_t n * Q n)
    (hw_l : ∀ n, w_l n = priorityUnit (f_tilde n) (h n) - V * E_l n * Q n)
    (hw_t : ∀ n, w_t n = priorityUnit (f_tilde n) (h n) - V * E_t n * Q n)
    (hstep_h : ∀ n,
      h_next n = aoiStep (h n) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t M).1 n +
          (maxWeightSchedule Finset.univ w_l w_t M).2 n = 1)))
    (hstep_Q : ∀ n,
      Q_next n = virtualQueueNext (Q n) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t M).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t M).2 n)))
    {p_l p_t : ι → ℝ} (hp : (p_l, p_t) ∈ lpPolicyFeasible M)
    (hpE : ∀ n, p_l n * E_l n + p_t n * E_t n ≤ E_bar n) :
    (agePotential f_tilde h_next - agePotential f_tilde h) +
        (V / 2) * ∑ n : ι, (Q_next n ^ 2 - Q n ^ 2) ≤
      driftConstantPaper V E_l E_t E_bar +
        ∑ n : ι, (h n : ℝ) * (f n (h n) - f n (h n - 1)) -
        ∑ n : ι, (p_l n + p_t n) * priorityUnit (f_tilde n) (h n) := by
  rw [← driftConstant_eq_paper V hEbar_half hEbar_nn]
  exact combined_drift_maxWeight_unitDelay M hV hEl hEt hf hagree hh hQ w_l w_t hw_l hw_t
    hstep_h hstep_Q hp hpE

end
end

end Papers.arxiv_2310_18895
