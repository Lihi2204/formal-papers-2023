module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javad Nazarian Sarkooh, Azam Ehsani,
Zeynal Pashaei, and Roghayeh Abdi, "Variational principle for neutralized Bowen topological
entropy on subsets of non-autonomous dynamical systems", arXiv:2303.10132 (v1),
https://arxiv.org/abs/2303.10132. Original paper copyright (c) 2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_10132.Defs

import Papers.arxiv_2303_10132.VitaliCovering

/-!
# Equivalence of Neutralized Bowen and Neutralized Weighted Bowen Topological Entropies

For a non-autonomous discrete-time dynamical system `f : ℕ → X → X` of continuous maps on a compact
pseudometric space `X` and an arbitrary subset `Z ⊆ X`, this module establishes the quantitative
horizon-by-horizon premeasure sandwich between the neutralized Bowen Carathéodory premeasure
`neutralizedBowenPremeasure` and the neutralized weighted Bowen Carathéodory premeasure
`neutralizedWeightedPremeasure`, together with the resulting measure, scale-entropy, and
topological-entropy equivalences:

1. **Unconditional weighted-by-unweighted upper bounds**: on any pseudometric space `X` without
   compactness or continuity hypotheses, every unweighted countable cover assigns unit weights,
   giving `W(n, α, ε, Z) ≤ M(n, α, ε, Z)`, `W(α, ε, Z) ≤ M(α, ε, Z)`, `W(ε, Z) ≤ M(ε, Z)`, and
   `h_top^{NWB}(f, Z) ≤ h_top^{NB}(f, Z)`.
2. **Quantitative Vitali premeasure lower bound**: when `X` is compact and every map `f k` is
   continuous, for all `ε > 0`, `α : ℝ`, `θ > 0`, and sufficiently large minimal horizons `n`,
   `M(n, α + θ, ε / 2, Z) ≤ W(n, α, ε, Z) ≤ M(n, α, ε, Z)`.
3. **Measure, scale-entropy, and topological-entropy coincidence**: passing to `n → ∞`, critical
   exponents, and `ε → 0⁺` yields `M(α + θ, ε / 2, Z) ≤ W(α, ε, Z)`,
   `M(ε / 2, Z) ≤ W(ε, Z)`, and `h_top^{NB}(f, Z) = h_top^{NWB}(f, Z)`.

## Main declarations

- `neutralizedWeightedPremeasure_le_neutralizedBowenPremeasure`: unconditional horizon
  inequality `W(n, α, ε, Z) ≤ M(n, α, ε, Z)` on any pseudometric space.
- `exists_nat_neutralizedBowenPremeasure_le_neutralizedWeightedPremeasure`,
  `eventually_neutralizedBowenPremeasure_le_neutralizedWeightedPremeasure`: quantitative
  premeasure sandwich `M(n, α + θ, ε / 2, Z) ≤ W(n, α, ε, Z) ≤ M(n, α, ε, Z)` for sufficiently
  large `n` on compact pseudometric spaces under continuous maps.
- `neutralizedBowenMeasure_add_le_neutralizedWeightedMeasure`,
  `neutralizedWeightedMeasure_le_neutralizedBowenMeasure`: Carathéodory measure comparison
  inequalities.
- `neutralizedBowenScaleEntropy_half_le_neutralizedWeightedScaleEntropy`,
  `neutralizedWeightedScaleEntropy_le_neutralizedBowenScaleEntropy`: scale-entropy
  comparison inequalities between scales `ε / 2` and `ε`.
- `neutralizedWeightedEntropy_le_neutralizedBowenEntropy`,
  `neutralizedBowenEntropy_eq_neutralizedWeightedEntropy`: unconditional upper bound and
  equality `h_top^{NB}(f, Z) = h_top^{NWB}(f, Z)` on compact pseudometric spaces under continuous
  maps.

## Source correspondence

- `arXiv:2303.10132v1`, Section 3 (`\label{propj}`, lines 324–357):
  `neutralizedWeightedPremeasure_le_neutralizedBowenPremeasure`,
  `exists_nat_neutralizedBowenPremeasure_le_neutralizedWeightedPremeasure`,
  `eventually_neutralizedBowenPremeasure_le_neutralizedWeightedPremeasure`,
  `neutralizedBowenMeasure_add_le_neutralizedWeightedMeasure`,
  `neutralizedWeightedMeasure_le_neutralizedBowenMeasure`,
  `neutralizedBowenScaleEntropy_half_le_neutralizedWeightedScaleEntropy`,
  `neutralizedWeightedScaleEntropy_le_neutralizedBowenScaleEntropy`,
  `neutralizedWeightedEntropy_le_neutralizedBowenEntropy`, and
  `neutralizedBowenEntropy_eq_neutralizedWeightedEntropy`.

## Formalization Notes

- At line 345 in the proof of `\label{propj}`, `main.tex` carries over the typographical non-empty
  intersection write-up $I_m^t(i) \cap I_m^t(j) \neq \emptyset$ from `\label{lemmaj}` before using
  pairwise disjointness $I_m^t(i) \cap I_m^t(j) = \emptyset$ at line 350 to conclude
  $\sum_{j \in J} \sum_{i \in I_m^t(j)} c_i \le \sum_{i \in I_m^t} c_i$; the proof here invokes the
  pairwise-disjoint Vitali covering lemma
  `exists_finset_subset_pairwiseDisjoint_ballOverlapIndexSetOn_cover_five_mul` from
  `VitaliCovering.lean`.
- Although `\label{propj}` assumes $Z \neq \emptyset$, all premeasure, measure, scale-entropy, and
  topological-entropy inequalities and equalities hold unconditionally for arbitrary $Z \subseteq X$
  (including $Z = \emptyset$, where both sides vanish).
-/

@[expose] public section

namespace Papers.arxiv_2303_10132

open Dynamics Set Filter Topology ENNReal
open scoped NNReal ENNReal

/-! ### Private Helpers for Quantitative Vitali Slicing -/

section PrivateHelpers

private lemma exists_threshold_nat {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m ≥ N,
      5 < Real.exp ((m : ℝ) * (ε / 2)) ∧
      (m : ℝ) ^ 2 * Real.exp (-(m : ℝ) * θ) ≤ 1 := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (8 / ε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (27 / θ ^ 3)
  refine ⟨max 2 (max N₁ N₂), le_max_left _ _, fun m hm ↦ ⟨?_, ?_⟩⟩
  · have hm₁ : (N₁ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_max_left N₁ N₂).trans ((le_max_right 2 _).trans hm)
    have h8 : 8 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp (hN₁.trans_le hm₁)
    linarith [Real.add_one_le_exp ((m : ℝ) * (ε / 2))]
  · have hm₂ : (N₂ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_max_right N₁ N₂).trans ((le_max_right 2 _).trans hm)
    have hmθ : 27 < (m : ℝ) * θ ^ 3 :=
      (div_lt_iff₀ (pow_pos hθ 3)).mp (hN₂.trans_le hm₂)
    have hpow_le : (m : ℝ) ^ 2 ≤ ((m : ℝ) * θ / 3) ^ 3 := by
      have hmul : (m : ℝ) ^ 2 * 27 ≤ (m : ℝ) ^ 2 * ((m : ℝ) * θ ^ 3) :=
        mul_le_mul_of_nonneg_left hmθ.le (sq_nonneg (m : ℝ))
      linarith [show ((m : ℝ) * θ / 3) ^ 3 = (m : ℝ) ^ 2 * ((m : ℝ) * θ ^ 3) / 27 by ring]
    have hlin : (m : ℝ) * θ / 3 ≤ Real.exp ((m : ℝ) * θ / 3) := by
      linarith [Real.add_one_le_exp ((m : ℝ) * θ / 3)]
    have hcube : ((m : ℝ) * θ / 3) ^ 3 ≤ (Real.exp ((m : ℝ) * θ / 3)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hlin 3
    have hexp3 : (Real.exp ((m : ℝ) * θ / 3)) ^ 3 = Real.exp ((m : ℝ) * θ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hm2_le : (m : ℝ) ^ 2 ≤ Real.exp ((m : ℝ) * θ) :=
      hpow_le.trans (hcube.trans_eq hexp3)
    calc (m : ℝ) ^ 2 * Real.exp (-(m : ℝ) * θ)
        ≤ Real.exp ((m : ℝ) * θ) * Real.exp (-(m : ℝ) * θ) :=
          mul_le_mul_of_nonneg_right hm2_le (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp

private lemma sum_range_inv_sq_le_one {n : ℕ} (hn : 2 ≤ n) (K : ℕ) :
    (∑ k ∈ Finset.range K, (1 / ((n + k : ℕ) : ℝ) ^ 2)) ≤ 1 := by
  let g : ℕ → ℝ := fun k ↦ 1 / ((n : ℝ) - 1 + (k : ℝ))
  have hterm : ∀ k : ℕ, 1 / ((n + k : ℕ) : ℝ) ^ 2 ≤ g k - g (k + 1) := fun k ↦ by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := k.cast_nonneg
    have hpos1 : 0 < (n : ℝ) - 1 + (k : ℝ) := by linarith
    have hpos2 : 0 < (n : ℝ) + (k : ℝ) := by linarith
    have hne1 : (n : ℝ) - 1 + (k : ℝ) ≠ 0 := hpos1.ne'
    have hne2 : (n : ℝ) + (k : ℝ) ≠ 0 := hpos2.ne'
    have hgk1 : g (k + 1) = 1 / ((n : ℝ) + (k : ℝ)) := by
      simp only [g, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have hdiff : g k - g (k + 1) =
        1 / (((n : ℝ) - 1 + (k : ℝ)) * ((n : ℝ) + (k : ℝ))) := by
      rw [hgk1]
      simp only [g]
      field_simp
      ring
    rw [hdiff, Nat.cast_add]
    refine one_div_le_one_div_of_le (mul_pos hpos1 hpos2) ?_
    nlinarith
  have htelescope : ∀ m : ℕ, (∑ k ∈ Finset.range m, (g k - g (k + 1))) = g 0 - g m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  calc ∑ k ∈ Finset.range K, (1 / ((n + k : ℕ) : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.range K, (g k - g (k + 1)) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = g 0 - g K := htelescope K
    _ ≤ 1 := by
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := K.cast_nonneg
      have hg0 : g 0 ≤ 1 := by
        simp only [g, Nat.cast_zero, add_zero]
        exact div_le_one_of_le₀ (by linarith) (by linarith)
      have hgK : 0 ≤ g K := by
        simp only [g]
        exact div_nonneg zero_le_one (by linarith)
      linarith

private lemma tsum_subtype_div_sq_le {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (∑' m : {m : ℕ // n ≤ m}, ENNReal.ofReal (t / (m.1 : ℝ) ^ 2)) ≤ ENNReal.ofReal t := by
  let eqv : ℕ ≃ {m : ℕ // n ≤ m} :=
    { toFun := fun k ↦ ⟨n + k, Nat.le_add_right n k⟩
      invFun := fun m ↦ m.1 - n
      left_inv := fun k ↦ Nat.add_sub_cancel_left n k
      right_inv := fun m ↦ Subtype.ext (Nat.add_sub_of_le m.2) }
  rw [← eqv.tsum_eq, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun K ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ div_nonneg ht (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [eqv, Equiv.coe_fn_mk]
  have hfactor : (∑ k ∈ Finset.range K, t / ((n + k : ℕ) : ℝ) ^ 2) =
      t * ∑ k ∈ Finset.range K, (1 / ((n + k : ℕ) : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfactor]
  exact mul_le_of_le_one_right ht (sum_range_inv_sq_le_one hn K)

private def BowenSpace (X : Type*) (_ : ℕ → X → X) (_ : ℕ) : Type _ := X

private def toBowenSpace {X : Type*} (f : ℕ → X → X) (m : ℕ) (x : X) : BowenSpace X f m := x

private def ofBowenSpace {X : Type*} {f : ℕ → X → X} {m : ℕ} (x : BowenSpace X f m) : X := x

private instance instPseudoMetricSpaceBowenSpace {X : Type*} [PseudoMetricSpace X]
    (f : ℕ → X → X) (m : ℕ) : PseudoMetricSpace (BowenSpace X f m) where
  dist x y := nonautonBowenDist f 0 m (ofBowenSpace x) (ofBowenSpace y)
  dist_self x := nonautonBowenDist_self f 0 m (ofBowenSpace x)
  dist_comm x y := nonautonBowenDist_comm f 0 m (ofBowenSpace x) (ofBowenSpace y)
  dist_triangle x y z :=
    nonautonBowenDist_triangle f 0 m (ofBowenSpace x) (ofBowenSpace y) (ofBowenSpace z)

private lemma mem_ball_bowenSpace_iff {X : Type*} [PseudoMetricSpace X] {f : ℕ → X → X}
    {m : ℕ} {x y : BowenSpace X f m} {r : ℝ} (hr : 0 < r) :
    y ∈ Metric.ball x r ↔ ofBowenSpace y ∈ nonautonBowenBall f 0 m (ofBowenSpace x) r := by
  cases m with
  | zero =>
    change nonautonBowenDist f 0 0 (ofBowenSpace y) (ofBowenSpace x) < r ↔ _
    simp [hr]
  | succ k =>
    rw [Metric.mem_ball, dist_comm]
    exact (mem_nonautonBowenBall_iff_nonautonBowenDist_lt (Nat.succ_pos k)).symm

private lemma continuous_toBowenSpace {X : Type*} [PseudoMetricSpace X] {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) (m : ℕ) :
    Continuous (toBowenSpace (X := X) f m) := by
  refine continuous_def.mpr fun U hU ↦ isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU (toBowenSpace f m z) hz
  refine ⟨nonautonBowenBall f 0 m z r, fun w hw ↦ hsub ((mem_ball_bowenSpace_iff hr).mpr hw),
    isOpen_nonautonBowenBall hf 0 m z r, self_mem_nonautonBowenBall hr⟩

private lemma compactSpace_bowenSpace {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {f : ℕ → X → X} (hf : ∀ k, Continuous (f k)) (m : ℕ) :
    CompactSpace (BowenSpace X f m) := by
  refine ⟨?_⟩
  have hsurj : Function.Surjective (toBowenSpace (X := X) f m) := fun y ↦ ⟨ofBowenSpace y, rfl⟩
  rw [← Set.range_eq_univ.mpr hsurj]
  exact isCompact_range (continuous_toBowenSpace hf m)

private lemma finset_sum_indicator_le_of_pairwiseDisjoint {ι κ : Type*} {J : Finset ι}
    {A : ι → Set κ} (hJ : (J : Set ι).PairwiseDisjoint A) (g : κ → ℝ≥0∞) (k : κ) :
    (∑ j ∈ J, (A j).indicator g k) ≤ g k := by
  classical
  by_cases hk : ∃ j ∈ J, k ∈ A j
  · obtain ⟨j₀, hj₀J, hkj₀⟩ := hk
    rw [Finset.sum_eq_single j₀]
    · simp [Set.indicator_of_mem hkj₀]
    · intro j hjJ hne
      have hnotMem : k ∉ A j :=
        Set.disjoint_left.mp (hJ hj₀J hjJ hne.symm) hkj₀
      simp [Set.indicator_of_notMem hnotMem]
    · intro hj₀
      exact absurd hj₀J hj₀
  · push Not at hk
    have hzero : ∀ j ∈ J, (A j).indicator g k = 0 := fun j hjJ ↦
      Set.indicator_of_notMem (hk j hjJ) g
    simp [Finset.sum_eq_zero hzero]

private lemma neutralizedBowenPremeasure_iUnion_nat_le {X : Type*} [PseudoMetricSpace X]
    (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (Z : ℕ → Set X) :
    neutralizedBowenPremeasure f n α ε (⋃ k, Z k) ≤
      ∑' k, neutralizedBowenPremeasure f n α ε (Z k) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hfin ↦ ?_
  have hterm_lt : ∀ k : ℕ, neutralizedBowenPremeasure f n α ε (Z k) <
      neutralizedBowenPremeasure f n α ε (Z k) + (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fun k ↦
    ENNReal.lt_add_right (ne_top_of_tsum_ne_top hfin.ne k)
      (mul_ne_zero (ENNReal.coe_pos.mpr hδ).ne' (ENNReal.pow_ne_zero (by simp) _))
  have hex : ∀ k : ℕ, ∃ I : Set (X × ℕ), I.Countable ∧ (∀ p ∈ I, n ≤ p.2) ∧
      (Z k ⊆ ⋃ p ∈ I, neutralizedBowenBall f p.2 p.1 ε) ∧
      (∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ)))) <
        neutralizedBowenPremeasure f n α ε (Z k) + (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
    fun k ↦ by
      have hk := hterm_lt k
      nth_rw 1 [neutralizedBowenPremeasure_def] at hk
      simp only [iInf_lt_iff] at hk
      obtain ⟨I, hI_cnt, hI_n, hI_cov, hI_sum⟩ := hk
      exact ⟨I, hI_cnt, hI_n, hI_cov, hI_sum⟩
  choose I hI_cnt hI_n hI_cov hI_sum using hex
  have hU_cnt : (⋃ k, I k).Countable := Set.countable_iUnion hI_cnt
  have hU_n : ∀ p ∈ ⋃ k, I k, n ≤ p.2 := by
    rintro p hp
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    exact hI_n k p hk
  have hU_cov : (⋃ k, Z k) ⊆ ⋃ p ∈ ⋃ k, I k, neutralizedBowenBall f p.2 p.1 ε := by
    refine Set.iUnion_subset fun k z hz ↦ ?_
    obtain ⟨p, hpk, hzp⟩ := Set.mem_iUnion₂.mp (hI_cov k hz)
    exact Set.mem_iUnion₂.mpr ⟨p, Set.mem_iUnion_of_mem k hpk, hzp⟩
  have hhalf_sum : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
    calc ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1)
        = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k :=
          tsum_congr fun k ↦ by rw [pow_succ, mul_comm]
      _ = (2⁻¹ : ℝ≥0∞) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = (2⁻¹ : ℝ≥0∞) * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  calc neutralizedBowenPremeasure f n α ε (⋃ k, Z k)
      ≤ ∑' p : ⋃ k, I k, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) :=
        neutralizedBowenPremeasure_le_tsum hU_cnt hU_n hU_cov
    _ ≤ ∑' k, ∑' p : I k, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) :=
        tsum_iUnion_le_tsum
          (fun p : X × ℕ ↦ ENNReal.ofReal (Real.exp (-α * (p.2 : ℝ)))) I
    _ ≤ ∑' k, (neutralizedBowenPremeasure f n α ε (Z k) +
          (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) :=
        tsum_le_tsum (fun k ↦ (hI_sum k).le)
    _ = (∑' k, neutralizedBowenPremeasure f n α ε (Z k)) +
          ∑' k, (δ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := tsum_add
    _ = (∑' k, neutralizedBowenPremeasure f n α ε (Z k)) + δ := by
        rw [ENNReal.tsum_mul_left, hhalf_sum, mul_one]

private lemma neutralizedBowenPremeasure_superlevel_le {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {f : ℕ → X → X} (hf : ∀ k, Continuous (f k)) {ι : Type*}
    (Z : Set X) {n m : ℕ} (hnm : n ≤ m) {α θ ε t : ℝ} (ht : 0 < t) (hm_pos : 1 ≤ m)
    (hm_five : 5 < Real.exp ((m : ℝ) * (ε / 2)))
    (hm_theta : (m : ℝ) ^ 2 * Real.exp (-(m : ℝ) * θ) ≤ 1)
    (x : ι → X) (c : ι → ℝ) :
    neutralizedBowenPremeasure f n (α + θ) (ε / 2)
        {y ∈ Z | ENNReal.ofReal (t / (m : ℝ) ^ 2) <
          ∑' i : ι, ENNReal.ofReal (c i) * (neutralizedBowenBall f m (x i) ε).indicator 1 y} ≤
      ENNReal.ofReal (1 / t) *
        ∑' i : ι, ENNReal.ofReal (c i) * ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := by
  classical
  have : CompactSpace (BowenSpace X f m) := compactSpace_bowenSpace hf m
  set s : ℝ := t / (m : ℝ) ^ 2
  have hm_cast_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hs : 0 < s := div_pos ht (sq_pos_of_pos hm_cast_pos)
  set Z_ms : Set X :=
    {y ∈ Z | ENNReal.ofReal s <
      ∑' i : ι, ENNReal.ofReal (c i) * (neutralizedBowenBall f m (x i) ε).indicator 1 y}
  set S : Set ι := {i : ι | (neutralizedBowenBall f m (x i) ε ∩ Z_ms).Nonempty}
  set r : ℝ := Real.exp (-(m : ℝ) * ε)
  have hr : 0 < r := Real.exp_pos _
  let xB : ι → BowenSpace X f m := fun i ↦ toBowenSpace f m (x i)
  obtain ⟨J, hJS, _, hJ_disj, hJ_cov⟩ :=
    exists_finset_subset_pairwiseDisjoint_ballOverlapIndexSetOn_cover_five_mul hr S xB
  have h5r_le : 5 * r ≤ Real.exp (-(m : ℝ) * (ε / 2)) := by
    calc 5 * r ≤ Real.exp ((m : ℝ) * (ε / 2)) * Real.exp (-(m : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right hm_five.le hr.le
      _ = Real.exp (-(m : ℝ) * (ε / 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hZ_cov : Z_ms ⊆ ⋃ j ∈ J, neutralizedBowenBall f m (x j) (ε / 2) := by
    intro y hy
    have hex_i : ∃ i : ι, y ∈ neutralizedBowenBall f m (x i) ε := by
      by_contra! hnone
      have h0 : (∑' i : ι, ENNReal.ofReal (c i) *
          (neutralizedBowenBall f m (x i) ε).indicator 1 y) = 0 := by
        simp [Set.indicator_of_notMem (hnone _)]
      exact absurd (hy.2.trans_eq h0) (not_lt_of_ge zero_le)
    obtain ⟨i, hyi⟩ := hex_i
    have hiS : i ∈ S := ⟨y, hyi, hy⟩
    have hyB : toBowenSpace f m y ∈ ⋃ k ∈ S, Metric.ball (xB k) r := by
      refine Set.mem_iUnion₂.mpr ⟨i, hiS, (mem_ball_bowenSpace_iff hr).mpr ?_⟩
      rwa [← neutralizedBowenBallAt_def, ← neutralizedBowenBall_def]
    obtain ⟨j, hjJ, hyjB⟩ := Set.mem_iUnion₂.mp (hJ_cov hyB)
    have hyj5 : y ∈ nonautonBowenBall f 0 m (x j) (5 * r) :=
      (mem_ball_bowenSpace_iff (by positivity)).mp hyjB
    refine Set.mem_iUnion₂.mpr ⟨j, hjJ, ?_⟩
    rw [neutralizedBowenBall_def, neutralizedBowenBallAt_def]
    exact nonautonBowenBall_mono_radius h5r_le hyj5
  have hpre_J : neutralizedBowenPremeasure f n (α + θ) (ε / 2) Z_ms ≤
      (J.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(α + θ) * (m : ℝ))) := by
    let F : Finset (X × ℕ) := J.image fun j ↦ (x j, m)
    have hF_n : ∀ p ∈ F, n ≤ p.2 := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      exact hnm
    have hF_cov : Z_ms ⊆ ⋃ p ∈ (F : Set (X × ℕ)), neutralizedBowenBall f p.2 p.1 (ε / 2) := by
      intro y hy
      obtain ⟨j, hjJ, hyj⟩ := Set.mem_iUnion₂.mp (hZ_cov hy)
      exact Set.mem_iUnion₂.mpr ⟨(x j, m), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hjJ), hyj⟩
    have hF_sum : (∑ p ∈ F, ENNReal.ofReal (Real.exp (-(α + θ) * (p.2 : ℝ)))) =
        (F.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(α + θ) * (m : ℝ))) := by
      have hcongr : (∑ p ∈ F, ENNReal.ofReal (Real.exp (-(α + θ) * (p.2 : ℝ)))) =
          ∑ _p ∈ F, ENNReal.ofReal (Real.exp (-(α + θ) * (m : ℝ))) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
        rfl
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    calc neutralizedBowenPremeasure f n (α + θ) (ε / 2) Z_ms
        ≤ ∑ p ∈ F, ENNReal.ofReal (Real.exp (-(α + θ) * (p.2 : ℝ))) :=
          neutralizedBowenPremeasure_le_finset_sum hF_n hF_cov
      _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(α + θ) * (m : ℝ))) := hF_sum
      _ ≤ (J.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(α + θ) * (m : ℝ))) :=
          mul_le_mul_left (Nat.cast_le.mpr Finset.card_image_le) _
  have hcard_J : (J.card : ℝ≥0∞) * ENNReal.ofReal s ≤ ∑' i : ι, ENNReal.ofReal (c i) := by
    have hj_bound : ∀ j ∈ J, ENNReal.ofReal s ≤
        ∑' i : ι, (ballOverlapIndexSetOn S xB r j).indicator
          (fun k ↦ ENNReal.ofReal (c k)) i := by
      intro j hjJ
      obtain ⟨yj, hyj_ball, hyj_Z⟩ := hJS hjJ
      refine hyj_Z.2.le.trans (tsum_le_tsum fun i ↦ ?_)
      by_cases hyi : yj ∈ neutralizedBowenBall f m (x i) ε
      · have hiS : i ∈ S := ⟨yj, hyi, hyj_Z⟩
        have hyj_B : toBowenSpace f m yj ∈ Metric.ball (xB j) r := by
          refine (mem_ball_bowenSpace_iff hr).mpr ?_
          rwa [← neutralizedBowenBallAt_def, ← neutralizedBowenBall_def]
        have hyi_B : toBowenSpace f m yj ∈ Metric.ball (xB i) r := by
          refine (mem_ball_bowenSpace_iff hr).mpr ?_
          rwa [← neutralizedBowenBallAt_def, ← neutralizedBowenBall_def]
        have himem : i ∈ ballOverlapIndexSetOn S xB r j :=
          mem_ballOverlapIndexSetOn_of_mem_ball hiS hyj_B hyi_B
        simp [Set.indicator_of_mem hyi, Set.indicator_of_mem himem]
      · simp [Set.indicator_of_notMem hyi]
    calc (J.card : ℝ≥0∞) * ENNReal.ofReal s
        = ∑ _j ∈ J, ENNReal.ofReal s := by simp
      _ ≤ ∑ j ∈ J, ∑' i : ι, (ballOverlapIndexSetOn S xB r j).indicator
            (fun k ↦ ENNReal.ofReal (c k)) i := Finset.sum_le_sum hj_bound
      _ = ∑' i : ι, ∑ j ∈ J, (ballOverlapIndexSetOn S xB r j).indicator
            (fun k ↦ ENNReal.ofReal (c k)) i :=
          (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
      _ ≤ ∑' i : ι, ENNReal.ofReal (c i) :=
          tsum_le_tsum fun i ↦
            finset_sum_indicator_le_of_pairwiseDisjoint hJ_disj _ i
  have hexp_real : Real.exp (-(α + θ) * (m : ℝ)) ≤
      s * ((1 / t) * Real.exp (-α * (m : ℝ))) := by
    have hm_exp : (m : ℝ) ^ 2 * Real.exp (-(α + θ) * (m : ℝ)) ≤ Real.exp (-α * (m : ℝ)) := by
      have hsplit : Real.exp (-(α + θ) * (m : ℝ)) =
          Real.exp (-α * (m : ℝ)) * Real.exp (-(m : ℝ) * θ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (m : ℝ) ^ 2 * Real.exp (-(α + θ) * (m : ℝ))
          = Real.exp (-α * (m : ℝ)) * ((m : ℝ) ^ 2 * Real.exp (-(m : ℝ) * θ)) := by
            rw [hsplit]; ring
        _ ≤ Real.exp (-α * (m : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hm_theta (Real.exp_nonneg _)
        _ = Real.exp (-α * (m : ℝ)) := mul_one _
    have hrhs : s * ((1 / t) * Real.exp (-α * (m : ℝ))) =
        Real.exp (-α * (m : ℝ)) / (m : ℝ) ^ 2 := by
      have ht_ne : t ≠ 0 := ht.ne'
      simp only [s]
      field_simp
    rw [hrhs, le_div_iff₀ (sq_pos_of_pos hm_cast_pos), mul_comm]
    exact hm_exp
  have hexp_enn : ENNReal.ofReal (Real.exp (-(α + θ) * (m : ℝ))) ≤
      ENNReal.ofReal s *
        (ENNReal.ofReal (1 / t) * ENNReal.ofReal (Real.exp (-α * (m : ℝ)))) := by
    refine (ENNReal.ofReal_le_ofReal hexp_real).trans_eq ?_
    rw [ENNReal.ofReal_mul hs.le, ENNReal.ofReal_mul (by positivity)]
  calc neutralizedBowenPremeasure f n (α + θ) (ε / 2) Z_ms
      ≤ (J.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(α + θ) * (m : ℝ))) := hpre_J
    _ ≤ (J.card : ℝ≥0∞) * (ENNReal.ofReal s *
          (ENNReal.ofReal (1 / t) * ENNReal.ofReal (Real.exp (-α * (m : ℝ))))) :=
        mul_le_mul_right hexp_enn _
    _ = ((J.card : ℝ≥0∞) * ENNReal.ofReal s) *
          (ENNReal.ofReal (1 / t) * ENNReal.ofReal (Real.exp (-α * (m : ℝ)))) := by
        rw [mul_assoc]
    _ ≤ (∑' i : ι, ENNReal.ofReal (c i)) *
          (ENNReal.ofReal (1 / t) * ENNReal.ofReal (Real.exp (-α * (m : ℝ)))) :=
        mul_le_mul_left hcard_J _
    _ = ENNReal.ofReal (1 / t) *
          ((∑' i : ι, ENNReal.ofReal (c i)) *
            ENNReal.ofReal (Real.exp (-α * (m : ℝ)))) := by ac_rfl
    _ = ENNReal.ofReal (1 / t) *
          ∑' i : ι, ENNReal.ofReal (c i) * ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := by
        rw [ENNReal.tsum_mul_right]

private lemma le_of_forall_pos_lt_one_le_inv_mul {a b : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → t < 1 → a ≤ ENNReal.ofReal (1 / t) * b) : a ≤ b := by
  rcases eq_top_or_lt_top b with rfl | hb_lt
  · exact le_top
  rcases eq_or_ne b 0 with rfl | hb_pos
  · simpa using h (1 / 2) (by norm_num) (by norm_num)
  refine ENNReal.le_of_forall_pos_le_add fun ε' hε' _ ↦ ?_
  set w : ℝ := b.toReal
  have hw_pos : 0 < w := ENNReal.toReal_pos hb_pos hb_lt.ne
  have hw_eq : ENNReal.ofReal w = b := ENNReal.ofReal_toReal hb_lt.ne
  set δ : ℝ := (ε' : ℝ) / w
  have hδ_pos : 0 < δ := div_pos (NNReal.coe_pos.mpr hε') hw_pos
  set t : ℝ := 1 / (1 + δ)
  have ht_pos : 0 < t := div_pos one_pos (by linarith)
  have ht_lt : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1t : 1 / t = 1 + δ := one_div_one_div (1 + δ)
  calc a ≤ ENNReal.ofReal (1 / t) * b := h t ht_pos ht_lt
    _ = ENNReal.ofReal (1 + δ) * ENNReal.ofReal w := by rw [h1t, hw_eq]
    _ = ENNReal.ofReal ((1 + δ) * w) := (ENNReal.ofReal_mul (by linarith)).symm
    _ = ENNReal.ofReal (w + (ε' : ℝ)) := by
      congr 1
      have hw_ne : w ≠ 0 := hw_pos.ne'
      simp only [δ]
      field_simp
    _ = ENNReal.ofReal w + ENNReal.ofReal (ε' : ℝ) :=
      ENNReal.ofReal_add hw_pos.le ε'.coe_nonneg
    _ = b + (ε' : ℝ≥0∞) := by rw [hw_eq, ENNReal.ofReal_coe_nnreal]

end PrivateHelpers

/-! ### Unconditional Upper Bounds: Weighted Premeasure, Measure, and Entropies ≤ Unweighted -/

section UnconditionalUpperBounds

variable {X : Type*} [PseudoMetricSpace X]

/-- Every unweighted countable cover of `Z` assigns unit weights `c = 1`, giving
`neutralizedWeightedPremeasure f n α ε Z ≤ neutralizedBowenPremeasure f n α ε Z` at every minimal
horizon `n`, exponent `α`, scale `ε`, and subset `Z`. -/
theorem neutralizedWeightedPremeasure_le_neutralizedBowenPremeasure (f : ℕ → X → X) (n : ℕ)
    (α ε : ℝ) (Z : Set X) :
    neutralizedWeightedPremeasure f n α ε Z ≤ neutralizedBowenPremeasure f n α ε Z := by
  rw [neutralizedBowenPremeasure_def]
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hn ↦ le_iInf fun hcov ↦ ?_
  have : Countable I := hI.to_subtype
  refine (neutralizedWeightedPremeasure_le_tsum (fun p : I ↦ p.1.1) (fun p : I ↦ p.1.2)
    (fun _ : I ↦ (1 : ℝ)) (fun _ ↦ one_pos) (fun p ↦ hn p.1 p.2) (fun y hy ↦ ?_)).trans_eq ?_
  · obtain ⟨p, hpI, hyp⟩ := Set.mem_iUnion₂.mp (hcov hy)
    refine le_trans ?_
      (le_tsum
        (fun q : I ↦ ENNReal.ofReal 1 * (neutralizedBowenBall f q.1.2 q.1.1 ε).indicator 1 y)
        ⟨p, hpI⟩)
    simp [Set.indicator_of_mem hyp]
  · simp

/-- Unconditional upper bound `neutralizedWeightedMeasure f α ε Z ≤ neutralizedBowenMeasure f α ε Z`
on any pseudometric space. -/
theorem neutralizedWeightedMeasure_le_neutralizedBowenMeasure (f : ℕ → X → X) (α ε : ℝ)
    (Z : Set X) :
    neutralizedWeightedMeasure f α ε Z ≤ neutralizedBowenMeasure f α ε Z := by
  rw [neutralizedWeightedMeasure_def, neutralizedBowenMeasure_def]
  exact iSup_mono fun n ↦ neutralizedWeightedPremeasure_le_neutralizedBowenPremeasure f n α ε Z

/-- Unconditional upper bound
`neutralizedWeightedScaleEntropy f ε Z ≤ neutralizedBowenScaleEntropy f ε Z` on any pseudometric
space. -/
theorem neutralizedWeightedScaleEntropy_le_neutralizedBowenScaleEntropy (f : ℕ → X → X) (ε : ℝ)
    (Z : Set X) :
    neutralizedWeightedScaleEntropy f ε Z ≤ neutralizedBowenScaleEntropy f ε Z := by
  rw [neutralizedWeightedScaleEntropy_def, neutralizedBowenScaleEntropy_def]
  refine iInf_mono fun α ↦ iInf_mono' fun hM ↦ ⟨?_, le_rfl⟩
  exact nonpos_iff_eq_zero.mp
    ((neutralizedWeightedMeasure_le_neutralizedBowenMeasure f (α : ℝ) ε Z).trans_eq hM)

/-- Unconditional upper bound `neutralizedWeightedEntropy f Z ≤ neutralizedBowenEntropy f Z` on any
pseudometric space. -/
theorem neutralizedWeightedEntropy_le_neutralizedBowenEntropy (f : ℕ → X → X) (Z : Set X) :
    neutralizedWeightedEntropy f Z ≤ neutralizedBowenEntropy f Z := by
  rw [neutralizedWeightedEntropy_def, neutralizedBowenEntropy_def]
  exact iInf_mono fun ε ↦ neutralizedWeightedScaleEntropy_le_neutralizedBowenScaleEntropy f ε.1 Z

end UnconditionalUpperBounds

/-! ### Quantitative Premeasure Sandwich and Topological-Entropy Coincidence -/

section CompactEquivalence

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- **Quantitative premeasure sandwich for neutralized Bowen and weighted Bowen premeasures**: on a
compact pseudometric space `X` under continuous maps `f k`, for every subset `Z ⊆ X`, scale
`ε > 0`, exponent `α : ℝ`, and gap `θ > 0`, there exists a threshold `N : ℕ` such that for all
`n ≥ N`,
`neutralizedBowenPremeasure f n (α + θ) (ε / 2) Z ≤ neutralizedWeightedPremeasure f n α ε Z` and
`neutralizedWeightedPremeasure f n α ε Z ≤ neutralizedBowenPremeasure f n α ε Z`. -/
theorem exists_nat_neutralizedBowenPremeasure_le_neutralizedWeightedPremeasure {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) (Z : Set X) {ε : ℝ} (hε : 0 < ε) (α : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ n ≥ N,
      neutralizedBowenPremeasure f n (α + θ) (ε / 2) Z ≤
        neutralizedWeightedPremeasure f n α ε Z ∧
      neutralizedWeightedPremeasure f n α ε Z ≤
        neutralizedBowenPremeasure f n α ε Z := by
  obtain ⟨N, hN2, hN⟩ := exists_threshold_nat hε hθ
  refine ⟨N, fun n hnN ↦
    ⟨?_, neutralizedWeightedPremeasure_le_neutralizedBowenPremeasure f n α ε Z⟩⟩
  have hn2 : 2 ≤ n := hN2.trans hnN
  rw [neutralizedWeightedPremeasure_def, neutralizedWeightedPremeasureFun_def]
  refine le_iInf fun I ↦ le_iInf fun _ ↦ le_iInf fun hcond ↦ le_iInf fun hcov ↦ ?_
  let M_ge := {m : ℕ // n ≤ m}
  let g' : I → M_ge := fun q ↦ ⟨q.1.2.2.1, (hcond q.1 q.2).2⟩
  let Im : M_ge → Type _ := fun m ↦ {q : I // g' q = m}
  have hsigma_cov : ∀ y : X,
      (∑' q : I, ENNReal.ofReal q.1.2.2.2 *
        (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator 1 y) =
      ∑' m : M_ge, ∑' i : Im m, ENNReal.ofReal i.1.1.2.2.2 *
        (neutralizedBowenBall f m.1 i.1.1.2.1 ε).indicator 1 y := fun y ↦ by
    rw [← (Equiv.sigmaFiberEquiv g').tsum_eq, tsum_sigma']
    refine tsum_congr fun m ↦ tsum_congr fun i ↦ ?_
    simp only [Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk]
    have hm_eq : i.1.1.2.2.1 = m.1 := congrArg Subtype.val i.2
    rw [hm_eq]
  have hsigma_wt :
      (∑' q : I, ENNReal.ofReal q.1.2.2.2 * ENNReal.ofReal (Real.exp (-α * (q.1.2.2.1 : ℝ)))) =
      ∑' m : M_ge, ∑' i : Im m, ENNReal.ofReal i.1.1.2.2.2 *
        ENNReal.ofReal (Real.exp (-α * (m.1 : ℝ))) := by
    rw [← (Equiv.sigmaFiberEquiv g').tsum_eq, tsum_sigma']
    refine tsum_congr fun m ↦ tsum_congr fun i ↦ ?_
    simp only [Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk]
    have hm_eq : i.1.1.2.2.1 = m.1 := congrArg Subtype.val i.2
    rw [hm_eq]
  refine le_of_forall_pos_lt_one_le_inv_mul fun t ht0 ht1 ↦ ?_
  let Z_m : M_ge → Set X := fun m ↦
    {y ∈ Z | ENNReal.ofReal (t / (m.1 : ℝ) ^ 2) <
      ∑' i : Im m, ENNReal.ofReal i.1.1.2.2.2 *
        (neutralizedBowenBall f m.1 i.1.1.2.1 ε).indicator 1 y}
  have hZ_sub : Z ⊆ ⋃ m : M_ge, Z_m m := by
    intro y hy
    by_contra hy_not
    have hall : ∀ m : M_ge,
        (∑' i : Im m, ENNReal.ofReal i.1.1.2.2.2 *
          (neutralizedBowenBall f m.1 i.1.1.2.1 ε).indicator 1 y) ≤
        ENNReal.ofReal (t / (m.1 : ℝ) ^ 2) := fun m ↦ by
      by_contra! hlt
      exact hy_not (Set.mem_iUnion.mpr ⟨m, hy, hlt⟩)
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (Z.indicator 1 y) := by simp [Set.indicator_of_mem hy]
        _ ≤ ∑' q : I, ENNReal.ofReal q.1.2.2.2 *
              (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator 1 y := hcov y
        _ = ∑' m : M_ge, ∑' i : Im m, ENNReal.ofReal i.1.1.2.2.2 *
              (neutralizedBowenBall f m.1 i.1.1.2.1 ε).indicator 1 y := hsigma_cov y
        _ ≤ ∑' m : M_ge, ENNReal.ofReal (t / (m.1 : ℝ) ^ 2) := tsum_le_tsum hall
        _ ≤ ENNReal.ofReal t := tsum_subtype_div_sq_le hn2 ht0.le
    have ht_lt_one : ENNReal.ofReal t < 1 := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht1
    exact ht_lt_one.not_ge h1_le
  let eqv : ℕ ≃ M_ge :=
    { toFun := fun k ↦ ⟨n + k, Nat.le_add_right n k⟩
      invFun := fun m ↦ m.1 - n
      left_inv := fun k ↦ Nat.add_sub_cancel_left n k
      right_inv := fun m ↦ Subtype.ext (Nat.add_sub_of_le m.2) }
  have hiUnion_le : neutralizedBowenPremeasure f n (α + θ) (ε / 2) (⋃ m : M_ge, Z_m m) ≤
      ∑' m : M_ge, neutralizedBowenPremeasure f n (α + θ) (ε / 2) (Z_m m) := by
    rw [← eqv.surjective.iUnion_comp Z_m, ← eqv.tsum_eq]
    exact neutralizedBowenPremeasure_iUnion_nat_le f n (α + θ) (ε / 2) (fun k ↦ Z_m (eqv k))
  have hm_slice : ∀ m : M_ge,
      neutralizedBowenPremeasure f n (α + θ) (ε / 2) (Z_m m) ≤
        ENNReal.ofReal (1 / t) * ∑' i : Im m, ENNReal.ofReal i.1.1.2.2.2 *
          ENNReal.ofReal (Real.exp (-α * (m.1 : ℝ))) := fun m ↦ by
    obtain ⟨hm5, hmθ⟩ := hN m.1 (hnN.trans m.2)
    have hm1 : 1 ≤ m.1 := by omega
    exact neutralizedBowenPremeasure_superlevel_le hf Z m.2 ht0 hm1 hm5 hmθ
      (fun i : Im m ↦ i.1.1.2.1) (fun i : Im m ↦ i.1.1.2.2.2)
  calc neutralizedBowenPremeasure f n (α + θ) (ε / 2) Z
      ≤ neutralizedBowenPremeasure f n (α + θ) (ε / 2) (⋃ m : M_ge, Z_m m) :=
        neutralizedBowenPremeasure_mono_subset hZ_sub n (α + θ) (ε / 2)
    _ ≤ ∑' m : M_ge, neutralizedBowenPremeasure f n (α + θ) (ε / 2) (Z_m m) := hiUnion_le
    _ ≤ ∑' m : M_ge, ENNReal.ofReal (1 / t) * ∑' i : Im m, ENNReal.ofReal i.1.1.2.2.2 *
          ENNReal.ofReal (Real.exp (-α * (m.1 : ℝ))) := tsum_le_tsum hm_slice
    _ = ENNReal.ofReal (1 / t) * ∑' m : M_ge, ∑' i : Im m, ENNReal.ofReal i.1.1.2.2.2 *
          ENNReal.ofReal (Real.exp (-α * (m.1 : ℝ))) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (1 / t) * ∑' q : I, ENNReal.ofReal q.1.2.2.2 *
          ENNReal.ofReal (Real.exp (-α * (q.1.2.2.1 : ℝ))) := by rw [hsigma_wt]

/-- `Filter.Eventually` form of the quantitative premeasure sandwich as `n → ∞` (`atTop`). -/
theorem eventually_neutralizedBowenPremeasure_le_neutralizedWeightedPremeasure {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) (Z : Set X) {ε : ℝ} (hε : 0 < ε) (α : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n in atTop,
      neutralizedBowenPremeasure f n (α + θ) (ε / 2) Z ≤
        neutralizedWeightedPremeasure f n α ε Z ∧
      neutralizedWeightedPremeasure f n α ε Z ≤
        neutralizedBowenPremeasure f n α ε Z :=
  Filter.eventually_atTop.mpr
    (exists_nat_neutralizedBowenPremeasure_le_neutralizedWeightedPremeasure hf Z hε α hθ)

/-- Carathéodory measure lower bound
`neutralizedBowenMeasure f (α + θ) (ε / 2) Z ≤ neutralizedWeightedMeasure f α ε Z` for `ε > 0` and
`θ > 0` on a compact pseudometric space under continuous maps. -/
theorem neutralizedBowenMeasure_add_le_neutralizedWeightedMeasure {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) (Z : Set X) {ε : ℝ} (hε : 0 < ε) (α : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    neutralizedBowenMeasure f (α + θ) (ε / 2) Z ≤ neutralizedWeightedMeasure f α ε Z := by
  obtain ⟨N, hN⟩ :=
    exists_nat_neutralizedBowenPremeasure_le_neutralizedWeightedPremeasure hf Z hε α hθ
  rw [neutralizedBowenMeasure_def, neutralizedWeightedMeasure_def]
  refine iSup_le fun k ↦ ?_
  calc neutralizedBowenPremeasure f k (α + θ) (ε / 2) Z
      ≤ neutralizedBowenPremeasure f (max k N) (α + θ) (ε / 2) Z :=
        neutralizedBowenPremeasure_monotone_horizon f (α + θ) (ε / 2) Z (le_max_left k N)
    _ ≤ neutralizedWeightedPremeasure f (max k N) α ε Z := (hN (max k N) (le_max_right k N)).1
    _ ≤ ⨆ n : ℕ, neutralizedWeightedPremeasure f n α ε Z :=
        le_iSup (fun n ↦ neutralizedWeightedPremeasure f n α ε Z) (max k N)

/-- Scale-entropy lower bound
`neutralizedBowenScaleEntropy f (ε / 2) Z ≤ neutralizedWeightedScaleEntropy f ε Z` for `ε > 0` on
a compact pseudometric space under continuous maps. -/
theorem neutralizedBowenScaleEntropy_half_le_neutralizedWeightedScaleEntropy {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) (Z : Set X) {ε : ℝ} (hε : 0 < ε) :
    neutralizedBowenScaleEntropy f (ε / 2) Z ≤ neutralizedWeightedScaleEntropy f ε Z := by
  rw [neutralizedWeightedScaleEntropy_def]
  refine le_iInf₂ fun (α : ℝ≥0) hW0 ↦ ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hM0 : neutralizedBowenMeasure f ((α + δ : ℝ≥0) : ℝ) (ε / 2) Z = 0 := by
    rw [NNReal.coe_add]
    exact nonpos_iff_eq_zero.mp <|
      (neutralizedBowenMeasure_add_le_neutralizedWeightedMeasure hf Z hε (α : ℝ)
        (NNReal.coe_pos.mpr hδ)).trans_eq hW0
  rw [neutralizedBowenScaleEntropy_def, ← ENNReal.coe_add]
  exact iInf₂_le (α + δ) hM0

/-- **Equivalence of neutralized Bowen and neutralized weighted Bowen topological entropies**: on a
compact pseudometric space `X` under continuous maps `f k`, for every subset `Z ⊆ X`,
`neutralizedBowenEntropy f Z = neutralizedWeightedEntropy f Z`. -/
theorem neutralizedBowenEntropy_eq_neutralizedWeightedEntropy {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) (Z : Set X) :
    neutralizedBowenEntropy f Z = neutralizedWeightedEntropy f Z := by
  apply le_antisymm
  · rw [neutralizedWeightedEntropy_def]
    exact le_iInf fun ε ↦ (neutralizedBowenEntropy_le_scaleEntropy f Z (half_pos ε.2)).trans
      (neutralizedBowenScaleEntropy_half_le_neutralizedWeightedScaleEntropy hf Z ε.2)
  · exact neutralizedWeightedEntropy_le_neutralizedBowenEntropy f Z

end CompactEquivalence

end Papers.arxiv_2303_10132
