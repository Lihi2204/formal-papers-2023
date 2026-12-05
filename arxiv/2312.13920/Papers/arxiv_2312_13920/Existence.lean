module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Module.Bases
public import Papers.arxiv_2312_13920.Defs
public import TauCeti.Analysis.Normed.Module.Bases.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Reflexive

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Module.Bases.Unconditional

/-!
# Existence of Non-Trivial Invariant Probability Measures for Weighted Shifts

This module formalizes Section 2 of Grivaux, Matheron, and Menet,
*Orthogonality of invariant measures for weighted shifts* (`arXiv:2312.13920v1`), characterizing
when a weighted backward shift $B_{\pmb w}$ on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$,
`RCLike 𝕜`) — and more generally on any Banach space with a boundedly complete unconditional
Schauder basis — admits a non-trivial invariant Borel probability measure ($m \ne \delta_0$).

## Main declarations

- `summable_of_upperNaturalDensity_pos_of_indicator_sum_le`,
  `summable_of_upperNaturalDensity_pos_of_filter_sum_le`: Bayart–Ruzsa /
  Charpentier–Grosse-Erdmann–Menet correlation-syndeticity summability criterion under standard
  Lean axioms.
- `summable_inv_norm_weightProd_rpow_of_upperNaturalDensity_pos`,
  `summable_inv_norm_weightProd_rpow_of_iInf_pos`: summability of
  $\sum_n \|w_0 \cdots w_{n-1}\|^{-p}$ from a positive-upper-density orbit subset with bounded norms
  and first coordinates bounded away from $0$.
- `fixedPointOfSummable`, `weightedShiftCLM_fixedPointOfSummable`,
  `isNonTrivialInvariantProbMeasure_dirac_fixedPointOfSummable`: explicit nonzero fixed point
  $x_n = (w_0 \cdots w_{n-1})^{-1}$ in $\ell_p(\mathbb{N}, \mathbb{K})$ and its Dirac invariant
  measure $\delta_x$.
- `exists_hasPositiveDensity_returnSet_of_measure_pos`: Birkhoff pointwise ergodic extraction of a
  positive-density visit-time set to any measurable set of positive measure.
- `summable_inv_norm_weightProd_rpow_of_isNonTrivialInvariantProbMeasure`,
  `exists_nonTrivialInvariantProbMeasure_weightedShiftCLM_iff`,
  `exists_invariantProbMeasure_zero_eq_zero_weightedShiftCLM_iff`: full characterization of the
  existence of non-trivial (or $\{0\}$-avoiding) $B_{\pmb w}$-invariant probability measures on
  $\ell_p(\mathbb{N}, \mathbb{K})$.
- `isWeightSeq_one`, `not_summable_inv_norm_weightProd_one_rpow`,
  `not_exists_nonTrivialInvariantProbMeasure_unweightedShift`,
  `eq_dirac_zero_of_isInvariantProbMeasure_unweightedShift`: non-existence of non-trivial invariant
  probability measures for the unweighted backward shift on $\ell_p(\mathbb{N}, \mathbb{K})$.
- `summable_inv_weightProd_smul_basis_of_upperNaturalDensity_pos`,
  `exists_nonTrivialInvariantProbMeasure_of_isBoundedlyComplete_iff`,
  `exists_nonTrivialInvariantProbMeasure_of_isBoundedlyComplete_iff_tendsto`: generalization to
  weighted backward shifts on Banach spaces with a boundedly complete unconditional Schauder basis.

## Source correspondence

Corresponds to `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`), `Sec2`:
- `[ChGEMe, Lemma 2.5]` (cited in proof of `summability`):
  `summable_of_upperNaturalDensity_pos_of_indicator_sum_le`,
  `summable_of_upperNaturalDensity_pos_of_filter_sum_le`.
- Lemma `summability`: `summable_inv_norm_weightProd_rpow_of_upperNaturalDensity_pos`,
  `summable_inv_norm_weightProd_rpow_of_iInf_pos`.
- Proposition `existe`: `fixedPointOfSummable`,
  `isNonTrivialInvariantProbMeasure_dirac_fixedPointOfSummable`,
  `exists_hasPositiveDensity_returnSet_of_measure_pos`,
  `summable_inv_norm_weightProd_rpow_of_isNonTrivialInvariantProbMeasure`,
  `exists_nonTrivialInvariantProbMeasure_weightedShiftCLM_iff`,
  `exists_invariantProbMeasure_zero_eq_zero_weightedShiftCLM_iff`,
  `not_exists_nonTrivialInvariantProbMeasure_unweightedShift`,
  `eq_dirac_zero_of_isInvariantProbMeasure_unweightedShift`.
- Section 2 Remark (lines 347–348):
  `summable_inv_weightProd_smul_basis_of_upperNaturalDensity_pos`,
  `exists_nonTrivialInvariantProbMeasure_of_isBoundedlyComplete_iff`,
  `exists_nonTrivialInvariantProbMeasure_of_isBoundedlyComplete_iff_tendsto`.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2312_13920

/-! ### 1. Bayart–Ruzsa Correlation-Syndeticity Summability Lemma -/

section BayartRuzsa

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma sum_range_indicator_one_eq_prefixCard (N : Set ℕ) (L : ℕ) :
    (∑ n ∈ Finset.range L, N.indicator (fun _ ↦ (1 : ℝ)) n) = (Dynamics.prefixCard N L : ℝ) := by
  classical
  rw [Dynamics.prefixCard_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n ∈ N <;> simp [hn]

private lemma abs_sum_range_add_sub_le {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1)
    (L s : ℕ) :
    |(∑ n ∈ Finset.range L, f (n + s)) - (∑ n ∈ Finset.range L, f n)| ≤ (s : ℝ) := by
  have h1 := Finset.sum_range_add f L s
  have h2 : ∑ k ∈ Finset.range (L + s), f k =
      (∑ r ∈ Finset.range s, f r) + ∑ n ∈ Finset.range L, f (n + s) := by
    rw [Nat.add_comm L s, Finset.sum_range_add]
    exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ by rw [Nat.add_comm])
  have hb1 : 0 ≤ ∑ r ∈ Finset.range s, f (L + r) := Finset.sum_nonneg fun r _ ↦ hf0 (L + r)
  have hb2 : ∑ r ∈ Finset.range s, f (L + r) ≤ (s : ℝ) :=
    (Finset.sum_le_sum fun r _ ↦ hf1 (L + r)).trans_eq (by simp)
  have hb3 : 0 ≤ ∑ r ∈ Finset.range s, f r := Finset.sum_nonneg fun r _ ↦ hf0 r
  have hb4 : ∑ r ∈ Finset.range s, f r ≤ (s : ℝ) :=
    (Finset.sum_le_sum fun r _ ↦ hf1 r).trans_eq (by simp)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_sum_range_shift_div {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1)
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {α : ℝ}
    (hfL : Tendsto (fun j ↦ (∑ n ∈ Finset.range (L j), f n) / (L j : ℝ)) atTop (𝓝 α)) (s : ℕ) :
    Tendsto (fun j ↦ (∑ n ∈ Finset.range (L j), f (n + s)) / (L j : ℝ)) atTop (𝓝 α) := by
  let diff : ℕ → ℝ := fun j ↦
    ((∑ n ∈ Finset.range (L j), f (n + s)) - (∑ n ∈ Finset.range (L j), f n)) / (L j : ℝ)
  have hdiff : Tendsto diff atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    refine (((tendsto_const_div_atTop_nhds_zero_nat (s : ℝ)).comp hL).eventually
      (gt_mem_nhds hε)).mono fun j hj ↦ ?_
    dsimp only [diff, Function.comp_def] at hj ⊢
    have hdenom : |(L j : ℝ)| = (L j : ℝ) := abs_of_nonneg (Nat.cast_nonneg (L j))
    rw [Real.dist_eq, sub_zero, abs_div, hdenom]
    exact (div_le_div_of_nonneg_right (abs_sum_range_add_sub_le hf0 hf1 (L j) s)
      (Nat.cast_nonneg (L j))).trans_lt hj
  simpa only [add_zero] using (hfL.add hdiff).congr fun j ↦ by
    dsimp only [diff]; rw [← add_div, add_sub_cancel]

private def IsDiffAvoid (K : Set ℕ) (S : Finset ℕ) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ < s₂ → s₂ - s₁ ∉ K

private lemma exists_maximal_isDiffAvoid {K : Set ℕ} {B : ℕ}
    (hcard : ∀ S : Finset ℕ, IsDiffAvoid K S → S.card ≤ B) :
    ∃ T : Finset ℕ, IsDiffAvoid K T ∧ ∀ x : ℕ, x ∉ T → ¬ IsDiffAvoid K (insert x T) := by
  suffices hrec : ∀ r : ℕ, ∀ S : Finset ℕ, IsDiffAvoid K S → B + 1 - S.card ≤ r →
      ∃ T : Finset ℕ, IsDiffAvoid K T ∧ ∀ x : ℕ, x ∉ T → ¬ IsDiffAvoid K (insert x T) from
    hrec (B + 1) ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) (by simp)
  intro r; induction r with
  | zero => intro S hS hr; have := hcard S hS; omega
  | succ r ih =>
    intro S hS hr
    by_cases hex : ∃ x : ℕ, x ∉ S ∧ IsDiffAvoid K (insert x S)
    · obtain ⟨x, hxS, hins⟩ := hex
      have := Finset.card_insert_of_notMem hxS; have := hcard (insert x S) hins
      exact ih (insert x S) hins (by omega)
    · exact ⟨S, hS, fun x hxS hins ↦ hex ⟨x, hxS, hins⟩⟩

private lemma exists_shift_mem_of_maximal_isDiffAvoid {K : Set ℕ} {T : Finset ℕ}
    (hT : IsDiffAvoid K T) (hmax : ∀ x : ℕ, x ∉ T → ¬ IsDiffAvoid K (insert x T)) :
    ∃ R : ℕ, ∀ k : ℕ, ∃ d ∈ Finset.range (R + 1), k + d ∈ K := by
  let R : ℕ := T.sup id + 1
  refine ⟨R, fun k ↦ ?_⟩
  have hlt_R : ∀ s ∈ T, s < R := fun s hs ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hs)
  have hlt_kR : ∀ s ∈ T, s < k + R := fun s hs ↦ (hlt_R s hs).trans_le (Nat.le_add_left R k)
  have hnot : ¬ IsDiffAvoid K (insert (k + R) T) :=
    hmax (k + R) fun hmem ↦ (hlt_kR (k + R) hmem).false
  unfold IsDiffAvoid at hnot; push Not at hnot
  obtain ⟨s₁, hs₁, s₂, hs₂, hs₁₂, hmemK⟩ := hnot
  rcases Finset.mem_insert.mp hs₁ with rfl | hs₁T
  · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂T
    · exact absurd hs₁₂ (lt_irrefl _)
    · exact absurd hs₁₂ (not_lt_of_gt (hlt_kR s₂ hs₂T))
  · rcases Finset.mem_insert.mp hs₂ with rfl | hs₂T
    · have := hlt_R s₁ hs₁T
      refine ⟨R - s₁, Finset.mem_range.mpr (by omega), ?_⟩
      rwa [show k + (R - s₁) = k + R - s₁ by omega]
    · exact absurd hmemK (hT s₁ hs₁T s₂ hs₂T hs₁₂)

private lemma growth_pow_bound {a : ℕ → ℝ} {Q : ℝ} (hQ1 : 1 ≤ Q)
    (hQ : ∀ k, a k ≤ Q * a (k + 1)) (k d : ℕ) :
    a k ≤ Q ^ d * a (k + d) := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    calc a k ≤ Q * a (k + 1) := hQ k
      _ ≤ Q * (Q ^ d * a (k + 1 + d)) :=
        mul_le_mul_of_nonneg_left (ih (k + 1)) (zero_le_one.trans hQ1)
      _ = Q ^ (d + 1) * a (k + (d + 1)) := by
        rw [← mul_assoc, ← pow_succ', Nat.add_assoc, Nat.add_comm 1 d]

private lemma card_isDiffAvoid_le_of_corr_tendsto {ind : ℕ → ℝ} (hind0 : ∀ n, 0 ≤ ind n)
    (hind1 : ∀ n, ind n ≤ 1) {L : ℕ → ℕ} (hL_pos : ∀ j, 0 < L j) (hL_top : Tendsto L atTop atTop)
    {δ : ℝ} (hδ : 0 < δ)
    (hL_dens : Tendsto (fun j ↦ (∑ n ∈ Finset.range (L j), ind n) / (L j : ℝ)) atTop (𝓝 δ))
    {c : ℕ → ℝ} (hc0 : c 0 = δ)
    (hc_coord : ∀ k, Tendsto
      (fun j ↦ (∑ n ∈ Finset.range (L j), ind n * ind (n + k)) / (L j : ℝ)) atTop (𝓝 (c k)))
    {S : Finset ℕ} (hS : IsDiffAvoid {k : ℕ | δ ^ 2 / 2 ≤ c k} S) :
    S.card ≤ ⌊2 / δ⌋₊ := by
  have hprod1 : ∀ m n, ind m * ind n ≤ 1 := fun m n ↦
    (mul_le_of_le_one_right (hind0 m) (hind1 n)).trans (hind1 m)
  let G : ℕ → ℝ := fun n ↦ ∑ s ∈ S, ind (n + s)
  have hG_lim1 : Tendsto (fun j ↦ (∑ n ∈ Finset.range (L j), G n) / (L j : ℝ))
      atTop (𝓝 ((S.card : ℝ) * δ)) := by
    have hswap : (fun j ↦ (∑ n ∈ Finset.range (L j), G n) / (L j : ℝ)) =
        fun j ↦ ∑ s ∈ S, (∑ n ∈ Finset.range (L j), ind (n + s)) / (L j : ℝ) := by
      ext j; dsimp only [G]; rw [Finset.sum_comm, Finset.sum_div]
    rw [hswap]
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      tendsto_sum_finset S fun s _ ↦ tendsto_sum_range_shift_div hind0 hind1 hL_top hL_dens s
  have hpair_lim : ∀ s₁ s₂ : ℕ,
      Tendsto (fun j ↦ (∑ n ∈ Finset.range (L j), ind (n + s₁) * ind (n + s₂)) / (L j : ℝ))
        atTop (𝓝 (c (max s₁ s₂ - min s₁ s₂))) := fun s₁ s₂ ↦ by
    let d := max s₁ s₂ - min s₁ s₂
    have hshift := tendsto_sum_range_shift_div (fun n ↦ mul_nonneg (hind0 n) (hind0 (n + d)))
      (fun n ↦ hprod1 n (n + d)) hL_top (hc_coord d) (min s₁ s₂)
    refine hshift.congr fun j ↦ congrArg (· / (L j : ℝ)) (Finset.sum_congr rfl fun n _ ↦ ?_)
    dsimp only [d]
    rcases le_total s₁ s₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, Nat.add_assoc, Nat.add_sub_of_le hle]
    · rw [min_eq_right hle, max_eq_left hle, Nat.add_assoc, Nat.add_sub_of_le hle, mul_comm]
  have hG_lim2 : Tendsto (fun j ↦ (∑ n ∈ Finset.range (L j), G n ^ 2) / (L j : ℝ))
      atTop (𝓝 (∑ s₁ ∈ S, ∑ s₂ ∈ S, c (max s₁ s₂ - min s₁ s₂))) := by
    have hexp : (fun j ↦ (∑ n ∈ Finset.range (L j), G n ^ 2) / (L j : ℝ)) =
        fun j ↦ ∑ s₁ ∈ S, ∑ s₂ ∈ S,
          (∑ n ∈ Finset.range (L j), ind (n + s₁) * ind (n + s₂)) / (L j : ℝ) := by
      ext j; dsimp only [G]; simp_rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm, Finset.sum_div]
    rw [hexp]
    exact tendsto_sum_finset S fun s₁ _ ↦ tendsto_sum_finset S fun s₂ _ ↦ hpair_lim s₁ s₂
  have hcs_lim : ((S.card : ℝ) * δ) ^ 2 ≤ ∑ s₁ ∈ S, ∑ s₂ ∈ S, c (max s₁ s₂ - min s₁ s₂) := by
    refine le_of_tendsto_of_tendsto (hG_lim1.pow 2) hG_lim2 (Eventually.of_forall fun j ↦ ?_)
    have hLj_pos : (0 : ℝ) < L j := Nat.cast_pos.mpr (hL_pos j)
    have hcs : (∑ n ∈ Finset.range (L j), G n) ^ 2 ≤
        (L j : ℝ) * ∑ n ∈ Finset.range (L j), G n ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range (L j)) (f := G)
    dsimp only
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hLj_pos) hLj_pos]; nlinarith
  have hrow_le : ∀ s₁ ∈ S, ∑ s₂ ∈ S, c (max s₁ s₂ - min s₁ s₂) ≤
      δ + ((S.card : ℝ) - 1) * (δ ^ 2 / 2) := fun s₁ hs₁ ↦ by
    rw [← Finset.add_sum_erase S _ hs₁]
    simp only [max_self, min_self, tsub_self, hc0]
    have herase_card : ((S.erase s₁).card : ℝ) = (S.card : ℝ) - 1 := by
      have h1r : ((S.erase s₁).card : ℝ) + 1 = (S.card : ℝ) := by
        exact_mod_cast Finset.card_erase_add_one hs₁
      linarith
    have hoff : ∑ s₂ ∈ S.erase s₁, c (max s₁ s₂ - min s₁ s₂) ≤
        ((S.erase s₁).card : ℝ) * (δ ^ 2 / 2) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ δ ^ 2 / 2) fun s₂ hs₂ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      obtain ⟨hne, hs₂S⟩ := Finset.mem_erase.mp hs₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_left hlt.le, min_eq_right hlt.le]; exact (not_le.mp (hS s₂ hs₂S s₁ hs₁ hlt)).le
      · rw [max_eq_right hgt.le, min_eq_left hgt.le]; exact (not_le.mp (hS s₁ hs₁ s₂ hs₂S hgt)).le
    rw [herase_card] at hoff; linarith
  have hquad : ((S.card : ℝ) * δ) ^ 2 ≤ (S.card : ℝ) * (δ + ((S.card : ℝ) - 1) * (δ ^ 2 / 2)) :=
    hcs_lim.trans ((Finset.sum_le_sum fun s₁ hs₁ ↦ hrow_le s₁ hs₁).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  refine Nat.le_floor ((le_div_iff₀ hδ).mpr ?_)
  have hx_nn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg S.card
  nlinarith [sq_pos_of_pos hδ]

private lemma exists_corr_syndetic_of_upperNaturalDensity_pos {N : Set ℕ}
    (hN : 0 < Dynamics.upperNaturalDensity N) :
    ∃ (c : ℕ → ℝ) (R : ℕ), (∀ k, 0 ≤ c k) ∧
      (∀ k, ∃ d ∈ Finset.range (R + 1), Dynamics.upperNaturalDensity N ^ 2 / 2 ≤ c (k + d)) ∧
      ∀ {a : ℕ → ℝ}, (∀ k, 0 ≤ a k) → ∀ {C : ℝ},
        (∀ n ∈ N, ∀ M : ℕ, ∑ k ∈ Finset.range (M + 1), N.indicator (fun _ ↦ a k) (n + k) ≤ C) →
        ∀ M : ℕ, ∑ k ∈ Finset.range M, c k * a k ≤ C := by
  set δ : ℝ := Dynamics.upperNaturalDensity N
  obtain ⟨n₀, hn₀⟩ := (Dynamics.infinite_of_upperNaturalDensity_pos hN).nonempty
  obtain ⟨L, hL_mono, hL_pos, hL_dens⟩ :=
    Dynamics.exists_strictMono_pos_tendsto_upperNaturalDensity N
  let ind : ℕ → ℝ := N.indicator (fun _ ↦ (1 : ℝ))
  have hind0 : ∀ n, 0 ≤ ind n := fun n ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n
  have hind1 : ∀ n, ind n ≤ 1 := fun n ↦ by by_cases hn : n ∈ N <;> simp [ind, hn]
  have hind_sq : ∀ n, ind n * ind n = ind n := fun n ↦ by by_cases hn : n ∈ N <;> simp [ind, hn]
  let corr : ℕ → ℕ → ℝ := fun j k ↦
    (∑ n ∈ Finset.range (L j), ind n * ind (n + k)) / (L j : ℝ)
  have hcorr_mem : ∀ j k, corr j k ∈ Set.Icc (0 : ℝ) 1 := fun j k ↦ by
    have hLj_pos : (0 : ℝ) < L j := Nat.cast_pos.mpr (hL_pos j)
    refine ⟨div_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hind0 n) (hind0 (n + k)))
      hLj_pos.le, (div_le_one hLj_pos).mpr ?_⟩
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun n _ ↦ ?_).trans_eq (by simp)
    exact (mul_le_of_le_one_right (hind0 n) (hind1 (n + k))).trans (hind1 n)
  let cSeq : ℕ → ℕ → Set.Icc (0 : ℝ) 1 := fun j k ↦ ⟨corr j k, hcorr_mem j k⟩
  obtain ⟨c, -, φ, hφ_mono, hc_lim⟩ :=
    (isCompact_univ (X := ℕ → Set.Icc (0 : ℝ) 1)).isSeqCompact.subseq_of_frequently_in
      (Frequently.of_forall fun j ↦ mem_univ (cSeq j))
  have hc_coord : ∀ k, Tendsto (fun j ↦ corr (φ j) k) atTop (𝓝 (c k : ℝ)) := fun k ↦
    continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hc_lim) k)
  have hLφ_top : Tendsto (fun j ↦ L (φ j)) atTop atTop :=
    hL_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop
  have hLφ_dens : Tendsto (fun j ↦ (∑ n ∈ Finset.range (L (φ j)), ind n) / (L (φ j) : ℝ))
      atTop (𝓝 δ) :=
    (hL_dens.comp hφ_mono.tendsto_atTop).congr fun j ↦ by
      simp [ind, sum_range_indicator_one_eq_prefixCard]
  have hc_zero : (c 0 : ℝ) = δ := by
    have h0 : (fun j ↦ corr (φ j) 0) =
        fun j ↦ (∑ n ∈ Finset.range (L (φ j)), ind n) / (L (φ j) : ℝ) := by
      ext j; dsimp only [corr]; simp_rw [Nat.add_zero, hind_sq]
    exact tendsto_nhds_unique (hc_coord 0) (h0 ▸ hLφ_dens)
  let K : Set ℕ := {k : ℕ | δ ^ 2 / 2 ≤ (c k : ℝ)}
  have hcard_avoid : ∀ S : Finset ℕ, IsDiffAvoid K S → S.card ≤ ⌊2 / δ⌋₊ := fun S hS ↦
    card_isDiffAvoid_le_of_corr_tendsto hind0 hind1 (fun j ↦ hL_pos (φ j)) hLφ_top hN hLφ_dens
      hc_zero hc_coord hS
  obtain ⟨T, hT_avoid, hT_max⟩ := exists_maximal_isDiffAvoid hcard_avoid
  obtain ⟨R, hR_shift⟩ := exists_shift_mem_of_maximal_isDiffAvoid hT_avoid hT_max
  refine ⟨fun k ↦ (c k : ℝ), R, fun k ↦ (c k).2.1, hR_shift, fun {a} ha {C} hsum M ↦ ?_⟩
  have hC0 : 0 ≤ C := (ha 0).trans (by simpa [hn₀] using hsum n₀ hn₀ 0)
  have hind_a : ∀ n k, N.indicator (fun _ ↦ a k) (n + k) = ind (n + k) * a k := fun n k ↦ by
    by_cases hnk : n + k ∈ N <;> simp [ind, hnk]
  have hj_bound : ∀ j : ℕ, ∑ k ∈ Finset.range (M + 1), corr (φ j) k * a k ≤ C := fun j ↦ by
    have hLj_pos : (0 : ℝ) < L (φ j) := Nat.cast_pos.mpr (hL_pos (φ j))
    have hn_bound : ∀ n : ℕ,
        ∑ k ∈ Finset.range (M + 1), (ind n * ind (n + k)) * a k ≤ ind n * C := fun n ↦ by
      by_cases hn : n ∈ N
      · have hindn : ind n = 1 := Set.indicator_of_mem hn _
        rw [hindn, one_mul]
        exact (Finset.sum_congr rfl fun k _ ↦ by rw [one_mul, hind_a]).le.trans (hsum n hn M)
      · simp [ind, hn]
    have htot : ∑ n ∈ Finset.range (L (φ j)),
        ∑ k ∈ Finset.range (M + 1), (ind n * ind (n + k)) * a k ≤ (L (φ j) : ℝ) * C :=
      (Finset.sum_le_sum fun n _ ↦ hn_bound n).trans
        ((Finset.sum_mul _ _ C).symm.le.trans (mul_le_mul_of_nonneg_right
          ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun n _ ↦ hind1 n).trans_eq
            (by simp)) hC0))
    rw [Finset.sum_comm] at htot
    calc ∑ k ∈ Finset.range (M + 1), corr (φ j) k * a k
        = (∑ k ∈ Finset.range (M + 1),
            ∑ n ∈ Finset.range (L (φ j)), (ind n * ind (n + k)) * a k) / (L (φ j) : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [corr]; rw [div_mul_eq_mul_div, Finset.sum_mul]
      _ ≤ ((L (φ j) : ℝ) * C) / (L (φ j) : ℝ) := div_le_div_of_nonneg_right htot hLj_pos.le
      _ = C := mul_div_cancel_left₀ C hLj_pos.ne'
  have hlim_sum : Tendsto (fun j ↦ ∑ k ∈ Finset.range (M + 1), corr (φ j) k * a k)
      atTop (𝓝 (∑ k ∈ Finset.range (M + 1), (c k : ℝ) * a k)) :=
    tendsto_sum_finset _ fun k _ ↦ (hc_coord k).mul_const (a k)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M))
    fun k _ _ ↦ mul_nonneg (c k).2.1 (ha k)).trans
    (le_of_tendsto hlim_sum (Eventually.of_forall hj_bound))

/-- **Bayart–Ruzsa / Charpentier–Grosse-Erdmann–Menet correlation-syndeticity lemma**
(under standard Lean axioms):
if $N \subseteq \mathbb{N}$ has positive upper natural density, $a : \mathbb{N} \to \mathbb{R}$ is
nonnegative with forward growth ratio control $a_k \le Q\,a_{k+1}$ ($Q \ge 1$), and the shifted
partial sums $\sum_{0 \le k \le M,\, n + k \in N} a_k$ are uniformly bounded above for all
$n \in N$ and $M \in \mathbb{N}$, then $\sum_{k=0}^\infty a_k < \infty$. -/
theorem summable_of_upperNaturalDensity_pos_of_indicator_sum_le {N : Set ℕ}
    (hN : 0 < Dynamics.upperNaturalDensity N) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {C : ℝ}
    (hsum : ∀ n ∈ N, ∀ M : ℕ,
      ∑ k ∈ Finset.range (M + 1), N.indicator (fun _ ↦ a k) (n + k) ≤ C)
    (hgrowth : ∃ Q ≥ 1, ∀ k, a k ≤ Q * a (k + 1)) :
    Summable a := by
  set δ : ℝ := Dynamics.upperNaturalDensity N
  obtain ⟨c, R, hc0, hR_shift, hc_sum⟩ := exists_corr_syndetic_of_upperNaturalDensity_pos hN
  have hsum_ca : Summable (fun k ↦ c k * a k) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (hc0 k) (ha k)) (hc_sum ha hsum)
  obtain ⟨Q, hQ1, hQ⟩ := hgrowth
  have hdom : Summable (fun k ↦ (Q ^ R * (2 / δ ^ 2)) *
      ∑ d ∈ Finset.range (R + 1), c (k + d) * a (k + d)) :=
    (summable_sum fun d _ ↦ (_root_.summable_nat_add_iff d).mpr hsum_ca).mul_left _
  refine Summable.of_nonneg_of_le ha (fun k ↦ ?_) hdom
  obtain ⟨d, hd_mem, hkd_K⟩ := hR_shift k
  have hd_le : d ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_mem)
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hN
  have hstep1 : a k ≤ Q ^ R * a (k + d) :=
    (growth_pow_bound hQ1 hQ k d).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ1 hd_le) (ha (k + d)))
  have hstep2 : a (k + d) ≤ (2 / δ ^ 2) * (c (k + d) * a (k + d)) :=
    (show a (k + d) = (2 / δ ^ 2) * ((δ ^ 2 / 2) * a (k + d)) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkd_K (ha (k + d))) (by positivity))
  have hstep3 : c (k + d) * a (k + d) ≤
      ∑ j ∈ Finset.range (R + 1), c (k + j) * a (k + j) :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc0 (k + j)) (ha (k + j))) hd_mem
  calc a k
      ≤ Q ^ R * ((2 / δ ^ 2) * (c (k + d) * a (k + d))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ = (Q ^ R * (2 / δ ^ 2)) * (c (k + d) * a (k + d)) := (mul_assoc _ _ _).symm
    _ ≤ (Q ^ R * (2 / δ ^ 2)) * ∑ j ∈ Finset.range (R + 1), c (k + j) * a (k + j) :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)

/-- Filtered-sum formulation of the Bayart–Ruzsa correlation-syndeticity lemma when membership in
$N$ is decidable. -/
theorem summable_of_upperNaturalDensity_pos_of_filter_sum_le {N : Set ℕ} [DecidablePred (· ∈ N)]
    (hN : 0 < Dynamics.upperNaturalDensity N) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {C : ℝ}
    (hsum : ∀ n ∈ N, ∀ M : ℕ,
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ n + k ∈ N), a k ≤ C)
    (hgrowth : ∃ Q ≥ 1, ∀ k, a k ≤ Q * a (k + 1)) :
    Summable a := by
  refine summable_of_upperNaturalDensity_pos_of_indicator_sum_le (C := C) hN ha
    (fun n hn M ↦ (le_of_eq ?_).trans (hsum n hn M)) hgrowth
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hnk : n + k ∈ N <;> simp [hnk]

end BayartRuzsa

/-! ### 2. Orbit-Bound Summability Lemma (`summability`) -/

section SummabilityLemma

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If $B_{\pmb w}$ on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) admits a vector $x$ and
a set $N \subseteq \mathbb{N}$ of positive upper natural density along which $\|B_{\pmb w}^n x\|$ is
bounded above and $\|e_0^*(B_{\pmb w}^n x)\| \ge \alpha > 0$, then
$\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$. -/
theorem summable_inv_norm_weightProd_rpow_of_upperNaturalDensity_pos
    {w : ℕ → 𝕜} (hw : IsWeightSeq w) (hp_top : p ≠ ∞)
    {x : lp (fun _ : ℕ ↦ 𝕜) p} {N : Set ℕ}
    (hN : 0 < Dynamics.upperNaturalDensity N)
    (hbdd : BddAbove ((fun n : ℕ ↦ ‖((weightedShiftCLM (p := p) w hw) ^ n) x‖) '' N))
    (hinf : ∃ α > 0, ∀ n ∈ N, α ≤ ‖coordCLM 0 (((weightedShiftCLM (p := p) w hw) ^ n) x)‖) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let T := weightedShiftCLM (p := p) w hw
  obtain ⟨C₁, hC₁⟩ := hbdd
  obtain ⟨α, hα, hcoord⟩ := hinf
  obtain ⟨n₀, hn₀⟩ := (Dynamics.infinite_of_upperNaturalDensity_pos hN).nonempty
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg ((T ^ n₀) x)).trans (hC₁ ⟨n₀, hn₀, rfl⟩)
  let a : ℕ → ℝ := fun k ↦ 1 / ‖weightProd w k‖ ^ p.toReal
  have ha : ∀ k, 0 ≤ a k := fun _ ↦ by positivity
  refine summable_of_upperNaturalDensity_pos_of_indicator_sum_le hN ha
    (C := (C₁ / α) ^ p.toReal) (fun n hn M ↦ ?_) ?_
  · have hαp_pos : 0 < α ^ p.toReal := Real.rpow_pos_of_pos hα p.toReal
    have hterm : ∀ k : ℕ, N.indicator (fun _ ↦ a k) (n + k) ≤
        (1 / α ^ p.toReal) * ‖((T ^ n) x) k‖ ^ p.toReal := fun k ↦ by
      by_cases hnk : n + k ∈ N
      · rw [Set.indicator_of_mem hnk]
        have hwk_pos : 0 < ‖weightProd w k‖ := norm_pos_iff.mpr (hw.weightProd_ne_zero k)
        have hwk_p_pos : 0 < ‖weightProd w k‖ ^ p.toReal := Real.rpow_pos_of_pos hwk_pos p.toReal
        have hid : weightProd w k * ((T ^ n) x) k = coordCLM 0 ((T ^ (n + k)) x) := by
          rw [coordCLM_apply, weightedShiftCLM_pow_apply, ← mul_assoc, ← weightProd_add,
            Nat.add_comm k n, weightedShiftCLM_pow_zero_apply]
        have hprod_ge : α ≤ ‖weightProd w k‖ * ‖((T ^ n) x) k‖ := by
          simpa only [norm_mul] using (hcoord (n + k) hnk).trans_eq (congrArg norm hid).symm
        let u : ℝ := ‖weightProd w k‖ ^ p.toReal
        let v : ℝ := ‖((T ^ n) x) k‖ ^ p.toReal
        have hrpow : α ^ p.toReal ≤ u * v := by
          dsimp only [u, v]; rw [← Real.mul_rpow hwk_pos.le (norm_nonneg _)]
          exact Real.rpow_le_rpow hα.le hprod_ge hp.le
        change 1 / u ≤ (1 / α ^ p.toReal) * v
        rw [one_div_mul_eq_div, div_le_div_iff₀ hwk_p_pos hαp_pos, one_mul, mul_comm v u]
        exact hrpow
      · rw [Set.indicator_of_notMem hnk]; positivity
    calc ∑ k ∈ Finset.range (M + 1), N.indicator (fun _ ↦ a k) (n + k)
        ≤ ∑ k ∈ Finset.range (M + 1), (1 / α ^ p.toReal) * ‖((T ^ n) x) k‖ ^ p.toReal :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (1 / α ^ p.toReal) * ∑ k ∈ Finset.range (M + 1), ‖((T ^ n) x) k‖ ^ p.toReal :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / α ^ p.toReal) * ‖(T ^ n) x‖ ^ p.toReal :=
          mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp ((T ^ n) x) _) (by positivity)
      _ ≤ (1 / α ^ p.toReal) * C₁ ^ p.toReal :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (hC₁ ⟨n, hn, rfl⟩) hp.le) (by positivity)
      _ = (C₁ / α) ^ p.toReal := by rw [Real.div_rpow hC₁_nn hα.le, one_div, inv_mul_eq_div]
  · obtain ⟨Mw, _, hMw⟩ := hw.exists_norm_le
    let B : ℝ := max Mw 1
    have hB1 : 1 ≤ B := le_max_right Mw 1
    refine ⟨B ^ p.toReal, Real.one_le_rpow hB1 hp.le, fun k ↦ ?_⟩
    have hwk_pos : 0 < ‖weightProd w k‖ := norm_pos_iff.mpr (hw.weightProd_ne_zero k)
    have hwk1_pos : 0 < ‖weightProd w (k + 1)‖ := norm_pos_iff.mpr (hw.weightProd_ne_zero (k + 1))
    have hstep : ‖weightProd w (k + 1)‖ ≤ ‖weightProd w k‖ * B := by
      rw [weightProd_succ, norm_mul]
      exact mul_le_mul_of_nonneg_left ((hMw k).trans (le_max_left Mw 1)) hwk_pos.le
    have hrpow : ‖weightProd w (k + 1)‖ ^ p.toReal ≤
        ‖weightProd w k‖ ^ p.toReal * B ^ p.toReal := by
      rw [← Real.mul_rpow hwk_pos.le (zero_le_one.trans hB1)]
      exact Real.rpow_le_rpow hwk1_pos.le hstep hp.le
    change 1 / ‖weightProd w k‖ ^ p.toReal ≤ B ^ p.toReal * (1 / ‖weightProd w (k + 1)‖ ^ p.toReal)
    rw [mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hwk_pos p.toReal)
      (Real.rpow_pos_of_pos hwk1_pos p.toReal), one_mul, mul_comm]
    exact hrpow

/-- Infimum formulation of the orbit-bound summability lemma: if $N \subseteq \mathbb{N}$ has
positive upper natural density (so $N$ is nonempty), $\sup_{n \in N} \|B_{\pmb w}^n x\| < \infty$,
and $\inf_{n \in N} \|e_0^*(B_{\pmb w}^n x)\| > 0$, then
$\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$. -/
theorem summable_inv_norm_weightProd_rpow_of_iInf_pos
    {w : ℕ → 𝕜} (hw : IsWeightSeq w) (hp_top : p ≠ ∞)
    {x : lp (fun _ : ℕ ↦ 𝕜) p} {N : Set ℕ}
    (hN : 0 < Dynamics.upperNaturalDensity N)
    (hbdd : BddAbove ((fun n : ℕ ↦ ‖((weightedShiftCLM (p := p) w hw) ^ n) x‖) '' N))
    (hinf : 0 < ⨅ n : N, ‖coordCLM 0 (((weightedShiftCLM (p := p) w hw) ^ (n : ℕ)) x)‖) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal) := by
  have : Nonempty N := (Dynamics.infinite_of_upperNaturalDensity_pos hN).nonempty.to_subtype
  have hbdd_below : BddBelow
      (Set.range fun n : N ↦ ‖coordCLM 0 (((weightedShiftCLM (p := p) w hw) ^ (n : ℕ)) x)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  exact summable_inv_norm_weightProd_rpow_of_upperNaturalDensity_pos hw hp_top hN hbdd
    ⟨⨅ n : N, ‖coordCLM 0 (((weightedShiftCLM (p := p) w hw) ^ (n : ℕ)) x)‖, hinf,
      fun n hn ↦ ciInf_le hbdd_below ⟨n, hn⟩⟩

end SummabilityLemma

/-! ### 3. Fixed Point Construction and Characterization of Non-Trivial Invariant Measures -/

section PointwiseErgodicVisit

/-- By Birkhoff's pointwise ergodic theorem, for every invariant probability measure $m$ of
$T : X \to X$ and every measurable set $U \subseteq X$ with $m(U) > 0$, there exists $x \in X$
whose visit-time set `returnSet T x U` has strictly positive natural density. -/
theorem exists_hasPositiveDensity_returnSet_of_measure_pos {X : Type*} [MeasurableSpace X]
    {T : X → X} {m : Measure X} (hm : IsInvariantProbMeasure T m)
    {U : Set X} (hU_meas : MeasurableSet U) (hU_pos : 0 < m U) :
    ∃ x : X, HasPositiveDensity (returnSet T x U) := by
  have := hm.isProbabilityMeasure
  let f : X → ℝ := U.indicator 1
  have hf_int : Integrable f m := (integrable_const (1 : ℝ)).indicator hU_meas
  let g : X → ℝ := m[f | MeasurableSpace.invariants T]
  have hae := hm.measurePreserving.ae_tendsto_birkhoffAverage_condExp hf_int
  have : IsFiniteMeasure (m.trim (MeasurableSpace.invariants_le T)) :=
    isFiniteMeasure_trim (MeasurableSpace.invariants_le T)
  have hint_pos : 0 < ∫ x, g x ∂m := by
    rw [integral_condExp (MeasurableSpace.invariants_le T)]
    dsimp only [f]
    rw [integral_indicator_one hU_meas, measureReal_def]
    exact ENNReal.toReal_pos hU_pos.ne' (measure_ne_top m U)
  obtain ⟨x, hx_tendsto, hx_pos⟩ :
      ∃ x : X, Tendsto (fun N ↦ birkhoffAverage ℝ T f N x) atTop (𝓝 (g x)) ∧ 0 < g x := by
    by_contra hnot; push Not at hnot
    have hle_ae : g ≤ᵐ[m] 0 := by filter_upwards [hae] with x hx using hnot x hx
    have hnonpos : ∫ x, g x ∂m ≤ 0 := by
      simpa using integral_mono_ae integrable_condExp (integrable_zero X ℝ m) hle_ae
    linarith
  refine ⟨x, g x, hx_pos, (hx_tendsto.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_⟩
  classical
  dsimp only [Function.comp_def, f]
  rw [birkhoffAverage, birkhoffSum, Dynamics.prefixCard_eq_card_filter,
    Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  push_cast; rfl

private lemma exists_orbit_bound_of_isNonTrivialInvariantProbMeasure {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace X] [BorelSpace X]
    {T : X →L[𝕜] X} {f₀ : X →L[𝕜] 𝕜} (hsep : ∀ z : X, z ≠ 0 → ∃ n : ℕ, f₀ ((T ^ n) z) ≠ 0)
    {m : Measure X} (hm : IsNonTrivialInvariantProbMeasure (⇑T) m) :
    ∃ (x : X) (N : Set ℕ), 0 < Dynamics.upperNaturalDensity N ∧
      BddAbove ((fun n : ℕ ↦ ‖(T ^ n) x‖) '' N) ∧
      ∃ α > 0, ∀ n ∈ N, α ≤ ‖f₀ ((T ^ n) x)‖ := by
  obtain ⟨hm_inv, hm0_lt⟩ := isNonTrivialInvariantProbMeasure_iff_measure_zero_lt_one.mp hm
  let m' : Measure X := removeZeroAtom m
  have hm' : IsInvariantProbMeasure (⇑T) m' :=
    isInvariantProbMeasure_removeZeroAtom (map_zero T) hm_inv hm0_lt
  have := hm'.isProbabilityMeasure
  let U : ℕ → Set X := fun k ↦ {z : X | ‖z‖ < (k : ℝ) ∧ 1 / (k : ℝ) < ‖f₀ z‖}
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦ (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_norm.comp f₀.continuous))
  have hcov : ({0}ᶜ : Set X) ⊆ ⋃ n : ℕ, ⋃ k : ℕ, (⇑T)^[n] ⁻¹' U (k + 1) := fun z hz ↦ by
    obtain ⟨n, hfn⟩ := hsep z hz
    obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hfn)
    let k : ℕ := max ⌊‖(T ^ n) z‖⌋₊ k₂
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
    rw [Set.mem_preimage, ← Dynamics.clm_pow_apply_eq_iterate]
    refine ⟨(Nat.lt_floor_add_one _).trans_le ?_, ?_⟩
    · exact_mod_cast Nat.add_le_add_right (le_max_left ⌊‖(T ^ n) z‖⌋₊ k₂) 1
    · have hk2 : ((k₂ + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (le_max_right ⌊‖(T ^ n) z‖⌋₊ k₂) 1
      exact (one_div_le_one_div_of_le (by positivity) hk2).trans_lt (by simpa using hk₂)
  obtain ⟨k₀, hk₀_pos⟩ : ∃ k₀ : ℕ, 0 < m' (U (k₀ + 1)) := by
    by_contra hall; push Not at hall
    have hpre0 : ∀ n k : ℕ, m' ((⇑T)^[n] ⁻¹' U (k + 1)) = 0 := fun n k ↦ by
      rw [(hm'.measurePreserving.iterate n).measure_preimage
        (hU_open (k + 1)).measurableSet.nullMeasurableSet, nonpos_iff_eq_zero.mp (hall k)]
    have hcompl0 : m' {0}ᶜ = 0 :=
      measure_mono_null hcov (measure_iUnion_null fun n ↦ measure_iUnion_null fun k ↦ hpre0 n k)
    have huniv := measure_add_measure_compl (μ := m') (measurableSet_singleton (0 : X))
    rw [removeZeroAtom_zero m, hcompl0, add_zero, measure_univ] at huniv
    exact zero_ne_one huniv
  obtain ⟨x, hx_dens⟩ := exists_hasPositiveDensity_returnSet_of_measure_pos hm'
    (hU_open (k₀ + 1)).measurableSet hk₀_pos
  refine ⟨x, returnSet (⇑T) x (U (k₀ + 1)), hx_dens.upperNaturalDensity_pos,
    ⟨((k₀ + 1 : ℕ) : ℝ), ?_⟩, 1 / ((k₀ + 1 : ℕ) : ℝ), by positivity, fun n hn ↦ ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    rw [mem_returnSet_iff, ← Dynamics.clm_pow_apply_eq_iterate] at hn; exact hn.1.le
  · rw [mem_returnSet_iff, ← Dynamics.clm_pow_apply_eq_iterate] at hn; exact hn.2.le

end PointwiseErgodicVisit

section FixedPointBasic

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}

/-- Membership in $\ell_p(\mathbb{N}, \mathbb{K})$ of the inverse prefix-product sequence
$n \mapsto (w_0 \cdots w_{n-1})^{-1}$ when $\sum_n \|w_0 \cdots w_{n-1}\|^{-p} < \infty$. -/
theorem memℓp_inv_weightProd {w : ℕ → 𝕜} (hp_top : p ≠ ∞)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal)) :
    Memℓp (fun n : ℕ ↦ (weightProd w n)⁻¹) p := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    have heq : (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ (0 : ℝ≥0∞).toReal) = fun _ ↦ (1 : ℝ) := by
      ext n; simp
    rw [heq] at hsum
    exact zero_ne_one (tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℝ))
      hsum.tendsto_atTop_zero tendsto_const_nhds)
  refine memℓp_gen (hsum.congr fun n ↦ ?_)
  rw [norm_inv, Real.inv_rpow (norm_nonneg _), one_div]

/-- The explicit nonzero fixed point $x = \sum_{n=0}^\infty (w_0 \cdots w_{n-1})^{-1} e_n$ of
$B_{\pmb w}$ in $\ell_p(\mathbb{N}, \mathbb{K})$ when
$\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$. -/
def fixedPointOfSummable {w : ℕ → 𝕜} (_hw : IsWeightSeq w) (hp_top : p ≠ ∞)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal)) :
    lp (fun _ : ℕ ↦ 𝕜) p :=
  ⟨fun n ↦ (weightProd w n)⁻¹, memℓp_inv_weightProd hp_top hsum⟩

lemma fixedPointOfSummable_def {w : ℕ → 𝕜} (hw : IsWeightSeq w) (hp_top : p ≠ ∞)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal)) :
    fixedPointOfSummable hw hp_top hsum =
      ⟨fun n ↦ (weightProd w n)⁻¹, memℓp_inv_weightProd hp_top hsum⟩ := rfl

@[simp, grind =] lemma fixedPointOfSummable_apply {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    (hp_top : p ≠ ∞) (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal)) (n : ℕ) :
    fixedPointOfSummable hw hp_top hsum n = (weightProd w n)⁻¹ := rfl

/-- The zeroth coordinate of `fixedPointOfSummable` equals $1$. -/
lemma fixedPointOfSummable_zero {w : ℕ → 𝕜} (hw : IsWeightSeq w) (hp_top : p ≠ ∞)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal)) :
    fixedPointOfSummable hw hp_top hsum 0 = 1 := by simp

/-- `fixedPointOfSummable` is nonzero since its zeroth coordinate equals $1$. -/
theorem fixedPointOfSummable_ne_zero {w : ℕ → 𝕜} (hw : IsWeightSeq w) (hp_top : p ≠ ∞)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal)) :
    fixedPointOfSummable hw hp_top hsum ≠ 0 := fun h0 ↦
  (one_ne_zero (α := 𝕜)) (by simpa using congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y 0) h0)

end FixedPointBasic

section ExistenceEquivalence

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `fixedPointOfSummable` is a fixed point of `weightedShiftCLM w hw`. -/
@[simp] theorem weightedShiftCLM_fixedPointOfSummable {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    (hp_top : p ≠ ∞) (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal)) :
    weightedShiftCLM (p := p) w hw (fixedPointOfSummable hw hp_top hsum) =
      fixedPointOfSummable hw hp_top hsum := by
  ext k
  rw [weightedShiftCLM_apply, fixedPointOfSummable_apply, fixedPointOfSummable_apply,
    weightProd_succ]
  have := hw.weightProd_ne_zero k; have := hw.ne_zero k; field_simp

/-- The Dirac measure at `fixedPointOfSummable` is an invariant probability measure for
`weightedShiftCLM w hw` not charging $\{0\}$. -/
theorem isInvariantProbMeasure_dirac_fixedPointOfSummable {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    (hp_top : p ≠ ∞) (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal)) :
    IsInvariantProbMeasure (weightedShiftCLM (p := p) w hw)
      (Measure.dirac (fixedPointOfSummable hw hp_top hsum)) ∧
      Measure.dirac (fixedPointOfSummable hw hp_top hsum) {0} = 0 := by
  let x := fixedPointOfSummable hw hp_top hsum
  let T := weightedShiftCLM (p := p) w hw
  refine ⟨⟨inferInstance, T.continuous.measurable, ?_⟩, ?_⟩
  · rw [Measure.map_dirac' T.continuous.measurable, weightedShiftCLM_fixedPointOfSummable]
  · rw [Measure.dirac_apply' x (measurableSet_singleton (0 : lp (fun _ : ℕ ↦ 𝕜) p)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr
        (fixedPointOfSummable_ne_zero hw hp_top hsum))]

/-- The Dirac measure at `fixedPointOfSummable` is a non-trivial invariant probability measure for
`weightedShiftCLM w hw`. -/
theorem isNonTrivialInvariantProbMeasure_dirac_fixedPointOfSummable {w : ℕ → 𝕜}
    (hw : IsWeightSeq w) (hp_top : p ≠ ∞)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal)) :
    IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) w hw)
      (Measure.dirac (fixedPointOfSummable hw hp_top hsum)) := by
  obtain ⟨hinv, h0⟩ := isInvariantProbMeasure_dirac_fixedPointOfSummable hw hp_top hsum
  exact isNonTrivialInvariantProbMeasure_iff_measure_zero_lt_one.mpr ⟨hinv, by simp [h0]⟩

/-- Forward implication of `existe`: if `weightedShiftCLM w hw` on $\ell_p(\mathbb{N}, \mathbb{K})$
($1 \le p < \infty$) admits a non-trivial invariant probability measure, then
$\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$. -/
theorem summable_inv_norm_weightProd_rpow_of_isNonTrivialInvariantProbMeasure
    {w : ℕ → 𝕜} (hw : IsWeightSeq w) (hp_top : p ≠ ∞)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) w hw) m) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal) := by
  let T := weightedShiftCLM (p := p) w hw
  have hsep : ∀ z : lp (fun _ : ℕ ↦ 𝕜) p, z ≠ 0 → ∃ n : ℕ, coordCLM 0 ((T ^ n) z) ≠ 0 := by
    intro z hz
    obtain ⟨n, hzn⟩ : ∃ n : ℕ, z n ≠ 0 := by
      by_contra hall; push Not at hall; exact hz (by ext k; exact hall k)
    refine ⟨n, ?_⟩
    rw [coordCLM_apply, weightedShiftCLM_pow_zero_apply]
    exact mul_ne_zero (hw.weightProd_ne_zero n) hzn
  obtain ⟨x, N, hN, hbdd, hinf⟩ := exists_orbit_bound_of_isNonTrivialInvariantProbMeasure hsep hm
  exact summable_inv_norm_weightProd_rpow_of_upperNaturalDensity_pos (x := x) hw hp_top hN hbdd hinf

/-- **Characterization of non-trivial invariant measures for weighted backward shifts** (`existe`):
for $1 \le p < \infty$, the weighted backward shift $B_{\pmb w}$ on $\ell_p(\mathbb{N}, \mathbb{K})$
admits a non-trivial invariant Borel probability measure ($m \ne \delta_0$) if and only if
$\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$. -/
theorem exists_nonTrivialInvariantProbMeasure_weightedShiftCLM_iff
    {w : ℕ → 𝕜} (hw : IsWeightSeq w) (hp_top : p ≠ ∞) :
    (∃ m : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) w hw) m) ↔
      Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal) :=
  ⟨fun ⟨_, hm⟩ ↦ summable_inv_norm_weightProd_rpow_of_isNonTrivialInvariantProbMeasure hw hp_top hm,
    fun hsum ↦ ⟨Measure.dirac (fixedPointOfSummable hw hp_top hsum),
      isNonTrivialInvariantProbMeasure_dirac_fixedPointOfSummable hw hp_top hsum⟩⟩

/-- Atomless-at-zero variant of `exists_nonTrivialInvariantProbMeasure_weightedShiftCLM_iff`:
$B_{\pmb w}$ on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) admits an invariant Borel
probability measure $m$ with $m(\{0\}) = 0$ if and only if
$\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$. -/
theorem exists_invariantProbMeasure_zero_eq_zero_weightedShiftCLM_iff
    {w : ℕ → 𝕜} (hw : IsWeightSeq w) (hp_top : p ≠ ∞) :
    (∃ m : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsInvariantProbMeasure (weightedShiftCLM (p := p) w hw) m ∧ m {0} = 0) ↔
      Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal) :=
  ⟨fun ⟨m, hm, hm0⟩ ↦
    summable_inv_norm_weightProd_rpow_of_isNonTrivialInvariantProbMeasure hw hp_top
      (isNonTrivialInvariantProbMeasure_iff_measure_zero_lt_one.mpr ⟨hm, by simp [hm0]⟩),
    fun hsum ↦ ⟨Measure.dirac (fixedPointOfSummable hw hp_top hsum),
      isInvariantProbMeasure_dirac_fixedPointOfSummable hw hp_top hsum⟩⟩

end ExistenceEquivalence

/-! ### 4. Unweighted Backward Shift Corollary -/

section UnweightedShift

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The constant unit sequence $n \mapsto 1$ is a valid weight sequence. -/
theorem isWeightSeq_one : IsWeightSeq (fun _ : ℕ ↦ (1 : 𝕜)) :=
  ⟨fun _ ↦ one_ne_zero, ⟨1, Set.forall_mem_range.mpr fun _ ↦ by simp⟩⟩

/-- For the constant unit weight sequence $w_n = 1$, the series
$\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p}$ diverges. -/
theorem not_summable_inv_norm_weightProd_one_rpow (p : ℝ≥0∞) :
    ¬ Summable (fun n : ℕ ↦ 1 / ‖weightProd (fun _ : ℕ ↦ (1 : 𝕜)) n‖ ^ p.toReal) := by
  intro hsum
  have heq : (fun n : ℕ ↦ 1 / ‖weightProd (fun _ : ℕ ↦ (1 : 𝕜)) n‖ ^ p.toReal) =
      fun _ : ℕ ↦ (1 : ℝ) := by ext n; simp [weightProd_def]
  rw [heq] at hsum
  exact zero_ne_one (tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℝ))
    hsum.tendsto_atTop_zero tendsto_const_nhds)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For $1 \le p < \infty$, the unweighted backward shift on $\ell_p(\mathbb{N}, \mathbb{K})$ admits
no non-trivial invariant Borel probability measure. -/
theorem not_exists_nonTrivialInvariantProbMeasure_unweightedShift
    (hw : IsWeightSeq (fun _ : ℕ ↦ (1 : 𝕜))) (hp_top : p ≠ ∞) :
    ¬ ∃ m : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) (fun _ ↦ 1) hw) m := by
  rw [exists_nonTrivialInvariantProbMeasure_weightedShiftCLM_iff hw hp_top]
  exact not_summable_inv_norm_weightProd_one_rpow p

/-- Every Borel probability measure on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$)
invariant under the unweighted backward shift equals $\delta_0$. -/
theorem eq_dirac_zero_of_isInvariantProbMeasure_unweightedShift
    (hw : IsWeightSeq (fun _ : ℕ ↦ (1 : 𝕜))) (hp_top : p ≠ ∞)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : IsInvariantProbMeasure (weightedShiftCLM (p := p) (fun _ ↦ 1) hw) m) :
    m = Measure.dirac 0 := by
  by_contra hne
  exact not_exists_nonTrivialInvariantProbMeasure_unweightedShift hw hp_top ⟨m, hm, hne⟩

end UnweightedShift

/-! ### 5. Boundedly Complete Unconditional Schauder Basis Generalization -/

section BoundedlyCompleteBasis

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : UnconditionalSchauderBasis ℕ 𝕜 X)

private lemma clm_pow_basis_eq_zero_of_lt {T : X →L[𝕜] X} {w : ℕ → 𝕜}
    (hT0 : T (b 0) = 0) (hTsucc : ∀ n, T (b (n + 1)) = w n • b n) {m j : ℕ} (hj : j < m) :
    (T ^ m) (b j) = 0 := by
  induction m generalizing j with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    rw [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply,
      ← Dynamics.clm_pow_apply_eq_iterate]
    rcases j with _ | j
    · rw [hT0, map_zero]
    · rw [hTsucc, map_smul, ih (Nat.lt_of_succ_lt_succ hj), smul_zero]

private lemma clm_pow_basis_add {T : X →L[𝕜] X} {w : ℕ → 𝕜}
    (hTsucc : ∀ n, T (b (n + 1)) = w n • b n) (k m : ℕ) :
    (T ^ m) (b (k + m)) = (∏ i ∈ Finset.range m, w (k + i)) • b k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply, hTsucc,
      ← Dynamics.clm_pow_apply_eq_iterate, map_smul, ih, smul_smul, mul_comm,
      ← Finset.prod_range_succ]

private lemma clm_pow_inv_weightProd_smul_basis {T : X →L[𝕜] X} {w : ℕ → 𝕜}
    (hw : ∀ n, w n ≠ 0) (hTsucc : ∀ n, T (b (n + 1)) = w n • b n) (k d : ℕ) :
    (T ^ d) ((weightProd w (k + d))⁻¹ • b (k + d)) = (weightProd w k)⁻¹ • b k := by
  rw [map_smul, clm_pow_basis_add b hTsucc k d, smul_smul, weightProd_add w k d, mul_inv,
    mul_assoc, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw (k + i)), mul_one]

private lemma coord_clm_pow_apply {T : X →L[𝕜] X} {w : ℕ → 𝕜}
    (hT0 : T (b 0) = 0) (hTsucc : ∀ n, T (b (n + 1)) = w n • b n) (n k : ℕ) (z : X) :
    b.coord k ((T ^ n) z) = (∏ i ∈ Finset.range n, w (k + i)) * b.coord (k + n) z := by
  let f : X →L[𝕜] 𝕜 := (b.coord k).comp (T ^ n)
  have hmap : HasSum (fun j ↦ f (b.coord j z • b j)) (f z) := (b.expansion z).map f f.continuous
  have hsingle : (fun j ↦ f (b.coord j z • b j)) =
      fun j ↦ if j = k + n then (∏ i ∈ Finset.range n, w (k + i)) * b.coord (k + n) z else 0 := by
    ext j; dsimp only [f, ContinuousLinearMap.comp_apply]; rw [map_smul, map_smul, smul_eq_mul]
    by_cases hlt : j < n
    · have hne : j ≠ k + n := by omega
      simp [clm_pow_basis_eq_zero_of_lt b hT0 hTsucc hlt, hne]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + n := ⟨j - n, (Nat.sub_add_cancel (not_lt.mp hlt)).symm⟩
      rw [clm_pow_basis_add b hTsucc m n, map_smul, smul_eq_mul, b.ortho k m]
      by_cases hmk : m = k
      · subst hmk; simp [mul_comm]
      · simp [hmk]
  rw [hsingle] at hmap
  exact hmap.unique (hasSum_ite_eq (k + n) _)

private lemma coord_zero_clm_pow_apply {T : X →L[𝕜] X} {w : ℕ → 𝕜}
    (hT0 : T (b 0) = 0) (hTsucc : ∀ n, T (b (n + 1)) = w n • b n) (n : ℕ) (z : X) :
    b.coord 0 ((T ^ n) z) = weightProd w n * b.coord n z := by
  simpa only [zero_add, weightProd_def] using coord_clm_pow_apply b hT0 hTsucc n 0 z

private lemma summable_smul_basis_iff_exists_tendsto (a : ℕ → 𝕜) :
    Summable (fun n : ℕ ↦ a n • b n) ↔
      ∃ s : X, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n • b n) atTop (𝓝 s) := by
  refine ⟨fun h ↦ ⟨∑' n, a n • b n, h.hasSum.comp tendsto_finset_range⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  have hcoord : ∀ i : ℕ, b.coord i s = a i := fun i ↦ by
    have hev : (fun N : ℕ ↦ b.coord i (∑ n ∈ Finset.range N, a n • b n)) =ᶠ[atTop]
        fun _ ↦ a i := by
      filter_upwards [eventually_ge_atTop (i + 1)] with N hN
      exact b.coord_sum a (Finset.mem_range.mpr (by omega))
    exact tendsto_nhds_unique (((b.coord i).continuous.tendsto s).comp hs)
      (tendsto_const_nhds.congr' hev.symm)
  exact ⟨s, by simpa only [hcoord] using b.expansion s⟩

private lemma exists_nonTrivialInvariantProbMeasure_of_summable_basis [MeasurableSpace X]
    [BorelSpace X] {T : X →L[𝕜] X} {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hT0 : T (b 0) = 0) (hTsucc : ∀ n, T (b (n + 1)) = w n • b n)
    (hsum : Summable (fun n : ℕ ↦ (weightProd w n)⁻¹ • b n)) :
    ∃ m : Measure X, IsNonTrivialInvariantProbMeasure (⇑T) m := by
  let u : ℕ → X := fun n ↦ (weightProd w n)⁻¹ • b n
  obtain ⟨s, hs⟩ := hsum
  have hTs_range : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), T (u n)) atTop (𝓝 (T s)) :=
    ((hs.map T T.continuous).comp tendsto_finset_range).comp (tendsto_add_atTop_nat 1)
  have hstep : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), T (u n) = ∑ n ∈ Finset.range N, u n :=
    fun N ↦ by
      rw [Finset.sum_range_succ', show T (u 0) = 0 by simp [u, hT0], add_zero]
      exact Finset.sum_congr rfl fun n _ ↦ by
        simpa only [u, pow_one] using clm_pow_inv_weightProd_smul_basis b hw hTsucc n 1
  have hTs : T s = s :=
    tendsto_nhds_unique (hTs_range.congr hstep) (hs.comp tendsto_finset_range)
  have hs0 : b.coord 0 s = 1 := by simpa using b.coord_eq_of_hasSum hs 0
  have hs_ne : s ≠ 0 := fun h0 ↦ one_ne_zero (α := 𝕜) (by simpa [h0] using hs0.symm)
  refine ⟨Measure.dirac s, isNonTrivialInvariantProbMeasure_iff_measure_zero_lt_one.mpr
    ⟨⟨inferInstance, T.continuous.measurable, ?_⟩, ?_⟩⟩
  · rw [Measure.map_dirac' T.continuous.measurable, hTs]
  · rw [Measure.dirac_apply' s (measurableSet_singleton (0 : X)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hs_ne)]
    exact zero_lt_one

/-- **Orbit-bound summability lemma for boundedly complete unconditional bases**:
if $X$ is a Banach space with a boundedly complete unconditional Schauder basis $(b_n)_{n \ge 0}$,
$T : X \to_L[\mathbb{K}] X$ satisfies $T(b_0) = 0$ and $T(b_{n + 1}) = w_n b_n$ with $w_n \ne 0$,
and $x \in X$ has bounded orbit norms and zeroth basis coordinates bounded away from $0$ along a
set $N \subseteq \mathbb{N}$ of positive upper natural density, then
$\sum_{n=0}^\infty (w_0 \cdots w_{n-1})^{-1} b_n$ is unconditionally summable in $X$. -/
theorem summable_inv_weightProd_smul_basis_of_upperNaturalDensity_pos [CompleteSpace X]
    (hbc : b.toSchauderBasis.IsBoundedlyComplete)
    {T : X →L[𝕜] X} {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hT0 : T (b 0) = 0) (hTsucc : ∀ n, T (b (n + 1)) = w n • b n)
    {x : X} {N : Set ℕ} (hN : 0 < Dynamics.upperNaturalDensity N)
    (hbdd : BddAbove ((fun n : ℕ ↦ ‖(T ^ n) x‖) '' N))
    (hinf : ∃ α > 0, ∀ n ∈ N, α ≤ ‖b.coord 0 ((T ^ n) x)‖) :
    Summable (fun n : ℕ ↦ (weightProd w n)⁻¹ • b n) := by
  classical
  obtain ⟨C₁, hC₁⟩ := hbdd
  obtain ⟨α, hα, hcoord⟩ := hinf
  obtain ⟨n₀, hn₀⟩ := (Dynamics.infinite_of_upperNaturalDensity_pos hN).nonempty
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg ((T ^ n₀) x)).trans (hC₁ ⟨n₀, hn₀, rfl⟩)
  let u : ℕ → X := fun k ↦ (weightProd w k)⁻¹ • b k
  let K₀ : ℝ := 4 * α⁻¹ * (b.nnNormProjBound : ℝ) * C₁
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hmult : ∀ n ∈ N, ∀ M : ℕ, ∀ θ : ℕ → 𝕜, (∀ k, ‖θ k‖ ≤ 1) →
      ‖∑ k ∈ Finset.range (M + 1), if n + k ∈ N then θ k • u k else 0‖ ≤ K₀ := by
    intro n hn M θ hθ
    let a : ℕ → 𝕜 := fun k ↦ if n + k ∈ N then θ k * (b.coord 0 ((T ^ (n + k)) x))⁻¹ else 0
    have ha_le : ∀ k ∈ Finset.range (M + 1), ‖a k‖ ≤ α⁻¹ := fun k _ ↦ by
      dsimp only [a]; split_ifs with hnk
      · rw [norm_mul, norm_inv]
        exact (mul_le_of_le_one_left (by positivity) (hθ k)).trans (inv_anti₀ hα (hcoord _ hnk))
      · rw [norm_zero]; positivity
    have hterm : ∀ k : ℕ,
        a k • b.coord k ((T ^ n) x) • b k = if n + k ∈ N then θ k • u k else 0 := fun k ↦ by
      dsimp only [a, u]; split_ifs with hnk
      · have hid : weightProd w k * b.coord k ((T ^ n) x) = b.coord 0 ((T ^ (n + k)) x) := by
          rw [coord_clm_pow_apply b hT0 hTsucc, ← mul_assoc, ← weightProd_add, Nat.add_comm k n,
            coord_zero_clm_pow_apply b hT0 hTsucc]
        have hwk_ne : weightProd w k ≠ 0 := weightProd_ne_zero fun j _ ↦ hw j
        have hznk_ne : b.coord 0 ((T ^ (n + k)) x) ≠ 0 :=
          norm_ne_zero_iff.mp (hα.trans_le (hcoord (n + k) hnk)).ne'
        rw [smul_smul, smul_smul]; congr 1; apply mul_right_cancel₀ hwk_ne
        rw [mul_assoc _ _ (weightProd w k), mul_comm (b.coord k ((T ^ n) x)) (weightProd w k), hid,
          mul_assoc (θ k), inv_mul_cancel₀ hznk_ne, mul_one, mul_assoc, inv_mul_cancel₀ hwk_ne,
          mul_one]
      · simp
    calc ‖∑ k ∈ Finset.range (M + 1), if n + k ∈ N then θ k • u k else 0‖
        = ‖∑ k ∈ Finset.range (M + 1), a k • b.coord k ((T ^ n) x) • b k‖ :=
          congrArg norm (Finset.sum_congr rfl fun k _ ↦ (hterm k).symm)
      _ ≤ 4 * α⁻¹ * (b.nnNormProjBound : ℝ) * ‖(T ^ n) x‖ :=
          b.norm_sum_smul_coord_smul_le b.norm_proj_le_nnNormProjBound (Finset.range (M + 1))
            (by positivity) ha_le ((T ^ n) x)
      _ ≤ K₀ := mul_le_mul_of_nonneg_left (hC₁ ⟨n, hn, rfl⟩) (by positivity)
  have hdual_ind : ∀ (ψ : StrongDual 𝕜 X), ∀ n ∈ N, ∀ M : ℕ,
      ∑ k ∈ Finset.range (M + 1), N.indicator (fun _ ↦ ‖ψ (u k)‖) (n + k) ≤ K₀ * ‖ψ‖ := by
    intro ψ n hn M
    let θ : ℕ → 𝕜 := fun k ↦ if ψ (u k) = 0 then 0 else RCLike.ofReal ‖ψ (u k)‖ / ψ (u k)
    have hθ_norm : ∀ k, ‖θ k‖ ≤ 1 := fun k ↦ by
      dsimp only [θ]; split_ifs with h0
      · simp
      · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr h0)]
    have hθ_eval : ∀ k, ψ (θ k • u k) = RCLike.ofReal ‖ψ (u k)‖ := fun k ↦ by
      rw [map_smul, smul_eq_mul]; dsimp only [θ]; split_ifs with h0
      · simp [h0]
      · exact div_mul_cancel₀ _ h0
    let S : X := ∑ k ∈ Finset.range (M + 1), if n + k ∈ N then θ k • u k else 0
    have hreS : RCLike.re (ψ S) =
        ∑ k ∈ Finset.range (M + 1), N.indicator (fun _ ↦ ‖ψ (u k)‖) (n + k) := by
      dsimp only [S]; rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hnk
      · rw [Set.indicator_of_mem hnk, hθ_eval, RCLike.ofReal_re]
      · simp [Set.indicator_of_notMem hnk]
    exact hreS.symm.le.trans ((RCLike.re_le_norm (ψ S)).trans ((ψ.le_opNorm S).trans
      ((mul_le_mul_of_nonneg_left (hmult n hn M θ hθ_norm) (norm_nonneg ψ)).trans_eq
        (mul_comm _ _))))
  set δ : ℝ := Dynamics.upperNaturalDensity N
  obtain ⟨c, R, hc0, hR_shift, hc_sum⟩ := exists_corr_syndetic_of_upperNaturalDensity_pos hN
  let B_op : ℝ := (2 / δ ^ 2) * K₀ * ∑ j ∈ Finset.range (R + 1), ‖T ^ j‖
  have hpartial_bdd : BddAbove (Set.range fun M : ℕ ↦ ‖∑ k ∈ Finset.range M, u k‖) := by
    refine ⟨B_op, Set.forall_mem_range.mpr fun M ↦
      NormedSpace.norm_le_dual_bound 𝕜 _ (by positivity) fun φ ↦ ?_⟩
    have hterm_le : ∀ k : ℕ, ‖φ (u k)‖ ≤
        (2 / δ ^ 2) * ∑ j ∈ Finset.range (R + 1), c (k + j) * ‖(φ.comp (T ^ j)) (u (k + j))‖ :=
      fun k ↦ by
        obtain ⟨d, hd_mem, hkd⟩ := hR_shift k
        have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hN
        have heval : (φ.comp (T ^ d)) (u (k + d)) = φ (u k) := by
          dsimp only [ContinuousLinearMap.comp_apply, u]
          rw [clm_pow_inv_weightProd_smul_basis b hw hTsucc k d]
        have h1 : ‖φ (u k)‖ ≤ (2 / δ ^ 2) * (c (k + d) * ‖(φ.comp (T ^ d)) (u (k + d))‖) := by
          refine (show ‖φ (u k)‖ = (2 / δ ^ 2) * ((δ ^ 2 / 2) * ‖φ (u k)‖) by field_simp).trans_le
            ?_
          rw [← heval]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkd (norm_nonneg _))
            (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j ↦ c (k + j) * ‖(φ.comp (T ^ j)) (u (k + j))‖)
            (fun j _ ↦ mul_nonneg (hc0 (k + j)) (norm_nonneg _)) hd_mem) (by positivity))
    have hshift_sum : ∀ j : ℕ, ∑ k ∈ Finset.range M, c (k + j) * ‖(φ.comp (T ^ j)) (u (k + j))‖ ≤
        K₀ * (‖φ‖ * ‖T ^ j‖) := fun j ↦ by
      let ψ : StrongDual 𝕜 X := φ.comp (T ^ j)
      have hsub : ∑ k ∈ Finset.range M, c (k + j) * ‖ψ (u (k + j))‖ ≤
          ∑ m ∈ Finset.range (j + M), c m * ‖ψ (u m)‖ := by
        rw [Finset.sum_range_add (fun m ↦ c m * ‖ψ (u m)‖) j M,
          show ∑ k ∈ Finset.range M, c (k + j) * ‖ψ (u (k + j))‖ =
            ∑ k ∈ Finset.range M, c (j + k) * ‖ψ (u (j + k))‖ from
            Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]]
        exact le_add_of_nonneg_left
          (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hc0 m) (norm_nonneg _))
      exact hsub.trans ((hc_sum (fun _ ↦ norm_nonneg _) (hdual_ind ψ) (j + M)).trans
        (mul_le_mul_of_nonneg_left (φ.opNorm_comp_le (T ^ j)) hK₀_nn))
    calc ‖φ (∑ k ∈ Finset.range M, u k)‖
        ≤ ∑ k ∈ Finset.range M, ‖φ (u k)‖ := by rw [map_sum]; exact norm_sum_le _ _
      _ ≤ (2 / δ ^ 2) * ∑ j ∈ Finset.range (R + 1),
            ∑ k ∈ Finset.range M, c (k + j) * ‖(φ.comp (T ^ j)) (u (k + j))‖ := by
          refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 / δ ^ 2) * ∑ j ∈ Finset.range (R + 1), K₀ * (‖φ‖ * ‖T ^ j‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hshift_sum j) (by positivity)
      _ = B_op * ‖φ‖ := by
          dsimp only [B_op]
          rw [Finset.mul_sum, mul_assoc (2 / δ ^ 2 * K₀), Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨y, hy⟩ := (SchauderBasis.isBoundedlyComplete_iff b.toSchauderBasis).mp hbc
    (fun k ↦ (weightProd w k)⁻¹) (by simpa only [b.coe_toSchauderBasis] using hpartial_bdd)
  have hy' : ∀ k, b.coord k y = (weightProd w k)⁻¹ := by
    simpa only [b.toSchauderBasis_coord] using hy
  exact ⟨y, by simpa only [hy'] using b.expansion y⟩

/-- **Characterization of non-trivial invariant measures on Banach spaces with a boundedly
complete unconditional Schauder basis** (Section 2 Remark):
if $X$ is a Banach space with a boundedly complete unconditional Schauder basis $(b_n)_{n \ge 0}$
and $T : X \to_L[\mathbb{K}] X$ is a weighted backward shift satisfying $T(b_0) = 0$ and
$T(b_{n + 1}) = w_n b_n$ with $w_n \ne 0$, then $T$ admits a non-trivial invariant Borel
probability measure ($m \ne \delta_0$) if and only if
$\sum_{n=0}^\infty (w_0 \cdots w_{n-1})^{-1} b_n$ is unconditionally summable in $X$. -/
theorem exists_nonTrivialInvariantProbMeasure_of_isBoundedlyComplete_iff [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] (hbc : b.toSchauderBasis.IsBoundedlyComplete)
    {T : X →L[𝕜] X} {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hT0 : T (b 0) = 0) (hTsucc : ∀ n, T (b (n + 1)) = w n • b n) :
    (∃ m : Measure X, IsNonTrivialInvariantProbMeasure (⇑T) m) ↔
      Summable (fun n : ℕ ↦ (weightProd w n)⁻¹ • b n) := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, exists_nonTrivialInvariantProbMeasure_of_summable_basis b hw hT0 hTsucc⟩
  have hsep : ∀ z : X, z ≠ 0 → ∃ n : ℕ, b.coord 0 ((T ^ n) z) ≠ 0 := fun z hz ↦ by
    obtain ⟨n, hzn⟩ : ∃ n : ℕ, b.coord n z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hz ((b.expansion z).unique (by simpa only [hall, zero_smul] using hasSum_zero))
    refine ⟨n, ?_⟩
    rw [coord_zero_clm_pow_apply b hT0 hTsucc]
    exact mul_ne_zero (weightProd_ne_zero fun j _ ↦ hw j) hzn
  obtain ⟨x, N, hN, hbdd, hinf⟩ := exists_orbit_bound_of_isNonTrivialInvariantProbMeasure hsep hm
  exact summable_inv_weightProd_smul_basis_of_upperNaturalDensity_pos (x := x) b hbc hw hT0 hTsucc
    hN hbdd hinf

/-- Ordered partial-sum convergence formulation of
`exists_nonTrivialInvariantProbMeasure_of_isBoundedlyComplete_iff`: $T$ admits a non-trivial
invariant Borel probability measure on $X$ if and only if the partial sums
$\sum_{n=0}^{N-1} (w_0 \cdots w_{n-1})^{-1} b_n$ converge in norm as $N \to \infty$. -/
theorem exists_nonTrivialInvariantProbMeasure_of_isBoundedlyComplete_iff_tendsto [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] (hbc : b.toSchauderBasis.IsBoundedlyComplete)
    {T : X →L[𝕜] X} {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hT0 : T (b 0) = 0) (hTsucc : ∀ n, T (b (n + 1)) = w n • b n) :
    (∃ m : Measure X, IsNonTrivialInvariantProbMeasure (⇑T) m) ↔
      ∃ s : X, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (weightProd w n)⁻¹ • b n) atTop (𝓝 s) :=
  (exists_nonTrivialInvariantProbMeasure_of_isBoundedlyComplete_iff b hbc hw hT0 hTsucc).trans
    (summable_smul_basis_iff_exists_tendsto b _)

end BoundedlyCompleteBasis

end Papers.arxiv_2312_13920
