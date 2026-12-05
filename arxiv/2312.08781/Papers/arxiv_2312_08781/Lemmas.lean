module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wu, Xuejun Wang, "The von Bahr-Esseen
   type inequality under sub-linear expectations and applications", arXiv:2312.08781v1,
   https://arxiv.org/abs/2312.08781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.SublinearExpectation.Choquet
public import PaperLib.Probability.SublinearExpectation.PengSpace
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Analysis.Asymptotics.DyadicSlowVariation
import PaperLib.Probability.SublinearExpectation.PengCredal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Auxiliary Lemmas on Slowly Varying Functions and Choquet Tail Series

This module formalizes the slowly varying dyadic bounds and Choquet tail-series lemmas from
Section 3 of Wu and Wang ("The von Bahr-Esseen type inequality under sub-linear expectations
and applications", `arXiv:2312.08781v1`) under standard Lean axioms, including a counterexample
and sharp repair for the tail-series equivalence near zero.

## Main declarations

* `Papers.arxiv_2312_08781.lemma3_1_i`, `Papers.arxiv_2312_08781.lemma3_1_ii`,
  `Papers.arxiv_2312_08781.lemma3_1_iii`: dyadic ratio asymptotics and two-sided positive and
  negative exponent geometric sum bounds for measurable slowly varying functions.
* `Papers.arxiv_2312_08781.lemma3_2_ii`, `Papers.arxiv_2312_08781.lemma3_2_i_mp`,
  `Papers.arxiv_2312_08781.lemma3_2_i_counterexample`,
  `Papers.arxiv_2312_08781.lemma3_2_i_mpr_of_bddAbove`,
  `Papers.arxiv_2312_08781.lemma3_2_i_iff_of_bddAbove`: dyadic and integer tail-series
  characterizations of Choquet integrability, counterexample when the slowly varying function is
  unbounded near `0+`, and sharp boundedness-near-zero repair.

## Source correspondence

Corresponds to the first half of Section 3 of `main.tex`:
- Slowly varying dyadic ratio limit and geometric sum bounds (`Lemma 3.1`): `lemma3_1_i`,
  `lemma3_1_ii`, `lemma3_1_iii`.
- Choquet integrability vs. weighted tail series (`Lemma 3.2`): `lemma3_2_ii`, `lemma3_2_i_mp`,
  `lemma3_2_i_mpr_of_bddAbove`, `lemma3_2_i_iff_of_bddAbove`, and `lemma3_2_i_counterexample`.

## Formalization Notes

1. In the reverse direction of the Choquet tail-series equivalence, the source assumes only that
   `l` is positive, measurable, and slowly varying at `+∞`, which imposes no control on `l(u)` near
   `0+`. Consequently, a bounded observable such as `X(ω) = ω` on `((0, 1], Lebesgue)` with
   `l(x) = x ^ (-2)` on `(0, 1)` satisfies the tail-series summability condition while failing
   Choquet integrability (`lemma3_2_i_counterexample`). Requiring local boundedness of
   `u ↦ u ^ p * l (u ^ (1 / α))` on `(0, R]` restores the equivalence (`lemma3_2_i_mpr_of_bddAbove`,
   `lemma3_2_i_iff_of_bddAbove`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_08781

/-! ### 1. Slowly Varying Functions and Dyadic Sum Bounds -/

section Lemma31

/-- Dyadic block supremum ratio convergence for a measurable slowly varying function. -/
theorem lemma3_1_i {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) :
    Filter.Tendsto
      (fun k : ℕ ↦
        sSup ((fun x : ℝ ↦ l x / l ((2 : ℝ) ^ k)) ''
          Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))))
      Filter.atTop (nhds 1) :=
  hl.tendsto_sSup_div_pow_two hl_meas

/-- Two-sided dyadic geometric sum bounds for a positive measurable slowly varying function with
positive exponent `r > 0`. -/
theorem lemma3_1_ii {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x) {r : ℝ} (hr : 0 < r) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
        ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ∧
      ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ ((j : ℝ) * r) * l ((2 : ℝ) ^ j) ≤
        C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hlo, hhi⟩ :=
    hl.dyadic_sum_Icc_bounds hl_meas (fun k ↦ hl_pos ((2 : ℝ) ^ k) (by positivity)) hr
  exact ⟨C₁, hC₁, C₂, hC₂, fun k hk ↦ ⟨hlo k hk, hhi k⟩⟩

/-- Tail summability and two-sided dyadic tail-sum bounds for a positive measurable slowly varying
function with negative exponent `r < 0`. -/
theorem lemma3_1_iii {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x) {r : ℝ} (hr : r < 0) :
    (∀ k : ℕ, Summable (fun j : {j : ℕ | k ≤ j} ↦
      (2 : ℝ) ^ (((j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (j : ℕ)))) ∧
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ k : ℕ,
      C₁ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) ≤
        (∑' j : {j : ℕ | k ≤ j}, (2 : ℝ) ^ (((j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (j : ℕ))) ∧
      (∑' j : {j : ℕ | k ≤ j}, (2 : ℝ) ^ (((j : ℕ) : ℝ) * r) * l ((2 : ℝ) ^ (j : ℕ))) ≤
        C₂ * (2 : ℝ) ^ ((k : ℝ) * r) * l ((2 : ℝ) ^ k) :=
  ⟨fun k ↦ hl.summable_pow_two_rpow_mul_Ici hl_meas hr k,
    hl.dyadic_tail_sum_Ici_bounds hl_meas (fun k ↦ hl_pos ((2 : ℝ) ^ k) (by positivity)) hr⟩

end Lemma31

/-! ### 2. Choquet Integrability and Tail Series -/

section Lemma32

private lemma rpow_mul_slowlyVarying_nonneg {Ω : Type*} (X : Ω → ℝ) {l : ℝ → ℝ}
    {p α : ℝ} (hp : 0 < p) (hl_pos : ∀ x > 0, 0 < l x) :
    ∀ ω : Ω, 0 ≤ |X ω| ^ p * l (|X ω| ^ (1 / α)) := fun ω ↦ by
  rcases eq_or_lt_of_le (abs_nonneg (X ω)) with h0 | hpos
  · rw [← h0, Real.zero_rpow hp.ne', zero_mul]
  · exact mul_nonneg (Real.rpow_nonneg hpos.le p) (hl_pos _ (Real.rpow_pos_of_pos hpos _)).le

private lemma summable_pnat_iff_nat {f : ℕ → ℝ} :
    Summable (fun n : ℕ+ ↦ f (n : ℕ)) ↔ Summable f := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ (n : ℕ) - 1
      left_inv := fun k ↦ Nat.add_sub_cancel k 1
      right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos) }
  rw [← Equiv.summable_iff e]; exact summable_nat_add_iff 1

private lemma dyadic_blocks_pairwiseDisjoint (N : ℕ) :
    (Finset.range N : Set ℕ).PairwiseDisjoint fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
  intro i _ j _ hij
  change Disjoint (Finset.Ico (2 ^ i) (2 ^ (i + 1))) (Finset.Ico (2 ^ j) (2 ^ (j + 1)))
  rw [Finset.disjoint_left]
  intro m hmi hmj
  have hi := Finset.mem_Ico.mp hmi; have hj := Finset.mem_Ico.mp hmj
  rcases hij.lt_or_gt with h | h
  · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h; omega
  · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h; omega

private lemma finset_pnat_sum_le_dyadic_sum {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (s : Finset ℕ+) :
    ∑ n ∈ s, f (n : ℕ) ≤
      ∑ k ∈ Finset.range (s.sup (fun n : ℕ+ ↦ (n : ℕ)) + 1),
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n := by
  let N : ℕ := s.sup (fun n : ℕ+ ↦ (n : ℕ)) + 1
  have hsub : s.image (fun n : ℕ+ ↦ (n : ℕ)) ⊆
      (Finset.range N).biUnion fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
    intro m hm; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hn_le : (n : ℕ) < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun n : ℕ+ ↦ (n : ℕ)) hn)
    let k := Nat.log 2 (n : ℕ)
    have hk1 : 2 ^ k ≤ (n : ℕ) := Nat.pow_log_le_self 2 (Nat.ne_of_gt n.pos)
    have hk2 : (n : ℕ) < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have hkN : k < N := by
      by_contra hge
      have := (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)).trans hk1
      have := (Nat.lt_two_pow_self (n := (n : ℕ))).trans (Nat.pow_lt_pow_right (by norm_num) hn_le)
      omega
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkN, Finset.mem_Ico.mpr ⟨hk1, hk2⟩⟩
  calc ∑ n ∈ s, f (n : ℕ)
      = ∑ m ∈ s.image (fun n : ℕ+ ↦ (n : ℕ)), f m :=
        (Finset.sum_image fun _ _ _ _ h ↦ PNat.coe_injective h).symm
    _ ≤ ∑ m ∈ (Finset.range N).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ by
          obtain ⟨k, _, hmk⟩ := Finset.mem_biUnion.mp hm
          exact hf m (Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hmk).1)
    _ = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m :=
        Finset.sum_biUnion (dyadic_blocks_pairwiseDisjoint N)

private lemma summable_of_dyadic_blocks_le {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    {g : ℕ → ℝ} (hg : Summable g)
    (hblock : ∀ k : ℕ, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n ≤ g k) :
    Summable (fun n : ℕ+ ↦ f (n : ℕ)) := by
  refine summable_of_sum_le (c := ∑' k : ℕ, g k) (fun n ↦ hf (n : ℕ) n.pos) fun s ↦ ?_
  have hgnn : ∀ k : ℕ, 0 ≤ g k := fun k ↦
    (Finset.sum_nonneg fun m hm ↦
      hf m (Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hm).1)).trans (hblock k)
  calc ∑ n ∈ s, f (n : ℕ)
      ≤ ∑ k ∈ Finset.range (s.sup (fun n : ℕ+ ↦ (n : ℕ)) + 1),
          ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n :=
        finset_pnat_sum_le_dyadic_sum hf s
    _ ≤ ∑ k ∈ Finset.range (s.sup (fun n : ℕ+ ↦ (n : ℕ)) + 1), g k :=
        Finset.sum_le_sum fun k _ ↦ hblock k
    _ ≤ ∑' k : ℕ, g k := hg.sum_le_tsum _ fun k _ ↦ hgnn k

private lemma dyadic_block_rpow_bounds (e : ℝ) {k n : ℕ}
    (hn : n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ)) :
    min 1 ((2 : ℝ) ^ e) * (2 : ℝ) ^ ((k : ℝ) * e) ≤ (n : ℝ) ^ e ∧
      (n : ℝ) ^ e ≤ max 1 ((2 : ℝ) ^ e) * (2 : ℝ) ^ ((k : ℝ) * e) := by
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.one_le_two_pow.trans hn_lo
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow_le : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn_lo
  have hpow_lt : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn_hi
  rw [show (2 : ℝ) ^ ((k : ℝ) * e) = ((2 : ℝ) ^ k) ^ e by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le]]
  rcases le_total 0 e with he | he
  · refine ⟨?_, ?_⟩
    · calc min 1 ((2 : ℝ) ^ e) * ((2 : ℝ) ^ k) ^ e
          ≤ 1 * ((2 : ℝ) ^ k) ^ e := by gcongr; exact min_le_left _ _
        _ = ((2 : ℝ) ^ k) ^ e := one_mul _
        _ ≤ (n : ℝ) ^ e := Real.rpow_le_rpow h2k_pos.le hpow_le he
    · calc (n : ℝ) ^ e ≤ ((2 : ℝ) ^ (k + 1)) ^ e := Real.rpow_le_rpow hn_pos.le hpow_lt.le he
        _ = (2 : ℝ) ^ e * ((2 : ℝ) ^ k) ^ e := by
            rw [pow_succ', Real.mul_rpow two_pos.le h2k_pos.le]
        _ ≤ max 1 ((2 : ℝ) ^ e) * ((2 : ℝ) ^ k) ^ e := by gcongr; exact le_max_right _ _
  · refine ⟨?_, ?_⟩
    · calc min 1 ((2 : ℝ) ^ e) * ((2 : ℝ) ^ k) ^ e
          ≤ (2 : ℝ) ^ e * ((2 : ℝ) ^ k) ^ e := by gcongr; exact min_le_right _ _
        _ = ((2 : ℝ) ^ (k + 1)) ^ e := by rw [pow_succ', Real.mul_rpow two_pos.le h2k_pos.le]
        _ ≤ (n : ℝ) ^ e := Real.rpow_le_rpow_of_nonpos hn_pos hpow_lt.le he
    · calc (n : ℝ) ^ e ≤ ((2 : ℝ) ^ k) ^ e := Real.rpow_le_rpow_of_nonpos h2k_pos hpow_le he
        _ = 1 * ((2 : ℝ) ^ k) ^ e := (one_mul _).symm
        _ ≤ max 1 ((2 : ℝ) ^ e) * ((2 : ℝ) ^ k) ^ e := by gcongr; exact le_max_left _ _

private lemma exists_potter_step_growth {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l)
    (hl_meas : Measurable l) {θ r : ℝ} (hθ : 1 < θ) (hr : 0 < r) :
    ∃ T > (0 : ℝ), ∃ M : ℕ+, (∀ x ≥ T, 0 < l x) ∧
      (∀ x ≥ T, ∀ y ≥ T,
        l y / l x ≤ 2 * max ((y / x) ^ (r / 2)) ((y / x) ^ (-(r / 2)))) ∧
      (∀ k : ℕ, T ≤ θ ^ k →
        2 * (θ ^ ((k : ℝ) * r) * l (θ ^ k)) ≤
          θ ^ (((k + (M : ℕ) : ℕ) : ℝ) * r) * l (θ ^ (k + (M : ℕ)))) := by
  obtain ⟨T, hT, hpos, hpot⟩ := hl.exists_potter_bound hl_meas one_lt_two (half_pos hr)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ θ ^ ((m : ℝ) * r / 2)) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop_of_base_gt_one θ hθ).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hr))).congr
      fun m ↦ by simp [mul_div_assoc]
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop 4)
  let M : ℕ+ := ⟨max M₀ 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right M₀ 1)⟩
  have hM4 : (4 : ℝ) < θ ^ (((M : ℕ) : ℝ) * r / 2) := hM₀ (M : ℕ) (le_max_left M₀ 1)
  refine ⟨T, hT, M, hpos, hpot, fun k hk ↦ ?_⟩
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hkM_ge : T ≤ θ ^ (k + (M : ℕ)) :=
    hk.trans (pow_le_pow_right₀ hθ.le (Nat.le_add_right k (M : ℕ)))
  have h_pot := hpot (θ ^ (k + (M : ℕ))) hkM_ge (θ ^ k) hk
  have hdiv : θ ^ k / θ ^ (k + (M : ℕ)) = (θ ^ (M : ℕ))⁻¹ := by
    rw [pow_add, div_mul_cancel_left₀ (pow_pos hθ0 k).ne']
  rw [Asymptotics.max_rpow_eq_of_le_one (div_pos (pow_pos hθ0 k) (pow_pos hθ0 _))
      (by rw [hdiv]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hθ.le)) (half_pos hr),
    hdiv, Real.inv_rpow (pow_pos hθ0 _).le, Real.rpow_neg (pow_pos hθ0 _).le, inv_inv,
    ← Real.rpow_natCast θ (M : ℕ), ← Real.rpow_mul hθ0.le] at h_pot
  have h_l_lo : l (θ ^ k) ≤ 2 * θ ^ (((M : ℕ) : ℝ) * (r / 2)) * l (θ ^ (k + (M : ℕ))) :=
    (div_le_iff₀ (hpos _ hkM_ge)).mp h_pot
  have h_step : 2 * θ ^ ((k : ℝ) * r) * (2 * θ ^ (((M : ℕ) : ℝ) * (r / 2))) ≤
      θ ^ (((k + (M : ℕ) : ℕ) : ℝ) * r) := by
    have hexp : ((k + (M : ℕ) : ℕ) : ℝ) * r =
        (k : ℝ) * r + ((M : ℕ) : ℝ) * (r / 2) + ((M : ℕ) : ℝ) * r / 2 := by push_cast; ring
    rw [hexp, Real.rpow_add hθ0, Real.rpow_add hθ0]
    calc 2 * θ ^ ((k : ℝ) * r) * (2 * θ ^ (((M : ℕ) : ℝ) * (r / 2)))
        = 4 * (θ ^ ((k : ℝ) * r) * θ ^ (((M : ℕ) : ℝ) * (r / 2))) := by ring
      _ ≤ θ ^ (((M : ℕ) : ℝ) * r / 2) * (θ ^ ((k : ℝ) * r) * θ ^ (((M : ℕ) : ℝ) * (r / 2))) :=
          mul_le_mul_of_nonneg_right hM4.le (by positivity)
      _ = _ := by ring
  calc 2 * (θ ^ ((k : ℝ) * r) * l (θ ^ k))
      ≤ 2 * (θ ^ ((k : ℝ) * r) *
          (2 * θ ^ (((M : ℕ) : ℝ) * (r / 2)) * l (θ ^ (k + (M : ℕ))))) := by gcongr
    _ = (2 * θ ^ ((k : ℝ) * r) * (2 * θ ^ (((M : ℕ) : ℝ) * (r / 2)))) * l (θ ^ (k + (M : ℕ))) := by
        ring
    _ ≤ θ ^ (((k + (M : ℕ) : ℕ) : ℝ) * r) * l (θ ^ (k + (M : ℕ))) :=
        mul_le_mul_of_nonneg_right h_step (hpos _ hkM_ge).le

private lemma geometric_step_seq_props {l : ℝ → ℝ} {T θ r : ℝ} (M : ℕ) (hθ : 1 < θ)
    (hpos : ∀ x ≥ T, 0 < l x)
    (hgrowth : ∀ k : ℕ, T ≤ θ ^ k →
      2 * (θ ^ ((k : ℝ) * r) * l (θ ^ k)) ≤
        θ ^ (((k + M : ℕ) : ℝ) * r) * l (θ ^ (k + M)))
    (K₀ : ℕ) (hK₀ : ∀ k ≥ K₀, T ≤ θ ^ k) {c : ℝ} (hc : 0 < c) :
    let b : ℕ → ℝ := fun m ↦
      c * (θ ^ (((K₀ + M * m : ℕ) : ℝ) * r) * l (θ ^ (K₀ + M * m)))
    (∀ m : ℕ, 2 * b m ≤ b (m + 1)) ∧ (∀ m : ℕ, 0 < b m) ∧ StrictMono b ∧
      Filter.Tendsto b Filter.atTop Filter.atTop := by
  intro b
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hstep : ∀ m : ℕ, 2 * b m ≤ b (m + 1) := fun m ↦ by
    have hgr := hgrowth (K₀ + M * m) (hK₀ _ (Nat.le_add_right K₀ _))
    rw [show K₀ + M * m + M = K₀ + M * (m + 1) by ring] at hgr
    dsimp only [b]; linarith [mul_le_mul_of_nonneg_left hgr hc.le]
  have hpos_b : ∀ m : ℕ, 0 < b m := fun m ↦
    mul_pos hc (mul_pos (Real.rpow_pos_of_pos hθ0 _) (hpos _ (hK₀ _ (Nat.le_add_right K₀ _))))
  have hmono : StrictMono b := strictMono_nat_of_lt_succ fun m ↦ by linarith [hstep m, hpos_b m]
  have htop : Filter.Tendsto b Filter.atTop Filter.atTop := by
    have hpow2 : ∀ m : ℕ, (2 : ℝ) ^ m * b 0 ≤ b m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (hstep m)
    exact Filter.tendsto_atTop_mono hpow2
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (hpos_b 0))
  exact ⟨hstep, hpos_b, hmono, htop⟩

private lemma potter_tail_rpow_lower {l : ℝ → ℝ} {T p α c₀ θ : ℝ}
    (hT : 0 < T) (hp : 0 < p) (hα : 0 < α) (hc₀ : 0 < c₀) (hθ : 1 < θ)
    (hpos : ∀ x ≥ T, 0 < l x)
    (hpot : ∀ x ≥ T, ∀ y ≥ T,
      l y / l x ≤ 2 * max ((y / x) ^ (α * p / 2)) ((y / x) ^ (-(α * p / 2))))
    {k : ℕ} (hkT : T ≤ θ ^ k) (hkc : T ≤ c₀ ^ (1 / α) * θ ^ k)
    {u : ℝ} (hu : c₀ * θ ^ ((k : ℝ) * α) < u) :
    min (1 / 2) ((1 / 2) * c₀ ^ (3 * p / 2)) * (θ ^ ((k : ℝ) * α * p) * l (θ ^ k)) ≤
      u ^ p * l (u ^ (1 / α)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  let x : ℝ := θ ^ k
  have hx_pos : 0 < x := pow_pos hθ0 k
  have hu_pos : 0 < u := (mul_pos hc₀ (Real.rpow_pos_of_pos hθ0 _)).trans hu
  let y : ℝ := u ^ (1 / α)
  have hy_gt : c₀ ^ (1 / α) * x < y := by
    have hlhs : c₀ ^ (1 / α) * x = (c₀ * θ ^ ((k : ℝ) * α)) ^ (1 / α) := by
      rw [Real.mul_rpow hc₀.le (Real.rpow_pos_of_pos hθ0 _).le, ← Real.rpow_mul hθ0.le,
        mul_assoc, mul_one_div_cancel hα.ne', mul_one, Real.rpow_natCast]
    exact hlhs ▸ Real.rpow_lt_rpow (mul_pos hc₀ (Real.rpow_pos_of_pos hθ0 _)).le hu
      (one_div_pos.mpr hα)
  have hyT : T ≤ y := hkc.trans hy_gt.le
  have hy_pos : 0 < y := hT.trans_le hyT
  have hly_pos : 0 < l y := hpos y hyT
  have hlx_pos : 0 < l x := hpos x hkT
  rw [show u ^ p = y ^ (α * p) by
        dsimp only [y]
        rw [← Real.rpow_mul hu_pos.le, ← mul_assoc, one_div_mul_cancel hα.ne', one_mul],
    show θ ^ ((k : ℝ) * α * p) = x ^ (α * p) by
      dsimp only [x]; rw [← Real.rpow_natCast θ k, ← Real.rpow_mul hθ0.le]; congr 1; ring]
  have h_pot := hpot y hyT x hkT
  set δ : ℝ := α * p / 2
  have hδ : 0 < δ := div_pos (mul_pos hα hp) two_pos
  have hx_δ : x ^ (α * p) = x ^ δ * x ^ δ := by
    rw [← Real.rpow_add hx_pos]; congr 1; dsimp only [δ]; ring
  have hy_δ : y ^ (α * p) = y ^ δ * y ^ δ := by
    rw [← Real.rpow_add hy_pos]; congr 1; dsimp only [δ]; ring
  rcases le_total x y with hxy | hyx
  · rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hx_pos hy_pos) ((div_le_one hy_pos).mpr hxy) hδ,
      Real.rpow_neg (div_pos hx_pos hy_pos).le, ← Real.inv_rpow (div_pos hx_pos hy_pos).le,
      inv_div, Real.div_rpow hy_pos.le hx_pos.le] at h_pot
    have hl_le : l x * x ^ δ ≤ 2 * y ^ δ * l y := by
      have hxδ_pos := Real.rpow_pos_of_pos hx_pos δ
      calc l x * x ^ δ ≤ (2 * (y ^ δ / x ^ δ) * l y) * x ^ δ :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ hly_pos).mp h_pot) hxδ_pos.le
        _ = 2 * l y * ((y ^ δ / x ^ δ) * x ^ δ) := by ring
        _ = 2 * y ^ δ * l y := by rw [div_mul_cancel₀ _ hxδ_pos.ne']; ring
    have h_half : (1 / 2) * (x ^ (α * p) * l x) ≤ y ^ (α * p) * l y := by
      calc (1 / 2) * (x ^ (α * p) * l x) = (1 / 2) * x ^ δ * (l x * x ^ δ) := by rw [hx_δ]; ring
        _ ≤ (1 / 2) * y ^ δ * (2 * y ^ δ * l y) := by gcongr
        _ = y ^ (α * p) * l y := by rw [hy_δ]; ring
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h_half
  · rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hy_pos).mpr hyx) hδ,
      Real.div_rpow hx_pos.le hy_pos.le] at h_pot
    have hl_le : l x * y ^ δ ≤ 2 * x ^ δ * l y := by
      have hyδ_pos := Real.rpow_pos_of_pos hy_pos δ
      calc l x * y ^ δ ≤ (2 * (x ^ δ / y ^ δ) * l y) * y ^ δ :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ hly_pos).mp h_pot) hyδ_pos.le
        _ = 2 * l y * ((x ^ δ / y ^ δ) * y ^ δ) := by ring
        _ = 2 * x ^ δ * l y := by rw [div_mul_cancel₀ _ hyδ_pos.ne']; ring
    have h_base : (c₀ ^ (1 / α) * x) ^ (3 * α * p / 2) =
        c₀ ^ (3 * p / 2) * x ^ (α * p) * x ^ δ := by
      calc (c₀ ^ (1 / α) * x) ^ (3 * α * p / 2)
          = (c₀ ^ (1 / α)) ^ (3 * α * p / 2) * x ^ (3 * α * p / 2) :=
            Real.mul_rpow (Real.rpow_nonneg hc₀.le _) hx_pos.le
        _ = c₀ ^ (3 * p / 2) * x ^ (α * p + δ) := by
            rw [← Real.rpow_mul hc₀.le]
            congr 2 <;> [field_simp [hα.ne']; (dsimp only [δ]; ring)]
        _ = c₀ ^ (3 * p / 2) * (x ^ (α * p) * x ^ δ) := by rw [Real.rpow_add hx_pos]
        _ = c₀ ^ (3 * p / 2) * x ^ (α * p) * x ^ δ := by ring
    have h_y3 : y ^ (α * p) * (l x * y ^ δ) = y ^ (3 * α * p / 2) * l x := by
      rw [show y ^ (α * p) * (l x * y ^ δ) = (y ^ (α * p) * y ^ δ) * l x by ring,
        ← Real.rpow_add hy_pos, show α * p + δ = 3 * α * p / 2 by dsimp only [δ]; ring]
    have h_c0 : (1 / 2) * c₀ ^ (3 * p / 2) * (x ^ (α * p) * l x) ≤ y ^ (α * p) * l y := by
      have h_mul : x ^ δ * ((1 / 2) * c₀ ^ (3 * p / 2) * (x ^ (α * p) * l x)) ≤
          x ^ δ * (y ^ (α * p) * l y) := by
        calc x ^ δ * ((1 / 2) * c₀ ^ (3 * p / 2) * (x ^ (α * p) * l x))
            = (1 / 2) * (c₀ ^ (1 / α) * x) ^ (3 * α * p / 2) * l x := by rw [h_base]; ring
          _ ≤ (1 / 2) * y ^ (3 * α * p / 2) * l x := by gcongr
          _ = (1 / 2) * (y ^ (α * p) * (l x * y ^ δ)) := by rw [h_y3]; ring
          _ ≤ (1 / 2) * (y ^ (α * p) * (2 * x ^ δ * l y)) := by gcongr
          _ = x ^ δ * (y ^ (α * p) * l y) := by ring
      exact le_of_mul_le_mul_left h_mul (Real.rpow_pos_of_pos hx_pos δ)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h_c0

/-- Dyadic tail-series summability from Choquet integrability (`θ > 1`). -/
theorem lemma3_2_ii {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)} {Eh : (Ω → ℝ) → EReal}
    {X : Ω → ℝ} {l : ℝ → ℝ} {p α θ c₀ : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh)
    (hp : 0 < p) (hα : 0 < α)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    (hθ : 1 < θ) (hc₀ : 0 < c₀) :
    Summable (fun k : ℕ+ ↦
      θ ^ ((k : ℕ) * α * p) * l (θ ^ (k : ℕ)) *
        ProbabilityTheory.pengUpperCapacity 𝓗 Eh
          {ω | c₀ * θ ^ ((k : ℕ) * α) < |X ω|}) := by
  let V := ProbabilityTheory.pengUpperCapacity 𝓗 Eh
  let Y : Ω → ℝ := fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))
  have hY_nn : ∀ ω, 0 ≤ Y ω := rpow_mul_slowlyVarying_nonneg X hp hl_pos
  have hC_ne_top : ProbabilityTheory.choquetIntegralPos V Y ≠ ⊤ :=
    (ProbabilityTheory.choquetIntegrable_iff_choquetIntegralPos_ne_top_of_nonneg
      hEh.pengUpperCapacity_univ hY_nn).mp hC
  have hap : 0 < α * p := mul_pos hα hp
  obtain ⟨T, hT, M, hpos, hpot, hgrowth⟩ := exists_potter_step_growth hl hl_meas hθ hap
  have hpow_top : Filter.Tendsto (fun k : ℕ ↦ θ ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hθ
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hpow_top.eventually_ge_atTop T)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
    (hpow_top.eventually_ge_atTop (T / c₀ ^ (1 / α)))
  let K₀ : ℕ := max K₁ K₂
  have hkT : ∀ k ≥ K₀, T ≤ θ ^ k := fun k hk ↦ hK₁ k ((le_max_left K₁ K₂).trans hk)
  have hkc : ∀ k ≥ K₀, T ≤ c₀ ^ (1 / α) * θ ^ k := fun k hk ↦
    (div_le_iff₀' (Real.rpow_pos_of_pos hc₀ _)).mp (hK₂ k ((le_max_right K₁ K₂).trans hk))
  let c₃ : ℝ := min (1 / 2) ((1 / 2) * c₀ ^ (3 * p / 2))
  have hc₃ : 0 < c₃ := lt_min (by norm_num) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hc₀ _))
  let a : ℕ → ℝ := fun k ↦
    θ ^ ((k : ℝ) * α * p) * l (θ ^ k) * V {ω | c₀ * θ ^ ((k : ℝ) * α) < |X ω|}
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans hθ) _).le
      (hl_pos _ (pow_pos (zero_lt_one.trans hθ) k)).le) (hEh.pengUpperCapacity_nonneg _)
  have hclass : ∀ r : ℕ, Summable (fun m : ℕ ↦ a (K₀ + r + (M : ℕ) * m)) := fun r ↦ by
    obtain ⟨hb_step, hb_pos, hb_mono, _⟩ :=
      geometric_step_seq_props (M : ℕ) hθ hpos
        (fun k hk ↦ by simpa only [Nat.add_assoc] using hgrowth k hk) (K₀ + r)
        (fun k hk ↦ hkT k (le_trans (Nat.le_add_right K₀ r) hk)) hc₃
    let b : ℕ → ℝ := fun m ↦
      c₃ * (θ ^ (((K₀ + r + (M : ℕ) * m : ℕ) : ℝ) * (α * p)) *
        l (θ ^ (K₀ + r + (M : ℕ) * m)))
    have h_tsum := ProbabilityTheory.tsum_ofReal_mul_le_choquetIntegralPos
      (fun _ _ h ↦ hEh.pengUpperCapacity_mono h) hEh.pengUpperCapacity_nonneg Y
      (hb_pos 0).le hb_mono
    have h_sum_succ : Summable (fun m : ℕ ↦ a (K₀ + r + (M : ℕ) * (m + 1))) := by
      refine summable_of_sum_le
        (c := (2 / c₃) * (ProbabilityTheory.choquetIntegralPos V Y).toReal)
        (fun m ↦ ha_nn _) fun s ↦ ?_
      have h_le_fin : ∀ m : ℕ, (c₃ / 2) * a (K₀ + r + (M : ℕ) * (m + 1)) ≤
          (b (m + 1) - b m) * V {ω | b (m + 1) ≤ Y ω} := fun m ↦ by
        have hk_ge : K₀ ≤ K₀ + r + (M : ℕ) * (m + 1) := by omega
        have hV_le : V {ω | c₀ * θ ^ (((K₀ + r + (M : ℕ) * (m + 1) : ℕ) : ℝ) * α) < |X ω|} ≤
            V {ω | b (m + 1) ≤ Y ω} :=
          hEh.pengUpperCapacity_mono fun ω hω ↦ by
            dsimp only [Set.mem_ofPred_eq, Y] at hω ⊢
            simpa only [b, mul_assoc] using
              potter_tail_rpow_lower hT hp hα hc₀ hθ hpos hpot (hkT _ hk_ge) (hkc _ hk_ge) hω
        have h_eq_b : (1 / 2) * b (m + 1) *
            V {ω | c₀ * θ ^ (((K₀ + r + (M : ℕ) * (m + 1) : ℕ) : ℝ) * α) < |X ω|} =
            (c₃ / 2) * a (K₀ + r + (M : ℕ) * (m + 1)) := by
          dsimp only [a, b]
          rw [show θ ^ (((K₀ + r + (M : ℕ) * (m + 1) : ℕ) : ℝ) * (α * p)) =
              θ ^ (((K₀ + r + (M : ℕ) * (m + 1) : ℕ) : ℝ) * α * p) by congr 1; ring]; ring
        calc (c₃ / 2) * a (K₀ + r + (M : ℕ) * (m + 1))
            = (1 / 2) * b (m + 1) *
                V {ω | c₀ * θ ^ (((K₀ + r + (M : ℕ) * (m + 1) : ℕ) : ℝ) * α) < |X ω|} := h_eq_b.symm
          _ ≤ (b (m + 1) - b m) *
                V {ω | c₀ * θ ^ (((K₀ + r + (M : ℕ) * (m + 1) : ℕ) : ℝ) * α) < |X ω|} :=
              mul_le_mul_of_nonneg_right (by linarith [hb_step m]) (hEh.pengUpperCapacity_nonneg _)
          _ ≤ (b (m + 1) - b m) * V {ω | b (m + 1) ≤ Y ω} :=
              mul_le_mul_of_nonneg_left hV_le (sub_nonneg.mpr (hb_mono (Nat.lt_succ_self m)).le)
      have h_sum_real : ∑ m ∈ s, (b (m + 1) - b m) * V {ω | b (m + 1) ≤ Y ω} ≤
          (ProbabilityTheory.choquetIntegralPos V Y).toReal := by
        refine (ENNReal.ofReal_le_iff_le_toReal hC_ne_top).mp ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦
          mul_nonneg (sub_nonneg.mpr (hb_mono (Nat.lt_succ_self m)).le)
            (hEh.pengUpperCapacity_nonneg _)]
        exact (sum_le_tsum s).trans h_tsum
      have h1 : (c₃ / 2) * ∑ m ∈ s, a (K₀ + r + (M : ℕ) * (m + 1)) ≤
          (ProbabilityTheory.choquetIntegralPos V Y).toReal := by
        rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun m _ ↦ h_le_fin m).trans h_sum_real
      calc ∑ m ∈ s, a (K₀ + r + (M : ℕ) * (m + 1))
          = (2 / c₃) * ((c₃ / 2) * ∑ m ∈ s, a (K₀ + r + (M : ℕ) * (m + 1))) := by
            field_simp [hc₃.ne']
        _ ≤ (2 / c₃) * (ProbabilityTheory.choquetIntegralPos V Y).toReal :=
            mul_le_mul_of_nonneg_left h1 (div_pos two_pos hc₃).le
    exact (summable_nat_add_iff 1).mp h_sum_succ
  have h_shift : Summable (fun n : ℕ ↦ a (K₀ + n)) := by
    refine summable_of_sum_le
      (c := ∑ r ∈ Finset.range (M : ℕ), ∑' m : ℕ, a (K₀ + r + (M : ℕ) * m))
      (fun n ↦ ha_nn (K₀ + n)) fun s ↦ ?_
    let N : ℕ := s.sup id + 1
    have hsub : s ⊆ (Finset.range (M : ℕ)).biUnion
        fun r ↦ (Finset.range N).image (fun m ↦ r + (M : ℕ) * m) := fun n hn ↦
      Finset.mem_biUnion.mpr ⟨n % (M : ℕ), Finset.mem_range.mpr (Nat.mod_lt n M.pos),
        Finset.mem_image.mpr ⟨n / (M : ℕ), Finset.mem_range.mpr
          ((Nat.div_le_self n (M : ℕ)).trans_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))),
          Nat.mod_add_div n (M : ℕ)⟩⟩
    have hdisj_mod : (Finset.range (M : ℕ) : Set ℕ).PairwiseDisjoint
        fun r ↦ (Finset.range N).image (fun m ↦ r + (M : ℕ) * m) := fun r₁ hr₁ r₂ hr₂ hne ↦ by
      change Disjoint ((Finset.range N).image (fun m ↦ r₁ + (M : ℕ) * m))
        ((Finset.range N).image (fun m ↦ r₂ + (M : ℕ) * m))
      rw [Finset.disjoint_left]
      intro n h1 h2
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨m₂, _, hm2⟩ := Finset.mem_image.mp h2
      have hmod := congrArg (· % (M : ℕ)) hm2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr₁),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hr₂)] at hmod
      exact hne hmod.symm
    calc ∑ n ∈ s, a (K₀ + n)
        ≤ ∑ n ∈ (Finset.range (M : ℕ)).biUnion
            (fun r ↦ (Finset.range N).image (fun m ↦ r + (M : ℕ) * m)), a (K₀ + n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ha_nn _
      _ = ∑ r ∈ Finset.range (M : ℕ),
            ∑ n ∈ (Finset.range N).image (fun m ↦ r + (M : ℕ) * m), a (K₀ + n) :=
          Finset.sum_biUnion hdisj_mod
      _ ≤ ∑ r ∈ Finset.range (M : ℕ), ∑ m ∈ Finset.range N, a (K₀ + r + (M : ℕ) * m) :=
          Finset.sum_le_sum fun r _ ↦ (Finset.sum_image_le_of_nonneg fun _ _ ↦ ha_nn _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ by rw [add_assoc])
      _ ≤ ∑ r ∈ Finset.range (M : ℕ), ∑' m : ℕ, a (K₀ + r + (M : ℕ) * m) :=
          Finset.sum_le_sum fun r _ ↦ (hclass r).sum_le_tsum (Finset.range N) fun _ _ ↦ ha_nn _
  exact summable_pnat_iff_nat.mpr ((summable_nat_add_iff K₀).mp (h_shift.congr fun n ↦ by
    rw [add_comm]))

/-- Forward direction: Choquet integrability implies convergence of the weighted integer tail
series. -/
theorem lemma3_2_i_mp {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)} {Eh : (Ω → ℝ) → EReal}
    {X : Ω → ℝ} {l : ℝ → ℝ} {p α c₀ : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh)
    (hp : 0 < p) (hα : 0 < α)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    (hc₀ : 0 < c₀) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - 1) * l (n : ℝ) *
        ProbabilityTheory.pengUpperCapacity 𝓗 Eh
          {ω | c₀ * (n : ℝ) ^ α < |X ω|}) := by
  let V := ProbabilityTheory.pengUpperCapacity 𝓗 Eh
  have hdyad_nat := (summable_pnat_iff_nat (f := fun k : ℕ ↦
      (2 : ℝ) ^ ((k : ℝ) * α * p) * l ((2 : ℝ) ^ k) *
        V {ω | c₀ * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|})).mp
    (lemma3_2_ii hEh hp hα hl hl_meas hl_pos hC one_lt_two hc₀)
  obtain ⟨_, _, c₂, hc₂, hratio⟩ := hl.dyadic_ratio_bounds hl_meas hl_pos
  let C_exp : ℝ := max 1 ((2 : ℝ) ^ (α * p - 1))
  refine summable_of_dyadic_blocks_le
    (f := fun n : ℕ ↦ (n : ℝ) ^ (α * p - 1) * l (n : ℝ) * V {ω | c₀ * (n : ℝ) ^ α < |X ω|})
    (fun n hn ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (hl_pos (n : ℝ) (by exact_mod_cast hn)).le) (hEh.pengUpperCapacity_nonneg _))
    (hdyad_nat.mul_left (c₂ * C_exp)) fun k ↦ ?_
  have hblock_term : ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
      (n : ℝ) ^ (α * p - 1) * l (n : ℝ) * V {ω | c₀ * (n : ℝ) ^ α < |X ω|} ≤
        C_exp * (2 : ℝ) ^ ((k : ℝ) * (α * p - 1)) * (c₂ * l ((2 : ℝ) ^ k)) *
          V {ω | c₀ * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|} := fun n hn ↦ by
    obtain ⟨hn_lo, _⟩ := Finset.mem_Ico.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.one_le_two_pow.trans hn_lo
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h_l := ((hratio k).2 n hn).2
    have h_V : V {ω | c₀ * (n : ℝ) ^ α < |X ω|} ≤
        V {ω | c₀ * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|} :=
      hEh.pengUpperCapacity_mono fun ω hω ↦ by
        dsimp only [Set.mem_ofPred_eq] at hω ⊢
        have h_rhs : (2 : ℝ) ^ ((k : ℝ) * α) ≤ (n : ℝ) ^ α := by
          rw [show (2 : ℝ) ^ ((k : ℝ) * α) = ((2 : ℝ) ^ k) ^ α by
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le]]
          exact Real.rpow_le_rpow h2k_pos.le (by exact_mod_cast hn_lo) hα.le
        nlinarith
    have h_exp := (dyadic_block_rpow_bounds (α * p - 1) hn).2
    have hV_nn_n := hEh.pengUpperCapacity_nonneg {ω | c₀ * (n : ℝ) ^ α < |X ω|}
    have hV_nn := hEh.pengUpperCapacity_nonneg {ω | c₀ * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|}
    have hl_nn := (hl_pos ((2 : ℝ) ^ k) h2k_pos).le
    have h_l_nn := (hl_pos (n : ℝ) hn_pos).le
    gcongr
  have hcard : (Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ)).card = 2 ^ k := by
    rw [Nat.card_Ico, pow_succ']; omega
  have h2k_eq : (2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) * (α * p - 1)) =
      (2 : ℝ) ^ ((k : ℝ) * α * p) := by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add two_pos]; congr 1; ring
  calc ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
        (n : ℝ) ^ (α * p - 1) * l (n : ℝ) * V {ω | c₀ * (n : ℝ) ^ α < |X ω|}
      ≤ ∑ _n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
          C_exp * (2 : ℝ) ^ ((k : ℝ) * (α * p - 1)) * (c₂ * l ((2 : ℝ) ^ k)) *
            V {ω | c₀ * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|} := Finset.sum_le_sum hblock_term
    _ = ((2 : ℝ) ^ k) * (C_exp * (2 : ℝ) ^ ((k : ℝ) * (α * p - 1)) * (c₂ * l ((2 : ℝ) ^ k)) *
          V {ω | c₀ * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|}) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = (c₂ * C_exp) * (((2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) * (α * p - 1))) * l ((2 : ℝ) ^ k) *
          V {ω | c₀ * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|}) := by ring
    _ = (c₂ * C_exp) * ((2 : ℝ) ^ ((k : ℝ) * α * p) * l ((2 : ℝ) ^ k) *
          V {ω | c₀ * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|}) := by rw [h2k_eq]

/-- Counterexample showing that the reverse direction of the Choquet tail-series equivalence fails
when `l` is unbounded near `0+`. -/
theorem lemma3_2_i_counterexample :
    ∃ (𝓗 : Set (ℝ → ℝ)) (Eh : (ℝ → ℝ) → EReal) (X l : ℝ → ℝ) (p α c₀ : ℝ),
      0 < p ∧ 0 < α ∧ 0 < c₀ ∧
      ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh ∧ X ∈ 𝓗 ∧
      Asymptotics.IsSlowlyVarying l ∧ Measurable l ∧ (∀ x > 0, 0 < l x) ∧
      Summable (fun n : ℕ+ ↦
        (n : ℝ) ^ (α * p - 1) * l (n : ℝ) *
          ProbabilityTheory.pengUpperCapacity 𝓗 Eh
            {ω | c₀ * (n : ℝ) ^ α < |X ω|}) ∧
      ¬ ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
          (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))) := by
  let P : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 1)
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Ioc]⟩
  let 𝓗 : Set (ℝ → ℝ) := ProbabilityTheory.boundedMeasurablePengDomain ℝ
  let Eh : (ℝ → ℝ) → EReal := ProbabilityTheory.credalPengUpperExpectation {P}
  let X : ℝ → ℝ := fun ω ↦ min (max ω 0) 1
  let l : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else if x < 1 then x ^ (-2 : ℝ) else 1
  have hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh :=
    ProbabilityTheory.isPengSublinearExpectation_boundedMeasurablePengDomain
      (Set.singleton_nonempty P) fun Q hQ ↦ by rwa [Set.mem_singleton_iff.mp hQ]
  have hX_mem : X ∈ 𝓗 :=
    ProbabilityTheory.mem_boundedMeasurablePengDomain_iff.mpr ⟨by fun_prop, 1, fun ω ↦
      abs_le.mpr ⟨le_trans (by norm_num) (le_min (le_max_right ω 0) zero_le_one),
        min_le_right _ 1⟩⟩
  have hl_sv : Asymptotics.IsSlowlyVarying l := by
    refine (Asymptotics.isSlowlyVarying_const one_pos).congr ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp only [l]; split_ifs <;> [linarith; linarith; rfl]
  have hl_meas : Measurable l := Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_id.pow_const (-2 : ℝ)) measurable_const)
  have hl_pos : ∀ x > 0, 0 < l x := fun x hx ↦ by
    dsimp only [l]; split_ifs <;> [linarith; exact Real.rpow_pos_of_pos hx (-2); exact one_pos]
  have hsum : Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ ((1 : ℝ) * 1 - 1) * l (n : ℝ) *
        ProbabilityTheory.pengUpperCapacity 𝓗 Eh
          {ω | (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) < |X ω|}) := by
    have hzero : (fun n : ℕ+ ↦
        (n : ℝ) ^ ((1 : ℝ) * 1 - 1) * l (n : ℝ) *
          ProbabilityTheory.pengUpperCapacity 𝓗 Eh
            {ω | (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) < |X ω|}) = 0 := by
      ext n
      have h_empty : {ω : ℝ | (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) < |X ω|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hXabs : |X ω| ≤ 1 := abs_le.mpr
          ⟨le_trans (by norm_num) (le_min (le_max_right ω 0) zero_le_one), min_le_right _ 1⟩
        exact hXabs.trans (by simpa using (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast n.pos))
      rw [h_empty, hEh.pengUpperCapacity_empty, mul_zero, Pi.zero_apply]
    rw [hzero]; exact summable_zero
  have hnot_C : ¬ ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ (1 : ℝ) * l (|X ω| ^ (1 / (1 : ℝ)))) := fun hC ↦ by
    let V := ProbabilityTheory.pengUpperCapacity 𝓗 Eh
    let Y : ℝ → ℝ := fun ω ↦ |X ω| ^ (1 : ℝ) * l (|X ω| ^ (1 / (1 : ℝ)))
    have hY_nn : ∀ ω, 0 ≤ Y ω := rpow_mul_slowlyVarying_nonneg X one_pos hl_pos
    have hC_ne_top : ProbabilityTheory.choquetIntegralPos V Y ≠ ⊤ :=
      (ProbabilityTheory.choquetIntegrable_iff_choquetIntegralPos_ne_top_of_nonneg
        hEh.pengUpperCapacity_univ hY_nn).mp hC
    let b : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    have h_tsum := ProbabilityTheory.tsum_ofReal_mul_le_choquetIntegralPos
      (fun _ _ h ↦ hEh.pengUpperCapacity_mono h) hEh.pengUpperCapacity_nonneg Y
      (by norm_num : (0 : ℝ) ≤ b 0) (fun i j hij ↦ pow_lt_pow_right₀ one_lt_two hij)
    have hterm_ge : ∀ k : ℕ, ENNReal.ofReal (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((b (k + 1) - b k) * V {ω | b (k + 1) ≤ Y ω}) := fun k ↦ by
      let A : Set ℝ := Set.Ioo 0 ((2 : ℝ) ^ (k + 1))⁻¹
      have h2_ge : (1 : ℝ) < (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.one_lt_two_pow (Nat.succ_ne_zero k)
      have hA_sub : A ⊆ {ω | b (k + 1) ≤ Y ω} := fun ω ⟨hω0, hω_lt⟩ ↦ by
        have hω1 : ω < 1 := hω_lt.trans (inv_lt_one_of_one_lt₀ h2_ge)
        have hX_eq : X ω = ω := by dsimp only [X]; rw [max_eq_left hω0.le, min_eq_left hω1.le]
        have hl_eq : l ω = ω ^ (-2 : ℝ) := by
          dsimp only [l]; rw [ite_eq_right (not_le.mpr hω0), ite_eq_left hω1]
        have hY_eq : Y ω = ω⁻¹ := by
          dsimp only [Y]
          rw [hX_eq, abs_of_pos hω0, Real.rpow_one, div_one, Real.rpow_one, hl_eq,
            show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add hω0, Real.rpow_neg_one,
            ← mul_assoc, mul_inv_cancel₀ hω0.ne', one_mul]
        rw [Set.mem_ofPred_eq, hY_eq]
        exact (le_inv_comm₀ (one_pos.trans h2_ge) hω0).mpr hω_lt.le
      have hA_sub_Ioc : A ⊆ Set.Ioc 0 1 :=
        fun ω hω ↦ ⟨hω.1, hω.2.le.trans (inv_lt_one_of_one_lt₀ h2_ge).le⟩
      have hVA : V A = ((2 : ℝ) ^ (k + 1))⁻¹ := by
        dsimp only [V, 𝓗, Eh]
        rw [ProbabilityTheory.pengUpperCapacity_boundedMeasurable_eq_upperProb
          (Set.singleton_nonempty P) (fun Q hQ ↦ by rwa [Set.mem_singleton_iff.mp hQ])
          measurableSet_Ioo, ProbabilityTheory.upperProb_singleton, Measure.real_def,
          Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hA_sub_Ioc,
          Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
      have hV_ge : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ V {ω | b (k + 1) ≤ Y ω} := by
        have hmono := hEh.pengUpperCapacity_mono hA_sub
        change V A ≤ V {ω | b (k + 1) ≤ Y ω} at hmono
        rwa [hVA] at hmono
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show b (k + 1) - b k = (2 : ℝ) ^ k by dsimp only [b]; rw [pow_succ']; ring]
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) ^ (k + 1))⁻¹ := by rw [pow_succ']; field_simp
        _ ≤ (2 : ℝ) ^ k * V {ω | b (k + 1) ≤ Y ω} := by gcongr
    have h_top : (∑' _k : ℕ, ENNReal.ofReal (1 / 2 : ℝ)) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact hC_ne_top (top_unique (h_top ▸ (tsum_le_tsum hterm_ge).trans h_tsum))
  exact ⟨𝓗, Eh, X, l, 1, 1, 1, one_pos, one_pos, one_pos, hEh, hX_mem, hl_sv, hl_meas, hl_pos,
    hsum, hnot_C⟩

private lemma potter_tail_rpow_upper {l : ℝ → ℝ} {T p α c₀ : ℝ}
    (hT : 0 < T) (hp : 0 < p) (hα : 0 < α) (hc₀ : 0 < c₀)
    (hpos : ∀ x ≥ T, 0 < l x)
    (hpot : ∀ x ≥ T, ∀ y ≥ T,
      l y / l x ≤ 2 * max ((y / x) ^ (α * p / 2)) ((y / x) ^ (-(α * p / 2))))
    {k : ℕ} (hkT : T ≤ (2 : ℝ) ^ k)
    {u : ℝ} (hu_lo : T ^ α < u) (hu_hi : u ≤ c₀ * (2 : ℝ) ^ ((k : ℝ) * α)) :
    u ^ p * l (u ^ (1 / α)) ≤
      max 2 (2 * c₀ ^ (3 * p / 2)) * ((2 : ℝ) ^ ((k : ℝ) * α * p) * l ((2 : ℝ) ^ k)) := by
  let x : ℝ := (2 : ℝ) ^ k
  have hx_pos : 0 < x := by positivity
  have hu_pos : 0 < u := (Real.rpow_pos_of_pos hT α).trans hu_lo
  let y : ℝ := u ^ (1 / α)
  have hyT : T ≤ y := by
    rw [show T = (T ^ α) ^ (1 / α) by
      rw [← Real.rpow_mul hT.le, mul_one_div_cancel hα.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hT α).le hu_lo.le (one_div_pos.mpr hα).le
  have hy_pos : 0 < y := hT.trans_le hyT
  have hlx_pos : 0 < l x := hpos x hkT
  rw [show u ^ p = y ^ (α * p) by
        dsimp only [y]
        rw [← Real.rpow_mul hu_pos.le, ← mul_assoc, one_div_mul_cancel hα.ne', one_mul],
    show (2 : ℝ) ^ ((k : ℝ) * α * p) = x ^ (α * p) by
      dsimp only [x]; rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le]; congr 1; ring]
  have h_pot := hpot x hkT y hyT
  set δ : ℝ := α * p / 2
  have hδ : 0 < δ := div_pos (mul_pos hα hp) two_pos
  have hx_δ : x ^ (α * p) = x ^ δ * x ^ δ := by
    rw [← Real.rpow_add hx_pos]; congr 1; dsimp only [δ]; ring
  have hy_δ : y ^ (α * p) = y ^ δ * y ^ δ := by
    rw [← Real.rpow_add hy_pos]; congr 1; dsimp only [δ]; ring
  rcases le_total y x with hyx | hxy
  · rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hy_pos hx_pos) ((div_le_one hx_pos).mpr hyx) hδ,
      Real.rpow_neg (div_pos hy_pos hx_pos).le, ← Real.inv_rpow (div_pos hy_pos hx_pos).le,
      inv_div, Real.div_rpow hx_pos.le hy_pos.le] at h_pot
    have hl_le : y ^ δ * l y ≤ 2 * x ^ δ * l x := by
      have hyδ_pos := Real.rpow_pos_of_pos hy_pos δ
      calc y ^ δ * l y ≤ y ^ δ * (2 * (x ^ δ / y ^ δ) * l x) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hlx_pos).mp h_pot) hyδ_pos.le
        _ = 2 * x ^ δ * l x * (y ^ δ / y ^ δ) := by ring
        _ = 2 * x ^ δ * l x := by rw [div_self hyδ_pos.ne', mul_one]
    have h2_le : y ^ (α * p) * l y ≤ 2 * (x ^ (α * p) * l x) := by
      calc y ^ (α * p) * l y = y ^ δ * (y ^ δ * l y) := by rw [hy_δ]; ring
        _ ≤ x ^ δ * (2 * x ^ δ * l x) :=
            mul_le_mul (Real.rpow_le_rpow hy_pos.le hyx hδ.le) hl_le
              (mul_nonneg (Real.rpow_pos_of_pos hy_pos δ).le (hpos y hyT).le) (by positivity)
        _ = 2 * (x ^ (α * p) * l x) := by rw [hx_δ]; ring
    exact h2_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hx_pos).mpr hxy) hδ,
      Real.div_rpow hy_pos.le hx_pos.le] at h_pot
    have hl_le : x ^ δ * l y ≤ 2 * y ^ δ * l x := by
      have hxδ_pos := Real.rpow_pos_of_pos hx_pos δ
      calc x ^ δ * l y ≤ x ^ δ * (2 * (y ^ δ / x ^ δ) * l x) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hlx_pos).mp h_pot) hxδ_pos.le
        _ = 2 * y ^ δ * l x * (x ^ δ / x ^ δ) := by ring
        _ = 2 * y ^ δ * l x := by rw [div_self hxδ_pos.ne', mul_one]
    have hy_le_c0 : y ≤ c₀ ^ (1 / α) * x := by
      have hrhs : c₀ ^ (1 / α) * x = (c₀ * (2 : ℝ) ^ ((k : ℝ) * α)) ^ (1 / α) := by
        rw [Real.mul_rpow hc₀.le (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_mul two_pos.le,
          mul_assoc, mul_one_div_cancel hα.ne', mul_one, Real.rpow_natCast]
      exact hrhs ▸ Real.rpow_le_rpow hu_pos.le hu_hi (one_div_pos.mpr hα).le
    have h_base : (c₀ ^ (1 / α) * x) ^ (3 * α * p / 2) =
        c₀ ^ (3 * p / 2) * x ^ (α * p) * x ^ δ := by
      calc (c₀ ^ (1 / α) * x) ^ (3 * α * p / 2)
          = (c₀ ^ (1 / α)) ^ (3 * α * p / 2) * x ^ (3 * α * p / 2) :=
            Real.mul_rpow (Real.rpow_nonneg hc₀.le _) hx_pos.le
        _ = c₀ ^ (3 * p / 2) * x ^ (α * p + δ) := by
            rw [← Real.rpow_mul hc₀.le]
            congr 2 <;> [field_simp [hα.ne']; (dsimp only [δ]; ring)]
        _ = c₀ ^ (3 * p / 2) * (x ^ (α * p) * x ^ δ) := by rw [Real.rpow_add hx_pos]
        _ = c₀ ^ (3 * p / 2) * x ^ (α * p) * x ^ δ := by ring
    have hc0_le : y ^ (α * p) * l y ≤ 2 * c₀ ^ (3 * p / 2) * (x ^ (α * p) * l x) := by
      have h_mul : x ^ δ * (y ^ (α * p) * l y) ≤
          x ^ δ * (2 * c₀ ^ (3 * p / 2) * (x ^ (α * p) * l x)) := by
        calc x ^ δ * (y ^ (α * p) * l y) = y ^ (α * p) * (x ^ δ * l y) := by ring
          _ ≤ y ^ (α * p) * (2 * y ^ δ * l x) := by gcongr
          _ = 2 * y ^ (3 * α * p / 2) * l x := by
              rw [show y ^ (α * p) * (2 * y ^ δ * l x) = 2 * (y ^ (α * p) * y ^ δ) * l x by ring,
                ← Real.rpow_add hy_pos, show α * p + δ = 3 * α * p / 2 by dsimp only [δ]; ring]
          _ ≤ 2 * (c₀ ^ (1 / α) * x) ^ (3 * α * p / 2) * l x := by gcongr
          _ = x ^ δ * (2 * c₀ ^ (3 * p / 2) * (x ^ (α * p) * l x)) := by rw [h_base]; ring
      exact le_of_mul_le_mul_left h_mul (Real.rpow_pos_of_pos hx_pos δ)
    exact hc0_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma dyadic_summable_of_pnat_summable {Ω : Type*} {V : Set Ω → ℝ}
    (hV_mono : ∀ ⦃A B : Set Ω⦄, A ⊆ B → V A ≤ V B) (hV_nn : ∀ A : Set Ω, 0 ≤ V A)
    {X : Ω → ℝ} {l : ℝ → ℝ} {p α c₀ : ℝ}
    (hα : 0 < α) (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x) (hc₀ : 0 < c₀)
    (hsum : Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - 1) * l (n : ℝ) * V {ω | c₀ * (n : ℝ) ^ α < |X ω|})) :
    Summable (fun k : ℕ ↦
      (2 : ℝ) ^ ((k : ℝ) * α * p) * l ((2 : ℝ) ^ k) *
        V {ω | c₀ * (2 : ℝ) ^ ((k : ℝ) * α) < |X ω|}) := by
  classical
  obtain ⟨c₁, hc₁, _, _, hratio⟩ := hl.dyadic_ratio_bounds hl_meas hl_pos
  let c_exp : ℝ := min 1 ((2 : ℝ) ^ (α * p - 1))
  have hc_exp : 0 < c_exp := lt_min one_pos (Real.rpow_pos_of_pos two_pos _)
  let f_term : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ (α * p - 1) * l (n : ℝ) * V {ω | c₀ * (n : ℝ) ^ α < |X ω|}
  have hf_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ f_term n := fun n hn ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (hl_pos (n : ℝ) (by exact_mod_cast hn)).le) (hV_nn _)
  let g_succ : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ ((k : ℝ) * α * p) * l ((2 : ℝ) ^ k) *
      V {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|}
  have hg_succ_sum : Summable g_succ := by
    refine summable_of_sum_le
      (c := (c₁ * c_exp)⁻¹ * ∑' n : ℕ+, f_term (n : ℕ)) (fun k ↦
        mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
          (hl_pos ((2 : ℝ) ^ k) (by positivity)).le) (hV_nn _)) fun s ↦ ?_
    let S_nat : Finset ℕ := s.biUnion fun k ↦ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ)
    let S_pnat : Finset ℕ+ := S_nat.preimage PNat.val PNat.coe_injective.injOn
    have hS_pnat_img : S_pnat.image PNat.val = S_nat := by
      rw [Finset.image_preimage]; ext m
      simp only [Finset.mem_filter, Set.mem_range, and_iff_left_iff_imp]
      intro hm; obtain ⟨k, _, hmk⟩ := Finset.mem_biUnion.mp hm
      exact ⟨⟨m, Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hmk).1⟩, rfl⟩
    have hblock_lo : ∀ k : ℕ, (c₁ * c_exp) * g_succ k ≤
        ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), f_term n := fun k ↦ by
      have hcard : (Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ)).card = 2 ^ k := by
        rw [Nat.card_Ico, pow_succ']; omega
      have hterm : ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
          (c_exp * (2 : ℝ) ^ ((k : ℝ) * (α * p - 1))) * (c₁ * l ((2 : ℝ) ^ k)) *
            V {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|} ≤ f_term n := fun n hn ↦ by
        obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.one_le_two_pow.trans hn_lo
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h_l := ((hratio k).2 n hn).1
        have h_V : V {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|} ≤
            V {ω | c₀ * (n : ℝ) ^ α < |X ω|} :=
          hV_mono fun ω hω ↦ by
            dsimp only [Set.mem_ofPred_eq] at hω ⊢
            have h_lhs : (n : ℝ) ^ α ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) := by
              rw [show (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) = ((2 : ℝ) ^ (k + 1)) ^ α by
                rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul two_pos.le]]
              exact Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn_hi.le) hα.le
            nlinarith
        have h_exp := (dyadic_block_rpow_bounds (α * p - 1) hn).1
        have hV_nn' := hV_nn {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|}
        have hl_nn := (hl_pos ((2 : ℝ) ^ k) h2k_pos).le
        have h_cexp_nn : 0 ≤ c_exp * (2 : ℝ) ^ ((k : ℝ) * (α * p - 1)) := by positivity
        have hn_prod_nn : 0 ≤ (n : ℝ) ^ (α * p - 1) * l (n : ℝ) :=
          mul_nonneg (Real.rpow_nonneg hn_pos.le _) (hl_pos (n : ℝ) hn_pos).le
        dsimp only [f_term]; gcongr
      have h2k_eq : (2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) * (α * p - 1)) =
          (2 : ℝ) ^ ((k : ℝ) * α * p) := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add two_pos]; congr 1; ring
      calc (c₁ * c_exp) * g_succ k
          = ((2 : ℝ) ^ k) * ((c_exp * (2 : ℝ) ^ ((k : ℝ) * (α * p - 1))) *
              (c₁ * l ((2 : ℝ) ^ k)) *
              V {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|}) := by
            dsimp only [g_succ]
            rw [← mul_assoc (c₁ * c_exp), mul_comm (c₁ * c_exp), ← h2k_eq]; ring
        _ = ∑ _n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
              (c_exp * (2 : ℝ) ^ ((k : ℝ) * (α * p - 1))) * (c₁ * l ((2 : ℝ) ^ k)) *
                V {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|} := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), f_term n := Finset.sum_le_sum hterm
    have hdisj_s : (s : Set ℕ).PairwiseDisjoint
        fun k ↦ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ) :=
      fun i _ j _ hij ↦ dyadic_blocks_pairwiseDisjoint (max i j + 1)
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hij
    have h1 : (c₁ * c_exp) * ∑ k ∈ s, g_succ k ≤ ∑' n : ℕ+, f_term (n : ℕ) := by
      calc (c₁ * c_exp) * ∑ k ∈ s, g_succ k
          = ∑ k ∈ s, (c₁ * c_exp) * g_succ k := Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ s, ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), f_term n :=
            Finset.sum_le_sum fun k _ ↦ hblock_lo k
        _ = ∑ n ∈ S_nat, f_term n := (Finset.sum_biUnion hdisj_s).symm
        _ = ∑ n ∈ S_pnat, f_term (n : ℕ) := by
            rw [← hS_pnat_img, Finset.sum_image fun _ _ _ _ h ↦ PNat.coe_injective h]
        _ ≤ ∑' n : ℕ+, f_term (n : ℕ) := hsum.sum_le_tsum S_pnat fun n _ ↦ hf_nn (n : ℕ) n.pos
    calc ∑ k ∈ s, g_succ k
        = (c₁ * c_exp)⁻¹ * ((c₁ * c_exp) * ∑ k ∈ s, g_succ k) := by
          field_simp [(mul_pos hc₁ hc_exp).ne']
      _ ≤ (c₁ * c_exp)⁻¹ * ∑' n : ℕ+, f_term (n : ℕ) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_pos hc₁ hc_exp).le)
  have hr_pos : 0 < |α * p| + 1 := by positivity
  obtain ⟨T, hT, _, hpot⟩ := hl.exists_potter_bound hl_meas one_lt_two hr_pos
  obtain ⟨K_l, hK_l⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop T)
  let q : ℕ → ℝ := fun k ↦ l ((2 : ℝ) ^ (k + 1)) / l ((2 : ℝ) ^ k)
  let C_l : ℝ := max (2 * (2 : ℝ) ^ (|α * p| + 1))
    ((Finset.range (K_l + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K_l)⟩ q)
  have hl_step : ∀ k : ℕ, l ((2 : ℝ) ^ (k + 1)) ≤ C_l * l ((2 : ℝ) ^ k) := fun k ↦ by
    have hlk_pos : 0 < l ((2 : ℝ) ^ k) := hl_pos _ (by positivity)
    by_cases hk : K_l ≤ k
    · have hp_k := hpot ((2 : ℝ) ^ k) (hK_l k hk) ((2 : ℝ) ^ (k + 1))
        ((hK_l k hk).trans (pow_le_pow_right₀ one_le_two (Nat.le_succ k)))
      have hdiv : (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ k = 2 := by
        rw [pow_succ', mul_div_cancel_right₀ _ (pow_pos two_pos k).ne']
      rw [hdiv, Asymptotics.max_rpow_eq_of_one_le one_le_two hr_pos] at hp_k
      exact ((div_le_iff₀ hlk_pos).mp hp_k).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hlk_pos.le)
    · have hmem : k ∈ Finset.range (K_l + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.lt_of_not_le hk))
      exact (div_le_iff₀ hlk_pos).mp ((Finset.le_sup' q hmem).trans (le_max_right _ _))
  have h_shift : Summable (fun k : ℕ ↦
      (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α * p) * l ((2 : ℝ) ^ (k + 1)) *
        V {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|}) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg (by positivity)
      (hl_pos _ (by positivity)).le) (hV_nn _)) (fun k ↦ ?_)
      (hg_succ_sum.mul_left ((2 : ℝ) ^ (α * p) * C_l))
    have hpow_eq : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α * p) =
        (2 : ℝ) ^ (α * p) * (2 : ℝ) ^ ((k : ℝ) * α * p) := by
      rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_add two_pos]; congr 1; ring
    have hl_s := hl_step k
    have hV_nn' := hV_nn {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|}
    dsimp only [g_succ]
    calc (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α * p) * l ((2 : ℝ) ^ (k + 1)) *
          V {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|}
        ≤ ((2 : ℝ) ^ (α * p) * (2 : ℝ) ^ ((k : ℝ) * α * p)) * (C_l * l ((2 : ℝ) ^ k)) *
            V {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|} := by
          rw [hpow_eq]; gcongr
      _ = ((2 : ℝ) ^ (α * p) * C_l) * ((2 : ℝ) ^ ((k : ℝ) * α * p) * l ((2 : ℝ) ^ k) *
            V {ω | c₀ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) < |X ω|}) := by ring
  exact (summable_nat_add_iff 1).mp h_shift

/-- Sharp reverse implication from the weighted integer tail series to Choquet integrability,
assuming local boundedness near `0+`. -/
theorem lemma3_2_i_mpr_of_bddAbove {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : Ω → ℝ} {l : ℝ → ℝ} {p α c₀ : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh)
    (hp : 0 < p) (hα : 0 < α)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hc₀ : 0 < c₀)
    (hsum : Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - 1) * l (n : ℝ) *
        ProbabilityTheory.pengUpperCapacity 𝓗 Eh
          {ω | c₀ * (n : ℝ) ^ α < |X ω|}))
    (hbdd : ∀ R > (0 : ℝ),
      BddAbove ((fun u : ℝ ↦ u ^ p * l (u ^ (1 / α))) '' Set.Ioc 0 R)) :
    ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))) := by
  let V := ProbabilityTheory.pengUpperCapacity 𝓗 Eh
  let Y : Ω → ℝ := fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))
  have hY_nn : ∀ ω, 0 ≤ Y ω := rpow_mul_slowlyVarying_nonneg X hp hl_pos
  rw [ProbabilityTheory.choquetIntegrable_iff_choquetIntegralPos_ne_top_of_nonneg
    hEh.pengUpperCapacity_univ hY_nn]
  have hdyad_all := dyadic_summable_of_pnat_summable
    (fun _ _ h ↦ hEh.pengUpperCapacity_mono h) hEh.pengUpperCapacity_nonneg hα hl hl_meas hl_pos
    hc₀ hsum
  have hap : 0 < α * p := mul_pos hα hp
  obtain ⟨T, hT, M, hpos, hpot, hgrowth⟩ := exists_potter_step_growth hl hl_meas one_lt_two hap
  obtain ⟨B₀', hB₀'⟩ := hbdd (T ^ α) (Real.rpow_pos_of_pos hT α)
  let B₀ : ℝ := max B₀' 0
  have hB₀_bound : ∀ u : ℝ, 0 ≤ u → u ≤ T ^ α → u ^ p * l (u ^ (1 / α)) ≤ B₀ := fun u hu0 huT ↦ by
    rcases hu0.eq_or_lt with rfl | hu_pos
    · rw [Real.zero_rpow hp.ne', zero_mul]; exact le_max_right B₀' 0
    · exact (hB₀' ⟨u, ⟨hu_pos, huT⟩, rfl⟩).trans (le_max_left B₀' 0)
  let C₄ : ℝ := max 2 (2 * c₀ ^ (3 * p / 2))
  have hC₄_pos : 0 < C₄ := lt_of_lt_of_le two_pos (le_max_left _ _)
  have hpow2_top : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hpow2_top.eventually_ge_atTop T)
  have hgrowth_top : Filter.Tendsto
      (fun k : ℕ ↦ C₄ * ((2 : ℝ) ^ ((k : ℝ) * α * p) * l ((2 : ℝ) ^ k)))
      Filter.atTop Filter.atTop :=
    (((hl.tendsto_rpow_mul_atTop hl_meas hap).comp hpow2_top).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [show ((2 : ℝ) ^ k) ^ (α * p) = (2 : ℝ) ^ ((k : ℝ) * α * p) by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le, mul_assoc]]).const_mul_atTop
      hC₄_pos
  obtain ⟨K₃, hK₃⟩ := Filter.eventually_atTop.mp (hgrowth_top.eventually_gt_atTop B₀)
  let K₀ : ℕ := max K₁ K₃
  have hK₀_T : ∀ k ≥ K₀, T ≤ (2 : ℝ) ^ k := fun k hk ↦ hK₁ k ((le_max_left K₁ K₃).trans hk)
  have hK₀_B : B₀ < C₄ * ((2 : ℝ) ^ ((K₀ : ℝ) * α * p) * l ((2 : ℝ) ^ K₀)) :=
    hK₃ K₀ (le_max_right K₁ K₃)
  let k_seq : ℕ → ℕ := fun m ↦ K₀ + (M : ℕ) * m
  let b : ℕ → ℝ := fun m ↦
    C₄ * ((2 : ℝ) ^ ((k_seq m : ℝ) * (α * p)) * l ((2 : ℝ) ^ k_seq m))
  obtain ⟨hb_step, hb_pos, hb_mono, hb_top⟩ :=
    geometric_step_seq_props (M : ℕ) one_lt_two hpos
      (fun k hk ↦ by simpa only [mul_assoc] using hgrowth k hk) K₀ hK₀_T hC₄_pos
  change ∀ m : ℕ, 2 * b m ≤ b (m + 1) at hb_step
  change ∀ m : ℕ, 0 < b m at hb_pos
  change StrictMono b at hb_mono
  change Filter.Tendsto b Filter.atTop Filter.atTop at hb_top
  have hb_ge0 : ∀ m : ℕ, b 0 ≤ b m := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih => linarith [ih, hb_step m, hb_pos m]
  have hC_choquet : ProbabilityTheory.choquetIntegralPos V Y ≤
      ENNReal.ofReal (b 0 * V Set.univ) +
        ∑' k : ℕ, ENNReal.ofReal ((b (k + 1) - b k) * V {ω | b k < Y ω}) :=
    ProbabilityTheory.choquetIntegralPos_le_tsum_ofReal_mul
      (fun _ _ h ↦ hEh.pengUpperCapacity_mono h) hEh.pengUpperCapacity_nonneg Y
      (hb_pos 0).le hb_mono hb_top
  let C₅ : ℝ := 2 * (2 : ℝ) ^ (((M : ℕ) : ℝ) * (3 * α * p / 2))
  have hb_upper_step : ∀ m : ℕ, b (m + 1) ≤ C₅ * b m := fun m ↦ by
    have hxT : T ≤ (2 : ℝ) ^ k_seq m := hK₀_T _ (Nat.le_add_right K₀ _)
    have hyT : T ≤ (2 : ℝ) ^ k_seq (m + 1) := hxT.trans (pow_le_pow_right₀ one_le_two
      (Nat.add_le_add_left (Nat.mul_le_mul_left (M : ℕ) (Nat.le_succ m)) K₀))
    have hp_m := hpot ((2 : ℝ) ^ k_seq m) hxT ((2 : ℝ) ^ k_seq (m + 1)) hyT
    have hdiv : (2 : ℝ) ^ k_seq (m + 1) / (2 : ℝ) ^ k_seq m = (2 : ℝ) ^ (M : ℕ) := by
      rw [show k_seq (m + 1) = k_seq m + (M : ℕ) by dsimp only [k_seq]; ring, pow_add,
        mul_div_cancel_left₀ _ (pow_pos two_pos _).ne']
    rw [Asymptotics.max_rpow_eq_of_one_le
        (by rw [hdiv]; exact one_le_pow₀ one_le_two) (half_pos hap),
      hdiv, ← Real.rpow_natCast (2 : ℝ) (M : ℕ), ← Real.rpow_mul two_pos.le] at hp_m
    have hl_next : l ((2 : ℝ) ^ k_seq (m + 1)) ≤
        2 * (2 : ℝ) ^ (((M : ℕ) : ℝ) * (α * p / 2)) * l ((2 : ℝ) ^ k_seq m) :=
      (div_le_iff₀ (hpos _ hxT)).mp hp_m
    have hpow_next : (2 : ℝ) ^ ((k_seq (m + 1) : ℝ) * (α * p)) =
        (2 : ℝ) ^ (((M : ℕ) : ℝ) * (α * p)) * (2 : ℝ) ^ ((k_seq m : ℝ) * (α * p)) := by
      rw [show (k_seq (m + 1) : ℝ) * (α * p) =
          ((M : ℕ) : ℝ) * (α * p) + (k_seq m : ℝ) * (α * p) by dsimp only [k_seq]; push_cast; ring,
        Real.rpow_add two_pos]
    have hC5_eq : C₅ = 2 * ((2 : ℝ) ^ (((M : ℕ) : ℝ) * (α * p)) *
        (2 : ℝ) ^ (((M : ℕ) : ℝ) * (α * p / 2))) := by
      dsimp only [C₅]; rw [← Real.rpow_add two_pos]; congr 2; ring
    dsimp only [b]
    calc C₄ * ((2 : ℝ) ^ ((k_seq (m + 1) : ℝ) * (α * p)) * l ((2 : ℝ) ^ k_seq (m + 1)))
        ≤ C₄ * (((2 : ℝ) ^ (((M : ℕ) : ℝ) * (α * p)) * (2 : ℝ) ^ ((k_seq m : ℝ) * (α * p))) *
            (2 * (2 : ℝ) ^ (((M : ℕ) : ℝ) * (α * p / 2)) * l ((2 : ℝ) ^ k_seq m))) := by
          rw [hpow_next]; gcongr
      _ = C₅ * (C₄ * ((2 : ℝ) ^ ((k_seq m : ℝ) * (α * p)) * l ((2 : ℝ) ^ k_seq m))) := by
          rw [hC5_eq]; ring
  have hsub_event : ∀ m : ℕ,
      {ω | b m < Y ω} ⊆ {ω | c₀ * (2 : ℝ) ^ ((k_seq m : ℝ) * α) < |X ω|} := fun m ω hω ↦ by
    by_contra hle
    have hY_le : Y ω ≤ b m := by
      rcases le_or_gt |X ω| (T ^ α) with hT_le | hT_lt
      · refine (hB₀_bound |X ω| (abs_nonneg _) hT_le).trans ?_
        have hK0_b : B₀ < b 0 := by
          dsimp only [b, k_seq]
          simpa only [Nat.mul_zero, Nat.add_zero, mul_assoc] using hK₀_B
        exact (hK0_b.trans_le (hb_ge0 m)).le
      · have hbm_eq : b m =
            C₄ * ((2 : ℝ) ^ ((k_seq m : ℝ) * α * p) * l ((2 : ℝ) ^ k_seq m)) := by
          dsimp only [b]; rw [mul_assoc]
        rw [hbm_eq]
        exact potter_tail_rpow_upper hT hp hα hc₀ hpos hpot
          (hK₀_T _ (Nat.le_add_right K₀ _)) hT_lt (not_lt.mp hle)
    exact (not_le_of_gt hω) hY_le
  have hsubseq_sum : Summable (fun m : ℕ ↦
      (2 : ℝ) ^ ((k_seq m : ℝ) * (α * p)) * l ((2 : ℝ) ^ k_seq m) *
        V {ω | c₀ * (2 : ℝ) ^ ((k_seq m : ℝ) * α) < |X ω|}) := by
    have hcomp : Summable (fun m : ℕ ↦
        (2 : ℝ) ^ ((k_seq m : ℝ) * α * p) * l ((2 : ℝ) ^ k_seq m) *
          V {ω | c₀ * (2 : ℝ) ^ ((k_seq m : ℝ) * α) < |X ω|}) :=
      hdyad_all.comp_injective fun _ _ h ↦
        Nat.eq_of_mul_eq_mul_left M.pos (Nat.add_left_cancel h)
    exact hcomp.congr fun m ↦ by
      rw [show (k_seq m : ℝ) * α * p = (k_seq m : ℝ) * (α * p) by ring]
  have htail_sum : Summable (fun m : ℕ ↦ (b (m + 1) - b m) * V {ω | b m < Y ω}) := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (sub_nonneg.mpr (hb_mono (Nat.lt_succ_self m)).le)
        (hEh.pengUpperCapacity_nonneg _))
      (fun m ↦ ?_) (hsubseq_sum.mul_left (C₅ * C₄))
    have hV_le := hEh.pengUpperCapacity_mono (hsub_event m)
    have hdiff_le : b (m + 1) - b m ≤ C₅ * b m := by linarith [hb_upper_step m, (hb_pos m).le]
    calc (b (m + 1) - b m) * V {ω | b m < Y ω}
        ≤ (C₅ * b m) * V {ω | c₀ * (2 : ℝ) ^ ((k_seq m : ℝ) * α) < |X ω|} :=
          mul_le_mul hdiff_le hV_le (hEh.pengUpperCapacity_nonneg _)
            (mul_nonneg (by positivity) (hb_pos m).le)
      _ = (C₅ * C₄) * ((2 : ℝ) ^ ((k_seq m : ℝ) * (α * p)) * l ((2 : ℝ) ^ k_seq m) *
            V {ω | c₀ * (2 : ℝ) ^ ((k_seq m : ℝ) * α) < |X ω|}) := by dsimp only [b]; ring
  have htsum_le : ∑' m : ℕ, ENNReal.ofReal ((b (m + 1) - b m) * V {ω | b m < Y ω}) ≤
      ENNReal.ofReal (∑' m : ℕ, (b (m + 1) - b m) * V {ω | b m < Y ω}) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦
      mul_nonneg (sub_nonneg.mpr (hb_mono (Nat.lt_succ_self m)).le)
        (hEh.pengUpperCapacity_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (htail_sum.sum_le_tsum s fun m _ ↦
      mul_nonneg (sub_nonneg.mpr (hb_mono (Nat.lt_succ_self m)).le)
        (hEh.pengUpperCapacity_nonneg _))
  exact (lt_of_le_of_lt (hC_choquet.trans (add_le_add le_rfl htsum_le))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)).ne

/-- Sharp equivalence between Choquet integrability and weighted tail-series summability assuming
local boundedness near `0+`. -/
theorem lemma3_2_i_iff_of_bddAbove {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : Ω → ℝ} {l : ℝ → ℝ} {p α c₀ : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh)
    (hp : 0 < p) (hα : 0 < α)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hc₀ : 0 < c₀)
    (hbdd : ∀ R > (0 : ℝ),
      BddAbove ((fun u : ℝ ↦ u ^ p * l (u ^ (1 / α))) '' Set.Ioc 0 R)) :
    ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
        (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))) ↔
      Summable (fun n : ℕ+ ↦
        (n : ℝ) ^ (α * p - 1) * l (n : ℝ) *
          ProbabilityTheory.pengUpperCapacity 𝓗 Eh
            {ω | c₀ * (n : ℝ) ^ α < |X ω|}) :=
  ⟨fun hC ↦ lemma3_2_i_mp hEh hp hα hl hl_meas hl_pos hC hc₀,
    fun hsum ↦ lemma3_2_i_mpr_of_bddAbove hEh hp hα hl hl_meas hl_pos hc₀ hsum hbdd⟩

end Lemma32

end Papers.arxiv_2312_08781
