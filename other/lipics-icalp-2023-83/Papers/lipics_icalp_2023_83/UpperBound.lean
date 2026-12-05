module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer and Michael Whitmeyer,
   "Searching for Regularity in Bounded Functions", lipics-icalp-2023-83, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.83. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2023_83.Defs
public import Papers.lipics_icalp_2023_83.SubspaceFourier
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Upper Bound on Regularity Codimension

This module formalizes Section 3 of Iyer and Whitmeyer (*Searching for Regularity in Bounded
Functions*):

- **Claim 20** (`claim20_pigeonhole`): pigeonhole construction of a small signed subset `S ⊆ J \ K`
  cancelling all degree-`(d - 1)` extensions into `S`;
- **Lemma 19** (`lemma19_fourier_small` and `lemma19_literal_counterexample`): iterative basis
  change and coordinate restriction making all degree-`d` Fourier coefficients at most `τ`;
- **Theorem 1** (`theorem1_inductive` and `theorem1_regularityCodim`): upper bound
  `r(f, δ) ≤ n - Ω(n^{1 / d!} (log (n / δ))^{-2})` for bounded degree-`d` functions.
-/

public section

namespace Papers.lipics_icalp_2023_83

open Cslib Cslib.BitString Finset Module
open scoped BigOperators

/-! ### Elementary binomial and logarithm helpers -/

section Helpers

private theorem nat_choose_le_exp_div_pow (a d : ℕ) (hd : 0 < d) :
    (a.choose d : ℝ) ≤ (Real.exp 1 * a / d) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdesc : (a.choose d : ℝ) * (d.factorial : ℝ) ≤ (a : ℝ) ^ d := by
    rw [← Nat.cast_mul, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast Nat.descFactorial_le_pow a d
  have hexp_term : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ (Real.exp 1) ^ d := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (d : ℝ)) (Nat.cast_nonneg d) (d + 1)
    have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    have hsingle := Finset.single_le_sum (f := fun i => (d : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ => by positivity) hmem
    have hexp_eq : Real.exp (d : ℝ) = (Real.exp 1) ^ d := by
      rw [← Real.exp_nat_mul, mul_one]
    exact hsingle.trans (hsum.trans_eq hexp_eq)
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have h1 : (a.choose d : ℝ) ≤ (a : ℝ) ^ d / (d.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    exact hdesc
  have h2 : (1 : ℝ) / (d.factorial : ℝ) ≤ (Real.exp 1 / d) ^ d := by
    rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hd_pos d), one_mul]
    exact (div_le_iff₀ hfac_pos).mp hexp_term
  calc
    (a.choose d : ℝ) ≤ (a : ℝ) ^ d * ((1 : ℝ) / (d.factorial : ℝ)) := by
      simpa [div_eq_mul_inv] using h1
    _ ≤ (a : ℝ) ^ d * (Real.exp 1 / d) ^ d :=
      mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg a) d)
    _ = (Real.exp 1 * a / d) ^ d := by
      rw [← mul_pow]
      congr 1
      ring

private theorem three_mul_le_three_pow {m : ℕ} (hm : 2 ≤ m) : 3 * m ≤ 3 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with h1 | hm2
    · have : m = 1 := by omega
      subst this
      norm_num
    · have ih' := ih hm2
      rw [pow_succ]
      have hge1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
      omega

private theorem two_pow_sub_one_ge {d : ℕ} (hd : 2 ≤ d) : d ≤ 2 ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hd) with h1 | hd2
    · have : d = 1 := by omega
      subst this
      norm_num
    · have ih' := ih hd2
      have hsub : d + 1 - 1 = (d - 1) + 1 := by omega
      rw [hsub, pow_succ]
      have hge1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
      omega

private theorem one_div_le_pow_one_div {x y : ℝ} {d : ℕ} (hd : 1 ≤ d) (hx : 0 ≤ x)
    (hy : 0 < y) (h : x ≤ y ^ d) : x ^ ((1 : ℝ) / d) ≤ y := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hinv_nn : (0 : ℝ) ≤ (1 : ℝ) / d := by positivity
  calc
    x ^ ((1 : ℝ) / d) ≤ (y ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hx h hinv_nn
    _ = y := by
      rw [← Real.rpow_natCast y d, ← Real.rpow_mul hy.le, mul_one_div_cancel hd_pos.ne',
        Real.rpow_one]

private theorem pow_one_div_le_self {x : ℝ} {d : ℕ} (hd : 1 ≤ d) (hx : 1 ≤ x) :
    x ^ ((1 : ℝ) / d) ≤ x := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hle : (1 : ℝ) / d ≤ 1 := div_le_one_of_le₀ hd1 (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le hx hle

private theorem weight_add_of_disjoint {n : ℕ} {β γ : BitString n}
    (hdisj : Disjoint (vecSupport β) (vecSupport γ)) :
    weight (β + γ) = weight β + weight γ := by
  have hu : symmDiff (vecSupport β) (vecSupport γ) = vecSupport β ∪ vecSupport γ := by
    ext i
    simp only [mem_symmDiff, Finset.mem_union]
    by_cases h1 : i ∈ vecSupport β
    · have h2 : i ∉ vecSupport γ := Finset.disjoint_left.mp hdisj h1
      simp only [h1, h2, not_false_eq_true, and_self, or_false, true_or]
    · by_cases h2 : i ∈ vecSupport γ <;> simp only [h1, h2, not_false_eq_true, and_self,
        false_and, or_false, or_true]
  rw [← card_vecSupport, vecSupport_add, hu, Finset.card_union_of_disjoint hdisj,
    card_vecSupport, card_vecSupport]

private theorem mem_filter_coordSubspace_mp {n : ℕ} {S : Finset (Fin n)}
    {d : DecidablePred fun x : BitString n => ∀ i, i ∉ S → x i = false}
    {β : BitString n} (hβ : β ∈ @Finset.filter _ _ d Finset.univ) :
    β ∈ coordSubspace S :=
  ((@Finset.mem_filter (BitString n) _ d Finset.univ β).mp hβ).2

private theorem mem_filter_coordSubspace_mpr {n : ℕ} {S : Finset (Fin n)}
    {d : DecidablePred fun x : BitString n => ∀ i, i ∉ S → x i = false}
    {β : BitString n} (hβ : β ∈ coordSubspace S) :
    β ∈ @Finset.filter _ _ d Finset.univ :=
  (@Finset.mem_filter (BitString n) _ d Finset.univ β).mpr ⟨Finset.mem_univ β, hβ⟩

end Helpers

/-! ### Claim 20: Pigeonhole Principle -/

section Claim20

private theorem card_even_powerset {α : Type*} (T : Finset α)
    (hne : T.Nonempty) :
    #(T.powerset.filter fun U => Even #U) = 2 ^ (#T - 1) := by
  classical
  obtain ⟨t₀, ht₀⟩ := hne
  let E := T.powerset.filter fun U => Even #U
  let O := T.powerset.filter fun U => ¬ Even #U
  let toggle : Finset α → Finset α := fun U => if t₀ ∈ U then U.erase t₀ else insert t₀ U
  have htoggle_mem : ∀ U ∈ T.powerset, toggle U ∈ T.powerset := by
    intro U hU
    rw [Finset.mem_powerset] at hU ⊢
    dsimp only [toggle]
    split_ifs with h
    · exact (Finset.erase_subset t₀ U).trans hU
    · exact Finset.insert_subset_iff.mpr ⟨ht₀, hU⟩
  have htoggle_inv : ∀ U, toggle (toggle U) = U := by
    intro U
    dsimp only [toggle]
    split_ifs with h h1 h2
    · exact absurd h1 (Finset.notMem_erase t₀ U)
    · exact Finset.insert_erase h
    · exact Finset.erase_insert h
    · exact absurd (Finset.mem_insert_self t₀ U) h2
  have htoggle_parity : ∀ U, Even #(toggle U) ↔ ¬ Even #U := by
    intro U
    dsimp only [toggle]
    split_ifs with h
    · have hcard := Finset.card_erase_add_one h
      rw [← hcard, Nat.even_add_one, not_not]
    · rw [Finset.card_insert_of_notMem h, Nat.even_add_one]
  have heqEO : #E = #O := by
    refine Finset.card_bij (fun U _ => toggle U) ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_filter] at hU ⊢
      refine ⟨htoggle_mem U hU.1, ?_⟩
      rw [htoggle_parity]
      exact not_not.mpr hU.2
    · intro U₁ _ U₂ _ h
      have := congrArg toggle h
      rwa [htoggle_inv, htoggle_inv] at this
    · intro U hU
      rw [Finset.mem_filter] at hU
      exact ⟨toggle U, Finset.mem_filter.mpr ⟨htoggle_mem U hU.1, (htoggle_parity U).mpr hU.2⟩,
        htoggle_inv U⟩
  have hsum : #E + #O = 2 ^ #T := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_powerset]
  have hT_pos : 1 ≤ #T := Finset.card_pos.mpr ⟨t₀, ht₀⟩
  have hpow : 2 ^ #T = 2 * 2 ^ (#T - 1) := by
    conv_lhs => rw [show #T = (#T - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow] at hsum
  change #E = 2 ^ (#T - 1)
  rw [← heqEO, ← two_mul] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) hsum

private theorem card_filter_coordSubspace_weight {n k : ℕ} (K : Finset (Fin n))
    [DecidablePred fun γ : BitString n => γ ∈ coordSubspace K ∧ weight γ = k] :
    #(Finset.univ.filter fun γ : BitString n => γ ∈ coordSubspace K ∧ weight γ = k) =
      (#K).choose k := by
  let S := Finset.univ.filter fun γ : BitString n => γ ∈ coordSubspace K ∧ weight γ = k
  change #S = (#K).choose k
  rw [← Finset.card_powersetCard k K]
  refine Finset.card_bij (fun γ _ => vecSupport γ) ?_ ?_ ?_
  · intro γ hγ
    rw [Finset.mem_filter] at hγ
    rw [Finset.mem_powersetCard]
    exact ⟨mem_coordSubspace_iff_vecSupport_subset.mp hγ.2.1, by simpa using hγ.2.2⟩
  · intro γ₁ _ γ₂ _ h
    have := congrArg ofFinset h
    simpa using this
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    refine ⟨ofFinset A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, vecSupport_ofFinset A⟩
    · rw [mem_coordSubspace_iff_vecSupport_subset, vecSupport_ofFinset]
      exact hA.1
    · rw [← card_vecSupport, vecSupport_ofFinset]
      exact hA.2

/-- **Claim 20 (Pigeonhole Principle)**: Let `f : 𝔽₂ⁿ → [-1, 1]` have degree at most `d ≥ 1`.
For any `K ⊆ J ⊆ [n]` with `⌊C(|K|, d - 1) * log₂(5 / τ)⌋ + 2 ≤ |J \ K|`, there exist
`S ⊆ J \ K` with `2 ≤ |S| ≤ ⌊C(|K|, d - 1) * log₂(5 / τ)⌋ + 2` and signs `z : Fin n → {±1}`
such that for all `γ ∈ span(K)` of weight `d - 1`, `|∑_{j ∈ S} f̂(γ + e_j) z_j| ≤ τ`. -/
theorem claim20_pigeonhole {n d : ℕ} (hd : 1 ≤ d) (f : BitString n → ℝ)
    (hdeg : totalDegree f ≤ d) (hf : ∀ x, |f x| ≤ 1) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (K J : Finset (Fin n)) (_hKJ : K ⊆ J)
    (hroom : Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 2 ≤ #(J \ K)) :
    ∃ (S : Finset (Fin n)) (z : Fin n → ℝ),
      S ⊆ J \ K ∧ 2 ≤ #S ∧
      #S ≤ Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 2 ∧
      (∀ j, z j = 1 ∨ z j = -1) ∧
      ∀ γ ∈ coordSubspace K, weight γ = d - 1 →
        |∑ j ∈ S, vecFourierCoeff f (γ + Pi.single j true) * z j| ≤ τ := by
  classical
  let m : ℕ := Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 2
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hroom
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by rw [hT_card]; omega)
  let evenSubsets : Finset (Finset (Fin n)) := T.powerset.filter fun U => Even #U
  have heven_card : #evenSubsets = 2 ^ (m - 1) := by
    dsimp only [m]
    rw [← hT_card]
    exact card_even_powerset T hT_ne
  let Γ_K : Finset (BitString n) :=
    Finset.univ.filter fun γ => γ ∈ coordSubspace K ∧ weight γ = d - 1
  have hΓ_card : #Γ_K = (#K).choose (d - 1) := card_filter_coordSubspace_weight K
  have hT_disj_K : Disjoint T K :=
    Finset.disjoint_of_subset_left hT_sub Finset.sdiff_disjoint
  let a : Finset (Fin n) → BitString n → ℝ := fun U γ =>
    vecFourierCoeff (coordRestrict f U 0) γ
  have ha_bound : ∀ U γ, |a U γ| ≤ 1 := fun U γ =>
    abs_vecFourierCoeff_le_one (abs_coordRestrict_le_one hf U 0) γ
  have ha_formula : ∀ U ∈ T.powerset, ∀ γ ∈ Γ_K,
      a U γ = vecFourierCoeff f γ + ∑ j ∈ U, vecFourierCoeff f (γ + Pi.single j true) := by
    intro U hU γ hγ
    rw [Finset.mem_powerset] at hU
    rw [Finset.mem_filter] at hγ
    have hUK : Disjoint U K := Finset.disjoint_of_subset_left hU hT_disj_K
    have hγU : γ ∈ coordSubspace Uᶜ := by
      rw [mem_coordSubspace_iff_vecSupport_subset]
      exact (mem_coordSubspace_iff_vecSupport_subset.mp hγ.2.1).trans
        (Finset.subset_compl_iff_disjoint_left.mpr hUK)
    rw [show a U γ = vecFourierCoeff (coordRestrict f U 0) γ from rfl,
      vecFourierCoeff_coordRestrict f U 0 hγU]
    have hchi0 : ∀ β : BitString n, vecChi β (0 : BitString n) = 1 := fun β => by
      simp [vecChi_eq_signVal, dotProduct_zero, show (0 : Bool) = false from rfl]
    simp only [hchi0, mul_one]
    let B_U : Finset (BitString n) :=
      Finset.univ.filter fun x : BitString n => ∀ i, i ∉ U → x i = false
    have hmem_BU : ∀ β, β ∈ B_U ↔ β ∈ coordSubspace U := fun _ => by simp [B_U]
    have h0_mem : (0 : BitString n) ∈ B_U := by
      rw [hmem_BU]; exact (coordSubspace U).zero_mem
    have h1_mem : ∀ j ∈ U, (Pi.single j true : BitString n) ∈ B_U := fun j hj => by
      rw [hmem_BU]; exact single_mem_coordSubspace hj
    have hrest_zero : ∀ β ∈ B_U, β ≠ 0 → (∀ j ∈ U, β ≠ Pi.single j true) →
        vecFourierCoeff f (β + γ) = 0 := by
      intro β hβ hβ0 hβ1
      rw [hmem_BU] at hβ
      have hdisj_supp : Disjoint (vecSupport β) (vecSupport γ) :=
        Finset.disjoint_of_subset_left (mem_coordSubspace_iff_vecSupport_subset.mp hβ)
          (Finset.disjoint_of_subset_right (mem_coordSubspace_iff_vecSupport_subset.mp hγ.2.1) hUK)
      have hwt_add : weight (β + γ) = weight β + weight γ := weight_add_of_disjoint hdisj_supp
      have hwt_beta : 2 ≤ weight β := by
        by_contra hlt
        have hle1 : weight β ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · apply hβ0
          rw [← card_vecSupport, Finset.card_eq_zero] at h0
          simpa [h0] using (ofFinset_vecSupport β).symm
        · rw [← card_vecSupport, Finset.card_eq_one] at h1
          obtain ⟨j, hj⟩ := h1
          have hjU : j ∈ U := (mem_coordSubspace_iff_vecSupport_subset.mp hβ)
            (hj ▸ Finset.mem_singleton_self j)
          apply hβ1 j hjU
          rw [← ofFinset_vecSupport β, hj, ofFinset_singleton]
      have hgt : d < weight (β + γ) := by
        rw [hwt_add, hγ.2.2]
        omega
      exact (totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hdeg) (β + γ) hgt
    let singles : Finset (BitString n) := U.image fun j => Pi.single j true
    have hinj_single : Set.InjOn (fun j : Fin n => (Pi.single j true : BitString n)) U := by
      intro j₁ _ j₂ _ heq
      have := congrArg vecSupport heq
      rw [vecSupport_single, vecSupport_single] at this
      exact Finset.singleton_injective this
    have h0_notin : (0 : BitString n) ∉ singles := by
      intro h0
      rw [Finset.mem_image] at h0
      obtain ⟨j, _, hj0⟩ := h0
      have := congrArg (fun v : BitString n => v j) hj0
      simp [show (0 : Bool) = false from rfl] at this
    have hsub_BU : insert (0 : BitString n) singles ⊆ B_U := by
      intro β hβ
      rw [Finset.mem_insert] at hβ
      rcases hβ with rfl | hβs
      · exact h0_mem
      · rw [Finset.mem_image] at hβs
        obtain ⟨j, hjU, rfl⟩ := hβs
        exact h1_mem j hjU
    trans ∑ β ∈ insert (0 : BitString n) singles, vecFourierCoeff f (β + γ)
    · symm
      refine Finset.sum_subset (fun β hβ => mem_filter_coordSubspace_mpr
        ((hmem_BU β).mp (hsub_BU hβ))) fun β hβ hnot => ?_
      have hβ' : β ∈ B_U := (hmem_BU β).mpr (mem_filter_coordSubspace_mp hβ)
      apply hrest_zero β hβ'
      · intro h0; exact hnot (h0 ▸ Finset.mem_insert_self _ _)
      · intro j hjU h1; exact hnot (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j, hjU, h1.symm⟩))
    · rw [Finset.sum_insert h0_notin, zero_add,
        Finset.sum_image (fun j₁ hj₁ j₂ hj₂ h => hinj_single hj₁ hj₂ h)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm]
  let N_int : ℕ := Nat.floor (2 / τ) + 1
  let bucket : ℝ → ℕ := fun x => Nat.floor ((x + 1) / τ)
  have hbucket_lt : ∀ x, |x| ≤ 1 → bucket x < N_int := by
    intro x hx
    have hle1 : (x + 1) / τ ≤ 2 / τ :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hτ0.le
    have hlt_N : (x + 1) / τ < (Nat.floor (2 / τ) : ℝ) + 1 :=
      hle1.trans_lt (Nat.lt_floor_add_one (2 / τ))
    exact (Nat.floor_lt (div_nonneg (by linarith [(abs_le.mp hx).1]) hτ0.le)).mpr
      (by simpa [N_int] using hlt_N)
  let tag : Finset (Fin n) → (↥Γ_K → Fin N_int) := fun U γ =>
    ⟨bucket (a U γ.1), hbucket_lt (a U γ.1) (ha_bound U γ.1)⟩
  have hcard_lt : Fintype.card (↥Γ_K → Fin N_int) < #evenSubsets := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, heven_card, hΓ_card]
    rcases Nat.eq_zero_or_pos ((#K).choose (d - 1)) with hzero | hpos
    · rw [hzero, pow_zero]
      have hm1 : 1 ≤ m - 1 := by omega
      exact one_lt_pow₀ (by norm_num) (by omega)
    · have hN_lt_5 : (N_int : ℝ) < 5 / τ := by
        have hfl : (Nat.floor (2 / τ) : ℝ) ≤ 2 / τ := Nat.floor_le (by positivity)
        have h1_lt : (1 : ℝ) < 1 / τ := one_lt_one_div hτ0 hτ1
        have hN_cast : (N_int : ℝ) = (Nat.floor (2 / τ) : ℝ) + 1 := by
          dsimp only [N_int]; push_cast; rfl
        have h5 : (5 : ℝ) / τ = 2 / τ + 3 * (1 / τ) := by ring
        linarith
      have hexp_lt : ((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ) < (m - 1 : ℕ) := by
        have hm1 : (m - 1 : ℕ) =
            Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 1 := by
          dsimp only [m]; omega
        rw [hm1, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      rw [← @Nat.cast_lt ℝ]
      push_cast
      calc
        (N_int : ℝ) ^ (#K).choose (d - 1) < (5 / τ) ^ (#K).choose (d - 1) :=
          pow_lt_pow_left₀ hN_lt_5 (by positivity) hpos.ne'
        _ = (2 : ℝ) ^ (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) := by
          rw [← Real.rpow_natCast (5 / τ), mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        _ < (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
        _ = (2 : ℝ) ^ (m - 1) := Real.rpow_natCast 2 (m - 1)
  have hmaps : ∀ U ∈ evenSubsets, tag U ∈ (Finset.univ : Finset (↥Γ_K → Fin N_int)) :=
    fun _ _ => Finset.mem_univ _
  obtain ⟨U, hU, U', hU', hne_U, htag⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simpa [Finset.card_univ] using hcard_lt) hmaps
  have hUpow : U ∈ T.powerset := (Finset.mem_filter.mp hU).1
  have hU'pow : U' ∈ T.powerset := (Finset.mem_filter.mp hU').1
  have hUeven : Even #U := (Finset.mem_filter.mp hU).2
  have hU'even : Even #U' := (Finset.mem_filter.mp hU').2
  have hsymm_sub : symmDiff U U' ⊆ U ∪ U' := fun x hx => by
    rw [Finset.mem_symmDiff] at hx
    rcases hx with h | h <;> simp [h]
  have hdisj_sdiff : Disjoint (U \ U') (U' \ U) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  refine ⟨symmDiff U U', fun j => if j ∈ U then 1 else -1, ?_, ?_, ?_, ?_, ?_⟩
  · exact hsymm_sub.trans
      (Finset.union_subset (Finset.mem_powerset.mp hUpow) (Finset.mem_powerset.mp hU'pow) |>.trans
        hT_sub)
  · have hne_symm : (symmDiff U U').Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, symmDiff_eq_empty] at h
      exact hne_U h
    have heven_symm : Even #(symmDiff U U') := by
      have hcard_eq : #(symmDiff U U') + 2 * #(U ∩ U') = #U + #U' := by
        rw [symmDiff_def, Finset.card_union_of_disjoint hdisj_sdiff]
        have h1 := Finset.card_sdiff_add_card_inter U U'
        have h2 := Finset.card_sdiff_add_card_inter U' U
        rw [Finset.inter_comm U' U] at h2
        omega
      rcases hUeven with ⟨a1, ha1⟩
      rcases hU'even with ⟨a2, ha2⟩
      refine ⟨a1 + a2 - #(U ∩ U'), ?_⟩
      omega
    rcases heven_symm with ⟨k, hk⟩
    have hpos_symm : 0 < #(symmDiff U U') := Finset.card_pos.mpr hne_symm
    omega
  · calc
      #(symmDiff U U') ≤ #(U ∪ U') := Finset.card_le_card hsymm_sub
      _ ≤ #T := Finset.card_le_card
        (Finset.union_subset (Finset.mem_powerset.mp hUpow) (Finset.mem_powerset.mp hU'pow))
      _ = m := hT_card
  · intro j
    by_cases h : j ∈ U <;> simp [h]
  · intro γ hγK hwt
    have hγΓ : γ ∈ Γ_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγK, hwt⟩
    have heq_b : bucket (a U γ) = bucket (a U' γ) := by
      have := congrFun htag ⟨γ, hγΓ⟩
      simpa [tag] using Fin.mk.inj this
    have ha_diff : |a U γ - a U' γ| ≤ τ := by
      have hfl1 : (bucket (a U γ) : ℝ) ≤ (a U γ + 1) / τ ∧
          (a U γ + 1) / τ < (bucket (a U γ) : ℝ) + 1 :=
        ⟨Nat.floor_le (div_nonneg (by linarith [(abs_le.mp (ha_bound U γ)).1]) hτ0.le),
          Nat.lt_floor_add_one _⟩
      have hfl2 : (bucket (a U' γ) : ℝ) ≤ (a U' γ + 1) / τ ∧
          (a U' γ + 1) / τ < (bucket (a U' γ) : ℝ) + 1 :=
        ⟨Nat.floor_le (div_nonneg (by linarith [(abs_le.mp (ha_bound U' γ)).1]) hτ0.le),
          Nat.lt_floor_add_one _⟩
      rw [← heq_b] at hfl2
      have hdiv_lt : |(a U γ - a U' γ) / τ| ≤ 1 := by
        rw [abs_le]
        constructor
        · have : ((a U γ + 1) / τ - (a U' γ + 1) / τ) = (a U γ - a U' γ) / τ := by ring
          linarith
        · have : ((a U γ + 1) / τ - (a U' γ + 1) / τ) = (a U γ - a U' γ) / τ := by ring
          linarith
      rw [abs_div, abs_of_pos hτ0, div_le_one hτ0] at hdiv_lt
      exact hdiv_lt
    have hsum_eq : a U γ - a U' γ =
        ∑ j ∈ symmDiff U U', vecFourierCoeff f (γ + Pi.single j true) *
          (if j ∈ U then (1 : ℝ) else -1) := by
      rw [ha_formula U hUpow γ hγΓ, ha_formula U' hU'pow γ hγΓ]
      have hs1_split : ∑ j ∈ U, vecFourierCoeff f (γ + Pi.single j true) =
          ∑ j ∈ U \ U', vecFourierCoeff f (γ + Pi.single j true) +
            ∑ j ∈ U ∩ U', vecFourierCoeff f (γ + Pi.single j true) := by
        have h := Finset.sum_sdiff (f := fun j => vecFourierCoeff f (γ + Pi.single j true))
          (s₁ := U ∩ U') (s₂ := U) Finset.inter_subset_left
        rw [show U \ (U ∩ U') = U \ U' by ext; simp] at h
        exact h.symm
      have hs2_split : ∑ j ∈ U', vecFourierCoeff f (γ + Pi.single j true) =
          ∑ j ∈ U' \ U, vecFourierCoeff f (γ + Pi.single j true) +
            ∑ j ∈ U ∩ U', vecFourierCoeff f (γ + Pi.single j true) := by
        have h := Finset.sum_sdiff (f := fun j => vecFourierCoeff f (γ + Pi.single j true))
          (s₁ := U ∩ U') (s₂ := U') Finset.inter_subset_right
        rw [show U' \ (U ∩ U') = U' \ U by ext; simp] at h
        exact h.symm
      have hcancel : (vecFourierCoeff f γ + ∑ j ∈ U, vecFourierCoeff f (γ + Pi.single j true)) -
          (vecFourierCoeff f γ + ∑ j ∈ U', vecFourierCoeff f (γ + Pi.single j true)) =
          (∑ j ∈ U \ U', vecFourierCoeff f (γ + Pi.single j true)) -
            (∑ j ∈ U' \ U, vecFourierCoeff f (γ + Pi.single j true)) := by
        rw [hs1_split, hs2_split]
        ring
      rw [hcancel, symmDiff_def, Finset.sum_union hdisj_sdiff]
      have hs1 : ∑ j ∈ U \ U', vecFourierCoeff f (γ + Pi.single j true) *
          (if j ∈ U then (1 : ℝ) else -1) =
          ∑ j ∈ U \ U', vecFourierCoeff f (γ + Pi.single j true) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [(Finset.mem_sdiff.mp hj).1]
      have hs2 : ∑ j ∈ U' \ U, vecFourierCoeff f (γ + Pi.single j true) *
          (if j ∈ U then (1 : ℝ) else -1) =
          -(∑ j ∈ U' \ U, vecFourierCoeff f (γ + Pi.single j true)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [(Finset.mem_sdiff.mp hj).2]
      rw [hs1, hs2]
      ring
    rwa [← hsum_eq]

end Claim20

/-! ### Lemma 19: Fourier-Small Restriction and Literal Counterexample -/

section Lemma19

private def basisFlipEquiv {n : ℕ} (s₀ : Fin n) (J_i : Finset (Fin n)) (hs₀ : s₀ ∉ J_i) :
    BitString n ≃ₗ[Bool] BitString n :=
  let v : BitString n := ofFinset J_i
  have hvs₀ : v s₀ = false := by simp [v, hs₀]
  have happly_s₀ : ∀ x : BitString n, (x + (x s₀) • v) s₀ = x s₀ := fun x => by
    rw [Pi.add_apply, Pi.smul_apply, hvs₀, smul_eq_mul]
    cases x s₀ <;> rfl
  { toFun := fun x => x + (x s₀) • v
    invFun := fun x => x + (x s₀) • v
    left_inv := fun x => by
      dsimp only
      rw [happly_s₀, add_assoc, BitString.add_self, add_zero]
    right_inv := fun x => by
      dsimp only
      rw [happly_s₀, add_assoc, BitString.add_self, add_zero]
    map_add' := fun x y => by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      cases x i <;> cases y i <;> cases x s₀ <;> cases y s₀ <;> cases v i <;> rfl
    map_smul' := fun c x => by
      funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RingHom.id_apply]
      cases c <;> cases x i <;> cases x s₀ <;> cases v i <;> rfl }

private theorem linearAdjoint_basisFlipEquiv {n : ℕ} {s₀ : Fin n} {J_i : Finset (Fin n)}
    (hs₀ : s₀ ∉ J_i) (γ : BitString n) :
    linearAdjoint (basisFlipEquiv s₀ J_i hs₀).toLinearMap γ =
      γ + (ofFinset J_i ⬝ᵥ γ) • Pi.single s₀ true := by
  let M := basisFlipEquiv s₀ J_i hs₀
  funext j
  have hdot := linearAdjoint_dotProduct M.toLinearMap γ (Pi.single j true)
  rw [dotProduct_single] at hdot
  rw [← hdot]
  change γ ⬝ᵥ (Pi.single j true + ((Pi.single j true : BitString n) s₀) • ofFinset J_i) = _
  rw [dotProduct_add, dotProduct_single, dotProduct_smul, smul_eq_mul]
  by_cases hj : j = s₀
  · subst hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    rw [dotProduct_comm]
    cases γ j <;> cases ofFinset J_i ⬝ᵥ γ <;> rfl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_of_ne (Ne.symm hj), Pi.single_eq_of_ne hj, show (0 : Bool) = false from rfl]
    cases γ s₀ <;> cases γ j <;> cases ofFinset J_i ⬝ᵥ γ <;> rfl

private theorem lemma19_step {n d : ℕ} (hd : 1 ≤ d) (f : BitString n → ℝ)
    (hf : ∀ x, |f x| ≤ 1) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (M : BitString n ≃ₗ[Bool] BitString n) (K J : Finset (Fin n)) (hKJ : K ⊆ J)
    (b : BitString n) (hb : b ∈ coordSubspace Jᶜ)
    (hg_deg : totalDegree (coordRestrict (fun x => f (M x)) Jᶜ b) ≤ d)
    (hg_small : ∀ γ ∈ coordSubspace K, weight γ = d →
      |vecFourierCoeff (coordRestrict (fun x => f (M x)) Jᶜ b) γ| ≤ τ)
    (hroom : Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 2 ≤ #(J \ K)) :
    ∃ (M' : BitString n ≃ₗ[Bool] BitString n) (K' J' : Finset (Fin n)) (b' : BitString n),
      K ⊆ K' ∧ #K' = #K + 1 ∧ K' ⊆ J' ∧ J' ⊆ J ∧
      #J - #J' ≤ Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 1 ∧
      b' ∈ coordSubspace J'ᶜ ∧
      totalDegree (coordRestrict (fun x => f (M' x)) J'ᶜ b') ≤ d ∧
      ∀ γ ∈ coordSubspace K', weight γ = d →
        |vecFourierCoeff (coordRestrict (fun x => f (M' x)) J'ᶜ b') γ| ≤ τ := by
  let g : BitString n → ℝ := coordRestrict (fun x => f (M x)) Jᶜ b
  have hg_abs : ∀ x, |g x| ≤ 1 := fun x => hf _
  obtain ⟨S, z, hS_sub, hS_ge2, hS_le, hz_pm, hS_sum⟩ :=
    claim20_pigeonhole hd g hg_deg hg_abs hτ0 hτ1 K J hKJ hroom
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀⟩ := hS_ne
  let z' : Fin n → ℝ := fun j => z s₀ * z j
  have hz'_s₀ : z' s₀ = 1 := by
    rcases hz_pm s₀ with h | h <;> simp [z', h]
  have hz'_pm : ∀ j, z' j = 1 ∨ z' j = -1 := fun j => by
    rcases hz_pm s₀ with h1 | h1 <;> rcases hz_pm j with h2 | h2 <;> simp [z', h1, h2]
  have hz'_sum : ∀ γ ∈ coordSubspace K, weight γ = d - 1 →
      |∑ j ∈ S, vecFourierCoeff g (γ + Pi.single j true) * z' j| ≤ τ := by
    intro γ hγK hwt
    have hmul : ∑ j ∈ S, vecFourierCoeff g (γ + Pi.single j true) * z' j =
        z s₀ * ∑ j ∈ S, vecFourierCoeff g (γ + Pi.single j true) * z j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [z']
      ring
    rw [hmul, abs_mul]
    have habs_z : |z s₀| = 1 := by
      rcases hz_pm s₀ with h | h <;> simp [h]
    rw [habs_z, one_mul]
    exact hS_sum γ hγK hwt
  let J_i : Finset (Fin n) := S.erase s₀
  have hs₀_not_Ji : s₀ ∉ J_i := Finset.notMem_erase s₀ S
  have hJi_sub_S : J_i ⊆ S := Finset.erase_subset s₀ S
  have hJi_sub_J : J_i ⊆ J := hJi_sub_S.trans (hS_sub.trans Finset.sdiff_subset)
  have hJi_disj_K : Disjoint J_i K :=
    Finset.disjoint_of_subset_left hJi_sub_S
      (Finset.disjoint_of_subset_left hS_sub Finset.sdiff_disjoint)
  let M_i := basisFlipEquiv s₀ J_i hs₀_not_Ji
  let b_i : BitString n := fun j => if j ∈ J_i then decide (z' j = -1) else false
  have hb_i_mem : b_i ∈ coordSubspace J_i := fun j hj => by simp [b_i, hj]
  have hchi_bi : ∀ j ∈ J_i, vecChi (Pi.single j true) b_i = z' j := fun j hj => by
    rw [vecChi_eq_signVal, single_dotProduct]
    dsimp only [b_i]
    rw [ite_eq_left_iff.mpr (fun h => absurd hj h)]
    rcases hz'_pm j with h1 | h1
    · rw [h1]; norm_num
    · rw [h1]; norm_num
  let K' : Finset (Fin n) := insert s₀ K
  let J' : Finset (Fin n) := J \ J_i
  let M' : BitString n ≃ₗ[Bool] BitString n := M_i.trans M
  let b' : BitString n := b + b_i
  have hs₀_not_K : s₀ ∉ K := (Finset.mem_sdiff.mp (hS_sub hs₀)).2
  have hs₀_in_J : s₀ ∈ J := (Finset.mem_sdiff.mp (hS_sub hs₀)).1
  have hKJ' : K' ⊆ J' := by
    intro k hk
    rw [Finset.mem_insert] at hk
    rw [Finset.mem_sdiff]
    rcases hk with rfl | hkK
    · exact ⟨hs₀_in_J, hs₀_not_Ji⟩
    · exact ⟨hKJ hkK, Finset.disjoint_right.mp hJi_disj_K hkK⟩
  have hb'_mem : b' ∈ coordSubspace J'ᶜ := by
    intro i hi
    rw [Finset.mem_compl, not_not, Finset.mem_sdiff] at hi
    dsimp only [b']
    rw [Pi.add_apply, mem_coordSubspace.mp hb i (by simpa using hi.1),
      mem_coordSubspace.mp hb_i_mem i hi.2]
    rfl
  let h : BitString n → ℝ := coordRestrict (fun x => g (M_i x)) J_i b_i
  have hh_eq : coordRestrict (fun x => f (M' x)) J'ᶜ b' = h := by
    funext x
    dsimp only [h, g, M', LinearEquiv.trans_apply]
    simp only [coordRestrict_apply]
    congr 2
    funext k
    have hcomp_s₀ : (J'ᶜᶜ.piecewise x b') s₀ = x s₀ := by
      have hs₀_mem : s₀ ∈ J'ᶜᶜ := by
        rw [compl_compl]
        exact Finset.mem_sdiff.mpr ⟨hs₀_in_J, hs₀_not_Ji⟩
      exact Finset.piecewise_eq_of_mem _ _ _ hs₀_mem
    have hcomp_s₀' : (J_iᶜ.piecewise x b_i) s₀ = x s₀ :=
      Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_compl.mpr hs₀_not_Ji)
    change (M_i (J'ᶜᶜ.piecewise x b')) k = (Jᶜᶜ.piecewise (M_i (J_iᶜ.piecewise x b_i)) b) k
    by_cases hkJ : k ∈ J
    · have hkJc : k ∈ Jᶜᶜ := by simpa using hkJ
      rw [Finset.piecewise_eq_of_mem _ _ _ hkJc]
      change (J'ᶜᶜ.piecewise x b' + (J'ᶜᶜ.piecewise x b' s₀) • ofFinset J_i) k =
        (J_iᶜ.piecewise x b_i + (J_iᶜ.piecewise x b_i s₀) • ofFinset J_i) k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcomp_s₀, hcomp_s₀']
      by_cases hkJi : k ∈ J_i
      · have hkJ'c : k ∉ J'ᶜᶜ := by simp [J', hkJi]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hkJ'c, Finset.piecewise_eq_of_notMem _ _ _
          (Finset.mem_compl.not.mpr (not_not.mpr hkJi))]
        have hbk : b k = false := mem_coordSubspace.mp hb k (by simpa using hkJ)
        simp [b', hbk, show (0 : Bool) = false from rfl]
      · have hkJ' : k ∈ J'ᶜᶜ := by simp [J', hkJ, hkJi]
        rw [Finset.piecewise_eq_of_mem _ _ _ hkJ',
          Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_compl.mpr hkJi)]
    · have hkJ'c : k ∉ J'ᶜᶜ := by simp [J', hkJ]
      have hkJc : k ∉ Jᶜᶜ := by simp [hkJ]
      have hkJi : k ∉ J_i := fun hmem => hkJ (hJi_sub_J hmem)
      rw [Finset.piecewise_eq_of_notMem _ _ _ hkJc]
      change (J'ᶜᶜ.piecewise x b' + (J'ᶜᶜ.piecewise x b' s₀) • ofFinset J_i) k = b k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcomp_s₀,
        Finset.piecewise_eq_of_notMem _ _ _ hkJ'c,
        show ofFinset J_i k = false by simp [hkJi]]
      have hxs : x s₀ * false = false := by cases x s₀ <;> rfl
      rw [hxs]
      simp [b', b_i, hkJi, show (false : Bool) = 0 from rfl]
  have hgm_coeff : ∀ γ : BitString n,
      vecFourierCoeff (fun x => g (M_i x)) γ =
        vecFourierCoeff g (γ + (ofFinset J_i ⬝ᵥ γ) • Pi.single s₀ true) := fun γ => by
    rw [vecFourierCoeff_comp_linearEquiv g M_i γ]
    have hsymm : M_i.symm = M_i := rfl
    rw [hsymm, linearAdjoint_basisFlipEquiv hs₀_not_Ji γ]
  have hgm_deg_eq_zero : ∀ γ : BitString n, d + 1 < weight γ →
      vecFourierCoeff (fun x => g (M_i x)) γ = 0 := by
    intro γ hγ
    rw [hgm_coeff]
    have hwt : d < weight (γ + (ofFinset J_i ⬝ᵥ γ) • Pi.single s₀ true) := by
      have hsub : vecSupport γ \ {s₀} ⊆
          vecSupport (γ + (ofFinset J_i ⬝ᵥ γ) • (Pi.single s₀ true : BitString n)) := by
        intro j hj
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
        rw [mem_vecSupport, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj.2, smul_eq_mul]
        have hfalse : ((ofFinset J_i ⬝ᵥ γ) * (0 : Bool)) = false := by
          cases ofFinset J_i ⬝ᵥ γ <;> rfl
        rw [hfalse, show (false : Bool) = 0 from rfl, add_zero]
        exact mem_vecSupport.mp hj.1
      have hcard_sdiff : weight γ - 1 ≤ #(vecSupport γ \ {s₀}) := by
        have hu := Finset.card_le_card (Finset.sdiff_union_self_eq_union (s := vecSupport γ)
          (t := {s₀}) ▸ Finset.subset_union_left : vecSupport γ ⊆ (vecSupport γ \ {s₀}) ∪ {s₀})
        have hle := hu.trans (Finset.card_union_le _ _)
        simp only [Finset.card_singleton, card_vecSupport] at hle ⊢
        omega
      have hcard_le : weight γ - 1 ≤
          weight (γ + (ofFinset J_i ⬝ᵥ γ) • (Pi.single s₀ true : BitString n)) := by
        rw [← card_vecSupport (γ + (ofFinset J_i ⬝ᵥ γ) • (Pi.single s₀ true : BitString n))]
        exact hcard_sdiff.trans (Finset.card_le_card hsub)
      omega
    exact (totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hg_deg) _ hwt
  have hh_deg : totalDegree h ≤ d := by
    rw [totalDegree_le_iff_vecFourierCoeff_eq_zero]
    intro γ hγ
    by_cases hγJi : γ ∈ coordSubspace J_iᶜ
    · rw [show h = coordRestrict (fun x => g (M_i x)) J_i b_i from rfl,
        vecFourierCoeff_coordRestrict _ J_i b_i hγJi]
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hβ_mem : β ∈ coordSubspace J_i :=
        (Finset.mem_filter.mp (by
          convert hβ :
            β ∈ Finset.univ.filter fun x : BitString n => ∀ i, i ∉ J_i → x i = false)).2
      have hdisj : Disjoint (vecSupport β) (vecSupport γ) :=
        disjoint_compl_right.mono (mem_coordSubspace_iff_vecSupport_subset.mp hβ_mem)
          (mem_coordSubspace_iff_vecSupport_subset.mp hγJi)
      have hwt_sum : weight (β + γ) = weight β + weight γ := weight_add_of_disjoint hdisj
      by_cases hβ0 : β = 0
      · subst hβ0
        rw [zero_add, hgm_coeff]
        have hdot0 : ofFinset J_i ⬝ᵥ γ = false := by
          rw [dotProduct]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i ∈ J_i
          · have hγi : γ i = false := mem_coordSubspace.mp hγJi i (by simpa using hi)
            simp [hγi, show (false : Bool) = 0 from rfl]
          · simp [hi, show (false : Bool) = 0 from rfl]
        rw [hdot0, show (false : Bool) = 0 from rfl, zero_smul, add_zero]
        rw [(totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hg_deg) γ hγ, zero_mul]
      · have hβ_pos : 1 ≤ weight β := by
          by_contra h0
          apply hβ0
          have hwt0 : #(vecSupport β) = 0 := by simpa using Nat.lt_one_iff.mp (Nat.not_le.mp h0)
          rw [Finset.card_eq_zero] at hwt0
          simpa [hwt0] using (ofFinset_vecSupport β).symm
        rw [hgm_deg_eq_zero (β + γ) (by omega), zero_mul]
    · exact vecFourierCoeff_coordRestrict_eq_zero _ J_i b_i hγJi
  have hh_small : ∀ γ ∈ coordSubspace K', weight γ = d → |vecFourierCoeff h γ| ≤ τ := by
    intro γ hγK' hwt
    have hJi_disj_K' : Disjoint J_i K' :=
      Finset.disjoint_insert_right.mpr ⟨hs₀_not_Ji, hJi_disj_K⟩
    have hγJi : γ ∈ coordSubspace J_iᶜ := by
      rw [mem_coordSubspace_iff_vecSupport_subset]
      exact (mem_coordSubspace_iff_vecSupport_subset.mp hγK').trans
        (Finset.subset_compl_iff_disjoint_left.mpr hJi_disj_K')
    rw [show h = coordRestrict (fun x => g (M_i x)) J_i b_i from rfl,
      vecFourierCoeff_coordRestrict _ J_i b_i hγJi]
    let B_Ji : Finset (BitString n) :=
      Finset.univ.filter fun x : BitString n => ∀ i, i ∉ J_i → x i = false
    have hmem_BJi : ∀ β, β ∈ B_Ji ↔ β ∈ coordSubspace J_i := fun _ => by simp [B_Ji]
    have hrest_zero : ∀ β ∈ B_Ji, β ≠ 0 → (∀ j ∈ J_i, β ≠ Pi.single j true) →
        vecFourierCoeff (fun x => g (M_i x)) (β + γ) = 0 := by
      intro β hβ hβ0 hβ1
      rw [hmem_BJi] at hβ
      have hdisj : Disjoint (vecSupport β) (vecSupport γ) :=
        disjoint_compl_right.mono (mem_coordSubspace_iff_vecSupport_subset.mp hβ)
          (mem_coordSubspace_iff_vecSupport_subset.mp hγJi)
      have hwt_sum : weight (β + γ) = weight β + weight γ := weight_add_of_disjoint hdisj
      have hwt_beta : 2 ≤ weight β := by
        by_contra hlt
        have hle1 : weight β ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · apply hβ0
          rw [← card_vecSupport, Finset.card_eq_zero] at h0
          simpa [h0] using (ofFinset_vecSupport β).symm
        · rw [← card_vecSupport, Finset.card_eq_one] at h1
          obtain ⟨j, hj⟩ := h1
          have hjJi : j ∈ J_i := (mem_coordSubspace_iff_vecSupport_subset.mp hβ)
            (hj ▸ Finset.mem_singleton_self j)
          apply hβ1 j hjJi
          rw [← ofFinset_vecSupport β, hj, ofFinset_singleton]
      exact hgm_deg_eq_zero (β + γ) (by omega)
    let singles : Finset (BitString n) := J_i.image fun j => Pi.single j true
    have hinj_single : Set.InjOn (fun j : Fin n => (Pi.single j true : BitString n)) J_i := by
      intro j₁ _ j₂ _ heq
      have := congrArg vecSupport heq
      rw [vecSupport_single, vecSupport_single] at this
      exact Finset.singleton_injective this
    have h0_notin : (0 : BitString n) ∉ singles := by
      intro h0
      rw [Finset.mem_image] at h0
      obtain ⟨j, _, hj0⟩ := h0
      have := congrArg (fun v : BitString n => v j) hj0
      simp [show (0 : Bool) = false from rfl] at this
    have hsub_BJi : insert (0 : BitString n) singles ⊆ B_Ji := by
      intro β hβ
      rw [Finset.mem_insert] at hβ
      rcases hβ with rfl | hβs
      · rw [hmem_BJi]; exact (coordSubspace J_i).zero_mem
      · rw [Finset.mem_image] at hβs
        obtain ⟨j, hjJi, rfl⟩ := hβs
        rw [hmem_BJi]; exact single_mem_coordSubspace hjJi
    have hdot_γ : ofFinset J_i ⬝ᵥ γ = false := by
      rw [dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ J_i
      · have hγi : γ i = false := mem_coordSubspace.mp hγJi i (by simpa using hi)
        simp [hγi, show (false : Bool) = 0 from rfl]
      · simp [hi, show (false : Bool) = 0 from rfl]
    have hterm0 : vecFourierCoeff (fun x => g (M_i x)) ((0 : BitString n) + γ) * vecChi 0 b_i =
        vecFourierCoeff g γ := by
      rw [zero_add, hgm_coeff, hdot_γ, show (false : Bool) = 0 from rfl, zero_smul, add_zero,
        vecChi_zero, mul_one]
    have hterm_j : ∀ j ∈ J_i,
        vecFourierCoeff (fun x => g (M_i x)) (Pi.single j true + γ) *
          vecChi (Pi.single j true) b_i =
        vecFourierCoeff g (γ + Pi.single j true + Pi.single s₀ true) * z' j := by
      intro j hj
      rw [hgm_coeff, hchi_bi j hj]
      have hdot_j : ofFinset J_i ⬝ᵥ (Pi.single j true + γ) = true := by
        rw [dotProduct_add, dotProduct_single, hdot_γ, ofFinset_apply, decide_eq_true hj]
        rfl
      have htsmul : (true : Bool) • (Pi.single s₀ true : BitString n) = Pi.single s₀ true :=
        funext fun i => by
          rw [Pi.smul_apply, smul_eq_mul]
          cases (Pi.single s₀ true : BitString n) i <;> rfl
      rw [hdot_j, htsmul, add_comm (Pi.single j true) γ]
    refine le_trans (le_of_eq (congrArg (abs : ℝ → ℝ)
      (a₂ := vecFourierCoeff g γ +
        ∑ j ∈ J_i, vecFourierCoeff g (γ + Pi.single j true + Pi.single s₀ true) * z' j) ?_)) ?_
    · trans vecFourierCoeff (fun x => g (M_i x)) ((0 : BitString n) + γ) * vecChi 0 b_i +
          ∑ j ∈ J_i, vecFourierCoeff (fun x => g (M_i x)) (Pi.single j true + γ) *
            vecChi (Pi.single j true) b_i
      · trans ∑ β ∈ insert (0 : BitString n) singles,
            vecFourierCoeff (fun x => g (M_i x)) (β + γ) * vecChi β b_i
        · symm
          refine Finset.sum_subset (fun β hβ => mem_filter_coordSubspace_mpr
            ((hmem_BJi β).mp (hsub_BJi hβ))) fun β hβ hnot => ?_
          have hβ' : β ∈ B_Ji := (hmem_BJi β).mpr (mem_filter_coordSubspace_mp hβ)
          have h0 : vecFourierCoeff (fun x => g (M_i x)) (β + γ) = 0 := by
            apply hrest_zero β hβ'
            · intro h0; exact hnot (h0 ▸ Finset.mem_insert_self _ _)
            · intro j hjJi h1; exact hnot (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨j, hjJi, h1.symm⟩))
          rw [h0, zero_mul]
        · rw [Finset.sum_insert h0_notin, Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq =>
            hinj_single hj₁ hj₂ heq)]
      · rw [hterm0, Finset.sum_congr rfl hterm_j]
    by_cases hs₀_γ : γ s₀ = false
    · have hγK : γ ∈ coordSubspace K := fun i hi => by
        by_cases his₀ : i = s₀
        · subst his₀; exact hs₀_γ
        · exact mem_coordSubspace.mp hγK' i (by simp [K', hi, his₀])
      have hrest0 : ∀ j ∈ J_i,
          vecFourierCoeff g (γ + Pi.single j true + Pi.single s₀ true) * z' j = 0 := by
        intro j hj
        have hj_not_supp : j ∉ vecSupport γ := by
          rw [mem_vecSupport]
          have hγj : γ j = false := mem_coordSubspace.mp hγJi j (by simpa using hj)
          simp [hγj]
        have hs₀_not_supp : s₀ ∉ vecSupport γ := by
          rw [mem_vecSupport]; simp [hs₀_γ]
        have hjs₀_ne : j ≠ s₀ := fun h => hs₀_not_Ji (h ▸ hj)
        have hwt2 : weight (γ + Pi.single j true + Pi.single s₀ true) = d + 2 := by
          rw [← card_vecSupport, vecSupport_add, vecSupport_add, vecSupport_single,
            vecSupport_single]
          have h1 : symmDiff (vecSupport γ) {j} = insert j (vecSupport γ) := by
            ext i
            simp only [mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            by_cases hi : i = j <;> simp [hi, hj_not_supp]
          have h2 : symmDiff (insert j (vecSupport γ)) {s₀} =
              insert s₀ (insert j (vecSupport γ)) := by
            ext i
            simp only [mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            by_cases hi : i = s₀
            · subst hi; simp [hjs₀_ne.symm, hs₀_not_supp]
            · simp [hi]
          rw [h1, h2, Finset.card_insert_of_notMem (by simp [hjs₀_ne.symm, hs₀_not_supp]),
            Finset.card_insert_of_notMem hj_not_supp, card_vecSupport, hwt]
        rw [(totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hg_deg) _ (by omega), zero_mul]
      rw [Finset.sum_eq_zero hrest0, add_zero]
      exact hg_small γ hγK hwt
    · have hs₀_true : γ s₀ = true := Bool.eq_true_of_not_eq_false hs₀_γ
      let γ₀ : BitString n := γ + Pi.single s₀ true
      have hγ₀K : γ₀ ∈ coordSubspace K := fun i hi => by
        dsimp only [γ₀]
        rw [Pi.add_apply]
        by_cases his₀ : i = s₀
        · subst his₀
          simp [hs₀_true]
          rfl
        · rw [Pi.single_eq_of_ne his₀, mem_coordSubspace.mp hγK' i (by simp [K', hi, his₀])]
          rfl
      have hwt₀ : weight γ₀ = d - 1 := by
        rw [← card_vecSupport, vecSupport_add, vecSupport_single]
        have hs₀_supp : s₀ ∈ vecSupport γ := mem_vecSupport.mpr hs₀_true
        have hsd : symmDiff (vecSupport γ) {s₀} = vecSupport γ \ {s₀} := by
          ext i
          simp only [mem_symmDiff, Finset.mem_singleton, Finset.mem_sdiff]
          by_cases hi : i = s₀ <;> simp [hi, hs₀_supp]
        rw [hsd, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hs₀_supp),
          Finset.card_singleton, card_vecSupport, hwt]
      have hγ_eq : γ = γ₀ + Pi.single s₀ true := by
        simp [γ₀, add_assoc, BitString.add_self]
      have hsum_j : ∀ j ∈ J_i,
          vecFourierCoeff g (γ + Pi.single j true + Pi.single s₀ true) * z' j =
          vecFourierCoeff g (γ₀ + Pi.single j true) * z' j := by
        intro j _
        congr 2
        dsimp only [γ₀]
        abel
      have hrewrite : vecFourierCoeff g γ +
          ∑ j ∈ J_i, vecFourierCoeff g (γ + Pi.single j true + Pi.single s₀ true) * z' j =
          ∑ j ∈ S, vecFourierCoeff g (γ₀ + Pi.single j true) * z' j := by
        rw [Finset.sum_congr rfl hsum_j]
        have hS_eq : insert s₀ J_i = S := Finset.insert_erase hs₀
        rw [← hS_eq, Finset.sum_insert hs₀_not_Ji, hγ_eq, hz'_s₀, mul_one]
      rw [hrewrite]
      exact hz'_sum γ₀ hγ₀K hwt₀
  refine ⟨M', K', J', b', Finset.subset_insert _ _, Finset.card_insert_of_notMem hs₀_not_K,
    hKJ', Finset.sdiff_subset, ?_, hb'_mem, hh_eq ▸ hh_deg, ?_⟩
  · have hJ_diff : #J - #J' = #J_i := by
      have hle : J_i ⊆ J := hJi_sub_J
      rw [Finset.card_sdiff_of_subset hle]
      have hcard_le : #J_i ≤ #J := Finset.card_le_card hle
      omega
    have hJi_card : #J_i = #S - 1 := Finset.card_erase_of_mem hs₀
    omega
  · intro γ hγK' hwt
    rw [hh_eq]
    exact hh_small γ hγK' hwt

/-- **Lemma 19 (repaired)**: For `1 ≤ d ≤ n`, `τ ∈ (0, 1)`, and `f : 𝔽₂ⁿ → [-1, 1]` of degree at
most `d`, there exist an invertible linear map `M`, a coordinate subset `J` of size at least
`⌊(d / (8e)) * (n / log₂(5 / τ))^{1 / d}⌋`, and `b ∈ span(Jᶜ)` such that `h := (f ∘ M)_{Jᶜ ← b}`
has degree at most `d` and all weight-`d` Fourier coefficients at most `τ` in magnitude. -/
theorem lemma19_fourier_small {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (f : BitString n → ℝ)
    (hdeg : totalDegree f ≤ d) (hf : ∀ x, |f x| ≤ 1) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ (M : BitString n ≃ₗ[Bool] BitString n) (J : Finset (Fin n)) (b : BitString n),
      b ∈ coordSubspace Jᶜ ∧
      Nat.floor (((d : ℝ) / (8 * Real.exp 1)) *
        ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d)) ≤ #J ∧
      totalDegree (coordRestrict (fun x => f (M x)) Jᶜ b) ≤ d ∧
      ∀ γ : BitString n, weight γ = d →
        |vecFourierCoeff (coordRestrict (fun x => f (M x)) Jᶜ b) γ| ≤ τ := by
  have hlog_gt2 : 2 < Real.logb 2 (5 / τ) := by
    have h4_lt : (4 : ℝ) < 5 / τ := by
      rw [lt_div_iff₀ hτ0]
      linarith
    have h2 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
      simp [Real.logb_self_eq_one]
    conv_lhs => rw [← h2]
    exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4) h4_lt
  have hlog_pos : 0 < Real.logb 2 (5 / τ) := by linarith
  let x_target : ℝ := ((d : ℝ) / (8 * Real.exp 1)) *
    ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d)
  by_cases hsmall : x_target < d
  · have hle_univ : d - 1 ≤ #(Finset.univ : Finset (Fin n)) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Nat.sub_le d 1).trans hdn
    obtain ⟨K, -, hK_card⟩ := Finset.exists_subset_card_eq hle_univ
    refine ⟨LinearEquiv.refl Bool (BitString n), K, 0, (coordSubspace Kᶜ).zero_mem, ?_, ?_, ?_⟩
    · have hfl_lt : (Nat.floor x_target : ℝ) < d := (Nat.floor_le (by positivity)).trans_lt hsmall
      have hfl_nat : Nat.floor x_target < d := by exact_mod_cast hfl_lt
      have : Nat.floor x_target ≤ d - 1 := Nat.le_pred_of_lt hfl_nat
      simpa [x_target, hK_card] using this
    · simpa using (totalDegree_coordRestrict_le f Kᶜ 0).trans hdeg
    · intro γ hwt
      by_cases hγK : γ ∈ coordSubspace K
      · exfalso
        have hle : #(vecSupport γ) ≤ #K :=
          Finset.card_le_card (mem_coordSubspace_iff_vecSupport_subset.mp hγK)
        rw [card_vecSupport, hwt, hK_card] at hle
        omega
      · have hzero := vecFourierCoeff_coordRestrict_eq_zero f Kᶜ 0 (by simpa using hγK)
        simpa [hzero] using hτ0.le
  · push Not at hsmall
    let m_end : ℕ := Nat.ceil x_target
    have hm_ge_d : d ≤ m_end := by
      have : (d : ℝ) ≤ m_end := hsmall.trans (Nat.le_ceil x_target)
      exact_mod_cast this
    have hn_ge : 2 * (8 * Real.exp 1) ^ d < (n : ℝ) := by
      have h8e_le : 8 * Real.exp 1 ≤ ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d) := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        have h1 : (d : ℝ) ≤ ((d : ℝ) / (8 * Real.exp 1)) *
            ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d) := hsmall
        have h2 : (8 * Real.exp 1) * (d : ℝ) ≤ (d : ℝ) *
            ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d) := by
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * Real.exp 1)
          have hne8 : (8 * Real.exp 1 : ℝ) ≠ 0 := by positivity
          calc
            8 * Real.exp 1 * (d : ℝ) ≤
                8 * Real.exp 1 * ((d : ℝ) / (8 * Real.exp 1) *
                  ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d)) := hmul
            _ = (d : ℝ) * ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d) := by
                field_simp
        exact le_of_mul_le_mul_right (by linarith) hd_pos
      have hpow : (8 * Real.exp 1) ^ d ≤ (n : ℝ) / Real.logb 2 (5 / τ) := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        calc
          (8 * Real.exp 1) ^ d ≤
              (((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d)) ^ d :=
            pow_le_pow_left₀ (by positivity) h8e_le d
          _ = (n : ℝ) / Real.logb 2 (5 / τ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne',
              Real.rpow_one]
      have hmul : 2 * (8 * Real.exp 1) ^ d < Real.logb 2 (5 / τ) * (8 * Real.exp 1) ^ d :=
        mul_lt_mul_of_pos_right hlog_gt2 (pow_pos (by positivity) d)
      have hmul2 : Real.logb 2 (5 / τ) * (8 * Real.exp 1) ^ d ≤ n := by
        rwa [le_div_iff₀ hlog_pos, mul_comm] at hpow
      exact hmul.trans_le hmul2
    have hx_ge_1 : 1 ≤ x_target := (by exact_mod_cast hd : (1 : ℝ) ≤ d).trans hsmall
    have hm_le_2x : (m_end : ℝ) ≤ ((d : ℝ) / (4 * Real.exp 1)) *
        ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d) := by
      have hceil_le : (m_end : ℝ) ≤ x_target + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2x : x_target + 1 ≤ 2 * x_target := by linarith
      calc
        (m_end : ℝ) ≤ 2 * x_target := hceil_le.trans h2x
        _ = ((d : ℝ) / (4 * Real.exp 1)) *
            ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d) := by
          dsimp only [x_target]
          ring
    have hm_le_quarter : (m_end : ℝ) ≤ (n : ℝ) / 4 := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (5 / τ) := hlog_gt2.le
        have hfrac : ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / (1 : ℕ)) ≤ (n : ℝ) / 2 := by
          rw [Nat.cast_one, div_one, Real.rpow_one]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hlog_ge2
        have h1 : (m_end : ℝ) ≤ (1 / (4 * Real.exp 1)) * ((n : ℝ) / 2) := by
          simpa using hm_le_2x.trans (mul_le_mul_of_nonneg_left hfrac (by positivity))
        have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hcoeff : 1 / (4 * Real.exp 1) * ((n : ℝ) / 2) ≤ (n : ℝ) / 4 := by
          rw [show (1 : ℝ) / (4 * Real.exp 1) * ((n : ℝ) / 2) = (n : ℝ) / (8 * Real.exp 1) by ring]
          exact div_le_div_of_nonneg_left hn0 (by norm_num) (by linarith)
        exact h1.trans hcoeff
      · have hpow_d : (d : ℝ) ^ d ≤ (8 * Real.exp 1) ^ (d * (d - 1)) := by
          have hd_nat : d ≤ 2 ^ (d - 1) := two_pow_sub_one_ge hd2
          have hd_r : (d : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast hd_nat
          have h2_le : (2 : ℝ) ^ (d - 1) ≤ (8 * Real.exp 1) ^ (d - 1) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
          calc
            (d : ℝ) ^ d ≤ ((8 * Real.exp 1) ^ (d - 1)) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg d) (hd_r.trans h2_le) d
            _ = (8 * Real.exp 1) ^ (d * (d - 1)) := by rw [← pow_mul, mul_comm (d - 1) d]
        have hn_sub : (8 * Real.exp 1) ^ (d * (d - 1)) ≤ (n : ℝ) ^ (d - 1) := by
          have h1 : (8 * Real.exp 1) ^ d ≤ (n : ℝ) := by
            have := hn_ge.le
            nlinarith [pow_pos (by positivity : 0 < 8 * Real.exp 1) d]
          calc
            (8 * Real.exp 1) ^ (d * (d - 1)) = ((8 * Real.exp 1) ^ d) ^ (d - 1) := pow_mul _ _ _
            _ ≤ (n : ℝ) ^ (d - 1) := pow_le_pow_left₀ (by positivity) h1 _
        have hde_le : (d : ℝ) / Real.exp 1 ≤ ((n : ℝ) ^ (d - 1)) ^ ((1 : ℝ) / d) := by
          have hdd : ((d : ℝ) / Real.exp 1) ^ d ≤ (n : ℝ) ^ (d - 1) := by
            have hdiv : ((d : ℝ) / Real.exp 1) ^ d ≤ (d : ℝ) ^ d :=
              pow_le_pow_left₀ (by positivity)
                (div_le_self (Nat.cast_nonneg d) (by linarith [Real.exp_one_gt_d9])) d
            exact hdiv.trans (hpow_d.trans hn_sub)
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
          calc
            (d : ℝ) / Real.exp 1 = (((d : ℝ) / Real.exp 1) ^ d) ^ ((1 : ℝ) / d) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                mul_one_div_cancel hd_pos.ne', Real.rpow_one]
            _ ≤ ((n : ℝ) ^ (d - 1)) ^ ((1 : ℝ) / d) :=
              Real.rpow_le_rpow (by positivity) hdd (by positivity)
        have hfrac_le : ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d) ≤
            (n : ℝ) ^ ((1 : ℝ) / d) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          exact div_le_self (Nat.cast_nonneg n) (by linarith)
        have hn_eq : ((n : ℝ) ^ (d - 1)) ^ ((1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / d) = n := by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
          rw [← Real.rpow_natCast (n : ℝ) (d - 1), ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_add hn_pos]
          have hsum : ((d - 1 : ℕ) : ℝ) * ((1 : ℝ) / d) + (1 : ℝ) / d = 1 := by
            rw [Nat.cast_sub hd, Nat.cast_one]
            field_simp
            ring
          rw [hsum, Real.rpow_one]
        calc
          (m_end : ℝ) ≤ ((d : ℝ) / (4 * Real.exp 1)) * (n : ℝ) ^ ((1 : ℝ) / d) :=
            hm_le_2x.trans (mul_le_mul_of_nonneg_left hfrac_le (by positivity))
          _ = (1 / 4 : ℝ) * (((d : ℝ) / Real.exp 1) * (n : ℝ) ^ ((1 : ℝ) / d)) := by ring
          _ ≤ (1 / 4 : ℝ) * (((n : ℝ) ^ (d - 1)) ^ ((1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / d)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hde_le (by positivity)) (by norm_num)
          _ = (n : ℝ) / 4 := by rw [hn_eq]; ring
    have hchoose_budget : 2 * Real.logb 2 (5 / τ) * (m_end.choose d : ℝ) ≤ (n : ℝ) / 2 := by
      have hcb := nat_choose_le_exp_div_pow m_end d hd
      have hinner : Real.exp 1 * m_end / d ≤
          (1 / 4 : ℝ) * ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d) := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        calc
          Real.exp 1 * m_end / d ≤
              Real.exp 1 * (((d : ℝ) / (4 * Real.exp 1)) *
                ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d)) / d := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm_le_2x (Real.exp_pos 1).le) hd_pos.le
          _ = (1 / 4 : ℝ) * ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d) := by
            have hexp0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
            field_simp
      have hpow_cb : (m_end.choose d : ℝ) ≤ (1 / 4 : ℝ) ^ d * ((n : ℝ) / Real.logb 2 (5 / τ)) := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        calc
          (m_end.choose d : ℝ) ≤ (Real.exp 1 * m_end / d) ^ d := hcb
          _ ≤ ((1 / 4 : ℝ) * ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d)) ^ d :=
            pow_le_pow_left₀ (by positivity) hinner d
          _ = (1 / 4 : ℝ) ^ d * (((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d)) ^ d := by
            rw [mul_pow]
          _ = (1 / 4 : ℝ) ^ d * ((n : ℝ) / Real.logb 2 (5 / τ)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have hq_le : (1 / 4 : ℝ) ^ d ≤ 1 / 4 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      have hlog0 : Real.logb 2 (5 / τ) ≠ 0 := hlog_pos.ne'
      calc
        2 * Real.logb 2 (5 / τ) * (m_end.choose d : ℝ) ≤
            2 * Real.logb 2 (5 / τ) * ((1 / 4 : ℝ) * ((n : ℝ) / Real.logb 2 (5 / τ))) := by
          refine mul_le_mul_of_nonneg_left (hpow_cb.trans
            (mul_le_mul_of_nonneg_right hq_le (by positivity))) (by positivity)
        _ = (n : ℝ) / 2 := by field_simp; ring
    let t : ℕ := m_end - (d - 1)
    have hloop : ∀ r : ℕ, r ≤ t →
        ∃ (M : BitString n ≃ₗ[Bool] BitString n) (K J : Finset (Fin n)) (b : BitString n),
          K ⊆ J ∧ #K = (d - 1) + r ∧ b ∈ coordSubspace Jᶜ ∧
          ((n - #J : ℕ) : ℝ) ≤ 2 * Real.logb 2 (5 / τ) * ((#K).choose d : ℝ) ∧
          totalDegree (coordRestrict (fun x => f (M x)) Jᶜ b) ≤ d ∧
          ∀ γ ∈ coordSubspace K, weight γ = d →
            |vecFourierCoeff (coordRestrict (fun x => f (M x)) Jᶜ b) γ| ≤ τ := by
      intro r hr
      induction r with
      | zero =>
        have hle_univ : d - 1 ≤ #(Finset.univ : Finset (Fin n)) := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact (Nat.sub_le d 1).trans hdn
        obtain ⟨K₀, -, hK₀⟩ := Finset.exists_subset_card_eq hle_univ
        refine ⟨LinearEquiv.refl Bool (BitString n), K₀, Finset.univ, 0,
          Finset.subset_univ K₀, by simpa using hK₀, (coordSubspace _).zero_mem, ?_, ?_, ?_⟩
        · simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.cast_zero]
          positivity
        · have hcr : coordRestrict (fun x => f ((LinearEquiv.refl Bool (BitString n)) x))
              (∅ : Finset (Fin n)) 0 = f := by
            funext x
            rw [coordRestrict_apply, Finset.compl_empty, Finset.piecewise_univ]
            rfl
          rw [show (Finset.univ : Finset (Fin n))ᶜ = ∅ from Finset.compl_univ, hcr]
          exact hdeg
        · intro γ hγK hwt
          exfalso
          have hle : #(vecSupport γ) ≤ #K₀ :=
            Finset.card_le_card (mem_coordSubspace_iff_vecSupport_subset.mp hγK)
          rw [card_vecSupport, hwt, hK₀] at hle
          omega
      | succ r ih =>
        obtain ⟨M, K, J, b, hKJ, hK_card, hb_mem, hbudget, hdeg_g, hsmall_g⟩ :=
          ih (Nat.le_of_succ_le hr)
        have hr_lt : r < t := hr
        have hK_lt_mend : #K < m_end := by omega
        have hK_ge_d1 : d - 1 ≤ #K := by omega
        have hchoose_ge1 : 1 ≤ (#K).choose (d - 1) :=
          Nat.choose_pos hK_ge_d1
        have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (5 / τ) := hlog_gt2.le
        have hprod_ge2 : (2 : ℝ) ≤ ((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ) := by
          have h1 : (1 : ℝ) ≤ (#K).choose (d - 1) := by exact_mod_cast hchoose_ge1
          nlinarith
        have hfl_room :
            ((Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 2 : ℕ) : ℝ) ≤
              2 * Real.logb 2 (5 / τ) * ((#K).choose (d - 1) : ℝ) := by
          have hfl : (Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) : ℝ) ≤
              ((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ) := Nat.floor_le (by positivity)
          push_cast
          linarith
        have hpascal : (#K).choose d + (#K).choose (d - 1) = (#K + 1).choose d := by
          have hd_eq : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd_eq, add_comm ((#K).choose ((d - 1) + 1))]
          conv_rhs => rw [hd_eq]
          exact Nat.choose_succ_succ (#K) (d - 1)
        have hchoose_K1_le : ((#K + 1).choose d : ℝ) ≤ (m_end.choose d : ℝ) := by
          exact_mod_cast Nat.choose_le_choose d (by omega : #K + 1 ≤ m_end)
        have htotal_le_n : ((n - #J : ℕ) : ℝ) +
            ((Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 2 : ℕ) : ℝ) +
            (#K : ℝ) ≤ n := by
          calc
            ((n - #J : ℕ) : ℝ) +
                ((Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 2 : ℕ) : ℝ) +
                (#K : ℝ)
              ≤ 2 * Real.logb 2 (5 / τ) * ((#K).choose d : ℝ) +
                  2 * Real.logb 2 (5 / τ) * ((#K).choose (d - 1) : ℝ) + (m_end : ℝ) := by
                have hK_le_r : (#K : ℝ) ≤ (m_end : ℝ) := by exact_mod_cast hK_lt_mend.le
                linarith
            _ = 2 * Real.logb 2 (5 / τ) * ((#K + 1).choose d : ℝ) + (m_end : ℝ) := by
                have hp : ((#K).choose d : ℝ) + ((#K).choose (d - 1) : ℝ) =
                    ((#K + 1).choose d : ℝ) := by exact_mod_cast hpascal
                rw [← mul_add, hp]
            _ ≤ 2 * Real.logb 2 (5 / τ) * (m_end.choose d : ℝ) + (m_end : ℝ) := by
                gcongr
            _ ≤ (n : ℝ) / 2 + (n : ℝ) / 4 := add_le_add hchoose_budget hm_le_quarter
            _ ≤ n := by linarith
        have hJ_le_n : #J ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ J
        have hroom_nat : Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 2 ≤
            #(J \ K) := by
          rw [Finset.card_sdiff_of_subset hKJ]
          have hle_n : (n - #J) +
              (Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) + 2) + #K ≤ n := by
            exact_mod_cast htotal_le_n
          omega
        obtain ⟨M', K', J', b', _, hK'_card, hKJ', hJ'J, hJ_diff, hb'_mem, hdeg', hsmall'⟩ :=
          lemma19_step hd f hf hτ0 hτ1 M K J hKJ b hb_mem hdeg_g hsmall_g hroom_nat
        refine ⟨M', K', J', b', hKJ', by omega, hb'_mem, ?_, hdeg', hsmall'⟩
        have hJ_diff_r : ((n - #J' : ℕ) : ℝ) = ((n - #J : ℕ) : ℝ) + ((#J - #J' : ℕ) : ℝ) := by
          have h1 : #J' ≤ #J := Finset.card_le_card hJ'J
          exact_mod_cast (by omega : n - #J' = (n - #J) + (#J - #J'))
        have hstep_le : ((#J - #J' : ℕ) : ℝ) ≤
            2 * Real.logb 2 (5 / τ) * ((#K).choose (d - 1) : ℝ) := by
          have hfl : (Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) : ℝ) ≤
              ((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ) := Nat.floor_le (by positivity)
          have hcast : ((#J - #J' : ℕ) : ℝ) ≤
              (Nat.floor (((#K).choose (d - 1) : ℝ) * Real.logb 2 (5 / τ)) : ℝ) + 1 := by
            exact_mod_cast hJ_diff
          linarith
        rw [hJ_diff_r, hK'_card]
        have hp : ((#K).choose d : ℝ) + ((#K).choose (d - 1) : ℝ) = ((#K + 1).choose d : ℝ) := by
          exact_mod_cast hpascal
        have hsum_le : ((n - #J : ℕ) : ℝ) + ((#J - #J' : ℕ) : ℝ) ≤
            2 * Real.logb 2 (5 / τ) * ((#K).choose d : ℝ) +
              2 * Real.logb 2 (5 / τ) * ((#K).choose (d - 1) : ℝ) :=
          add_le_add hbudget hstep_le
        calc
          ((n - #J : ℕ) : ℝ) + ((#J - #J' : ℕ) : ℝ)
            ≤ 2 * Real.logb 2 (5 / τ) * (((#K).choose d : ℝ) + ((#K).choose (d - 1) : ℝ)) := by
                linarith
          _ = 2 * Real.logb 2 (5 / τ) * ((#K + 1).choose d : ℝ) := by rw [hp]
    obtain ⟨M, K, J, b, hKJ, hK_card, hb_mem, _, hdeg_g, hsmall_g⟩ := hloop t le_rfl
    have hb_Kc : b ∈ coordSubspace Kᶜ := fun i hi =>
      mem_coordSubspace.mp hb_mem i (by
        rw [Finset.mem_compl, not_not] at hi ⊢
        exact hKJ hi)
    have hrest_eq : coordRestrict (fun x => f (M x)) Kᶜ b =
        coordRestrict (coordRestrict (fun x => f (M x)) Jᶜ b) (J \ K) 0 := by
      funext x
      rw [coordRestrict_apply, coordRestrict_apply, coordRestrict_apply]
      congr 2
      funext i
      by_cases hiK : i ∈ K
      · have hiJ : i ∈ J := hKJ hiK
        have hiJK : i ∉ J \ K := by simp [hiK]
        simp [hiK, hiJ, hiJK]
      · by_cases hiJ : i ∈ J
        · have hiJK : i ∈ J \ K := Finset.mem_sdiff.mpr ⟨hiJ, hiK⟩
          have hbi : b i = false := mem_coordSubspace.mp hb_mem i (by simpa using hiJ)
          simp [hiK, hiJ, hiJK, hbi, show (0 : Bool) = false from rfl]
        · simp [hiK, hiJ]
    refine ⟨M, K, b, hb_Kc, ?_, ?_, ?_⟩
    · change Nat.floor x_target ≤ #K
      have hfl : Nat.floor x_target ≤ m_end := Nat.floor_le_ceil x_target
      have hm_ge_d1 : d - 1 ≤ m_end := (Nat.sub_le d 1).trans hm_ge_d
      have hK_eq_m : #K = m_end := by omega
      exact hfl.trans hK_eq_m.symm.le
    · rw [hrest_eq]
      exact (totalDegree_coordRestrict_le _ _ _).trans hdeg_g
    · intro γ hwt
      by_cases hγK : γ ∈ coordSubspace K
      · rw [hrest_eq]
        have hγJKc : γ ∈ coordSubspace (J \ K)ᶜ := by
          rw [mem_coordSubspace_iff_vecSupport_subset]
          exact (mem_coordSubspace_iff_vecSupport_subset.mp hγK).trans
            (Finset.subset_compl_iff_disjoint_left.mpr Finset.sdiff_disjoint)
        rw [vecFourierCoeff_coordRestrict _ (J \ K) 0 hγJKc]
        refine le_trans (le_of_eq (congrArg (abs : ℝ → ℝ) ?_)) (hsmall_g γ hγK hwt)
        trans vecFourierCoeff (coordRestrict (fun x => f (M x)) Jᶜ b) ((0 : BitString n) + γ) *
            vecChi (0 : BitString n) 0
        · refine Finset.sum_eq_single_of_mem (0 : BitString n)
            (mem_filter_coordSubspace_mpr (coordSubspace (J \ K)).zero_mem)
            fun β hβ hne => ?_
          have hβ_mem : β ∈ coordSubspace (J \ K) := mem_filter_coordSubspace_mp hβ
          have hdisj : Disjoint (vecSupport β) (vecSupport γ) :=
            disjoint_compl_right.mono (mem_coordSubspace_iff_vecSupport_subset.mp hβ_mem)
              (mem_coordSubspace_iff_vecSupport_subset.mp hγJKc)
          have hwt_sum : weight (β + γ) = weight β + weight γ := weight_add_of_disjoint hdisj
          have hβ_pos : 1 ≤ weight β := by
            by_contra h0
            apply hne
            have hwt0 : #(vecSupport β) = 0 := by simpa using Nat.lt_one_iff.mp (Nat.not_le.mp h0)
            rw [Finset.card_eq_zero] at hwt0
            simpa [hwt0] using (ofFinset_vecSupport β).symm
          rw [(totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hdeg_g) (β + γ) (by omega), zero_mul]
        · rw [zero_add, vecChi_zero, mul_one]
      · have hγKcc : γ ∉ coordSubspace Kᶜᶜ := by simpa using hγK
        rw [vecFourierCoeff_coordRestrict_eq_zero (fun x => f (M x)) Kᶜ b hγKcc, abs_zero]
        exact hτ0.le

/-- Counterexample to the literal statement of Lemma 19 (with `4 * e` and un-floored real lower
bound): for `n = 2`, `d = 1`, `τ = 1 / 10`, and `f(x) = 0.6 χ₀(x) + 0.3 χ₁(x)`, every choice of
`(M, J, b)` violates either the un-floored cardinality bound or `|ĥ(γ)| ≤ 1 / 10`. -/
theorem lemma19_literal_counterexample :
    ∃ (n d : ℕ) (_hd : 1 ≤ d) (_hdn : d ≤ n) (f : BitString n → ℝ)
      (_hdeg : totalDegree f ≤ d) (_hf : ∀ x, |f x| ≤ 1) (τ : ℝ) (_hτ0 : 0 < τ) (_hτ1 : τ < 1),
      ¬ ∃ (M : BitString n ≃ₗ[Bool] BitString n) (J : Finset (Fin n)) (b : BitString n),
        b ∈ coordSubspace Jᶜ ∧
        ((d : ℝ) / (4 * Real.exp 1)) * ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / d) ≤
          (#J : ℝ) ∧
        totalDegree (coordRestrict (fun x => f (M x)) Jᶜ b) ≤ d ∧
        ∀ γ : BitString n, weight γ = d →
          |vecFourierCoeff (coordRestrict (fun x => f (M x)) Jᶜ b) γ| ≤ τ := by
  let f : BitString 2 → ℝ := fun x => (6 / 10 : ℝ) * signVal (x 0) + (3 / 10 : ℝ) * signVal (x 1)
  have hf_deg : totalDegree f ≤ 1 := by
    rw [totalDegree_le_iff_mem_lowDegree]
    have h0 : (fun x : BitString 2 => signVal (x 0)) ∈ lowDegree ℝ (Fin 2) 1 := by
      have heq : (fun x : BitString 2 => signVal (x 0)) = chi ℝ ({0} : Finset (Fin 2)) :=
        funext fun x => by
          rw [chi_eq_signVal_parityOn, parityOn, Finset.filter_singleton]
          cases x 0 <;> simp [signVal]
      rw [heq]
      exact chi_mem_lowDegree (F := ℝ) ({0} : Finset (Fin 2))
    have h1 : (fun x : BitString 2 => signVal (x 1)) ∈ lowDegree ℝ (Fin 2) 1 := by
      have heq : (fun x : BitString 2 => signVal (x 1)) = chi ℝ ({1} : Finset (Fin 2)) :=
        funext fun x => by
          rw [chi_eq_signVal_parityOn, parityOn, Finset.filter_singleton]
          cases x 1 <;> simp [signVal]
      rw [heq]
      exact chi_mem_lowDegree (F := ℝ) ({1} : Finset (Fin 2))
    exact (lowDegree ℝ (Fin 2) 1).add_mem
      ((lowDegree ℝ (Fin 2) 1).smul_mem (6 / 10 : ℝ) h0)
      ((lowDegree ℝ (Fin 2) 1).smul_mem (3 / 10 : ℝ) h1)
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x => by
    dsimp only [f]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> norm_num
  refine ⟨2, 1, le_rfl, by norm_num, f, hf_deg, hf_bdd, (1 / 10 : ℝ), by norm_num, by norm_num, ?_⟩
  rintro ⟨M, J, b, hb, hJ_lb, _, hsmall⟩
  have hrhs_pos : 0 < ((1 : ℕ) : ℝ) / (4 * Real.exp 1) *
      ((2 : ℝ) / Real.logb 2 (5 / (1 / 10 : ℝ))) ^ ((1 : ℝ) / (1 : ℕ)) := by
    have hlog_pos : 0 < Real.logb 2 (5 / (1 / 10 : ℝ)) :=
      Real.logb_pos (by norm_num) (by norm_num)
    positivity
  have hJ_pos : 1 ≤ #J := by
    by_contra h0
    have hJ0 : (#J : ℝ) = 0 := by
      have : #J = 0 := by omega
      simp [this]
    linarith
  have hJ_le2 : #J ≤ 2 := by simpa [Fintype.card_fin] using Finset.card_le_univ J
  have hdiff_lb : ∀ (y v : BitString 2), v ≠ 0 →
      (3 / 10 : ℝ) ≤ |(f y - f (y + v)) / 2| := by
    intro y v hv
    have hv_cases : v 0 = true ∨ v 1 = true := by
      by_contra hfalse
      push Not at hfalse
      apply hv
      funext i
      fin_cases i
      · exact Bool.eq_false_of_not_eq_true hfalse.1
      · exact Bool.eq_false_of_not_eq_true hfalse.2
    dsimp only [f]
    rcases Bool.dichotomy (v 0) with h2 | h2 <;> rcases Bool.dichotomy (v 1) with h3 | h3
    · exfalso
      rcases hv_cases with h | h
      · exact absurd (h2.symm.trans h) Bool.false_ne_true
      · exact absurd (h3.symm.trans h) Bool.false_ne_true
    all_goals
      rcases Bool.dichotomy (y 0) with h0 | h0 <;> rcases Bool.dichotomy (y 1) with h1 | h1 <;>
      · simp only [Pi.add_apply, h0, h1, h2, h3, Bool.add_eq_xor]
        norm_num [signVal]
  let e2 : BitString 2 ≃ Bool × Bool :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun x => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hsum2 : ∀ (g : BitString 2 → ℝ), ∑ x : BitString 2, g x =
      g (e2.symm (false, false)) + g (e2.symm (false, true)) +
      g (e2.symm (true, false)) + g (e2.symm (true, true)) := fun g => by
    rw [Fintype.sum_equiv e2 _ (fun p => g (e2.symm p)) (fun _ => by simp)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ring
  have hcard2 : (#(Finset.univ : Finset (BitString 2)) : ℝ) = 4 := by
    simp [Fintype.card_fin]
  rcases eq_or_lt_of_le hJ_le2 with hJ2 | hJ1
  · have hJ_univ : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ2)
    have hrest : coordRestrict (fun x => f (M x)) Jᶜ b = fun x => f (M x) := by
      funext x
      rw [coordRestrict_apply, compl_compl, hJ_univ, Finset.piecewise_univ]
    rw [hrest] at hsmall
    let e0 : BitString 2 := Pi.single 0 true
    let e1 : BitString 2 := Pi.single 1 true
    have he0_wt : weight e0 = 1 := by simp [← card_vecSupport, e0]
    have he1_wt : weight e1 = 1 := by simp [← card_vecSupport, e1]
    have hc0 := hsmall e0 he0_wt
    have hc1 := hsmall e1 he1_wt
    rw [vecFourierCoeff_comp_linearEquiv] at hc0 hc1
    let A := linearAdjoint M.symm.toLinearMap
    have hA_inj : Function.Injective A := linearAdjoint_injective M.symm
    have hw0_ne : A e0 ≠ 0 := fun h => by
      have : e0 = 0 := hA_inj (h.trans (map_zero A).symm)
      have := congrFun this 0
      simp [e0, show (0 : Bool) = false from rfl] at this
    have hw1_ne : A e1 ≠ 0 := fun h => by
      have : e1 = 0 := hA_inj (h.trans (map_zero A).symm)
      have := congrFun this 1
      simp [e1, show (0 : Bool) = false from rfl] at this
    have hw01_ne : A e0 ≠ A e1 := fun h => by
      have := congrFun (hA_inj h) 0
      simp [e0, e1] at this
    have hvec_coeff : ∀ γ : BitString 2, γ ≠ 0 → γ ≠ e0 + e1 →
        (3 / 10 : ℝ) ≤ |vecFourierCoeff f γ| := by
      intro γ hγ0 hγ11
      rw [vecFourierCoeff_eq_expect, Finset.expect_eq_sum_div_card, hsum2, hcard2]
      have hchi : ∀ (a b : Bool), vecChi γ (e2.symm (a, b)) =
          signVal (γ 0 * a + γ 1 * b) := fun a b => by
        rw [vecChi_eq_signVal, dotProduct, Fin.sum_univ_two]
        simp [e2]
      rw [hchi, hchi, hchi, hchi]
      dsimp only [f, e2]
      rcases Bool.dichotomy (γ 0) with hg0 | hg0 <;> rcases Bool.dichotomy (γ 1) with hg1 | hg1
      · exfalso; apply hγ0; funext i
        fin_cases i <;> simp [hg0, hg1, show (0 : Bool) = false from rfl]
      · rw [hg0, hg1]
        simp only [show ∀ a b : Bool, a * b = (a && b) from fun _ _ => rfl, Bool.add_eq_xor]
        norm_num [signVal]
      · rw [hg0, hg1]
        simp only [show ∀ a b : Bool, a * b = (a && b) from fun _ _ => rfl, Bool.add_eq_xor]
        norm_num [signVal]
      · exfalso; apply hγ11; funext i
        fin_cases i <;> simp [hg0, hg1, e0, e1, show (0 : Bool) = false from rfl]
    by_cases h0_eq : A e0 = e0 + e1
    · have h1_ne : A e1 ≠ e0 + e1 := fun h => hw01_ne (h0_eq.trans h.symm)
      have hlb := hvec_coeff (A e1) hw1_ne h1_ne
      linarith
    · have hlb := hvec_coeff (A e0) hw0_ne h0_eq
      linarith
  · have hJ_one : #J = 1 := by omega
    obtain ⟨i₀, hJ_eq⟩ := Finset.card_eq_one.mp hJ_one
    have hi₀ : i₀ = 0 ∨ i₀ = 1 := by fin_cases i₀ <;> simp
    rcases hi₀ with rfl | rfl
    · let γ : BitString 2 := Pi.single 0 true
      have hγ_wt : weight γ = 1 := by simp [← card_vecSupport, γ]
      have hc := hsmall γ hγ_wt
      have hM_ne : M (Pi.single 0 true) ≠ 0 := fun h => by
        have : (Pi.single 0 true : BitString 2) = 0 := M.injective (h.trans (map_zero M).symm)
        have := congrFun this 0
        simp [show (0 : Bool) = false from rfl] at this
      have hlb := hdiff_lb (M b) (M (Pi.single 0 true)) hM_ne
      have hb_0 : b 0 = false := mem_coordSubspace.mp hb 0 (by simp [hJ_eq])
      have hval_eq : vecFourierCoeff (coordRestrict (fun x => f (M x)) Jᶜ b) γ =
          (f (M b) - f (M b + M (Pi.single 0 true))) / 2 := by
        rw [vecFourierCoeff_eq_expect, Finset.expect_eq_sum_div_card, hsum2, hcard2]
        have hchi : ∀ (a c : Bool), vecChi γ (e2.symm (a, c)) = signVal a := fun a c => by
          rw [vecChi_eq_signVal, single_dotProduct]; rfl
        have hp_f : ∀ c : Bool, Jᶜᶜ.piecewise (e2.symm (false, c)) b = b := fun c => by
          funext j; fin_cases j <;> simp [hJ_eq, e2, hb_0]
        have hp_t : ∀ c : Bool, Jᶜᶜ.piecewise (e2.symm (true, c)) b =
            b + Pi.single 0 true := fun c => by
          funext j; fin_cases j <;> simp [hJ_eq, e2, hb_0, show (0 : Bool) = false from rfl]
        simp only [coordRestrict_apply, hp_f, hp_t, hchi, signVal_false, signVal_true, map_add]
        ring
      rw [hval_eq] at hc
      linarith
    · let γ : BitString 2 := Pi.single 1 true
      have hγ_wt : weight γ = 1 := by simp [← card_vecSupport, γ]
      have hc := hsmall γ hγ_wt
      have hM_ne : M (Pi.single 1 true) ≠ 0 := fun h => by
        have : (Pi.single 1 true : BitString 2) = 0 := M.injective (h.trans (map_zero M).symm)
        have := congrFun this 1
        simp [show (0 : Bool) = false from rfl] at this
      have hlb := hdiff_lb (M b) (M (Pi.single 1 true)) hM_ne
      have hb_1 : b 1 = false := mem_coordSubspace.mp hb 1 (by simp [hJ_eq])
      have hval_eq : vecFourierCoeff (coordRestrict (fun x => f (M x)) Jᶜ b) γ =
          (f (M b) - f (M b + M (Pi.single 1 true))) / 2 := by
        rw [vecFourierCoeff_eq_expect, Finset.expect_eq_sum_div_card, hsum2, hcard2]
        have hchi : ∀ (a c : Bool), vecChi γ (e2.symm (a, c)) = signVal c := fun a c => by
          rw [vecChi_eq_signVal, single_dotProduct]; rfl
        have hp_f : ∀ a : Bool, Jᶜᶜ.piecewise (e2.symm (a, false)) b = b := fun a => by
          funext j; fin_cases j <;> simp [hJ_eq, e2, hb_1]
        have hp_t : ∀ a : Bool, Jᶜᶜ.piecewise (e2.symm (a, true)) b =
            b + Pi.single 1 true := fun a => by
          funext j; fin_cases j <;> simp [hJ_eq, e2, hb_1, show (0 : Bool) = false from rfl]
        simp only [coordRestrict_apply, hp_f, hp_t, hchi, signVal_false, signVal_true, map_add]
        ring
      rw [hval_eq] at hc
      linarith

end Lemma19

end Papers.lipics_icalp_2023_83
