module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.BaseTester
public import Papers.arxiv_2302_09013.OutdegreeReduction
public import Papers.arxiv_2302_09013.FiberOrientation

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dyadic Bucketing and Case Split

Formalization of Section 4.2 (`\label{section_bucketing}`, `main.tex:974-1008`) of Xi Chen and
Cassandra Marcussen, *"Uniformity Testing over Hypergrids with Subcube Conditioning"*
(`arXiv:2302.09013v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Outer dyadic bucketing**: `outer_dyadic_bucket` extracts a dyadic threshold `α₀` and subset
  family `E₀` of `t`-subsets on which `tvDistUniform (projPMF Tᶜ p) ≥ α₀` and `ζ * α₀` captures
  `α` up to a logarithmic factor.
- **Degree-bucket decomposition**: `sqrt_expect_le_sum_dyadic_bucketProb` decomposes expected
  square-root bounded integer degrees into dyadic degree-bucket probabilities, and
  `exists_dyadic_deg_and_mass_bucket` performs the two-stage dyadic bucketing over degree scale
  `d` and mass threshold `ξ`.
- **Section 4.2 case split**: `sec4_2_case_split` combines `outer_dyadic_bucket`,
  `fiber_lemma3_6`, and `exists_dyadic_deg_and_mass_bucket` to split into Case 1
  (`unevenDigraph` outdegrees) or Case 2 (`fiberOutDeg` at a common scale `κ`).

## Main declarations

- `Papers.arxiv_2302_09013.outer_dyadic_bucket`
- `Papers.arxiv_2302_09013.sqrt_expect_le_sum_dyadic_bucketProb`
- `Papers.arxiv_2302_09013.exists_dyadic_deg_and_mass_bucket`
- `Papers.arxiv_2302_09013.sec4_2_case_split`

## Source correspondence

- Section 4.2 (`\label{section_bucketing}`, `main.tex:974-1008`): `outer_dyadic_bucket`,
  `sqrt_expect_le_sum_dyadic_bucketProb`, `exists_dyadic_deg_and_mass_bucket`,
  `sec4_2_case_split`.

## Formalization Notes

None in this module; Case 2 is formulated directly on the repaired hypergraph fiber outdegree
`fiberOutDeg` from `FiberOrientation.lean`, with explicit power-of-two constants `2^20` and
`2^30` replacing asymptotic `Ω(·)` notation.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Elementary logarithm, ceiling-log, and event-probability helpers -/

section Helpers

private lemma two_thirds_le_log_two : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ (3 : ℕ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma log_le_of_le_exp_nat {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : x ≤ (2.718 : ℝ) ^ k) :
    Real.log x ≤ (k : ℝ) := by
  have hexp : (2.718 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hpow : (2.718 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    have h1 := pow_le_pow_left₀ (by norm_num) hexp k
    rwa [← Real.exp_nat_mul, mul_one] at h1
  rw [← Real.log_exp (k : ℝ)]; exact Real.log_le_log hx (hk.trans hpow)

private lemma log_le_half {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < u / 2)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h3 : Real.log u = Real.log (u / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]; ring_nf
  linarith

private lemma one_le_nat_clog_of_two_le {M : ℕ} (hM : 2 ≤ M) : 1 ≤ Nat.clog 2 M := by
  by_contra h0
  have hpow := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (show Nat.clog 2 M ≤ 0 by omega)
  omega

private lemma two_le_nat_clog_of_four_le {M : ℕ} (hM : 4 ≤ M) : 2 ≤ Nat.clog 2 M := by
  by_contra hlt; push Not at hlt
  have hpow := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (Nat.lt_succ_iff.mp hlt); omega

private lemma pow_pred_clog_lt {M : ℕ} (hM : 2 ≤ M) : 2 ^ (Nat.clog 2 M - 1) < M := by
  have hpos := one_le_nat_clog_of_two_le hM
  by_contra hle; push Not at hle
  have hc := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle; omega

private lemma nat_clog_two_le_log {M : ℕ} (hM : 1 ≤ M) :
    (Nat.clog 2 M : ℝ) ≤ (3 / 2 : ℝ) * Real.log (M : ℝ) + 1 := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp
  · have hpos := one_le_nat_clog_of_two_le hM2
    have hlt : ((2 : ℝ) ^ (Nat.clog 2 M - 1)) < (M : ℝ) := by
      exact_mod_cast pow_pred_clog_lt hM2
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 M - 1)) hlt.le
    rw [Real.log_pow, Nat.cast_sub (R := ℝ) hpos, Nat.cast_one] at hlog
    have hnn : (0 : ℝ) ≤ (Nat.clog 2 M : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Nat.clog 2 M : ℝ) := by exact_mod_cast hpos
      linarith
    have hmul := mul_le_mul_of_nonneg_left two_thirds_le_log_two hnn
    linarith

private lemma probEvent_mono {α : Type*} (μ : PMF α) {A B : Finset α} (hAB : A ⊆ B) :
    probEvent μ A ≤ probEvent μ B := by
  rw [probEvent_def, probEvent_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun x _ _ ↦ μ.toProbDist_nonneg x

private lemma probEvent_biUnion_le {α β : Type*} [DecidableEq α] (μ : PMF α) (s : Finset β)
    (f : β → Finset α) :
    probEvent μ (s.biUnion f) ≤ ∑ i ∈ s, probEvent μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probEvent_def]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : probEvent μ (f a ∪ s.biUnion f) ≤ probEvent μ (f a) + probEvent μ (s.biUnion f) := by
      rw [probEvent_def, probEvent_def, probEvent_def, ← Finset.union_sdiff_self_eq_union,
        Finset.sum_union Finset.disjoint_sdiff]
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun x _ _ ↦ μ.toProbDist_nonneg x)
    linarith

private lemma probEvent_filter_add_sdiff {α : Type*} [DecidableEq α] (μ : PMF α) (E : Finset α)
    (P : α → Prop) [DecidablePred P] :
    probEvent μ (E.filter P) + probEvent μ (E \ E.filter P) = probEvent μ E := by
  simp only [probEvent_def]; rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset P E)

private lemma exists_ge_div_card_of_sum_ge {β : Type*} {s : Finset β} (hs : s.Nonempty)
    {g : β → ℝ} {c : ℝ} (hc : c ≤ ∑ i ∈ s, g i) :
    ∃ i ∈ s, c / (s.card : ℝ) ≤ g i := by
  by_contra hall; push Not at hall
  have hlt := Finset.sum_lt_sum_of_nonempty hs hall
  simp only [Finset.sum_const, nsmul_eq_mul] at hlt
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.card_pos.ne')] at hlt; linarith

end Helpers

/-! ### 2. Outer dyadic bucketing over `T ~ S(t)` -/

section OuterBucketing

private lemma outer_dyadic_bucket_sharp {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (ht : t ≤ Fintype.card ι) (p : PMF (Hypergrid m))
    (hα : 0 < expectPMF (uniformSubsetPMF t ht) (fun T ↦ tvDistUniform (projPMF Tᶜ p))) :
    let α := expectPMF (uniformSubsetPMF t ht) (fun T ↦ tvDistUniform (projPMF Tᶜ p))
    ∃ (α₀ : ℝ) (E₀ : Finset (Finset ι)) (ζ : ℝ),
      (∀ T ∈ E₀, T.card = t ∧ α₀ ≤ tvDistUniform (projPMF Tᶜ p)) ∧
      α / 10 < α₀ ∧ α₀ ≤ 1 ∧
      ζ = probEvent (uniformSubsetPMF t ht) E₀ ∧ 0 < ζ ∧
      α / (16 * (Real.log (1 / α) + 1)) ≤ ζ * α₀ := by
  classical
  intro α; have hα_pos : 0 < α := hα
  let μ := uniformSubsetPMF t ht
  let f : Finset ι → ℝ := fun T ↦ tvDistUniform (projPMF Tᶜ p)
  have hf1 : ∀ T, f T ≤ 1 := fun _ ↦ tvDistUniform_le_one _
  have hα_le1 : α ≤ 1 := expectPMF_le_of_le μ hf1
  obtain ⟨j, hj⟩ := exists_dyadic_bucket_prob_ge μ f hf1 hα le_rfl
  let J₁ := Nat.clog 2 ⌈4 / α⌉₊
  let α₀ : ℝ := (2 : ℝ)⁻¹ ^ (j.1 + 1)
  let E_raw : Finset (Finset ι) := univ.filter fun T ↦ α₀ ≤ f T
  let E₀ : Finset (Finset ι) := univ.filter fun T ↦ T.card = t ∧ α₀ ≤ f T
  have hprob_eq : probEvent μ E₀ = probEvent μ E_raw := by
    rw [probEvent_def, probEvent_def, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hcard : T.card = t
    · simp [hcard]
    · simp only [hcard, false_and, ↓reduceIte]
      split_ifs
      · symm; dsimp only [μ]; rw [toProbDist_uniformSubsetPMF]; simp [hcard]
      · rfl
  have h4α : (4 : ℝ) ≤ 4 / α := by rw [le_div_iff₀ hα_pos]; nlinarith
  have hceil_ge4 : 4 ≤ ⌈4 / α⌉₊ := by
    have : (4 : ℝ) ≤ (⌈4 / α⌉₊ : ℝ) := h4α.trans (Nat.le_ceil _); exact_mod_cast this
  have hJ1_ge2 : 2 ≤ J₁ := two_le_nat_clog_of_four_le hceil_ge4
  have hJ1_pos : (0 : ℝ) < (J₁ : ℝ) := by exact_mod_cast (by omega : 0 < J₁)
  have hceil_lt : (⌈4 / α⌉₊ : ℝ) < 5 / α := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / α)
    have h1 : (1 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα_pos]; linarith
    have h45 : 4 / α + 1 / α = 5 / α := by ring
    linarith
  have hα0_gt : α / 10 < α₀ := by
    have hpow_le : (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ J₁ :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt j.2)
    have hpow_pred : ((2 : ℝ) ^ (J₁ - 1)) < (⌈4 / α⌉₊ : ℝ) := by
      exact_mod_cast pow_pred_clog_lt (by omega : 2 ≤ ⌈4 / α⌉₊)
    have hpowJ : (2 : ℝ) ^ J₁ = 2 * (2 : ℝ) ^ (J₁ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ J₁)]
    have h25 : 2 * (5 / α) = 10 / α := by ring
    have hlt10 : (2 : ℝ) ^ (j.1 + 1) < 10 / α := by linarith
    dsimp only [α₀]
    rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hlt10 hα_pos
    have heq : α * (10 / α) = 10 := by field_simp [hα_pos.ne']
    linarith
  have hα0_le1 : α₀ ≤ 1 := by dsimp only [α₀]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hα0_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  have hζ_lb : α / (4 * (J₁ : ℝ)) ≤ probEvent μ E₀ * α₀ := by
    rw [hprob_eq]; refine le_trans ?_ (mul_le_mul_of_nonneg_right hj hα0_pos.le)
    apply le_of_eq; dsimp only [α₀, J₁]
    rw [inv_pow, mul_div_right_comm, mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (j.1 + 1) ≠ 0), mul_one]
  have hζ_pos : 0 < probEvent μ E₀ := by
    by_contra hle; push Not at hle
    have h0 := mul_nonpos_of_nonpos_of_nonneg hle hα0_pos.le
    have hpos : 0 < α / (4 * (J₁ : ℝ)) := by positivity
    linarith
  have hlogα : 0 ≤ Real.log (1 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα_pos]; linarith)
  have hJ1_le : (J₁ : ℝ) ≤ 4 * (Real.log (1 / α) + 1) := by
    have h1 := nat_clog_two_le_log (by omega : 1 ≤ ⌈4 / α⌉₊)
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (⌈4 / α⌉₊ : ℝ)) hceil_lt.le
    have h3 : Real.log (5 / α) = Real.log 5 + Real.log (1 / α) := by
      rw [show 5 / α = 5 * (1 / α) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog5 : Real.log 5 ≤ 2 := log_le_of_le_exp_nat (by norm_num) (by norm_num)
    dsimp only [J₁]; linarith
  refine ⟨α₀, E₀, probEvent μ E₀, fun T hT ↦ (Finset.mem_filter.mp hT).2,
    hα0_gt, hα0_le1, rfl, hζ_pos, le_trans ?_ hζ_lb⟩
  exact div_le_div_of_nonneg_left hα_pos.le (by positivity) (by linarith)

/-- Outer dyadic bucketing over `T ~ uniformSubsetPMF t ht`: extracts a dyadic threshold `α₀` and
family `E₀` of `t`-subsets where `tvDistUniform (projPMF Tᶜ p) ≥ α₀` and `ζ * α₀` captures the
mean `α` up to `28 * (Real.log (1 / α) + 1)`. -/
theorem outer_dyadic_bucket {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (ht : t ≤ Fintype.card ι) (p : PMF (Hypergrid m))
    (hα : 0 < expectPMF (uniformSubsetPMF t ht) (fun T ↦ tvDistUniform (projPMF Tᶜ p))) :
    let α := expectPMF (uniformSubsetPMF t ht) (fun T ↦ tvDistUniform (projPMF Tᶜ p))
    ∃ (α₀ : ℝ) (E₀ : Finset (Finset ι)) (ζ : ℝ),
      (∀ T ∈ E₀, T.card = t ∧ α₀ ≤ tvDistUniform (projPMF Tᶜ p)) ∧
      α / 10 < α₀ ∧ α₀ ≤ 1 ∧
      ζ = probEvent (uniformSubsetPMF t ht) E₀ ∧ 0 < ζ ∧
      α / (28 * (Real.log (1 / α) + 1)) ≤ ζ * α₀ := by
  intro α; have hα_pos : 0 < α := hα
  obtain ⟨α₀, E₀, ζ, hE₀, hgt, hle1, hζ_eq, hζ_pos, hbound⟩ := outer_dyadic_bucket_sharp ht p hα
  have hα_le1 : α ≤ 1 := expectPMF_le_of_le _ fun _ ↦ tvDistUniform_le_one _
  have hlog_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα_pos]; linarith)
  refine ⟨α₀, E₀, ζ, hE₀, hgt, hle1, hζ_eq, hζ_pos, le_trans ?_ hbound⟩
  exact div_le_div_of_nonneg_left hα_pos.le (by positivity) (by linarith)

end OuterBucketing

/-! ### 3. Dyadic degree-bucket decomposition and two-stage bucketing -/

section TwoStageBucketing

/-- Decomposes expected square-root bounded integer degrees `D : δ → ℕ` (`D x ≤ M_deg`) into a sum
over `R = Nat.clog 2 (M_deg + 1)` dyadic degree buckets `[2^r, 2 * 2^r]`. -/
theorem sqrt_expect_le_sum_dyadic_bucketProb {δ : Type*} [Fintype δ] (q : PMF δ) (D : δ → ℕ)
    {M_deg : ℕ} (hD : ∀ x, D x ≤ M_deg) :
    let R := Nat.clog 2 (M_deg + 1)
    expectPMF q (fun x ↦ √(D x : ℝ)) ≤
      ∑ r : Fin R, √(2 * (2 : ℝ) ^ r.1) *
        probEvent q (univ.filter fun x ↦ 2 ^ r.1 ≤ D x ∧ D x ≤ 2 * 2 ^ r.1) := by
  classical
  intro R
  let B : Fin R → Finset δ := fun r ↦ univ.filter fun x ↦ 2 ^ r.1 ≤ D x ∧ D x ≤ 2 * 2 ^ r.1
  have hpt (x : δ) :
      √(D x : ℝ) ≤ ∑ r : Fin R, √(2 * (2 : ℝ) ^ r.1) * (if x ∈ B r then (1 : ℝ) else 0) := by
    rcases Nat.eq_zero_or_pos (D x) with hx0 | hxpos
    · rw [hx0, Nat.cast_zero, Real.sqrt_zero]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (by split_ifs <;> norm_num)
    · let r_nat := Nat.log 2 (D x)
      have hr_le : 2 ^ r_nat ≤ D x := Nat.pow_log_le_self 2 hxpos.ne'
      have hr_lt_pow := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (D x)
      have hr_ub : D x ≤ 2 * 2 ^ r_nat := by
        change D x < 2 ^ (r_nat + 1) at hr_lt_pow
        rw [pow_succ'] at hr_lt_pow; omega
      have hpow_R : M_deg + 1 ≤ 2 ^ R := Nat.le_pow_clog (by norm_num : 1 < 2) (M_deg + 1)
      have hr_lt : r_nat < R := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
        (lt_of_le_of_lt (hr_le.trans (hD x)) (by omega))
      let r : Fin R := ⟨r_nat, hr_lt⟩
      have hterm := Finset.single_le_sum
        (f := fun t : Fin R ↦ √(2 * (2 : ℝ) ^ t.1) * (if x ∈ B t then (1 : ℝ) else 0))
        (fun t _ ↦ mul_nonneg (Real.sqrt_nonneg _) (by split_ifs <;> norm_num)) (mem_univ r)
      have hmem : x ∈ B r := Finset.mem_filter.mpr ⟨mem_univ x, hr_le, hr_ub⟩
      simp only [hmem, ↓reduceIte, mul_one] at hterm
      exact (Real.sqrt_le_sqrt (by exact_mod_cast hr_ub)).trans hterm
  refine (expectPMF_mono q hpt).trans_eq ?_
  rw [expectPMF_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : ∑ x : δ, q.toProbDist x * (√(2 * (2 : ℝ) ^ r.1) * (if x ∈ B r then (1 : ℝ) else 0)) =
      √(2 * (2 : ℝ) ^ r.1) * expectPMF q (fun x ↦ if x ∈ B r then (1 : ℝ) else 0) := by
    rw [expectPMF_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, ← probEvent_eq_expectPMF]

private lemma exists_dyadic_deg_and_mass_bucket_sharp {γ : Type*} [Finite γ] (μ : PMF γ)
    (E : Finset γ) (hE : 0 < probEvent μ E) {M_deg : ℕ} (hM : 1 ≤ M_deg)
    (p_bucket : γ → Fin (Nat.clog 2 (M_deg + 1)) → ℝ)
    (hp1 : ∀ T r, p_bucket T r ≤ 1) {η : ℝ} (hη : 0 < η)
    (hsum : ∀ T ∈ E, η ≤ ∑ r : Fin (Nat.clog 2 (M_deg + 1)),
      √(2 * (2 : ℝ) ^ r.1) * p_bucket T r) :
    let R := Nat.clog 2 (M_deg + 1)
    ∃ (r : Fin R) (ξ : ℝ) (E' : Finset γ),
      1 ≤ 2 ^ r.1 ∧ 2 ^ r.1 ≤ M_deg ∧ 0 < ξ ∧ E' ⊆ E ∧ 0 < probEvent μ E' ∧
      (∀ T ∈ E', ξ ≤ p_bucket T r) ∧
      probEvent μ E * η /
        (9 * (R : ℝ) ^ 2 *
          (Real.log (8 * (R : ℝ) ^ 2 * (M_deg : ℝ) / (probEvent μ E * η)) + 1)) ≤
        probEvent μ E' * √((2 ^ r.1 : ℕ) : ℝ) * ξ := by
  classical
  intro R
  let _ := Fintype.ofFinite γ
  have hR_ge1 : 1 ≤ R := one_le_nat_clog_of_two_le (by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hFinR_ne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  let E_r : Fin R → Finset γ := fun r ↦
    E.filter fun T ↦ η / (√2 * (R : ℝ)) ≤ √((2 ^ r.1 : ℕ) : ℝ) * p_bucket T r
  have hcover : E ⊆ univ.biUnion E_r := by
    intro T hT
    obtain ⟨r, _, hr⟩ := exists_ge_div_card_of_sum_ge hFinR_ne (hsum T hT)
    rw [Finset.card_univ, Fintype.card_fin] at hr
    refine Finset.mem_biUnion.mpr ⟨r, mem_univ r, Finset.mem_filter.mpr ⟨hT, ?_⟩⟩
    have hsq : √(2 * (2 : ℝ) ^ r.1) = √2 * √((2 ^ r.1 : ℕ) : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
    rw [hsq, mul_assoc] at hr; rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ hR_pos).mp hr; linarith
  obtain ⟨r, _, hr_prob⟩ := exists_ge_div_card_of_sum_ge hFinR_ne
    ((probEvent_mono μ hcover).trans (probEvent_biUnion_le μ univ E_r))
  rw [Finset.card_univ, Fintype.card_fin] at hr_prob
  let d : ℕ := 2 ^ r.1
  have hd_ge1 : 1 ≤ d := Nat.one_le_pow r.1 2 (by norm_num)
  have hd_le : d ≤ M_deg := by
    have h1 : 2 ^ r.1 ≤ 2 ^ (R - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (R - 1) < M_deg + 1 := pow_pred_clog_lt (by omega : 2 ≤ M_deg + 1)
    dsimp only [d]; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let E_d : Finset γ := E_r r
  let f : γ → ℝ := fun T ↦ if T ∈ E_d then p_bucket T r else 0
  have hf1 : ∀ T, f T ≤ 1 := fun T ↦ by dsimp only [f]; split_ifs <;> [exact hp1 T r; norm_num]
  let θ : ℝ := probEvent μ E * η / (√2 * (R : ℝ) ^ 2 * √(d : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hmean_θ : θ ≤ expectPMF μ f := by
    have hstep1 : probEvent μ E_d * (η / (√2 * (R : ℝ) * √(d : ℝ))) ≤ expectPMF μ f := by
      rw [expectPMF_def, probEvent_def, Finset.sum_mul,
        ← Finset.sum_subset (Finset.subset_univ E_d) (fun T _ hT ↦ by simp [f, hT])]
      refine Finset.sum_le_sum fun T hT ↦ ?_
      simp only [f, hT, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (μ.toProbDist_nonneg T)
      have hcond := (div_le_iff₀ (by positivity : (0 : ℝ) < √2 * (R : ℝ))).mp
        (Finset.mem_filter.mp hT).2
      rw [div_le_iff₀ (by positivity)]; change √(d : ℝ) * p_bucket T r * _ ≥ _ at hcond; linarith
    refine le_trans ?_ hstep1
    calc θ = (probEvent μ E / (R : ℝ)) * (η / (√2 * (R : ℝ) * √(d : ℝ))) := by dsimp only [θ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr_prob (by positivity)
  have hθ_le1 : θ ≤ 1 := hmean_θ.trans (expectPMF_le_of_le μ hf1)
  obtain ⟨j, hj⟩ := exists_dyadic_bucket_prob_ge μ f hf1 hθ_pos hmean_θ
  let J := Nat.clog 2 ⌈4 / θ⌉₊
  let ξ : ℝ := (2 : ℝ)⁻¹ ^ (j.1 + 1)
  let E' : Finset γ := univ.filter fun T ↦ ξ ≤ f T
  have hξ_pos : 0 < ξ := by dsimp only [ξ]; positivity
  have hE'_sub_Ed : E' ⊆ E_d := fun T hT ↦ by
    have hle := (Finset.mem_filter.mp hT).2
    by_contra hnot; simp only [f, hnot, ↓reduceIte] at hle; linarith
  have h4θ : (4 : ℝ) ≤ 4 / θ := by rw [le_div_iff₀ hθ_pos]; nlinarith
  have hceil_ge4 : 4 ≤ ⌈4 / θ⌉₊ := by
    have : (4 : ℝ) ≤ (⌈4 / θ⌉₊ : ℝ) := h4θ.trans (Nat.le_ceil _); exact_mod_cast this
  have hJ_ge2 : 2 ≤ J := two_le_nat_clog_of_four_le hceil_ge4
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hprob_mul : θ / (4 * (J : ℝ)) ≤ probEvent μ E' * ξ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hj hξ_pos.le)
    apply le_of_eq; dsimp only [ξ, J]
    rw [inv_pow, mul_div_right_comm, mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (j.1 + 1) ≠ 0), mul_one]
  have hE'_pos : 0 < probEvent μ E' := by
    by_contra hle; push Not at hle
    have h0 := mul_nonpos_of_nonpos_of_nonneg hle hξ_pos.le
    have hpos : 0 < θ / (4 * (J : ℝ)) := by positivity
    linarith
  have hsqrt_bound :
      probEvent μ E * η / (4 * √2 * (R : ℝ) ^ 2 * (J : ℝ)) ≤ probEvent μ E' * √(d : ℝ) * ξ := by
    refine le_trans ?_
      ((mul_le_mul_of_nonneg_left hprob_mul (Real.sqrt_nonneg _)).trans_eq (by ring))
    apply le_of_eq; dsimp only [θ]
    have hsqd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hsqd]
  let Z : ℝ := 8 * (R : ℝ) ^ 2 * (M_deg : ℝ) / (probEvent μ E * η)
  have h5sq2 : 5 * √2 ≤ 8 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsqd_le_M : √(d : ℝ) ≤ (M_deg : ℝ) := by
    have hM_real : (1 : ℝ) ≤ (M_deg : ℝ) := by exact_mod_cast hM
    have hd_le_M : (d : ℝ) ≤ (M_deg : ℝ) := by exact_mod_cast hd_le
    exact (Real.sqrt_le_sqrt hd_le_M).trans (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  have hceil_le_Z : (⌈4 / θ⌉₊ : ℝ) ≤ Z := by
    have h1 : (⌈4 / θ⌉₊ : ℝ) < 5 / θ := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / θ)
      have hinv : (1 : ℝ) ≤ 1 / θ := by rw [le_div_iff₀ hθ_pos]; linarith
      have h45 : 4 / θ + 1 / θ = 5 / θ := by ring
      linarith
    refine h1.le.trans ?_
    have h5θ : 5 / θ = 5 * √2 * (R : ℝ) ^ 2 * √(d : ℝ) / (probEvent μ E * η) := by
      dsimp only [θ]; field_simp [hE.ne', hη.ne']
    rw [h5θ]; dsimp only [Z]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnn : 0 ≤ (R : ℝ) ^ 2 * √(d : ℝ) := by positivity
    exact (by nlinarith : 5 * √2 * (R : ℝ) ^ 2 * √(d : ℝ) ≤ 8 * (R : ℝ) ^ 2 * √(d : ℝ)).trans
      (mul_le_mul_of_nonneg_left hsqd_le_M (by positivity))
  have hZ_ge4 : 4 ≤ Z := (by exact_mod_cast hceil_ge4 : (4 : ℝ) ≤ (⌈4 / θ⌉₊ : ℝ)).trans hceil_le_Z
  have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
  have hJ_le : (J : ℝ) ≤ (3 / 2 : ℝ) * (Real.log Z + 1) := by
    have h1 := nat_clog_two_le_log (by omega : 1 ≤ ⌈4 / θ⌉₊)
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (⌈4 / θ⌉₊ : ℝ)) hceil_le_Z
    dsimp only [J]; linarith
  have h6sq2 : 6 * √2 ≤ 9 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hden_le : 4 * √2 * (R : ℝ) ^ 2 * (J : ℝ) ≤ 9 * (R : ℝ) ^ 2 * (Real.log Z + 1) := by
    calc 4 * √2 * (R : ℝ) ^ 2 * (J : ℝ)
        ≤ 4 * √2 * (R : ℝ) ^ 2 * ((3 / 2 : ℝ) * (Real.log Z + 1)) :=
          mul_le_mul_of_nonneg_left hJ_le (by positivity)
      _ = (6 * √2) * ((R : ℝ) ^ 2 * (Real.log Z + 1)) := by ring
      _ ≤ 9 * ((R : ℝ) ^ 2 * (Real.log Z + 1)) :=
          mul_le_mul_of_nonneg_right h6sq2 (by positivity)
      _ = _ := by ring
  refine ⟨r, ξ, E', hd_ge1, hd_le, hξ_pos, hE'_sub_Ed.trans (Finset.filter_subset _ E), hE'_pos,
    fun T hT ↦ by simpa [f, hE'_sub_Ed hT] using (Finset.mem_filter.mp hT).2, ?_⟩
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans hsqrt_bound

/-- Two-stage dyadic bucketing over degree scale `d = 2^r` and mass threshold `ξ`: if every
`T ∈ E` satisfies `η ≤ ∑ r, √(2 * 2^r) * p_bucket T r`, then some degree bucket `r`, mass
threshold `ξ > 0`, and subfamily `E' ⊆ E` retain `probEvent μ E * η` up to logarithmic factors. -/
theorem exists_dyadic_deg_and_mass_bucket {γ : Type*} [Finite γ] (μ : PMF γ) (E : Finset γ)
    (hE : 0 < probEvent μ E) {M_deg : ℕ} (hM : 1 ≤ M_deg)
    (p_bucket : γ → Fin (Nat.clog 2 (M_deg + 1)) → ℝ)
    (hp1 : ∀ T r, p_bucket T r ≤ 1) {η : ℝ} (hη : 0 < η)
    (hsum : ∀ T ∈ E, η ≤ ∑ r : Fin (Nat.clog 2 (M_deg + 1)),
      √(2 * (2 : ℝ) ^ r.1) * p_bucket T r) :
    let R := Nat.clog 2 (M_deg + 1)
    ∃ (r : Fin R) (ξ : ℝ) (E' : Finset γ),
      1 ≤ 2 ^ r.1 ∧ 2 ^ r.1 ≤ M_deg ∧ 0 < ξ ∧ E' ⊆ E ∧ 0 < probEvent μ E' ∧
      (∀ T ∈ E', ξ ≤ p_bucket T r) ∧
      probEvent μ E * η /
        (18 * (R : ℝ) ^ 2 *
          (Real.log (8 * (R : ℝ) ^ 2 * (M_deg : ℝ) / (probEvent μ E * η)) + 1)) ≤
        probEvent μ E' * √((2 ^ r.1 : ℕ) : ℝ) * ξ := by
  intro R
  obtain ⟨r, ξ, E', hd1, hdM, hξ, hsub, hE'pos, hbuck, hbound⟩ :=
    exists_dyadic_deg_and_mass_bucket_sharp μ E hE hM p_bucket hp1 hη hsum
  have hR_ge1 : 1 ≤ R := one_le_nat_clog_of_two_le (by omega)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
  have hM1 : (1 : ℝ) ≤ (M_deg : ℝ) := by exact_mod_cast hM
  have hlog_pos : 0 < Real.log (8 * (R : ℝ) ^ 2 * (M_deg : ℝ) / (probEvent μ E * η)) + 1 := by
    obtain ⟨T, hT⟩ : E.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, probEvent_def, Finset.sum_empty] at hE; exact lt_irrefl 0 hE
    have hη_ub : η ≤ 2 * (R : ℝ) * (M_deg : ℝ) := by
      calc η ≤ ∑ r' : Fin R, √(2 * (2 : ℝ) ^ r'.1) * p_bucket T r' := hsum T hT
        _ ≤ ∑ _r' : Fin R, 2 * (M_deg : ℝ) := Finset.sum_le_sum fun r' _ ↦ by
            have h1 : 2 ^ r'.1 ≤ 2 ^ (R - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 : 2 ^ (R - 1) < M_deg + 1 := pow_pred_clog_lt (by omega : 2 ≤ M_deg + 1)
            have h3 : (2 : ℝ) ^ r'.1 ≤ (M_deg : ℝ) := by
              exact_mod_cast (by omega : 2 ^ r'.1 ≤ M_deg)
            refine (mul_le_mul_of_nonneg_left (hp1 T r') (Real.sqrt_nonneg _)).trans ?_
            rw [mul_one]; exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        _ = 2 * (R : ℝ) * (M_deg : ℝ) := by simp; ring
    have hge1 : 1 ≤ 8 * (R : ℝ) ^ 2 * (M_deg : ℝ) / (probEvent μ E * η) := by
      rw [le_div_iff₀ (by positivity)]
      have hprob1 := probEvent_le_one μ E; nlinarith
    linarith [Real.log_nonneg hge1]
  refine ⟨r, ξ, E', hd1, hdM, hξ, hsub, hE'pos, hbuck, le_trans ?_ hbound⟩
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have hnn : 0 ≤ (R : ℝ) ^ 2 *
      (Real.log (8 * (R : ℝ) ^ 2 * (M_deg : ℝ) / (probEvent μ E * η)) + 1) := by positivity
  linarith

end TwoStageBucketing

/-! ### 4. Main case split (`sec4_2_case_split`) -/

section CaseSplit

private lemma monotone_bucket_ratio {A B C D : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hC : 0 < C)
    (hD : 0 < D) (hCB : 1 ≤ C / B) :
    A / (D * (Real.log (C / A) + 1)) ≤ B / (D * (Real.log (C / B) + 1)) := by
  have hlogB : 0 ≤ Real.log (C / B) := Real.log_nonneg hCB
  have hlog_le := Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hC.le hA hAB)
  have hlogA : 0 ≤ Real.log (C / A) := hlogB.trans hlog_le
  have hden_le := mul_le_mul_of_nonneg_left (by linarith : Real.log (C / B) + 1 ≤
    Real.log (C / A) + 1) hD.le
  calc A / (D * (Real.log (C / A) + 1))
      ≤ B / (D * (Real.log (C / A) + 1)) := div_le_div_of_nonneg_right hAB (by positivity)
    _ ≤ B / (D * (Real.log (C / B) + 1)) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hden_le

private lemma log_X_ge_one {X : ℝ} (hX : 4 ≤ X) : 1 ≤ Real.log X := by
  have h4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [two_thirds_le_log_two]
  exact h4.trans (Real.log_le_log (by norm_num) hX)

private lemma log_ten_le_five_halves : Real.log 10 ≤ (5 / 2 : ℝ) := by
  have h100 : Real.log 100 ≤ 5 := log_le_of_le_exp_nat (by norm_num) (by norm_num)
  have hsq : Real.log 100 = 2 * Real.log 10 := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith

private lemma sec4_2_case1 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (ht1 : 1 ≤ t) (htn : t < Fintype.card ι)
    (p : PMF (Hypergrid m)) {α α₀ ζ : ℝ} (hα : 0 < α) (hα_le1 : α ≤ 1)
    (hα0_pos : 0 < α₀) (hα0_le1 : α₀ ≤ 1) (hζ_pos : 0 < ζ)
    (hζα0 : α / (16 * (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / α) + 1)) ≤ ζ * α₀)
    {E₁ : Finset (Finset ι)} (hE1_card : ∀ T ∈ E₁, T.card = t)
    (hE1_prob : ζ / 2 ≤ probEvent (uniformSubsetPMF t htn.le) E₁)
    (hE1_exp : ∀ T ∈ E₁,
      α₀ / (12 * (maxSide m : ℝ) * (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / α) + 1)) ≤
        expectPMF (projPMF Tᶜ p) (fun x ↦
          √((unevenDigraph (maxSide m) (projPMF Tᶜ p)).outDegree x : ℝ))) :
    let n := Fintype.card ι
    let m_max := maxSide m
    let L_nmα := Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1
    ∃ (d : ℕ) (ζ' ξ : ℝ) (E' : Finset (Finset ι)),
      1 ≤ d ∧ d ≤ n * m_max ∧ 0 < ζ' ∧ 0 < ξ ∧ (∀ T ∈ E', T.card = t) ∧
      ζ' ≤ probEvent (uniformSubsetPMF t htn.le) E' ∧
      (∀ T ∈ E', ξ ≤ probEvent (projPMF Tᶜ p) (univ.filter fun x ↦
        d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree x ∧
        (unevenDigraph m_max (projPMF Tᶜ p)).outDegree x ≤ 2 * d)) ∧
      α / ((2 ^ 20 : ℝ) * (m_max : ℝ) * L_nmα ^ 5) ≤ ζ' * √(d : ℝ) * ξ := by
  classical
  intro n m_max L_nmα; let μ := uniformSubsetPMF t htn.le
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast two_le_maxSide m
  let X : ℝ := (n : ℝ) * (m_max : ℝ) / α
  have hX_ge4 : 4 ≤ X := by dsimp only [X]; rw [le_div_iff₀ hα]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hL_ge2 : 2 ≤ L_nmα := by change 2 ≤ Real.log X + 1; linarith [log_X_ge_one hX_ge4]
  have hL_pos : 0 < L_nmα := by linarith
  have hm_le_X : (m_max : ℝ) ≤ X := by dsimp only [X]; rw [le_div_iff₀ hα]; nlinarith
  let η₁ : ℝ := α₀ / (12 * (m_max : ℝ) * L_nmα)
  have hη1_pos : 0 < η₁ := by positivity
  have hE1_pos : 0 < probEvent μ E₁ := lt_of_lt_of_le (by positivity) hE1_prob
  let M₁ : ℕ := n * m_max
  have hM1 : 1 ≤ M₁ := by have := two_le_maxSide m; dsimp only [M₁]; nlinarith
  let R₁ : ℕ := Nat.clog 2 (M₁ + 1)
  have hR1_ge1 : 1 ≤ R₁ := one_le_nat_clog_of_two_le (by omega)
  have hR1_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast (by omega : 0 < R₁)
  let p_buck₁ : Finset ι → Fin R₁ → ℝ := fun T r ↦ probEvent (projPMF Tᶜ p) (univ.filter fun x ↦
    2 ^ r.1 ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree x ∧
    (unevenDigraph m_max (projPMF Tᶜ p)).outDegree x ≤ 2 * 2 ^ r.1)
  have hsum₁ : ∀ T ∈ E₁, η₁ ≤ ∑ r : Fin R₁, √(2 * (2 : ℝ) ^ r.1) * p_buck₁ T r := fun T hT ↦
    (hE1_exp T hT).trans (sqrt_expect_le_sum_dyadic_bucketProb (projPMF Tᶜ p) _ fun x ↦
      (outDegree_le_of_adj_hypergrid (unevenDigraph m_max (projPMF Tᶜ p))
        (fun i ↦ le_maxSide m i.1)
        (fun _ _ huv ↦ (isUnevenEdge_iff.mp (unevenDigraph_adj_iff.mp huv).1).1) x).trans
        (Nat.mul_le_mul (by rw [Fintype.card_coe]; exact Finset.card_le_univ _) (Nat.sub_le _ 1)))
  obtain ⟨r, ξ, E', hd1, hdM1, hξ_pos, hE'_sub, hE'_pos, hbuck, hraw⟩ :=
    exists_dyadic_deg_and_mass_bucket_sharp μ E₁ hE1_pos hM1 p_buck₁
      (fun _ _ ↦ probEvent_le_one _ _) hη1_pos hsum₁
  let P₁_lb : ℝ := α / (384 * (m_max : ℝ) * L_nmα ^ 2)
  have hP1_pos : 0 < P₁_lb := by positivity
  have hζα0' : α / (16 * L_nmα) ≤ ζ * α₀ := hζα0
  have hP1_le : P₁_lb ≤ probEvent μ E₁ * η₁ := by
    calc P₁_lb = α / ((16 * L_nmα) * (24 * (m_max : ℝ) * L_nmα)) := by
          dsimp only [P₁_lb]; congr 1; ring
      _ = (α / (16 * L_nmα)) / (24 * (m_max : ℝ) * L_nmα) := by rw [div_div]
      _ ≤ (ζ * α₀) / (24 * (m_max : ℝ) * L_nmα) := div_le_div_of_nonneg_right hζα0' (by positivity)
      _ = (ζ / 2) * η₁ := by dsimp only [η₁]; rw [div_mul_div_comm]; congr 1; ring
      _ ≤ probEvent μ E₁ * η₁ := mul_le_mul_of_nonneg_right hE1_prob hη1_pos.le
  have hR1_le : (R₁ : ℝ) ≤ (3 / 2 : ℝ) * L_nmα := by
    have h1 := nat_clog_two_le_log (by omega : 1 ≤ M₁ + 1)
    have hnm_pos : (0 : ℝ) < (n : ℝ) * (m_max : ℝ) := by positivity
    have hM1_cast : ((M₁ + 1 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * X := by
      have hnm_le : (n : ℝ) * (m_max : ℝ) ≤ X := by dsimp only [X]; rw [le_div_iff₀ hα]; nlinarith
      push_cast [M₁]; nlinarith
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < ((M₁ + 1 : ℕ) : ℝ)) hM1_cast
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at h2
    have h54 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    change (R₁ : ℝ) ≤ (3 / 2 : ℝ) * (Real.log X + 1); dsimp only [R₁]; linarith
  have hR1_sq : (R₁ : ℝ) ^ 2 ≤ (9 / 4 : ℝ) * L_nmα ^ 2 := by nlinarith
  have hC1_ge1 : 1 ≤ 8 * (R₁ : ℝ) ^ 2 * (M₁ : ℝ) / (probEvent μ E₁ * η₁) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := probEvent_le_one μ E₁
    have hη1_le : η₁ ≤ 1 := by dsimp only [η₁]; rw [div_le_iff₀ (by positivity)]; nlinarith
    have hR1_r : (1 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR1_ge1
    have hM1_r : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM1
    nlinarith
  have hmono := monotone_bucket_ratio hP1_pos hP1_le
    (by positivity : 0 < 8 * (R₁ : ℝ) ^ 2 * (M₁ : ℝ)) (by positivity : 0 < 9 * (R₁ : ℝ) ^ 2) hC1_ge1
  have harg1 : 8 * (R₁ : ℝ) ^ 2 * (M₁ : ℝ) / P₁_lb ≤ 6912 * L_nmα ^ 4 * X ^ 2 := by
    have hM1_eq : (M₁ : ℝ) = (n : ℝ) * (m_max : ℝ) := by push_cast [M₁]; rfl
    have hdiv_eq : 8 * (R₁ : ℝ) ^ 2 * (M₁ : ℝ) / P₁_lb =
        3072 * (R₁ : ℝ) ^ 2 * L_nmα ^ 2 * (X * (m_max : ℝ)) := by
      dsimp only [P₁_lb, X]; rw [hM1_eq]; field_simp [hα.ne', hL_pos.ne']; ring
    rw [hdiv_eq]
    calc 3072 * (R₁ : ℝ) ^ 2 * L_nmα ^ 2 * (X * (m_max : ℝ))
        ≤ 3072 * ((9 / 4 : ℝ) * L_nmα ^ 2) * L_nmα ^ 2 * (X * X) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hm_le_X hX_pos.le)
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR1_sq (by norm_num)) (by positivity)
      _ = 6912 * L_nmα ^ 4 * X ^ 2 := by ring
  have hlog1_ub : Real.log (8 * (R₁ : ℝ) ^ 2 * (M₁ : ℝ) / P₁_lb) + 1 ≤ 8 * L_nmα := by
    have h1 := Real.log_le_log (by positivity) harg1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1
    have hlog6912 : Real.log 6912 ≤ 9 := log_le_of_le_exp_nat (by norm_num) (by norm_num)
    have hlogL := log_le_half hL_pos
    have hlogX_eq : Real.log X = L_nmα - 1 := by change Real.log X = (Real.log X + 1) - 1; ring
    linarith
  have hfinal1 :
      α / ((2 ^ 20 : ℝ) * (m_max : ℝ) * L_nmα ^ 5) ≤
        P₁_lb / (9 * (R₁ : ℝ) ^ 2 * (Real.log (8 * (R₁ : ℝ) ^ 2 * (M₁ : ℝ) / P₁_lb) + 1)) := by
    have hlog1_pos : 0 < Real.log (8 * (R₁ : ℝ) ^ 2 * (M₁ : ℝ) / P₁_lb) + 1 := by
      linarith [Real.log_nonneg (hC1_ge1.trans (div_le_div_of_nonneg_left (by positivity)
        hP1_pos hP1_le))]
    dsimp only [P₁_lb]; rw [div_div]
    refine div_le_div_of_nonneg_left hα.le (by positivity) ?_
    calc 384 * (m_max : ℝ) * L_nmα ^ 2 *
          (9 * (R₁ : ℝ) ^ 2 * (Real.log (8 * (R₁ : ℝ) ^ 2 * (M₁ : ℝ) / P₁_lb) + 1))
        ≤ 384 * (m_max : ℝ) * L_nmα ^ 2 * (9 * ((9 / 4 : ℝ) * L_nmα ^ 2) * (8 * L_nmα)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hR1_sq (by norm_num)) hlog1_ub
            hlog1_pos.le (by positivity)
      _ = 62208 * ((m_max : ℝ) * L_nmα ^ 5) := by ring
      _ ≤ (2 ^ 20 : ℝ) * ((m_max : ℝ) * L_nmα ^ 5) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 ^ 20 : ℝ) * (m_max : ℝ) * L_nmα ^ 5 := by ring
  exact ⟨2 ^ r.1, probEvent μ E', ξ, E', hd1, hdM1, hE'_pos, hξ_pos,
    fun T hT ↦ hE1_card T (hE'_sub hT), le_rfl, hbuck, (hfinal1.trans hmono).trans hraw⟩

private lemma sec4_2_case2_arith (n m_max κ d : ℕ) (hn2 : 2 ≤ n) (hm2 : 2 ≤ m_max)
    (hκ1 : 1 ≤ κ) {α α₀ ζ P_Eκ P_E' ξ : ℝ} (hα : 0 < α) (hα_le1 : α ≤ 1)
    (hα0_pos : 0 < α₀)
    (hζα0 : α / (16 * (Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1)) ≤ ζ * α₀)
    (hP_Eκ_pos : 0 < P_Eκ) (hP_Eκ_le1 : P_Eκ ≤ 1)
    (hEκ_lb : ζ / (96 * (Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1)) ≤ P_Eκ)
    (hη2_le :
      (m_max : ℝ) ^ κ * α₀ /
          (1152 * (m_max : ℝ) ^ 3 * (Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1) ^ 2) ≤
        (n : ℝ))
    (hraw :
      let L_nmα := Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1
      let η₂ := (m_max : ℝ) ^ κ * α₀ / (1152 * (m_max : ℝ) ^ 3 * L_nmα ^ 2)
      let R₂ := Nat.clog 2 (n + 1)
      P_Eκ * η₂ / (9 * (R₂ : ℝ) ^ 2 * (Real.log (8 * (R₂ : ℝ) ^ 2 * (n : ℝ) / (P_Eκ * η₂)) + 1)) ≤
        P_E' * √(d : ℝ) * ξ) :
    let L_nmα := Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1
    (m_max : ℝ) ^ κ * α / ((2 ^ 30 : ℝ) * (m_max : ℝ) ^ 3 * L_nmα ^ 7) ≤
      P_E' * √(d : ℝ) * ξ := by
  intro L_nmα
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm2
  let X : ℝ := (n : ℝ) * (m_max : ℝ) / α
  have hX_ge4 : 4 ≤ X := by dsimp only [X]; rw [le_div_iff₀ hα]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X := log_X_ge_one hX_ge4
  have hL_ge2 : 2 ≤ L_nmα := by change 2 ≤ Real.log X + 1; linarith
  have hL_pos : 0 < L_nmα := by linarith
  have hm_le_X : (m_max : ℝ) ≤ X := by dsimp only [X]; rw [le_div_iff₀ hα]; nlinarith
  let η₂ : ℝ := (m_max : ℝ) ^ κ * α₀ / (1152 * (m_max : ℝ) ^ 3 * L_nmα ^ 2)
  have hη2_pos : 0 < η₂ := by positivity
  let R₂ : ℕ := Nat.clog 2 (n + 1)
  have hR2_ge1 : 1 ≤ R₂ := one_le_nat_clog_of_two_le (by omega)
  have hR2_pos : (0 : ℝ) < (R₂ : ℝ) := by exact_mod_cast (by omega : 0 < R₂)
  let P₂_lb : ℝ := (m_max : ℝ) ^ κ * α / (1769472 * (m_max : ℝ) ^ 3 * L_nmα ^ 4)
  have hP2_pos : 0 < P₂_lb := by positivity
  have hζα0' : α / (16 * L_nmα) ≤ ζ * α₀ := hζα0
  have hP2_le : P₂_lb ≤ P_Eκ * η₂ := by
    calc P₂_lb = ((m_max : ℝ) ^ κ * α) /
            ((16 * L_nmα) * (110592 * (m_max : ℝ) ^ 3 * L_nmα ^ 3)) := by
          dsimp only [P₂_lb]; congr 1; ring
      _ = (m_max : ℝ) ^ κ * (α / (16 * L_nmα)) /
            (110592 * (m_max : ℝ) ^ 3 * L_nmα ^ 3) := by rw [← div_div, mul_div_assoc]
      _ ≤ (m_max : ℝ) ^ κ * (ζ * α₀) / (110592 * (m_max : ℝ) ^ 3 * L_nmα ^ 3) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hζα0' (by positivity))
              (by positivity)
      _ = (ζ / (96 * L_nmα)) * η₂ := by
            dsimp only [η₂]; rw [div_mul_div_comm]; congr 1 <;> ring
      _ ≤ P_Eκ * η₂ := mul_le_mul_of_nonneg_right hEκ_lb hη2_pos.le
  have hR2_le : (R₂ : ℝ) ≤ (3 / 2 : ℝ) * L_nmα := by
    have h1 := nat_clog_two_le_log (by omega : 1 ≤ n + 1)
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ X := by
      push_cast; dsimp only [X]; rw [le_div_iff₀ hα]; nlinarith
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn1_le
    change (R₂ : ℝ) ≤ (3 / 2 : ℝ) * (Real.log X + 1); dsimp only [R₂]; linarith
  have hR2_sq : (R₂ : ℝ) ^ 2 ≤ (9 / 4 : ℝ) * L_nmα ^ 2 := by nlinarith
  have hC2_ge1 : 1 ≤ 8 * (R₂ : ℝ) ^ 2 * (n : ℝ) / (P_Eκ * η₂) := by
    rw [le_div_iff₀ (by positivity)]
    have hR2_r : (1 : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hR2_ge1
    have hR2_sq1 : (1 : ℝ) ≤ (R₂ : ℝ) ^ 2 := one_le_pow₀ hR2_r
    have hprod_le : P_Eκ * η₂ ≤ (n : ℝ) :=
      (mul_le_mul hP_Eκ_le1 hη2_le hη2_pos.le zero_le_one).trans_eq (one_mul _)
    nlinarith only [hprod_le, hR2_sq1, hn_real]
  have hmono := monotone_bucket_ratio hP2_pos hP2_le
    (by positivity : 0 < 8 * (R₂ : ℝ) ^ 2 * (n : ℝ)) (by positivity : 0 < 9 * (R₂ : ℝ) ^ 2) hC2_ge1
  have harg2 : 8 * (R₂ : ℝ) ^ 2 * (n : ℝ) / P₂_lb ≤ 15925248 * L_nmα ^ 6 * X ^ 3 := by
    have hpow_ge2 : (2 : ℝ) ≤ (m_max : ℝ) ^ κ :=
      ((by norm_num : (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ)).le.trans
        (pow_le_pow_right₀ (by norm_num) hκ1)).trans (pow_le_pow_left₀ (by norm_num) hm_real κ)
    have hdiv_eq : 8 * (R₂ : ℝ) ^ 2 * (n : ℝ) / P₂_lb =
        8 * 1769472 * (R₂ : ℝ) ^ 2 * L_nmα ^ 4 * (X * (m_max : ℝ) ^ 2) / (m_max : ℝ) ^ κ := by
      dsimp only [P₂_lb, X]; field_simp [hα.ne', hL_pos.ne']
    rw [hdiv_eq]
    calc 8 * 1769472 * (R₂ : ℝ) ^ 2 * L_nmα ^ 4 * (X * (m_max : ℝ) ^ 2) / (m_max : ℝ) ^ κ
        ≤ 8 * 1769472 * ((9 / 4 : ℝ) * L_nmα ^ 2) * L_nmα ^ 4 * (X * X ^ 2) / 2 := by
          refine div_le_div₀ (by positivity) ?_ (by norm_num) hpow_ge2
          refine mul_le_mul ?_
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm_le_X 2) hX_pos.le)
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR2_sq (by norm_num)) (by positivity)
      _ = 15925248 * L_nmα ^ 6 * X ^ 3 := by ring
  have hlog2_ub : Real.log (8 * (R₂ : ℝ) ^ 2 * (n : ℝ) / P₂_lb) + 1 ≤ 14 * L_nmα := by
    have h1 := Real.log_le_log (by positivity) harg2
    have hm1 : Real.log (15925248 * L_nmα ^ 6 * X ^ 3) =
        Real.log (15925248 * L_nmα ^ 6) + Real.log (X ^ 3) :=
      Real.log_mul (by positivity) (by positivity)
    have hm2 : Real.log (15925248 * L_nmα ^ 6) =
        Real.log 15925248 + Real.log (L_nmα ^ 6) :=
      Real.log_mul (by norm_num) (by positivity)
    have hp1 : Real.log (L_nmα ^ (6 : ℕ)) = (6 : ℝ) * Real.log L_nmα := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have hp2 : Real.log (X ^ (3 : ℕ)) = (3 : ℝ) * Real.log X := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have hlogC : Real.log 15925248 ≤ 17 := log_le_of_le_exp_nat (by norm_num) (by norm_num)
    have hlogL := log_le_half hL_pos
    have hlogX_eq : Real.log X = L_nmα - 1 := by change Real.log X = (Real.log X + 1) - 1; ring
    linarith only [h1, hm1, hm2, hp1, hp2, hlogC, hlogL, hlogX_eq, hL_ge2]
  have hfinal2 :
      (m_max : ℝ) ^ κ * α / ((2 ^ 30 : ℝ) * (m_max : ℝ) ^ 3 * L_nmα ^ 7) ≤
        P₂_lb / (9 * (R₂ : ℝ) ^ 2 * (Real.log (8 * (R₂ : ℝ) ^ 2 * (n : ℝ) / P₂_lb) + 1)) := by
    have hlog2_pos : 0 < Real.log (8 * (R₂ : ℝ) ^ 2 * (n : ℝ) / P₂_lb) + 1 :=
      add_pos_of_nonneg_of_pos (Real.log_nonneg (hC2_ge1.trans (div_le_div_of_nonneg_left
        (by positivity) hP2_pos hP2_le))) zero_lt_one
    have hdiv_P2 :
        P₂_lb / (9 * (R₂ : ℝ) ^ 2 * (Real.log (8 * (R₂ : ℝ) ^ 2 * (n : ℝ) / P₂_lb) + 1)) =
        (m_max : ℝ) ^ κ * α / (1769472 * (m_max : ℝ) ^ 3 * L_nmα ^ 4 *
          (9 * (R₂ : ℝ) ^ 2 * (Real.log (8 * (R₂ : ℝ) ^ 2 * (n : ℝ) / P₂_lb) + 1))) := by
      dsimp only [P₂_lb]; rw [div_div]
    rw [hdiv_P2]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    calc 1769472 * (m_max : ℝ) ^ 3 * L_nmα ^ 4 *
          (9 * (R₂ : ℝ) ^ 2 * (Real.log (8 * (R₂ : ℝ) ^ 2 * (n : ℝ) / P₂_lb) + 1))
        ≤ 1769472 * (m_max : ℝ) ^ 3 * L_nmα ^ 4 *
          (9 * ((9 / 4 : ℝ) * L_nmα ^ 2) * (14 * L_nmα)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hR2_sq (by norm_num)) hlog2_ub
            hlog2_pos.le (by positivity)
      _ = 501645312 * ((m_max : ℝ) ^ 3 * L_nmα ^ 7) := by ring
      _ ≤ (2 ^ 30 : ℝ) * ((m_max : ℝ) ^ 3 * L_nmα ^ 7) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 ^ 30 : ℝ) * (m_max : ℝ) ^ 3 * L_nmα ^ 7 := by ring
  exact (hfinal2.trans hmono).trans hraw

private lemma sec4_2_case2 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (ht1 : 1 ≤ t) (htn : t < Fintype.card ι)
    (p : PMF (Hypergrid m)) {α α₀ ζ : ℝ} (hα : 0 < α) (hα_le1 : α ≤ 1)
    (hα0_gt : α / 10 < α₀) (hζ_pos : 0 < ζ)
    (hζα0 : α / (16 * (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / α) + 1)) ≤ ζ * α₀)
    {E₂ : Finset (Finset ι)}
    (hE2_card : ∀ T ∈ E₂, T.card = t ∧ α₀ ≤ tvDistUniform (projPMF Tᶜ p))
    (hE2_prob : ζ / 2 ≤ probEvent (uniformSubsetPMF t htn.le) E₂)
    (hE2_not1 : ∀ T ∈ E₂,
      ¬ (α₀ / (12 * (maxSide m : ℝ) *
          (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / α) + 1)) ≤
        expectPMF (projPMF Tᶜ p) (fun x ↦
          √((unevenDigraph (maxSide m) (projPMF Tᶜ p)).outDegree x : ℝ)))) :
    let n := Fintype.card ι
    let m_max := maxSide m
    let L_nmα := Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1
    ∃ (κ d : ℕ) (ζ' ξ : ℝ) (E' : Finset (Finset ι)),
      1 ≤ κ ∧ (κ : ℝ) ≤ 24 * Real.log (10 * (n : ℝ) * (m_max : ℝ) / α) ∧
      1 ≤ d ∧ d ≤ n ∧ 0 < ζ' ∧ 0 < ξ ∧ (∀ T ∈ E', T.card = t) ∧
      ζ' ≤ probEvent (uniformSubsetPMF t htn.le) E' ∧
      (∀ T ∈ E', ξ ≤ probEvent (projPMF Tᶜ p) (univ.filter fun x ↦
        d ≤ fiberOutDeg m_max (projPMF Tᶜ p) κ x ∧
        fiberOutDeg m_max (projPMF Tᶜ p) κ x ≤ 2 * d)) ∧
      (m_max : ℝ) ^ κ * α / ((2 ^ 30 : ℝ) * (m_max : ℝ) ^ 3 * L_nmα ^ 7) ≤
        ζ' * √(d : ℝ) * ξ := by
  classical
  intro n m_max L_nmα; let μ := uniformSubsetPMF t htn.le
  have hn1 : 1 ≤ n := by omega
  have hm2 : 2 ≤ m_max := two_le_maxSide m
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm2
  have hα0_pos : 0 < α₀ := by linarith
  let X : ℝ := (n : ℝ) * (m_max : ℝ) / α
  have hX_ge4 : 4 ≤ X := by dsimp only [X]; rw [le_div_iff₀ hα]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X := log_X_ge_one hX_ge4
  have hL_ge2 : 2 ≤ L_nmα := by change 2 ≤ Real.log X + 1; linarith
  have hL_pos : 0 < L_nmα := by linarith
  have hlog10X_le : Real.log (10 * X) ≤ 2 * L_nmα := by
    rw [Real.log_mul (by norm_num) hX_pos.ne']
    change Real.log 10 + Real.log X ≤ 2 * (Real.log X + 1)
    linarith [log_ten_le_five_halves]
  have hlog10X_ge1 : 1 ≤ Real.log (10 * X) := hlogX_ge1.trans (Real.log_le_log hX_pos (by linarith))
  let K_max_nat : ℕ := ⌊24 * Real.log (10 * X)⌋₊
  have hKmax_ge1 : 1 ≤ K_max_nat := Nat.le_floor (by push_cast; linarith)
  have hKmax_le_real : (K_max_nat : ℝ) ≤ 24 * Real.log (10 * X) := Nat.floor_le (by positivity)
  have hKmax_le_48L : (K_max_nat : ℝ) ≤ 48 * L_nmα := by linarith
  let E_κ : ℕ → Finset (Finset ι) := fun κ ↦ E₂.filter fun T ↦
    (m_max : ℝ) ^ κ * α₀ / (1152 * (m_max : ℝ) ^ 3 * L_nmα ^ 2) ≤
      expectPMF (projPMF Tᶜ p) (fun x ↦ √(fiberOutDeg m_max (projPMF Tᶜ p) κ x : ℝ))
  have hcover_κ : E₂ ⊆ (Finset.Icc 1 K_max_nat).biUnion E_κ := by
    intro T hT
    have hT_card := (hE2_card T hT).1; have hβ_ge := (hE2_card T hT).2
    have hlog_kT : Real.log (2 * (Fintype.card ↥(Tᶜ : Finset ι) : ℝ) + 2) ≤ L_nmα := by
      have hcard_le : Fintype.card ↥(Tᶜ : Finset ι) ≤ n - 1 := by
        rw [Fintype.card_coe, Finset.card_compl, hT_card]; omega
      have h2k : 2 * (Fintype.card ↥(Tᶜ : Finset ι) : ℝ) + 2 ≤ X := by
        have hcast : (Fintype.card ↥(Tᶜ : Finset ι) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
        rw [Nat.cast_sub hn1, Nat.cast_one] at hcast
        dsimp only [X]; rw [le_div_iff₀ hα]; nlinarith
      have h1 := Real.log_le_log (by positivity) h2k; change _ ≤ Real.log X + 1; linarith
    have hlog_kT_pos : 0 < Real.log (2 * (Fintype.card ↥(Tᶜ : Finset ι) : ℝ) + 2) :=
      Real.log_pos (by linarith [(Nat.cast_nonneg (Fintype.card ↥(Tᶜ : Finset ι)) : (0 : ℝ) ≤ _)])
    rcases fiber_lemma3_6 hm2 (fun i : ↥(Tᶜ : Finset ι) ↦ le_maxSide m i.1) (projPMF Tᶜ p) with
        hA | ⟨hβ_pos, hk_ge1, κ, hκ1, hκ_ub, hκ_exp⟩
    · exfalso; apply hE2_not1 T hT
      exact ((div_le_div_of_nonneg_left hα0_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left hlog_kT (by positivity))).trans
        (div_le_div_of_nonneg_right hβ_ge (by positivity))).trans hA
    · have hk_le_n : (Fintype.card ↥(Tᶜ : Finset ι) : ℝ) ≤ (n : ℝ) := by
        rw [Fintype.card_coe]; exact_mod_cast Finset.card_le_univ _
      have hk1r : (1 : ℝ) ≤ (Fintype.card ↥(Tᶜ : Finset ι) : ℝ) := by exact_mod_cast hk_ge1
      have harg_le : (Fintype.card ↥(Tᶜ : Finset ι) : ℝ) * (m_max : ℝ) /
          tvDistUniform (projPMF Tᶜ p) ≤ 10 * X :=
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hk_le_n (by positivity))
          (by positivity) (by linarith : α / 10 ≤ tvDistUniform (projPMF Tᶜ p))).trans_eq
          (by dsimp only [X]; ring)
      have hlog_arg_le := Real.log_le_log
        (by positivity : 0 < (Fintype.card ↥(Tᶜ : Finset ι) : ℝ) * (m_max : ℝ) /
          tvDistUniform (projPMF Tᶜ p)) harg_le
      have hlog_arg_pos : 0 < Real.log ((Fintype.card ↥(Tᶜ : Finset ι) : ℝ) * (m_max : ℝ) /
          tvDistUniform (projPMF Tᶜ p)) := by
        have hβ1 := tvDistUniform_le_one (projPMF Tᶜ p)
        have hge2 : (2 : ℝ) ≤ (Fintype.card ↥(Tᶜ : Finset ι) : ℝ) * (m_max : ℝ) /
            tvDistUniform (projPMF Tᶜ p) := by rw [le_div_iff₀ hβ_pos]; nlinarith
        exact Real.log_pos (by linarith)
      have hκ_le_Kmax : κ ≤ K_max_nat :=
        Nat.le_floor (hκ_ub.trans (mul_le_mul_of_nonneg_left hlog_arg_le (by norm_num)))
      refine Finset.mem_biUnion.mpr ⟨κ, Finset.mem_Icc.mpr ⟨hκ1, hκ_le_Kmax⟩,
        Finset.mem_filter.mpr ⟨hT, le_trans ?_ hκ_exp⟩⟩
      have hden : 576 * (m_max : ℝ) ^ 3 *
          Real.log (2 * (Fintype.card ↥(Tᶜ : Finset ι) : ℝ) + 2) *
          Real.log ((Fintype.card ↥(Tᶜ : Finset ι) : ℝ) * (m_max : ℝ) /
            tvDistUniform (projPMF Tᶜ p)) ≤ 1152 * (m_max : ℝ) ^ 3 * L_nmα ^ 2 := by
        have hprod := mul_le_mul hlog_kT (hlog_arg_le.trans hlog10X_le) hlog_arg_pos.le hL_pos.le
        have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 576 * (m_max : ℝ) ^ 3)
        linarith
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβ_ge (by positivity)) (by positivity))
  obtain ⟨κ, hκ_mem, hκ_prob⟩ := exists_ge_div_card_of_sum_ge
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hKmax_ge1⟩⟩
    ((probEvent_mono μ hcover_κ).trans (probEvent_biUnion_le μ _ E_κ))
  simp only [Nat.card_Icc, add_tsub_cancel_right] at hκ_prob
  have hκ1 : 1 ≤ κ := (Finset.mem_Icc.mp hκ_mem).1
  have hκ_le : (κ : ℝ) ≤ 24 * Real.log (10 * (n : ℝ) * (m_max : ℝ) / α) :=
    ((by exact_mod_cast (Finset.mem_Icc.mp hκ_mem).2 : (κ : ℝ) ≤ K_max_nat).trans
      hKmax_le_real).trans_eq (by congr 2; dsimp only [X]; ring)
  have hEκ_lb : ζ / (96 * L_nmα) ≤ probEvent μ (E_κ κ) := by
    refine le_trans ?_ hκ_prob
    calc ζ / (96 * L_nmα) = (ζ / 2) / (48 * L_nmα) := by
          rw [div_div]; congr 1; ring
      _ ≤ probEvent μ E₂ / (48 * L_nmα) := div_le_div_of_nonneg_right hE2_prob (by positivity)
      _ ≤ probEvent μ E₂ / (K_max_nat : ℝ) := div_le_div_of_nonneg_left (probEvent_nonneg _ _)
            (by exact_mod_cast (by omega : 0 < K_max_nat)) hKmax_le_48L
  have hEκ_pos : 0 < probEvent μ (E_κ κ) := lt_of_lt_of_le (by positivity) hEκ_lb
  let η₂ : ℝ := (m_max : ℝ) ^ κ * α₀ / (1152 * (m_max : ℝ) ^ 3 * L_nmα ^ 2)
  have hη2_pos : 0 < η₂ := by positivity
  let R₂ : ℕ := Nat.clog 2 (n + 1)
  let p_buck₂ : Finset ι → Fin R₂ → ℝ := fun T r ↦ probEvent (projPMF Tᶜ p) (univ.filter fun x ↦
    2 ^ r.1 ≤ fiberOutDeg m_max (projPMF Tᶜ p) κ x ∧
    fiberOutDeg m_max (projPMF Tᶜ p) κ x ≤ 2 * 2 ^ r.1)
  have hsum₂ : ∀ T ∈ E_κ κ, η₂ ≤ ∑ r : Fin R₂, √(2 * (2 : ℝ) ^ r.1) * p_buck₂ T r := fun T hT ↦
    (Finset.mem_filter.mp hT).2.trans (sqrt_expect_le_sum_dyadic_bucketProb (projPMF Tᶜ p) _
      fun x ↦ (fiberOutDeg_le_card m_max (projPMF Tᶜ p) κ x).trans
        (by rw [Fintype.card_coe]; exact Finset.card_le_univ _))
  obtain ⟨r, ξ, E', hd1, hdn, hξ_pos, hE'_sub, hE'_pos, hbuck, hraw⟩ :=
    exists_dyadic_deg_and_mass_bucket_sharp μ (E_κ κ) hEκ_pos hn1 p_buck₂
      (fun _ _ ↦ probEvent_le_one _ _) hη2_pos hsum₂
  obtain ⟨T₀, hT₀⟩ : (E_κ κ).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, probEvent_def, Finset.sum_empty] at hEκ_pos; exact lt_irrefl 0 hEκ_pos
  have hdeg_le (x : Hypergrid (fun i : ↥(T₀ᶜ : Finset ι) ↦ m i.1)) :
      (fiberOutDeg m_max (projPMF T₀ᶜ p) κ x : ℝ) ≤ (n : ℝ) := by
    have hle : fiberOutDeg m_max (projPMF T₀ᶜ p) κ x ≤ n :=
      (fiberOutDeg_le_card m_max (projPMF T₀ᶜ p) κ x).trans
        (by rw [Fintype.card_coe]; exact Finset.card_le_univ _)
    exact_mod_cast hle
  have hη2_le : η₂ ≤ (n : ℝ) := ((Finset.mem_filter.mp hT₀).2.trans
    (expectPMF_le_of_le _ fun x ↦ Real.sqrt_le_sqrt (hdeg_le x))).trans
    (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  refine ⟨κ, 2 ^ r.1, probEvent μ E', ξ, E', hκ1, hκ_le, hd1, hdn, hE'_pos, hξ_pos,
    fun T hT ↦ (hE2_card T (Finset.filter_subset _ E₂ (hE'_sub hT))).1,
    le_rfl, hbuck, ?_⟩
  exact sec4_2_case2_arith n m_max κ (2 ^ r.1) (by omega) hm2 hκ1 hα hα_le1 hα0_pos
    hζα0 hEκ_pos (probEvent_le_one _ _) hEκ_lb hη2_le hraw

/-- Separating into cases: combines outer dyadic bucketing over `T ~ uniformSubsetPMF t htn.le`,
the fiber outdegree reduction `fiber_lemma3_6`, and two-stage dyadic bucketing to yield either a
dense family of `t`-subsets with bounded dyadic outdegrees in `unevenDigraph` (Case 1) or at a
common scale `κ` in `fiberOutDeg` (Case 2). -/
theorem sec4_2_case_split {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (ht1 : 1 ≤ t) (htn : t < Fintype.card ι)
    (p : PMF (Hypergrid m))
    (hα : 0 < expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p))) :
    let n := Fintype.card ι
    let m_max := maxSide m
    let α := expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p))
    let L_nmα := Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1
    (∃ (d : ℕ) (ζ' ξ : ℝ) (E' : Finset (Finset ι)),
      1 ≤ d ∧ d ≤ n * m_max ∧ 0 < ζ' ∧ 0 < ξ ∧ (∀ T ∈ E', T.card = t) ∧
      ζ' ≤ probEvent (uniformSubsetPMF t htn.le) E' ∧
      (∀ T ∈ E', ξ ≤ probEvent (projPMF Tᶜ p) (univ.filter fun x ↦
        d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree x ∧
        (unevenDigraph m_max (projPMF Tᶜ p)).outDegree x ≤ 2 * d)) ∧
      α / ((2 ^ 20 : ℝ) * (m_max : ℝ) * L_nmα ^ 5) ≤ ζ' * √(d : ℝ) * ξ) ∨
    (∃ (κ d : ℕ) (ζ' ξ : ℝ) (E' : Finset (Finset ι)),
      1 ≤ κ ∧ (κ : ℝ) ≤ 24 * Real.log (10 * (n : ℝ) * (m_max : ℝ) / α) ∧
      1 ≤ d ∧ d ≤ n ∧ 0 < ζ' ∧ 0 < ξ ∧ (∀ T ∈ E', T.card = t) ∧
      ζ' ≤ probEvent (uniformSubsetPMF t htn.le) E' ∧
      (∀ T ∈ E', ξ ≤ probEvent (projPMF Tᶜ p) (univ.filter fun x ↦
        d ≤ fiberOutDeg m_max (projPMF Tᶜ p) κ x ∧
        fiberOutDeg m_max (projPMF Tᶜ p) κ x ≤ 2 * d)) ∧
      (m_max : ℝ) ^ κ * α / ((2 ^ 30 : ℝ) * (m_max : ℝ) ^ 3 * L_nmα ^ 7) ≤
        ζ' * √(d : ℝ) * ξ) := by
  classical
  intro n m_max α L_nmα
  have hα_pos : 0 < α := hα
  have hα_le1 : α ≤ 1 := expectPMF_le_of_le _ fun _ ↦ tvDistUniform_le_one _
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast two_le_maxSide m
  obtain ⟨α₀, E₀, ζ, hE₀, hα0_gt, hα0_le1, hζ_eq, hζ_pos, hζα0_raw⟩ :=
    outer_dyadic_bucket_sharp htn.le p hα
  have hα0_pos : 0 < α₀ := by linarith
  have hlog1α_le_L : Real.log (1 / α) + 1 ≤ L_nmα := by
    have h1 : 1 / α ≤ (n : ℝ) * (m_max : ℝ) / α :=
      div_le_div_of_nonneg_right (by nlinarith) hα_pos.le
    linarith [Real.log_le_log (by positivity) h1]
  have hζα0 : α / (16 * L_nmα) ≤ ζ * α₀ := by
    have hlog1α_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα_pos]; linarith)
    exact (div_le_div_of_nonneg_left hα_pos.le (by positivity) (by linarith)).trans hζα0_raw
  let E₁ : Finset (Finset ι) := E₀.filter fun T ↦
    α₀ / (12 * (m_max : ℝ) * L_nmα) ≤
      expectPMF (projPMF Tᶜ p) (fun x ↦
        √((unevenDigraph m_max (projPMF Tᶜ p)).outDegree x : ℝ))
  let E₂ : Finset (Finset ι) := E₀ \ E₁
  have hsplit : probEvent (uniformSubsetPMF t htn.le) E₁ +
      probEvent (uniformSubsetPMF t htn.le) E₂ = ζ := by
    rw [hζ_eq]; exact probEvent_filter_add_sdiff _ E₀ _
  by_cases hcase1 : ζ / 2 ≤ probEvent (uniformSubsetPMF t htn.le) E₁
  · exact Or.inl (sec4_2_case1 ht1 htn p hα_pos hα_le1 hα0_pos hα0_le1 hζ_pos hζα0
      (fun T hT ↦ (hE₀ T (Finset.filter_subset _ E₀ hT)).1) hcase1
      (fun T hT ↦ (Finset.mem_filter.mp hT).2))
  · push Not at hcase1
    exact Or.inr (sec4_2_case2 ht1 htn p hα_pos hα_le1 hα0_gt hζ_pos hζα0
      (fun T hT ↦ hE₀ T (Finset.mem_sdiff.mp hT).1) (by linarith)
      (fun T hT h1 ↦ (Finset.mem_sdiff.mp hT).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hT).1, h1⟩)))

end CaseSplit

end Papers.arxiv_2302_09013
