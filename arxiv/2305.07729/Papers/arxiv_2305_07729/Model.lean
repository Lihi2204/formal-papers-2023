module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suat Evren, "Social Surplus Maximization in
   Sponsored Search Auctions Requires Communication", arXiv:2305.07729 (v1),
   https://arxiv.org/abs/2305.07729v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.PrivateOutput
public import PaperLib.Data.Fin.MonotoneCount
import Mathlib.Algebra.Order.Rearrangement

/-!
# Sponsored Search Model, Rearrangement Optimality, OSSI, and Permutation Problem

This module formalizes the communication complexity preliminaries, sponsored search surplus model,
tick-size discretization, and problem definitions from Section 2 and Subsection 3.1 of Suat Evren,
"Social Surplus Maximization in Sponsored Search Auctions Requires Communication"
(`arXiv:2305.07729v1`, `main.tex`), under standard Lean axioms:

1. **Fooling-set lower bounds**: deterministic one-party-output complexity lower bounds in both
   real-logarithm and ceiling-logarithm forms, plus the specialization to bit-string functions.
2. **Sponsored search social surplus and rearrangement optimality**: definition of `socialSurplus`
   and `optimalSocialSurplus`, permutation invariance of `optimalSocialSurplus`, optimality of the
   identity assignment for antitone valuations and click-through rates via the rearrangement
   inequality, and evaluation via `Tuple.descendingSort`.
3. **Tick-size $2^{-m}$ correspondence and OSSI**: normalized click-through rates `tickRate`,
   integer-scaled input structures `OSSIWebsiteInput` and `OSSIBidderInput` with exact
   stars-and-bars cardinalities, the sorted and unsorted Optimal Social Surplus Inequality problems
   (`ossiFun`, `ossiUnsortedFun`), and invariance of deterministic communication complexity under
   local sorting.
4. **Permutation Problem (PP) and bit-string encoding**: the tuple permutation decision function
   `ppFun`, its characterization via `Tuple.descendingSort` and uniqueness on monotone tuples,
   the canonical bit-string equivalence `bitStringEquivTuple`, and complexity preservation for
   `ppBitFun`.

## Main declarations

- `foolingSet_logb_le_complexity`, `foolingSet_logb_le_complexity_bitstring`,
  `foolingSet_clog_le_complexity`: fooling-set communication lower bounds.
- `socialSurplus`, `optimalSocialSurplus`, `socialSurplus_perm_le_refl`,
  `optimalSocialSurplus_eq_refl`, `optimalSocialSurplus_comp_perm_left`,
  `optimalSocialSurplus_comp_perm_right`, `optimalSocialSurplus_eq_sum_descendingSort`:
  sponsored search surplus and rearrangement optimality.
- `tickRate`, `OSSIWebsiteInput`, `OSSIBidderInput`, `ossiWebsiteInputEquiv`,
  `ossiBidderInputEquiv`, `card_ossiBidderInput`, `card_ossiWebsiteInput`,
  `sum_mul_lt_n_mul_two_pow`, `ossiFun`, `ossiUnsortedFun`,
  `privateOutputComplexity_ossiUnsortedFun_eq_ossiFun`: OSSI problem and equivalences.
- `ppFun`, `ppFun_eq_decide_descendingSort_eq`, `ppFun_monotone_eq_true_iff`,
  `bitStringEquivTuple`, `ppBitFun`, `privateOutputComplexity_ppBitFun_eq_ppFun`:
  Permutation Problem and bit-string encoding.

## Source correspondence

From `main.tex` (`arXiv:2305.07729v1`):
- Section 2.1: `foolingSet_logb_le_complexity`,
  `foolingSet_logb_le_complexity_bitstring`, `foolingSet_clog_le_complexity`.
- Section 2.2 (`\label{rearrangement ineq}` and discrete tick-size OSSI model): `socialSurplus`,
  `optimalSocialSurplus`, `socialSurplus_perm_le_refl`, `optimalSocialSurplus_eq_refl`,
  `tickRate`, `OSSIWebsiteInput`, `OSSIBidderInput`, `sum_mul_lt_n_mul_two_pow`, `ossiFun`,
  `ossiUnsortedFun`, `privateOutputComplexity_ossiUnsortedFun_eq_ossiFun`.
- Section 3.1 (Permutation Problem definition): `ppFun`, `bitStringEquivTuple`, `ppBitFun`,
  `privateOutputComplexity_ppBitFun_eq_ppFun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_07729

/-! ### Fooling-Set Lower Bounds -/

section FoolingSetBounds

/-- **Fooling-Set Real-Logarithm Complexity Lower Bound**: if `F` is a finite fooling set for a
Boolean function `f : X × Y → Bool` with finite right input space `Y`, then
`Real.logb 2 (F.card : ℝ) ≤ CommunicationComplexity.privateOutputComplexity f`. -/
theorem foolingSet_logb_le_complexity {X Y : Type*} [Finite Y] {f : X × Y → Bool}
    {F : Finset (X × Y)} (hF : CommunicationComplexity.IsFoolingSet f (F : Set (X × Y))) :
    Real.logb 2 (F.card : ℝ) ≤ (CommunicationComplexity.privateOutputComplexity f : ℝ) :=
  let inst := Fintype.ofFinite Y
  CommunicationComplexity.logb_card_le_privateOutputComplexity
    ⟨Nat.clog 2 (@Fintype.card Y inst),
      @CommunicationComplexity.hasPrivateOutputComplexity_clog_of_fintype_right _ _ _ inst _ f⟩ hF

/-- Specialization of the fooling-set real-logarithm complexity lower bound to bit-string inputs
`(Fin N → Bool) × (Fin M → Bool) → Bool`. -/
theorem foolingSet_logb_le_complexity_bitstring {N M : ℕ}
    {f : (Fin N → Bool) × (Fin M → Bool) → Bool}
    {F : Finset ((Fin N → Bool) × (Fin M → Bool))}
    (hF : CommunicationComplexity.IsFoolingSet f (F : Set ((Fin N → Bool) × (Fin M → Bool)))) :
    Real.logb 2 (F.card : ℝ) ≤ (CommunicationComplexity.privateOutputComplexity f : ℝ) :=
  foolingSet_logb_le_complexity hF

/-- **Fooling-Set Ceiling-Logarithm Complexity Lower Bound**: if `F` is a finite fooling set for
`f : X × Y → Bool` with finite right input space `Y`, then
`Nat.clog 2 F.card ≤ CommunicationComplexity.privateOutputComplexity f`. -/
theorem foolingSet_clog_le_complexity {X Y : Type*} [Finite Y] {f : X × Y → Bool}
    {F : Finset (X × Y)} (hF : CommunicationComplexity.IsFoolingSet f (F : Set (X × Y))) :
    Nat.clog 2 F.card ≤ CommunicationComplexity.privateOutputComplexity f :=
  let inst := Fintype.ofFinite Y
  CommunicationComplexity.clog_card_le_privateOutputComplexity
    ⟨Nat.clog 2 (@Fintype.card Y inst),
      @CommunicationComplexity.hasPrivateOutputComplexity_clog_of_fintype_right _ _ _ inst _ f⟩ hF

end FoolingSetBounds

/-! ### Sponsored Search Surplus and Rearrangement Inequality -/

section SocialSurplus

/-- Total social surplus $\sum_{i} v_i \cdot \alpha_{\sigma(i)}$ achieved by assigning bidder $i$
to slot $\sigma(i)$ under valuations $v$ and slot click-through rates $\alpha$. -/
def socialSurplus {n : ℕ} {R : Type*} [CommSemiring R] (v α : Fin n → R)
    (σ : Equiv.Perm (Fin n)) : R :=
  ∑ i : Fin n, v i * α (σ i)

/-- Function-level definitional equality unfolding `socialSurplus`. -/
lemma socialSurplus_def {n : ℕ} {R : Type*} [CommSemiring R] (v α : Fin n → R) :
    socialSurplus v α = fun σ ↦ ∑ i : Fin n, v i * α (σ i) :=
  rfl

/-- Evaluation formula for `socialSurplus` at a slot-assignment permutation `σ`. -/
@[simp, grind =] lemma socialSurplus_apply {n : ℕ} {R : Type*} [CommSemiring R]
    (v α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    socialSurplus v α σ = ∑ i : Fin n, v i * α (σ i) :=
  rfl

/-- Maximum social surplus $\max_{\sigma \in S_n} \sum_{i} v_i \cdot \alpha_{\sigma(i)}$ over all
one-to-one assignments of $n$ advertisers to $n$ slots. -/
def optimalSocialSurplus {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    (v α : Fin n → R) : R :=
  Finset.univ.sup' Finset.univ_nonempty (socialSurplus v α)

/-- Definitional equality unfolding `optimalSocialSurplus`. -/
lemma optimalSocialSurplus_def {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    (v α : Fin n → R) :
    optimalSocialSurplus v α = Finset.univ.sup' Finset.univ_nonempty (socialSurplus v α) :=
  rfl

/-- Every permutation assignment achieves social surplus at most `optimalSocialSurplus v α`. -/
theorem socialSurplus_le_optimalSocialSurplus {n : ℕ} {R : Type*} [CommSemiring R]
    [LinearOrder R] (v α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    socialSurplus v α σ ≤ optimalSocialSurplus v α :=
  Finset.le_sup' (socialSurplus v α) (Finset.mem_univ σ)

/-- Upper-bound characterization of `optimalSocialSurplus v α`: the optimal surplus is at most
`r` iff every permutation assignment achieves surplus at most `r`. -/
lemma optimalSocialSurplus_le_iff {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    {v α : Fin n → R} {r : R} :
    optimalSocialSurplus v α ≤ r ↔ ∀ σ : Equiv.Perm (Fin n), socialSurplus v α σ ≤ r := by
  simp [optimalSocialSurplus_def, Finset.sup'_le_iff]

/-- Lower-bound characterization of `optimalSocialSurplus v α`: `r` is at most the optimal
surplus iff some permutation assignment achieves surplus at least `r`. -/
lemma le_optimalSocialSurplus_iff {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    {v α : Fin n → R} {r : R} :
    r ≤ optimalSocialSurplus v α ↔ ∃ σ : Equiv.Perm (Fin n), r ≤ socialSurplus v α σ := by
  simp [optimalSocialSurplus_def, Finset.le_sup'_iff]

/-- **Rearrangement Inequality for Social Surplus**: when valuations `v` and click-through rates
`α` are both antitone, any assignment `σ` yields at most the identity assignment surplus. -/
theorem socialSurplus_perm_le_refl {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] {v α : Fin n → R}
    (hv : Antitone v) (hα : Antitone α) (σ : Equiv.Perm (Fin n)) :
    socialSurplus v α σ ≤ socialSurplus v α (Equiv.refl (Fin n)) := by
  simpa [socialSurplus_apply] using (hv.monovary hα).sum_mul_comp_perm_le_sum_mul (σ := σ)

/-- **Optimality of Identity Matching**: when valuations `v` and click-through rates `α` are both
antitone, `optimalSocialSurplus v α` equals the identity-assignment surplus. -/
theorem optimalSocialSurplus_eq_refl {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] {v α : Fin n → R}
    (hv : Antitone v) (hα : Antitone α) :
    optimalSocialSurplus v α = socialSurplus v α (Equiv.refl (Fin n)) :=
  le_antisymm (optimalSocialSurplus_le_iff.mpr (socialSurplus_perm_le_refl hv hα))
    (socialSurplus_le_optimalSocialSurplus v α (Equiv.refl (Fin n)))

private lemma socialSurplus_comp_perm_left_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (v α : Fin n → R) (τ σ : Equiv.Perm (Fin n)) :
    socialSurplus (v ∘ τ) α σ = socialSurplus v α (σ * τ⁻¹) := by
  simp only [socialSurplus_apply, Function.comp_apply]
  calc
    ∑ i : Fin n, v (τ i) * α (σ i)
        = ∑ i : Fin n, v (τ i) * α (σ (τ.symm (τ i))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    _ = ∑ i : Fin n, v i * α (σ (τ.symm i)) :=
      τ.sum_comp Finset.univ (fun i ↦ v i * α (σ (τ.symm i))) (by simp)
    _ = ∑ i : Fin n, v i * α ((σ * τ⁻¹) i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

private lemma socialSurplus_comp_perm_right_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (v α : Fin n → R) (τ σ : Equiv.Perm (Fin n)) :
    socialSurplus v (α ∘ τ) σ = socialSurplus v α (τ * σ) := by
  simp [socialSurplus_apply, Equiv.Perm.mul_apply]

/-- Permuting the valuation tuple leaves `optimalSocialSurplus` invariant. -/
theorem optimalSocialSurplus_comp_perm_left {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    (v α : Fin n → R) (τ : Equiv.Perm (Fin n)) :
    optimalSocialSurplus (v ∘ τ) α = optimalSocialSurplus v α := by
  refine le_antisymm ?_ ?_
  · rw [optimalSocialSurplus_le_iff]
    intro σ
    rw [socialSurplus_comp_perm_left_eq]
    exact socialSurplus_le_optimalSocialSurplus v α _
  · rw [optimalSocialSurplus_le_iff]
    intro σ
    have h := socialSurplus_le_optimalSocialSurplus (v ∘ τ) α (σ * τ)
    rwa [socialSurplus_comp_perm_left_eq, mul_inv_cancel_right] at h

/-- Permuting the click-through rate tuple leaves `optimalSocialSurplus` invariant. -/
theorem optimalSocialSurplus_comp_perm_right {n : ℕ} {R : Type*} [CommSemiring R] [LinearOrder R]
    (v α : Fin n → R) (τ : Equiv.Perm (Fin n)) :
    optimalSocialSurplus v (α ∘ τ) = optimalSocialSurplus v α := by
  refine le_antisymm ?_ ?_
  · rw [optimalSocialSurplus_le_iff]
    intro σ
    rw [socialSurplus_comp_perm_right_eq]
    exact socialSurplus_le_optimalSocialSurplus v α _
  · rw [optimalSocialSurplus_le_iff]
    intro σ
    have h := socialSurplus_le_optimalSocialSurplus v (α ∘ τ) (τ⁻¹ * σ)
    rwa [socialSurplus_comp_perm_right_eq, mul_inv_cancel_left] at h

/-- For arbitrary tuples `v` and `α`, `optimalSocialSurplus v α` equals the identity-assignment
surplus of their descending rearrangements `Tuple.descendingSort v` and `Tuple.descendingSort α`.
-/
theorem optimalSocialSurplus_eq_sum_descendingSort {n : ℕ} {R : Type*} [CommSemiring R]
    [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] (v α : Fin n → R) :
    optimalSocialSurplus v α =
      socialSurplus (Tuple.descendingSort v) (Tuple.descendingSort α) (Equiv.refl (Fin n)) := by
  rw [← optimalSocialSurplus_comp_perm_left v α (Tuple.sortDesc v),
    ← optimalSocialSurplus_comp_perm_right (v ∘ Tuple.sortDesc v) α (Tuple.sortDesc α),
    ← Tuple.descendingSort_def v, ← Tuple.descendingSort_def α]
  exact optimalSocialSurplus_eq_refl (Tuple.antitone_descendingSort v)
    (Tuple.antitone_descendingSort α)

/-- The top `n` advertiser valuations extracted from `N ≥ n` advertisers in non-increasing order,
`topValuations hnN v i = Tuple.descendingSort v (Fin.castLE hnN i)`. -/
def topValuations {n N : ℕ} {R : Type*} [LinearOrder R] (hnN : n ≤ N) (v : Fin N → R) :
    Fin n → R :=
  fun i ↦ Tuple.descendingSort v (Fin.castLE hnN i)

/-- Function-level definitional equality unfolding `topValuations`. -/
lemma topValuations_def {n N : ℕ} {R : Type*} [LinearOrder R] (hnN : n ≤ N) (v : Fin N → R) :
    topValuations hnN v = fun i ↦ Tuple.descendingSort v (Fin.castLE hnN i) :=
  rfl

/-- Evaluation formula for `topValuations`. -/
@[simp, grind =] lemma topValuations_apply {n N : ℕ} {R : Type*} [LinearOrder R] (hnN : n ≤ N)
    (v : Fin N → R) (i : Fin n) :
    topValuations hnN v i = Tuple.descendingSort v (Fin.castLE hnN i) :=
  rfl

/-- The top `n` advertiser valuations `topValuations hnN v` are antitone. -/
theorem antitone_topValuations {n N : ℕ} {R : Type*} [LinearOrder R] (hnN : n ≤ N)
    (v : Fin N → R) :
    Antitone (topValuations hnN v) :=
  fun _ _ hij ↦ Tuple.antitone_descendingSort v hij

/-- For any injective selection `ι : Fin n ↪ Fin N` of `n` advertisers out of `N`, the `i`-th
largest selected valuation is at most the `i`-th largest valuation overall. -/
theorem descendingSort_comp_embedding_le_topValuations {n N : ℕ} {R : Type*} [LinearOrder R]
    (hnN : n ≤ N) (v : Fin N → R) (ι : Fin n ↪ Fin N) (i : Fin n) :
    Tuple.descendingSort (v ∘ ι) i ≤ topValuations hnN v i := by
  refine le_of_not_gt fun hlt ↦ ?_
  rw [topValuations_apply, Tuple.lt_descendingSort_iff] at hlt
  have hsub :
      (Finset.univ.filter fun j : Fin n ↦ topValuations hnN v i < (v ∘ ι) j).map ι ⊆
        Finset.univ.filter fun k : Fin N ↦ topValuations hnN v i < v k := by
    intro k hk
    rw [Finset.mem_map] at hk
    rcases hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hj.2⟩
  have hcard :
      (Finset.univ.filter fun j : Fin n ↦ topValuations hnN v i < (v ∘ ι) j).card ≤
        (Finset.univ.filter fun k : Fin N ↦ topValuations hnN v i < v k).card := by
    simpa [Finset.card_map] using Finset.card_le_card hsub
  have hlt' :
      ((Fin.castLE hnN i : Fin N) : ℕ) <
        (Finset.univ.filter fun k : Fin N ↦ topValuations hnN v i < v k).card := by
    simpa [Fin.val_castLE] using lt_of_lt_of_le hlt hcard
  exact lt_irrefl (topValuations hnN v i)
    ((Tuple.lt_descendingSort_iff v (Fin.castLE hnN i) (topValuations hnN v i)).mpr hlt')

/-- **Top-`n` Advertiser Surplus Upper Bound**: when `N ≥ n` advertisers have valuations `v` and
`n` slots have nonnegative click-through rates `α`, any injective assignment `ι : Fin n ↪ Fin N` of
slots to distinct advertisers achieves total surplus at most
`optimalSocialSurplus (topValuations hnN v) α`. -/
theorem sum_comp_embedding_le_optimalSocialSurplus_topValuations {n N : ℕ} {R : Type*}
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]
    (hnN : n ≤ N) {v : Fin N → R} {α : Fin n → R} (hα : ∀ i, 0 ≤ α i)
    (ι : Fin n ↪ Fin N) :
    ∑ i : Fin n, v (ι i) * α i ≤ optimalSocialSurplus (topValuations hnN v) α := by
  calc
    ∑ i : Fin n, v (ι i) * α i
        = socialSurplus (v ∘ ι) α (Equiv.refl (Fin n)) := rfl
    _ ≤ optimalSocialSurplus (v ∘ ι) α :=
        socialSurplus_le_optimalSocialSurplus (v ∘ ι) α (Equiv.refl (Fin n))
    _ = ∑ i : Fin n, Tuple.descendingSort (v ∘ ι) i * Tuple.descendingSort α i := by
        rw [optimalSocialSurplus_eq_sum_descendingSort, socialSurplus_apply]
        rfl
    _ ≤ ∑ i : Fin n, topValuations hnN v i * Tuple.descendingSort α i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_right
          (descendingSort_comp_embedding_le_topValuations hnN v ι i) ?_
        rw [Tuple.descendingSort_apply]
        exact hα (Tuple.sortDesc α i)
    _ = optimalSocialSurplus (topValuations hnN v) α := by
        rw [← optimalSocialSurplus_comp_perm_right (topValuations hnN v) α (Tuple.sortDesc α),
          ← Tuple.descendingSort_def α,
          optimalSocialSurplus_eq_refl (antitone_topValuations hnN v)
            (Tuple.antitone_descendingSort α),
          socialSurplus_apply]
        rfl

/-- **Top-`n` Advertiser Surplus Achievability**: there exists an injective assignment
`ι : Fin n ↪ Fin N` matching the `n` slots to the top `n` advertisers that achieves
`optimalSocialSurplus (topValuations hnN v) α`. -/
theorem exists_embedding_sum_eq_optimalSocialSurplus_topValuations {n N : ℕ} {R : Type*}
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]
    (hnN : n ≤ N) (v : Fin N → R) (α : Fin n → R) :
    ∃ ι : Fin n ↪ Fin N,
      ∑ i : Fin n, v (ι i) * α i = optimalSocialSurplus (topValuations hnN v) α := by
  let τ : Equiv.Perm (Fin n) := Tuple.sortDesc α
  let ι : Fin n ↪ Fin N :=
    ⟨fun i ↦ Tuple.sortDesc v (Fin.castLE hnN (τ.symm i)), fun i j hij ↦
      τ.symm.injective (Fin.castLE_injective hnN ((Tuple.sortDesc v).injective hij))⟩
  refine ⟨ι, ?_⟩
  have hsum :
      ∑ i : Fin n, v (ι i) * α i =
        ∑ k : Fin n, v (Tuple.sortDesc v (Fin.castLE hnN k)) * α (τ k) := by
    calc
      ∑ i : Fin n, v (ι i) * α i
          = ∑ k : Fin n, v (ι (τ k)) * α (τ k) :=
          (τ.sum_comp Finset.univ (fun i ↦ v (ι i) * α i) (by simp)).symm
      _ = ∑ k : Fin n, v (Tuple.sortDesc v (Fin.castLE hnN k)) * α (τ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change v (Tuple.sortDesc v (Fin.castLE hnN (τ.symm (τ k)))) * α (τ k) = _
          rw [Equiv.symm_apply_apply]
  rw [hsum, ← optimalSocialSurplus_comp_perm_right (topValuations hnN v) α τ,
    ← Tuple.descendingSort_def α,
    optimalSocialSurplus_eq_refl (antitone_topValuations hnN v)
      (Tuple.antitone_descendingSort α),
    socialSurplus_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [topValuations_apply, Tuple.descendingSort_apply, τ]

end SocialSurplus

/-! ### Tick-Size Discretization and OSSI Input / Problem Definitions -/

section OSSIModel

/-- Normalized click-through rate `a / 2^m ∈ [0, 1)` corresponding to an integer tick value
`a : Fin (2 ^ m)` at tick size `2^{-m}`. -/
noncomputable def tickRate (m : ℕ) (a : Fin (2 ^ m)) : ℝ :=
  (a : ℝ) / (2 : ℝ) ^ m

/-- Definitional equality unfolding `tickRate`. -/
lemma tickRate_def (m : ℕ) (a : Fin (2 ^ m)) :
    tickRate m a = (a : ℝ) / (2 : ℝ) ^ m :=
  rfl

/-- Every discretized click-through rate `tickRate m a` is nonnegative. -/
theorem tickRate_nonneg (m : ℕ) (a : Fin (2 ^ m)) : 0 ≤ tickRate m a := by
  rw [tickRate_def]
  positivity

/-- Every discretized click-through rate `tickRate m a` is strictly less than `1`. -/
theorem tickRate_lt_one (m : ℕ) (a : Fin (2 ^ m)) : tickRate m a < 1 := by
  rw [tickRate_def, div_lt_one (by positivity)]
  exact_mod_cast a.isLt

/-- The correspondence `tickRate m` from integer ticks `Fin (2 ^ m)` to real click-through rates
is strictly monotone. -/
theorem tickRate_strictMono (m : ℕ) : StrictMono (tickRate m) := fun _ _ hab ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

/-- A sequence of integer ticks is antitone iff the corresponding `tickRate` sequence is
antitone. -/
theorem antitone_tickRate_iff {m n : ℕ} {a : Fin n → Fin (2 ^ m)} :
    Antitone (fun i ↦ tickRate m (a i)) ↔ Antitone a := by
  refine ⟨fun h i j hij ↦ (tickRate_strictMono m).le_iff_le.mp (h hij),
    fun h i j hij ↦ (tickRate_strictMono m).monotone (h hij)⟩

/-- Rescaling click-through rates by `2^m` relates real-valued `socialSurplus` with `tickRate` to
integer-valued `socialSurplus`. -/
theorem socialSurplus_tickRate_eq_div {m n : ℕ} (b a : Fin n → Fin (2 ^ m))
    (σ : Equiv.Perm (Fin n)) :
    socialSurplus (fun i ↦ (b i : ℝ)) (fun i ↦ tickRate m (a i)) σ =
      ((socialSurplus (fun i ↦ (b i : ℕ)) (fun i ↦ (a i : ℕ)) σ : ℕ) : ℝ) /
        (2 : ℝ) ^ m := by
  simp only [socialSurplus_apply, tickRate_def, div_eq_mul_inv, ← mul_assoc]
  push_cast
  rw [Finset.sum_mul]

/-- Optimal real-valued social surplus with `tickRate` equals the integer-valued optimal social
surplus divided by `2^m`. -/
theorem optimalSocialSurplus_tickRate_eq_div {m n : ℕ} (b a : Fin n → Fin (2 ^ m)) :
    optimalSocialSurplus (fun i ↦ (b i : ℝ)) (fun i ↦ tickRate m (a i)) =
      ((optimalSocialSurplus (fun i ↦ (b i : ℕ)) (fun i ↦ (a i : ℕ)) : ℕ) : ℝ) /
        (2 : ℝ) ^ m := by
  refine le_antisymm ?_ ?_
  · rw [optimalSocialSurplus_le_iff]
    intro σ
    rw [socialSurplus_tickRate_eq_div]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (socialSurplus_le_optimalSocialSurplus _ _ σ)) (by positivity)
  · obtain ⟨σ, -, hσ⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
      (socialSurplus (fun i ↦ (b i : ℕ)) (fun i ↦ (a i : ℕ)))
    rw [← optimalSocialSurplus_def] at hσ
    rw [hσ, ← socialSurplus_tickRate_eq_div]
    exact socialSurplus_le_optimalSocialSurplus _ _ σ

/-- Comparing real-valued optimal social surplus under `tickRate` against `c / 2^m` is equivalent
to comparing integer-valued optimal social surplus against `c`. -/
theorem optimalSocialSurplus_tickRate_ge_iff (m n : ℕ) (b a : Fin n → Fin (2 ^ m)) (c : ℕ) :
    (c : ℝ) / (2 : ℝ) ^ m ≤
        optimalSocialSurplus (fun i ↦ (b i : ℝ)) (fun i ↦ tickRate m (a i)) ↔
      c ≤ optimalSocialSurplus (fun i ↦ (b i : ℕ)) (fun i ↦ (a i : ℕ)) := by
  rw [optimalSocialSurplus_tickRate_eq_div, div_le_div_iff_of_pos_right (by positivity),
    Nat.cast_le]

/-- Website input in the sorted OSSI problem: an antitone sequence of `n` integer-scaled
click-through rates below `2^m` and a surplus threshold `c < n * 2^(2m)`. -/
@[ext] structure OSSIWebsiteInput (m n : ℕ) where
  /-- Antitone vector of integer-scaled slot click-through rates in `Fin (2 ^ m)`. -/
  ctr : { a : Fin n → Fin (2 ^ m) // Antitone a }
  /-- Surplus comparison threshold `c < n * 2 ^ (2 * m)`. -/
  threshold : Fin (n * 2 ^ (2 * m))
  deriving DecidableEq

/-- Bidder input in the sorted OSSI problem: an antitone sequence of `n` integer valuations below
`2^m`. -/
@[ext] structure OSSIBidderInput (m n : ℕ) where
  /-- Antitone vector of integer valuations per click in `Fin (2 ^ m)`. -/
  bids : { b : Fin n → Fin (2 ^ m) // Antitone b }
  deriving DecidableEq

/-- Canonical equivalence between `OSSIWebsiteInput m n` and the product of antitone tuples with
`Fin (n * 2 ^ (2 * m))`. -/
def ossiWebsiteInputEquiv (m n : ℕ) :
    OSSIWebsiteInput m n ≃
      { a : Fin n → Fin (2 ^ m) // Antitone a } × Fin (n * 2 ^ (2 * m)) where
  toFun w := (w.ctr, w.threshold)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional equality unfolding `ossiWebsiteInputEquiv`. -/
lemma ossiWebsiteInputEquiv_def (m n : ℕ) :
    ossiWebsiteInputEquiv m n =
      { toFun := fun w ↦ (w.ctr, w.threshold)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- Forward evaluation of `ossiWebsiteInputEquiv`. -/
@[simp, grind =] lemma ossiWebsiteInputEquiv_apply (m n : ℕ) (w : OSSIWebsiteInput m n) :
    ossiWebsiteInputEquiv m n w = (w.ctr, w.threshold) :=
  rfl

/-- Inverse evaluation of `ossiWebsiteInputEquiv`. -/
@[simp, grind =] lemma ossiWebsiteInputEquiv_symm_apply (m n : ℕ)
    (p : { a : Fin n → Fin (2 ^ m) // Antitone a } × Fin (n * 2 ^ (2 * m))) :
    (ossiWebsiteInputEquiv m n).symm p = ⟨p.1, p.2⟩ :=
  rfl

/-- Canonical equivalence between `OSSIBidderInput m n` and antitone tuples of length `n` over
`Fin (2 ^ m)`. -/
def ossiBidderInputEquiv (m n : ℕ) :
    OSSIBidderInput m n ≃ { b : Fin n → Fin (2 ^ m) // Antitone b } where
  toFun b := b.bids
  invFun b := ⟨b⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional equality unfolding `ossiBidderInputEquiv`. -/
lemma ossiBidderInputEquiv_def (m n : ℕ) :
    ossiBidderInputEquiv m n =
      { toFun := fun b ↦ b.bids
        invFun := fun b ↦ ⟨b⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- Forward evaluation of `ossiBidderInputEquiv`. -/
@[simp, grind =] lemma ossiBidderInputEquiv_apply (m n : ℕ) (b : OSSIBidderInput m n) :
    ossiBidderInputEquiv m n b = b.bids :=
  rfl

/-- Inverse evaluation of `ossiBidderInputEquiv`. -/
@[simp, grind =] lemma ossiBidderInputEquiv_symm_apply (m n : ℕ)
    (b : { b : Fin n → Fin (2 ^ m) // Antitone b }) :
    (ossiBidderInputEquiv m n).symm b = ⟨b⟩ :=
  rfl

/-- Finite type instance on `OSSIWebsiteInput m n` via `ossiWebsiteInputEquiv`. -/
instance instFintypeOSSIWebsiteInput (m n : ℕ) : Fintype (OSSIWebsiteInput m n) :=
  Fintype.ofEquiv _ (ossiWebsiteInputEquiv m n).symm

/-- Finite type instance on `OSSIBidderInput m n` via `ossiBidderInputEquiv`. -/
instance instFintypeOSSIBidderInput (m n : ℕ) : Fintype (OSSIBidderInput m n) :=
  Fintype.ofEquiv _ (ossiBidderInputEquiv m n).symm

/-- Stars-and-bars cardinality of the bidder input space `OSSIBidderInput m n`:
`\binom{2^m + n - 1}{n}`. -/
theorem card_ossiBidderInput (m n : ℕ) :
    Fintype.card (OSSIBidderInput m n) = (2 ^ m + n - 1).choose n := by
  rw [Fintype.card_congr (ossiBidderInputEquiv m n), Tuple.card_antitone_fin_eq_choose]

/-- Exact cardinality of the website input space `OSSIWebsiteInput m n`:
`\binom{2^m + n - 1}{n} \cdot (n \cdot 2^{2m})`. -/
theorem card_ossiWebsiteInput (m n : ℕ) :
    Fintype.card (OSSIWebsiteInput m n) = (2 ^ m + n - 1).choose n * (n * 2 ^ (2 * m)) := by
  rw [Fintype.card_congr (ossiWebsiteInputEquiv m n), Fintype.card_prod,
    Tuple.card_antitone_fin_eq_choose, Fintype.card_fin]

/-- For `n > 0`, any inner product of `n` values bounded strictly by `2^m` is strictly bounded
by `n * 2^(2m)`, justifying the threshold domain `Fin (n * 2 ^ (2 * m))`. -/
theorem sum_mul_lt_n_mul_two_pow {m n : ℕ} (hn : 0 < n) (b a : Fin n → Fin (2 ^ m)) :
    ∑ i : Fin n, (b i : ℕ) * (a i : ℕ) < n * 2 ^ (2 * m) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  calc
    ∑ i : Fin n, (b i : ℕ) * (a i : ℕ) < ∑ _i : Fin n, 2 ^ (2 * m) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      calc
        (b i : ℕ) * (a i : ℕ) < 2 ^ m * 2 ^ m := Nat.mul_lt_mul'' (b i).isLt (a i).isLt
        _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
    _ = n * 2 ^ (2 * m) := by simp

/-- The **Optimal Social Surplus Inequality (OSSI)** Boolean decision function on sorted website
and bidder inputs: outputs `true` iff the optimal social surplus is at least the threshold. -/
def ossiFun (m n : ℕ) (p : OSSIWebsiteInput m n × OSSIBidderInput m n) : Bool :=
  decide (p.1.threshold.1 ≤
    optimalSocialSurplus (fun i ↦ (p.2.bids.1 i : ℕ)) (fun i ↦ (p.1.ctr.1 i : ℕ)))

/-- Definitional equality unfolding `ossiFun`. -/
lemma ossiFun_def (m n : ℕ) (p : OSSIWebsiteInput m n × OSSIBidderInput m n) :
    ossiFun m n p =
      decide (p.1.threshold.1 ≤
        optimalSocialSurplus (fun i ↦ (p.2.bids.1 i : ℕ)) (fun i ↦ (p.1.ctr.1 i : ℕ))) :=
  rfl

/-- Characterization of when `ossiFun m n p = true`. -/
@[simp, grind =] lemma ossiFun_eq_true_iff {m n : ℕ}
    {p : OSSIWebsiteInput m n × OSSIBidderInput m n} :
    ossiFun m n p = true ↔
      p.1.threshold.1 ≤
        optimalSocialSurplus (fun i ↦ (p.2.bids.1 i : ℕ)) (fun i ↦ (p.1.ctr.1 i : ℕ)) :=
  decide_eq_true_iff

/-- Tick-size `2^{-m}` real-valued equivalence for `ossiFun`: `ossiFun m n p = true` iff the
real optimal social surplus with `tickRate` is at least `c / 2^m`. -/
theorem ossiFun_eq_true_iff_tickRate {m n : ℕ}
    {p : OSSIWebsiteInput m n × OSSIBidderInput m n} :
    ossiFun m n p = true ↔
      (p.1.threshold.1 : ℝ) / (2 : ℝ) ^ m ≤
        optimalSocialSurplus (fun i ↦ (p.2.bids.1 i : ℝ))
          (fun i ↦ tickRate m (p.1.ctr.1 i)) := by
  rw [ossiFun_eq_true_iff, optimalSocialSurplus_tickRate_ge_iff]

/-- Direct inner-product formula for `ossiFun`: because both inputs are antitone, the optimal
social surplus equals the identity-matched inner product. -/
theorem ossiFun_eq_decide_sum_mul (m n : ℕ)
    (p : OSSIWebsiteInput m n × OSSIBidderInput m n) :
    ossiFun m n p =
      decide (p.1.threshold.1 ≤ ∑ i : Fin n, (p.2.bids.1 i : ℕ) * (p.1.ctr.1 i : ℕ)) := by
  rw [ossiFun_def]
  have hvb : Antitone (fun i ↦ (p.2.bids.1 i : ℕ)) := fun _ _ hij ↦ p.2.bids.2 hij
  have hva : Antitone (fun i ↦ (p.1.ctr.1 i : ℕ)) := fun _ _ hij ↦ p.1.ctr.2 hij
  rw [optimalSocialSurplus_eq_refl hvb hva, socialSurplus_apply]
  rfl

/-- Unsorted variant of the Optimal Social Surplus Inequality problem where neither the website's
click-through rates nor the bidders' valuations are assumed sorted. -/
def ossiUnsortedFun (m n : ℕ)
    (p : ((Fin n → Fin (2 ^ m)) × Fin (n * 2 ^ (2 * m))) × (Fin n → Fin (2 ^ m))) : Bool :=
  decide (p.1.2.1 ≤ optimalSocialSurplus (fun i ↦ (p.2 i : ℕ)) (fun i ↦ (p.1.1 i : ℕ)))

/-- Definitional equality unfolding `ossiUnsortedFun`. -/
lemma ossiUnsortedFun_def (m n : ℕ)
    (p : ((Fin n → Fin (2 ^ m)) × Fin (n * 2 ^ (2 * m))) × (Fin n → Fin (2 ^ m))) :
    ossiUnsortedFun m n p =
      decide (p.1.2.1 ≤ optimalSocialSurplus (fun i ↦ (p.2 i : ℕ)) (fun i ↦ (p.1.1 i : ℕ))) :=
  rfl

/-- Characterization of when `ossiUnsortedFun m n p = true`. -/
@[simp, grind =] lemma ossiUnsortedFun_eq_true_iff {m n : ℕ}
    {p : ((Fin n → Fin (2 ^ m)) × Fin (n * 2 ^ (2 * m))) × (Fin n → Fin (2 ^ m))} :
    ossiUnsortedFun m n p = true ↔
      p.1.2.1 ≤ optimalSocialSurplus (fun i ↦ (p.2 i : ℕ)) (fun i ↦ (p.1.1 i : ℕ)) :=
  decide_eq_true_iff

/-- Unsorted OSSI reduces locally without communication to sorted `ossiFun` via
`Tuple.descendingSort` on both sides. -/
theorem ossiUnsortedFun_eq_ossiFun_descendingSort (m n : ℕ)
    (p : ((Fin n → Fin (2 ^ m)) × Fin (n * 2 ^ (2 * m))) × (Fin n → Fin (2 ^ m))) :
    ossiUnsortedFun m n p =
      ossiFun m n
        (⟨⟨Tuple.descendingSort p.1.1, Tuple.antitone_descendingSort p.1.1⟩, p.1.2⟩,
         ⟨⟨Tuple.descendingSort p.2, Tuple.antitone_descendingSort p.2⟩⟩) := by
  rw [ossiUnsortedFun_def, ossiFun_def]
  have hb : (fun i ↦ (Tuple.descendingSort p.2 i).1) =
      (fun i ↦ (p.2 i : ℕ)) ∘ Tuple.sortDesc p.2 := by
    ext i
    simp [Tuple.descendingSort_def]
  have ha : (fun i ↦ (Tuple.descendingSort p.1.1 i).1) =
      (fun i ↦ (p.1.1 i : ℕ)) ∘ Tuple.sortDesc p.1.1 := by
    ext i
    simp [Tuple.descendingSort_def]
  dsimp
  rw [hb, ha, optimalSocialSurplus_comp_perm_left, optimalSocialSurplus_comp_perm_right]

private lemma privateOutputComplexity_le_of_comap {X Y X' Y' Z : Type*}
    {f : X × Y → Z} {f' : X' × Y' → Z} (gX : X → X') (gY : Y → Y')
    (h : ∀ x y, f (x, y) = f' (gX x, gY y))
    (hEx : ∃ c, CommunicationComplexity.HasPrivateOutputComplexity f' c) :
    CommunicationComplexity.privateOutputComplexity f ≤
      CommunicationComplexity.privateOutputComplexity f' := by
  obtain ⟨P, hP⟩ := CommunicationComplexity.exists_computes_privateOutputComplexity hEx
  refine CommunicationComplexity.privateOutputComplexity_le_of_computes
    (P := P.comap gX gY) fun x y ↦ ?_
  rw [CommunicationComplexity.PrivateOutputProtocol.run_comap, hP, h]

/-- Local sorting on each player's private input shows that the unsorted and sorted formulations
of OSSI have identical deterministic one-party-output communication complexity. -/
theorem privateOutputComplexity_ossiUnsortedFun_eq_ossiFun (m n : ℕ) :
    CommunicationComplexity.privateOutputComplexity (ossiUnsortedFun m n) =
      CommunicationComplexity.privateOutputComplexity (ossiFun m n) := by
  refine le_antisymm ?_ ?_
  · refine privateOutputComplexity_le_of_comap
      (fun w ↦ ⟨⟨Tuple.descendingSort w.1, Tuple.antitone_descendingSort w.1⟩, w.2⟩)
      (fun b ↦ ⟨⟨Tuple.descendingSort b, Tuple.antitone_descendingSort b⟩⟩)
      (fun w b ↦ ossiUnsortedFun_eq_ossiFun_descendingSort m n (w, b)) ?_
    exact ⟨Nat.clog 2 (Fintype.card (OSSIBidderInput m n)),
      CommunicationComplexity.hasPrivateOutputComplexity_clog_of_fintype_right _⟩
  · refine privateOutputComplexity_le_of_comap
      (fun w : OSSIWebsiteInput m n ↦ (w.ctr.1, w.threshold))
      (fun b : OSSIBidderInput m n ↦ b.bids.1)
      (fun w b ↦ ?_) ?_
    · rw [ossiUnsortedFun_eq_ossiFun_descendingSort]
      congr 1
      refine Prod.ext ?_ ?_
      · exact OSSIWebsiteInput.ext
          (Subtype.ext (Tuple.descendingSort_eq_self_iff_antitone.mpr w.ctr.2).symm) rfl
      · exact OSSIBidderInput.ext
          (Subtype.ext (Tuple.descendingSort_eq_self_iff_antitone.mpr b.bids.2).symm)
    · exact ⟨Nat.clog 2 (Fintype.card (Fin n → Fin (2 ^ m))),
        CommunicationComplexity.hasPrivateOutputComplexity_clog_of_fintype_right _⟩

end OSSIModel

/-! ### Permutation Problem (PP) and Bit-String Encoding -/

section PermutationProblem

/-- The **Permutation Problem (PP)** on `n`-tuples over `Fin (2 ^ m)`: outputs `true` iff the two
input tuples are equal up to a coordinate permutation. -/
def ppFun (m n : ℕ) (p : (Fin n → Fin (2 ^ m)) × (Fin n → Fin (2 ^ m))) : Bool :=
  decide (∃ σ : Equiv.Perm (Fin n), p.1 = p.2 ∘ σ)

/-- Definitional equality unfolding `ppFun`. -/
lemma ppFun_def (m n : ℕ) (p : (Fin n → Fin (2 ^ m)) × (Fin n → Fin (2 ^ m))) :
    ppFun m n p = decide (∃ σ : Equiv.Perm (Fin n), p.1 = p.2 ∘ σ) :=
  rfl

/-- Characterization of when `ppFun m n p = true`. -/
@[simp, grind =] lemma ppFun_eq_true_iff {m n : ℕ}
    {p : (Fin n → Fin (2 ^ m)) × (Fin n → Fin (2 ^ m))} :
    ppFun m n p = true ↔ ∃ σ : Equiv.Perm (Fin n), p.1 = p.2 ∘ σ :=
  decide_eq_true_iff

/-- Two tuples satisfy `ppFun` iff their canonical descending rearrangements
`Tuple.descendingSort` are equal. -/
theorem ppFun_eq_decide_descendingSort_eq (m n : ℕ) (x y : Fin n → Fin (2 ^ m)) :
    ppFun m n (x, y) = decide (Tuple.descendingSort x = Tuple.descendingSort y) := by
  rw [ppFun_def]
  exact decide_eq_decide.mpr Tuple.descendingSort_eq_iff_exists_perm.symm

/-- On monotone `n`-tuples, `ppFun` reduces to equality. -/
theorem ppFun_monotone_eq_true_iff {m n : ℕ}
    (x y : { f : Fin n → Fin (2 ^ m) // Monotone f }) :
    ppFun m n (x.1, y.1) = true ↔ x = y := by
  rw [ppFun_eq_true_iff]
  refine ⟨fun ⟨σ, h⟩ ↦ Subtype.ext (Tuple.monotone_eq_of_comp_perm x.2 y.2 h), ?_⟩
  rintro rfl
  exact ⟨Equiv.refl (Fin n), rfl⟩

/-- Canonical bijection between `(m * n)`-bit strings and `n`-tuples of `m`-bit integers in
`Fin (2 ^ m)`. -/
def bitStringEquivTuple (m n : ℕ) : (Fin (m * n) → Bool) ≃ (Fin n → Fin (2 ^ m)) :=
  let eIdx : Fin n × Fin m ≃ Fin (m * n) :=
    (finProdFinEquiv (m := n) (n := m)).trans (finCongr (Nat.mul_comm n m))
  ((eIdx.arrowCongr (Equiv.refl Bool)).symm.trans (Equiv.curry (Fin n) (Fin m) Bool)).trans
    (Equiv.piCongrRight fun _ : Fin n ↦
      (Equiv.piCongrRight fun _ : Fin m ↦ finTwoEquiv.symm).trans finFunctionFinEquiv)

/-- Definitional equality unfolding `bitStringEquivTuple`. -/
lemma bitStringEquivTuple_def (m n : ℕ) :
    bitStringEquivTuple m n =
      ((((finProdFinEquiv (m := n) (n := m)).trans (finCongr (Nat.mul_comm n m))).arrowCongr
          (Equiv.refl Bool)).symm.trans (Equiv.curry (Fin n) (Fin m) Bool)).trans
        (Equiv.piCongrRight fun _ : Fin n ↦
          (Equiv.piCongrRight fun _ : Fin m ↦ finTwoEquiv.symm).trans finFunctionFinEquiv) :=
  rfl

/-- Bit-string encoding of the Permutation Problem `ppFun m n` via `bitStringEquivTuple m n`. -/
def ppBitFun (m n : ℕ) (p : (Fin (m * n) → Bool) × (Fin (m * n) → Bool)) : Bool :=
  ppFun m n (bitStringEquivTuple m n p.1, bitStringEquivTuple m n p.2)

/-- Definitional equality unfolding `ppBitFun`. -/
lemma ppBitFun_def (m n : ℕ) (p : (Fin (m * n) → Bool) × (Fin (m * n) → Bool)) :
    ppBitFun m n p = ppFun m n (bitStringEquivTuple m n p.1, bitStringEquivTuple m n p.2) :=
  rfl

/-- Evaluation formula for `ppBitFun` in terms of `ppFun` and `bitStringEquivTuple`. -/
@[simp, grind =] lemma ppBitFun_apply (m n : ℕ)
    (p : (Fin (m * n) → Bool) × (Fin (m * n) → Bool)) :
    ppBitFun m n p = ppFun m n (bitStringEquivTuple m n p.1, bitStringEquivTuple m n p.2) :=
  rfl

/-- Deterministic one-party-output complexity is identical for `ppBitFun m n` and `ppFun m n`. -/
theorem privateOutputComplexity_ppBitFun_eq_ppFun (m n : ℕ) :
    CommunicationComplexity.privateOutputComplexity (ppBitFun m n) =
      CommunicationComplexity.privateOutputComplexity (ppFun m n) :=
  CommunicationComplexity.privateOutputComplexity_eq_of_equiv
    (bitStringEquivTuple m n) (bitStringEquivTuple m n) fun _ _ ↦ rfl

end PermutationProblem

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness on `m = 2, n = 2`: `OSSIWebsiteInput 2 2` and `OSSIBidderInput 2 2` are
jointly inhabited by strictly separated inputs on which `ossiFun` evaluates to both `true` and
`false`. -/
theorem exists_ossiFun_true_and_false :
    (∃ p : OSSIWebsiteInput 2 2 × OSSIBidderInput 2 2, ossiFun 2 2 p = true) ∧
      (∃ p : OSSIWebsiteInput 2 2 × OSSIBidderInput 2 2, ossiFun 2 2 p = false) := by
  let a : { a : Fin 2 → Fin 4 // Antitone a } := ⟨![3, 1], by decide⟩
  let b : { b : Fin 2 → Fin 4 // Antitone b } := ⟨![2, 1], by decide⟩
  refine ⟨⟨(⟨a, ⟨7, by decide⟩⟩, ⟨b⟩), ?_⟩, ⟨(⟨a, ⟨8, by decide⟩⟩, ⟨b⟩), ?_⟩⟩
  · rw [ossiFun_eq_decide_sum_mul]
    decide
  · rw [ossiFun_eq_decide_sum_mul]
    decide

/-- Non-vacuity witness on `m = 2, n = 2`: `ppFun 2 2` evaluates to `true` on permuted distinct
pairs `(![1, 3], ![3, 1])` and `false` on `(![1, 3], ![1, 2])`. -/
theorem exists_ppFun_true_and_false :
    ppFun 2 2 (![1, 3], ![3, 1]) = true ∧ ppFun 2 2 (![1, 3], ![1, 2]) = false := by
  refine ⟨?_, ?_⟩
  · rw [ppFun_eq_true_iff]
    refine ⟨Equiv.swap 0 1, ?_⟩
    ext i
    fin_cases i <;> rfl
  · rw [Bool.eq_false_iff, ne_eq, ppFun_eq_true_iff]
    rintro ⟨σ, h⟩
    have h1 : (3 : Fin 4) = (![1, 2] : Fin 2 → Fin 4) (σ 1) := congrFun h 1
    have hσ : σ 1 = 0 ∨ σ 1 = 1 := by
      rcases σ 1 with ⟨_ | _ | k, hk⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hσ with hσ | hσ <;> simp [hσ] at h1

end NonVacuity

end Papers.arxiv_2305_07729
