module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangliang Kong, "Locally Repairable
   Convertible Codes With Optimal Access Costs", arXiv:2308.06802,
   https://arxiv.org/abs/2308.06802, DOI: https://doi.org/10.1109/tit.2024.3435346. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06802.Defs

/-!
# Lower Bounds on Conversion Access Cost for Locally Repairable and MDS Convertible Codes

This module establishes universal lower bounds on the write, read, and total conversion access
costs of merge-regime `(n^I, k; n^F, ζ * k)` convertible codes whose final codes have locality `r`,
together with tight specializations and optimality criteria for optimal locally repairable
convertible codes (LRCCs) and Maximum Distance Separable (MDS) convertible codes under standard Lean
axioms:

* Remaining-symbol upper bound `|T(U_i)| = |U_i|` and nonlinear write access-cost lower bound under
  final-code locality `r` (`MergeConvertibleCode.card_remainCoords_le`,
  `MergeConvertibleCode.writeAccessCost_ge_of_hasLocality`).
* Read-excess parameter `readDelta`, repair-independent subsets `IsRepairIndependentIn` and
  `maxRepairIndependentCard`, and per-codeword read-symbol lower bounds across all distance regimes
  (`MergeConvertibleCode.card_readCoords_ge`,
  `MergeConvertibleCode.readDelta_nonpos_and_card_readCoords_ge_of_gt`).
* Repair-independent subsets of cardinality `⌈#A / (r + 1)⌉₊` for linear `[n^F, ζ * k, r]`-LRCs
  (`exists_repairIndependent_subset_of_linearLRC`) and general write / read access-cost lower bounds
  when the final code is linear with locality `r` (`MergeConvertibleCode.accessCostDelta`,
  `MergeConvertibleCode.accessCost_bounds_of_linear_finalCode`,
  `LinearMergeConvertibleCode.accessCost_bounds`).
* Nonlinear and linear access-cost lower bounds for optimal `(n^I, k * r, r; n^F, ζ * (k * r), r)`
  LRCCs (`MergeConvertibleCode.IsOptimalLRCC.accessCost_bounds`,
  `LinearMergeConvertibleCode.IsOptimalLRCC.accessCost_bounds`) and for `(n^I, k; n^F, ζ * k)` MDS
  convertible codes (`MergeConvertibleCode.IsMDSConvertible.accessCost_bounds`,
  `LinearMergeConvertibleCode.IsMDSConvertible.accessCost_bounds`), plus exact optimality criteria
  (`hasOptimalMDSAccessCost_of_costs_eq`, `hasOptimalLRCCAccessCost_of_costs_eq`).

## Main declarations

* `Papers.arxiv_2308_06802.MergeConvertibleCode.card_remainCoords_le`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.card_remainCoords_le_nat`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.writeAccessCost_ge_of_hasLocality`
* `Papers.arxiv_2308_06802.MergeConvertibleCode.readDelta`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.IsRepairIndependentIn`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.maxRepairIndependentCard`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.card_readCoords_ge`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.readDelta_nonpos_and_card_readCoords_ge_of_gt`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.readAccessCost_ge_of_gt`
* `Papers.arxiv_2308_06802.exists_repairIndependent_subset_of_linearLRC`
* `Papers.arxiv_2308_06802.MergeConvertibleCode.accessCostDelta`,
  `Papers.arxiv_2308_06802.MergeConvertibleCode.accessCost_bounds_of_linear_finalCode`,
  `Papers.arxiv_2308_06802.LinearMergeConvertibleCode.accessCost_bounds`
* `Papers.arxiv_2308_06802.MergeConvertibleCode.IsOptimalLRCC.accessCost_bounds`,
  `Papers.arxiv_2308_06802.LinearMergeConvertibleCode.IsOptimalLRCC.accessCost_bounds`
* `Papers.arxiv_2308_06802.MergeConvertibleCode.IsMDSConvertible.accessCost_bounds`,
  `Papers.arxiv_2308_06802.LinearMergeConvertibleCode.IsMDSConvertible.accessCost_bounds`
* `MergeConvertibleCode.IsMDSConvertible.hasOptimalMDSAccessCost_of_costs_eq`,
  `MergeConvertibleCode.IsOptimalLRCC.hasOptimalLRCCAccessCost_of_costs_eq`

## Source correspondence

* Xiangliang Kong, *Locally repairable convertible codes with optimal access costs*,
  `arXiv:2308.06802` (`main.tex`):
  `\label{thm1}`, `\label{ac_MDS}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06802

open TauCeti InformationTheory

/-! ### Arithmetic and subcode cardinality helpers -/

section Helpers

private lemma nat_ceil_mul_div_cancel_right {m r : ℕ} (hr : 1 ≤ r) :
    ⌈((m * r : ℕ) : ℚ) / r⌉₊ = m := by
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  push_cast; rw [mul_div_cancel_right₀ _ hr0, Nat.ceil_natCast]

private lemma int_sub_floor_div_eq_ceil_mul_div (x : ℤ) (r : ℕ) :
    x - ⌊(x : ℚ) / (r + 1)⌋ = ⌈((r : ℤ) * x : ℚ) / (r + 1)⌉ := by
  have hr1 : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  have hrew : ((r : ℤ) * x : ℚ) / (r + 1) = (x : ℚ) - (x : ℚ) / (r + 1) := by
    push_cast; field_simp [hr1.ne']; ring
  rw [hrew]; symm; rw [Int.ceil_eq_iff]
  have hlt := Int.lt_floor_add_one ((x : ℚ) / (r + 1))
  have hle := Int.floor_le ((x : ℚ) / (r + 1))
  push_cast; exact ⟨by linarith, by linarith⟩

private lemma nontrivial_range_of_injective_of_card_gt_one {α β : Type*} [Fintype α]
    {f : α → β} (hf : Function.Injective f) (hcard : 1 < Fintype.card α) :
    (Set.range f).Nontrivial := by
  have _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne α
  exact ⟨f a₁, ⟨a₁, rfl⟩, f a₂, ⟨a₂, rfl⟩, hf.ne hne⟩

end Helpers

/-! ### Remaining-symbol upper bound and read-symbol lower bounds -/

namespace MergeConvertibleCode

section RemainBounds

variable {F ιI ιF : Type*} [Finite F] [DecidableEq F] [Nontrivial F] [Fintype ιF] {k ζ r : ℕ}

/-- **Upper bound on remaining coordinates** (`|T(U_i)| = |U_i|`): in any merge-regime
`(n^I, k; n^F, ζ * k)` convertible code (`2 ≤ ζ`, `1 ≤ k`) over a nontrivial finite alphabet `F`
whose final code has locality `r ≥ 1`, every `i : Fin ζ` satisfies
`(M.targetFinset i).card = (M.remainCoords i).card` and
`((M.remainCoords i).card : ℤ) ≤ n^F - d(C^F) - ((ζ - 1) * k + ⌈(ζ - 1) * k / r⌉₊) + 2`. -/
theorem card_remainCoords_le (M : MergeConvertibleCode F ιI ιF k ζ)
    (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hloc : HasLocality M.finalCode.carrier r)
    (i : Fin ζ) :
    (M.targetFinset i).card = (M.remainCoords i).card ∧
      ((M.remainCoords i).card : ℤ) ≤
        (Fintype.card ιF : ℤ) - (M.finalCode.carrier.hammingMinDist : ℤ) -
          ((((ζ - 1) * k : ℕ) : ℤ) + (⌈(((ζ - 1) * k : ℕ) : ℚ) / r⌉₊ : ℤ)) + 2 := by
  refine ⟨M.card_targetFinset i, ?_⟩; classical
  let _ := Fintype.ofFinite F; let z₀ : Fin k → F := fun _ ↦ Classical.arbitrary F
  let P := ↥((Finset.univ : Finset (Fin ζ)).erase i)
  have hcardP : Fintype.card P = ζ - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  let emb : (P → Fin k → F) → (Fin (ζ * k) → F) := fun s ↦ mergeSliceEquiv.symm fun i' ↦
    if hi' : i' = i then z₀ else s ⟨i', Finset.mem_erase.mpr ⟨hi', Finset.mem_univ i'⟩⟩
  have hemb_inj : Function.Injective emb := fun s₁ s₂ heq ↦ by
    ext p j; have hne : p.1 ≠ i := (Finset.mem_erase.mp p.2).1
    have hslice := congrFun (congrArg mergeSliceEquiv heq) p.1
    simp only [emb, mergeSliceEquiv_apply, mergeSlice_mergeSliceEquiv_symm, hne, ↓reduceDIte]
      at hslice
    exact congrFun hslice j
  let f : (P → Fin k → F) → (ιF → F) := fun s ↦ M.finalCode.codeword (emb s)
  have hf_inj : Function.Injective f := M.finalCode.injective_codeword.comp hemb_inj
  let C_tilde : Set (ιF → F) := Set.range f
  have hsub_C : C_tilde ⊆ M.finalCode.carrier := fun _ ⟨_, hs⟩ ↦ hs ▸ M.finalCode.codeword_mem _
  have hcard_dom : Fintype.card (P → Fin k → F) = (Fintype.card F) ^ ((ζ - 1) * k) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hcardP, ← pow_mul, Nat.mul_comm]
  have hcard_tilde : Nat.card C_tilde = (Fintype.card F) ^ ((ζ - 1) * k) := by
    rw [Nat.card_range_of_injective hf_inj, Nat.card_eq_fintype_card, hcard_dom]
  have hpos_zk : 1 ≤ (ζ - 1) * k := Nat.mul_pos (by omega) hk
  have hnt_tilde : C_tilde.Nontrivial := nontrivial_range_of_injective_of_card_gt_one hf_inj
    (hcard_dom ▸ one_lt_pow₀ Fintype.one_lt_card (by omega))
  have hd_le : M.finalCode.carrier.hammingMinDist ≤ C_tilde.hammingMinDist :=
    Set.hammingMinDist_le_of_subset hnt_tilde hsub_C
  have hconst : ∀ c₁ ∈ C_tilde, ∀ c₂ ∈ C_tilde, ∀ j ∈ (M.targetFinset i : Set ιF), c₁ j = c₂ j := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ j hj
    obtain ⟨u, rfl⟩ := M.mem_targetFinset.mp (Finset.mem_coe.mp hj)
    change M.finalCode.codeword (emb s₁) (M.targetCoord i u) =
      M.finalCode.codeword (emb s₂) (M.targetCoord i u)
    rw [M.remain_eq (emb s₁) i u, M.remain_eq (emb s₂) i u]
    have hsl₁ : mergeSlice (emb s₁) i = z₀ := by
      simp only [emb, mergeSlice_mergeSliceEquiv_symm, ↓reduceDIte]
    have hsl₂ : mergeSlice (emb s₂) i = z₀ := by
      simp only [emb, mergeSlice_mergeSliceEquiv_symm, ↓reduceDIte]
    rw [hsl₁, hsl₂]
  let N : Set ιF := recoverableClosure C_tilde (M.targetFinset i : Set ιF)
  let C_restr : Set (↥Nᶜ → F) := Nᶜ.domRestrict '' C_tilde
  have hcard_restr : Nat.card C_restr = (Fintype.card F) ^ ((ζ - 1) * k) := by
    rw [natCard_image_restrict_compl_recoverableClosure hconst, hcard_tilde]
  have hdist_restr : C_restr.hammingMinDist = C_tilde.hammingMinDist :=
    hammingMinDist_image_restrict_compl_recoverableClosure hconst
  have hloc_restr : HasLocality C_restr r :=
    (hloc.anti_set hsub_C).image_restrict_compl_recoverableClosure hconst
  have hnt_restr := hloc_restr.add_ceil_div_le_card hr hcard_restr
  have hd_restr := hloc_restr.hammingMinDist_le hpos_zk hr hcard_restr
  have hN_ge : (M.remainCoords i).card ≤ N.ncard := by
    rw [← M.card_targetFinset i, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (subset_recoverableClosure C_tilde (M.targetFinset i : Set ιF))
  have hN_sum : N.ncard + Fintype.card ↥Nᶜ = Fintype.card ιF := by
    have hsum := Set.ncard_add_ncard_compl N
    rwa [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard Nᶜ] at hsum
  omega

/-- Natural-number form of `card_remainCoords_le` when
`d(C^F) + ((ζ - 1) * k + ⌈(ζ - 1) * k / r⌉₊) ≤ n^F`. -/
theorem card_remainCoords_le_nat (M : MergeConvertibleCode F ιI ιF k ζ)
    (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hloc : HasLocality M.finalCode.carrier r)
    (hsub : M.finalCode.carrier.hammingMinDist +
      ((ζ - 1) * k + ⌈(((ζ - 1) * k : ℕ) : ℚ) / r⌉₊) ≤ Fintype.card ιF) (i : Fin ζ) :
    (M.remainCoords i).card ≤ Fintype.card ιF - M.finalCode.carrier.hammingMinDist -
      ((ζ - 1) * k + ⌈(((ζ - 1) * k : ℕ) : ℚ) / r⌉₊) + 2 := by
  have h := (M.card_remainCoords_le hζ hk hr hloc i).2; omega

/-- **Nonlinear write access cost lower bound** under final-code locality `r ≥ 1`:
`ζ * (d(C^F) + (ζ - 1) * k + ⌈(ζ - 1) * k / r⌉₊ - 2) - (ζ - 1) * n^F ≤ M.writeAccessCost`. -/
theorem writeAccessCost_ge_of_hasLocality (M : MergeConvertibleCode F ιI ιF k ζ)
    (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hloc : HasLocality M.finalCode.carrier r) :
    (ζ : ℤ) * ((M.finalCode.carrier.hammingMinDist : ℤ) + (((ζ - 1) * k : ℕ) : ℤ) +
        (⌈(((ζ - 1) * k : ℕ) : ℚ) / r⌉₊ : ℤ) - 2) -
      ((ζ - 1 : ℕ) : ℤ) * (Fintype.card ιF : ℤ) ≤ (M.writeAccessCost : ℤ) := by
  let ub : ℤ := (Fintype.card ιF : ℤ) - (M.finalCode.carrier.hammingMinDist : ℤ) -
    ((((ζ - 1) * k : ℕ) : ℤ) + (⌈(((ζ - 1) * k : ℕ) : ℚ) / r⌉₊ : ℤ)) + 2
  have hsum : ∑ i : Fin ζ, ((M.remainCoords i).card : ℤ) ≤ ∑ _i : Fin ζ, ub :=
    Finset.sum_le_sum fun i _ ↦ (M.card_remainCoords_le hζ hk hr hloc i).2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hw := M.natCast_writeAccessCost
  have hζ_sub : ((ζ - 1 : ℕ) : ℤ) = (ζ : ℤ) - 1 := by omega
  rw [hw, hζ_sub]; linarith

end RemainBounds

section ReadDefs

variable {F ιI ιF : Type*} [DecidableEq ιI] [DecidableEq F] [Fintype ιF] {k ζ : ℕ}

/-- Read-excess parameter `Δ_i = #(U_i \ A_i) - d(C^F) + 1 : ℤ` for the `i`-th initial codeword. -/
noncomputable def readDelta (M : MergeConvertibleCode F ιI ιF k ζ) (i : Fin ζ) : ℤ :=
  ((M.remainCoords i \ M.readCoords i).card : ℤ) - (M.finalCode.carrier.hammingMinDist : ℤ) + 1
/-- Explicit formula for `MergeConvertibleCode.readDelta`. -/
theorem readDelta_def (M : MergeConvertibleCode F ιI ιF k ζ) (i : Fin ζ) :
    M.readDelta i = ((M.remainCoords i \ M.readCoords i).card : ℤ) -
      (M.finalCode.carrier.hammingMinDist : ℤ) + 1 := (rfl)

/-- `B : Finset ιF` is **repair-independent** inside `T(U_i \ A_i)` with locality `r` and cap
`⌊Δ_i / (r + 1)⌋` if `B ⊆ M.targetSubFinset i (M.remainCoords i \ M.readCoords i)`,
`(B.card : ℤ) ≤ ⌊(M.readDelta i : ℚ) / (r + 1)⌋`, and every `b ∈ B` admits an `r`-recovering set in
`M.finalCode.carrier` disjoint from `B`. -/
def IsRepairIndependentIn (M : MergeConvertibleCode F ιI ιF k ζ) (r : ℕ) (i : Fin ζ)
    (B : Finset ιF) : Prop :=
  B ⊆ M.targetSubFinset i (M.remainCoords i \ M.readCoords i) ∧
    (B.card : ℤ) ≤ ⌊(M.readDelta i : ℚ) / (r + 1)⌋ ∧
    ∀ b ∈ B, ∃ Ib : Finset ιF, IsRecoveringSet M.finalCode.carrier r b Ib ∧ Disjoint Ib B
/-- Defining conjunction for `MergeConvertibleCode.IsRepairIndependentIn`. -/
theorem isRepairIndependentIn_def (M : MergeConvertibleCode F ιI ιF k ζ) (r : ℕ) (i : Fin ζ)
    (B : Finset ιF) : M.IsRepairIndependentIn r i B ↔
      B ⊆ M.targetSubFinset i (M.remainCoords i \ M.readCoords i) ∧
        (B.card : ℤ) ≤ ⌊(M.readDelta i : ℚ) / (r + 1)⌋ ∧
        ∀ b ∈ B, ∃ Ib : Finset ιF, IsRecoveringSet M.finalCode.carrier r b Ib ∧ Disjoint Ib B :=
  Iff.rfl
@[simp, grind =]
theorem isRepairIndependentIn_iff {M : MergeConvertibleCode F ιI ιF k ζ} {r : ℕ} {i : Fin ζ}
    {B : Finset ιF} : M.IsRepairIndependentIn r i B ↔
      B ⊆ M.targetSubFinset i (M.remainCoords i \ M.readCoords i) ∧
        (B.card : ℤ) ≤ ⌊(M.readDelta i : ℚ) / (r + 1)⌋ ∧
        ∀ b ∈ B, ∃ Ib : Finset ιF, IsRecoveringSet M.finalCode.carrier r b Ib ∧ Disjoint Ib B :=
  Iff.rfl
/-- Whenever `0 ≤ M.readDelta i`, the empty finset satisfies `M.IsRepairIndependentIn r i ∅`. -/
theorem isRepairIndependentIn_empty {M : MergeConvertibleCode F ιI ιF k ζ} (r : ℕ) {i : Fin ζ}
    (hΔ : 0 ≤ M.readDelta i) : M.IsRepairIndependentIn r i ∅ := by
  refine ⟨Finset.empty_subset _, ?_, fun _ hb ↦ (Finset.notMem_empty _ hb).elim⟩
  rw [Finset.card_empty, Nat.cast_zero, Int.le_floor]
  exact div_nonneg (by exact_mod_cast hΔ) (by positivity)

/-- Maximum cardinality of a subset `B` of `T(U_i \ A_i)` satisfying `M.IsRepairIndependentIn`. -/
noncomputable def maxRepairIndependentCard (M : MergeConvertibleCode F ιI ιF k ζ) (r : ℕ)
    (i : Fin ζ) : ℕ :=
  (@Finset.filter _ (M.IsRepairIndependentIn r i) (Classical.decPred _)
    (M.targetSubFinset i (M.remainCoords i \ M.readCoords i)).powerset).sup Finset.card
/-- Explicit `Finset.sup` formula for `MergeConvertibleCode.maxRepairIndependentCard`. -/
theorem maxRepairIndependentCard_def (M : MergeConvertibleCode F ιI ιF k ζ) (r : ℕ) (i : Fin ζ)
    [DecidablePred (M.IsRepairIndependentIn r i)] :
    M.maxRepairIndependentCard r i =
      ((M.targetSubFinset i (M.remainCoords i \ M.readCoords i)).powerset.filter
        (M.IsRepairIndependentIn r i)).sup Finset.card := by
  unfold maxRepairIndependentCard; congr 2
/-- Every repair-independent subset `B` has cardinality at most `M.maxRepairIndependentCard r i`. -/
theorem IsRepairIndependentIn.card_le_maxRepairIndependentCard
    {M : MergeConvertibleCode F ιI ιF k ζ} {r : ℕ} {i : Fin ζ} {B : Finset ιF}
    (hB : M.IsRepairIndependentIn r i B) : B.card ≤ M.maxRepairIndependentCard r i := by
  classical
  rw [maxRepairIndependentCard_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB.1, hB⟩)
/-- Whenever `0 ≤ M.readDelta i`, some repair-independent `B` attains `maxRepairIndependentCard`. -/
theorem exists_isRepairIndependentIn_card_eq_maxRepairIndependentCard
    {M : MergeConvertibleCode F ιI ιF k ζ} (r : ℕ) {i : Fin ζ} (hΔ : 0 ≤ M.readDelta i) :
    ∃ B : Finset ιF,
      M.IsRepairIndependentIn r i B ∧ B.card = M.maxRepairIndependentCard r i := by
  classical
  let fam := (M.targetSubFinset i (M.remainCoords i \ M.readCoords i)).powerset.filter
    (M.IsRepairIndependentIn r i)
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isRepairIndependentIn_empty r hΔ⟩⟩
  obtain ⟨B, hB_mem, hB_eq⟩ := Finset.exists_mem_eq_sup fam hne Finset.card
  rw [maxRepairIndependentCard_def]; exact ⟨B, (Finset.mem_filter.mp hB_mem).2, hB_eq.symm⟩

end ReadDefs

section PrivateSliceHelpers

private def embSingle {F : Type*} {k ζ : ℕ} (z₀ : Fin k → F) (i : Fin ζ) (m : Fin k → F) :
    Fin (ζ * k) → F := mergeSliceEquiv.symm fun i' ↦ if i' = i then m else z₀
private lemma mergeSlice_embSingle_self {F : Type*} {k ζ : ℕ} (z₀ : Fin k → F) (i : Fin ζ)
    (m : Fin k → F) : mergeSlice (embSingle z₀ i m) i = m := by
  simp only [embSingle, mergeSlice_mergeSliceEquiv_symm, ↓reduceIte]
private lemma mergeSlice_embSingle_ne {F : Type*} {k ζ : ℕ} (z₀ : Fin k → F) {i i' : Fin ζ}
    (h : i' ≠ i) (m : Fin k → F) : mergeSlice (embSingle z₀ i m) i' = z₀ := by
  simp only [embSingle, mergeSlice_mergeSliceEquiv_symm, h, ↓reduceIte]
private lemma injective_embSingle {F : Type*} {k ζ : ℕ} (z₀ : Fin k → F) (i : Fin ζ) :
    Function.Injective (embSingle z₀ i) := fun _ _ heq ↦ by
  simpa only [mergeSliceEquiv_apply, mergeSlice_embSingle_self] using
    congrFun (congrArg mergeSliceEquiv heq) i

private lemma finalCode_embSingle_eq_of_eq_on {F ιI ιF : Type*} [DecidableEq ιI] {k ζ : ℕ}
    (M : MergeConvertibleCode F ιI ιF k ζ) (z₀ : Fin k → F) (i : Fin ζ) {K : Finset ιI}
    (hAK : M.readCoords i ⊆ K) {m₁ m₂ : Fin k → F}
    (heqK : ∀ x ∈ K, M.initialCode.codeword m₁ x = M.initialCode.codeword m₂ x)
    {j : ιF} (hj : j ∉ M.targetSubFinset i (M.remainCoords i \ K)) :
    M.finalCode.codeword (embSingle z₀ i m₁) j = M.finalCode.codeword (embSingle z₀ i m₂) j := by
  by_cases hmem : j ∈ ⋃ i', Set.range (M.targetCoord i')
  · obtain ⟨i', u, rfl⟩ := Set.mem_iUnion.mp hmem
    rw [M.remain_eq (embSingle z₀ i m₁) i' u, M.remain_eq (embSingle z₀ i m₂) i' u]
    by_cases hi' : i' = i
    · subst hi'
      have huK : u.1 ∈ K := by_contra fun hu_not ↦
        hj (M.mem_targetSubFinset.mpr ⟨u, Finset.mem_sdiff.mpr ⟨u.2, hu_not⟩, rfl⟩)
      rw [mergeSlice_embSingle_self, mergeSlice_embSingle_self]; exact heqK u.1 huK
    · rw [mergeSlice_embSingle_ne z₀ hi', mergeSlice_embSingle_ne z₀ hi']
  · rw [M.new_eq (embSingle z₀ i m₁) j hmem, M.new_eq (embSingle z₀ i m₂) j hmem]
    refine congrArg (fun g ↦ M.reconstructNew g j) (funext fun i' ↦ funext fun a ↦ ?_)
    by_cases hi' : i' = i
    · subst hi'; rw [mergeSlice_embSingle_self, mergeSlice_embSingle_self]; exact heqK a.1 (hAK a.2)
    · rw [mergeSlice_embSingle_ne z₀ hi', mergeSlice_embSingle_ne z₀ hi']

private lemma le_card_of_eq_on_imp_eq {F ιI ιF : Type*} [Finite F] [Nontrivial F] {k ζ : ℕ}
    (M : MergeConvertibleCode F ιI ιF k ζ) {K : Finset ιI}
    (hdet : ∀ m₁ m₂ : Fin k → F,
      (∀ x ∈ K, M.initialCode.codeword m₁ x = M.initialCode.codeword m₂ x) → m₁ = m₂) :
    k ≤ K.card := by
  classical
  let _ := Fintype.ofFinite F
  have hinj : Function.Injective (fun (m : Fin k → F) (x : ↥K) ↦ M.initialCode.codeword m x.1) :=
    fun m₁ m₂ heq ↦ hdet m₁ m₂ fun x hx ↦ congrFun heq ⟨x, hx⟩
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe] at hle
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hle

private lemma hammingMinDist_finalCode_pos {F ιI ιF : Type*} [Finite F] [DecidableEq F]
    [Nontrivial F] [Fintype ιF] {k ζ : ℕ} (M : MergeConvertibleCode F ιI ιF k ζ)
    (hk : 1 ≤ k) (i : Fin ζ) : 1 ≤ M.finalCode.carrier.hammingMinDist := by
  let _ := Fintype.ofFinite F; have hζ : 1 ≤ ζ := by have := i.isLt; omega
  have hnt : M.finalCode.carrier.Nontrivial := by
    rw [← M.finalCode.range_codeword]
    refine nontrivial_range_of_injective_of_card_gt_one M.finalCode.injective_codeword ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    exact one_lt_pow₀ Fintype.one_lt_card (Nat.ne_of_gt (Nat.mul_pos hζ hk))
  exact Set.hammingMinDist_pos_iff.mpr hnt

private lemma exists_singleSlice_subcode {F ιI ιF : Type*} [Finite F] [DecidableEq F]
    [Nontrivial F] [Fintype ιF] {k ζ : ℕ} (M : MergeConvertibleCode F ιI ιF k ζ)
    (z₀ : Fin k → F) (hk : 1 ≤ k) (i : Fin ζ) :
    M.finalCode.carrier.hammingMinDist ≤
      (Set.range fun m : Fin k → F ↦ M.finalCode.codeword (embSingle z₀ i m)).hammingMinDist := by
  let _ := Fintype.ofFinite F
  let f : (Fin k → F) → (ιF → F) := fun m ↦ M.finalCode.codeword (embSingle z₀ i m)
  have hf_inj : Function.Injective f :=
    M.finalCode.injective_codeword.comp (injective_embSingle z₀ i)
  have hsub : Set.range f ⊆ M.finalCode.carrier := fun _ ⟨_, hm⟩ ↦ hm ▸ M.finalCode.codeword_mem _
  have hnt : (Set.range f).Nontrivial := by
    refine nontrivial_range_of_injective_of_card_gt_one hf_inj ?_
    rw [Fintype.card_fun, Fintype.card_fin]; exact one_lt_pow₀ Fintype.one_lt_card (by omega)
  exact Set.hammingMinDist_le_of_subset hnt hsub

end PrivateSliceHelpers

section ReadProofs

variable {F ιI ιF : Type*} [Finite F] [DecidableEq F] [Nontrivial F] [DecidableEq ιI]
  [Fintype ιF] {k ζ : ℕ}

/-- When `M.readDelta i ≤ 0` and `1 ≤ k`, `k ≤ (M.readCoords i).card`. -/
theorem card_readCoords_ge_of_readDelta_nonpos (M : MergeConvertibleCode F ιI ιF k ζ)
    (hk : 1 ≤ k) {i : Fin ζ} (hΔ : M.readDelta i ≤ 0) : k ≤ (M.readCoords i).card := by
  let z₀ : Fin k → F := fun _ ↦ Classical.arbitrary F
  let C_tilde := Set.range (fun m : Fin k → F ↦ M.finalCode.codeword (embSingle z₀ i m))
  have hd_le : M.finalCode.carrier.hammingMinDist ≤ C_tilde.hammingMinDist :=
    M.exists_singleSlice_subcode z₀ hk i
  let T_rem := M.targetSubFinset i (M.remainCoords i \ M.readCoords i)
  have hT_card : T_rem.card = (M.remainCoords i \ M.readCoords i).card :=
    M.card_targetSubFinset_of_subset Finset.sdiff_subset
  rw [readDelta_def] at hΔ
  have hcompl_lt : (((T_rem : Set ιF)ᶜ)ᶜ).ncard < C_tilde.hammingMinDist := by
    rw [compl_compl, Set.ncard_coe_finset, hT_card]; omega
  have hinj := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist (C := C_tilde) hcompl_lt
  refine M.le_card_of_eq_on_imp_eq fun m₁ m₂ heq ↦ ?_
  have hc_eq : (⟨M.finalCode.codeword (embSingle z₀ i m₁), ⟨m₁, rfl⟩⟩ : C_tilde) =
      ⟨M.finalCode.codeword (embSingle z₀ i m₂), ⟨m₂, rfl⟩⟩ :=
    hinj <| funext fun j ↦ M.finalCode_embSingle_eq_of_eq_on z₀ i Finset.Subset.rfl heq j.2
  exact injective_embSingle z₀ i (M.finalCode.injective_codeword (congrArg Subtype.val hc_eq))

/-- For `1 ≤ k`, every repair-independent subset `B` inside `T(U_i \ A_i)` satisfies
`(k : ℤ) - M.readDelta i + (B.card : ℤ) ≤ ((M.readCoords i).card : ℤ)`. -/
theorem IsRepairIndependentIn.card_readCoords_ge {M : MergeConvertibleCode F ιI ιF k ζ}
    (hk : 1 ≤ k) {r : ℕ} {i : Fin ζ} {B : Finset ιF} (hB : M.IsRepairIndependentIn r i B) :
    (k : ℤ) - M.readDelta i + (B.card : ℤ) ≤ ((M.readCoords i).card : ℤ) := by
  classical
  rw [isRepairIndependentIn_def] at hB; obtain ⟨hB_sub, hB_card, hB_rec⟩ := hB
  let z₀ : Fin k → F := fun _ ↦ Classical.arbitrary F
  let C_tilde := Set.range (fun m : Fin k → F ↦ M.finalCode.codeword (embSingle z₀ i m))
  have hd_le : M.finalCode.carrier.hammingMinDist ≤ C_tilde.hammingMinDist :=
    M.exists_singleSlice_subcode z₀ hk i
  let T_rem := M.targetSubFinset i (M.remainCoords i \ M.readCoords i)
  have hT_card : T_rem.card = (M.remainCoords i \ M.readCoords i).card :=
    M.card_targetSubFinset_of_subset Finset.sdiff_subset
  have hd_pos : 1 ≤ M.finalCode.carrier.hammingMinDist := M.hammingMinDist_finalCode_pos hk i
  let Ib : ιF → Finset ιF := fun b ↦ if hb : b ∈ B then (hB_rec b hb).choose else ∅
  have hIb_rec : ∀ b ∈ B, IsRecoveringSet M.finalCode.carrier r b (Ib b) := fun b hb ↦ by
    simpa only [Ib, hb, ↓reduceDIte] using (hB_rec b hb).choose_spec.1
  have hIb_disj : ∀ b ∈ B, Disjoint (Ib b) B := fun b hb ↦ by
    simpa only [Ib, hb, ↓reduceDIte] using (hB_rec b hb).choose_spec.2
  let N_set : Finset ιF := B.biUnion Ib
  have hBN_card : (B ∪ N_set).card ≤ B.card * (r + 1) :=
    calc (B ∪ N_set).card ≤ B.card + N_set.card := Finset.card_union_le B N_set
      _ ≤ B.card + ∑ b ∈ B, (Ib b).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ B.card + ∑ _b ∈ B, r :=
          Nat.add_le_add_left (Finset.sum_le_sum fun b hb ↦ (hIb_rec b hb).card_le) _
      _ = B.card * (r + 1) := by simp [Nat.mul_succ, Nat.add_comm]
  have hB_mul_le : ((B.card * (r + 1) : ℕ) : ℤ) ≤ M.readDelta i := by
    have hr1 : (0 : ℚ) < (r : ℚ) + 1 := by positivity
    have hmul : ((B.card * (r + 1) : ℕ) : ℚ) ≤ (M.readDelta i : ℚ) := by
      push_cast; exact (le_div_iff₀ hr1).mp (Int.le_floor.mp hB_card)
    exact_mod_cast hmul
  have hd_sub_le : M.finalCode.carrier.hammingMinDist - 1 ≤ (T_rem \ (B ∪ N_set)).card := by
    have hsdiff := Finset.le_card_sdiff (B ∪ N_set) T_rem
    have hΔ_eq := M.readDelta_def i; rw [← hT_card] at hΔ_eq
    have hBN_z : ((B ∪ N_set).card : ℤ) ≤ M.readDelta i :=
      (Nat.cast_le.mpr hBN_card).trans hB_mul_le
    omega
  obtain ⟨D_rem, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hd_sub_le
  have hD_Trem : D_rem ⊆ T_rem := hD_sub.trans Finset.sdiff_subset
  let S : Finset ιF := Finset.univ \ D_rem
  have hBN_sub_S : B ∪ N_set ⊆ S := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxD ↦ (Finset.mem_sdiff.mp (hD_sub hxD)).2 hx⟩
  have hB_sub_S : B ⊆ S := Finset.subset_union_left.trans hBN_sub_S
  have hIb_sub_SB : ∀ b ∈ B, Ib b ⊆ S \ B := fun b hb x hx ↦
    Finset.mem_sdiff.mpr ⟨hBN_sub_S (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, hx⟩)),
      Finset.disjoint_left.mp (hIb_disj b hb) hx⟩
  let S₁ : Finset ιF := T_rem \ D_rem
  have hS₁_card_z : (S₁.card : ℤ) = M.readDelta i := by
    have hD_le_T : D_rem.card ≤ T_rem.card := Finset.card_le_card hD_Trem
    dsimp only [S₁]; rw [Finset.card_sdiff_of_subset hD_Trem, hD_card, M.readDelta_def, ← hT_card]
    omega
  have hB_sub_S₁ : B ⊆ S₁ := fun b hb ↦
    Finset.mem_sdiff.mpr ⟨hB_sub hb, (Finset.mem_sdiff.mp (hB_sub_S hb)).2⟩
  let W : Finset ιI := (M.remainCoords i \ M.readCoords i).filter fun x ↦
    ∃ hx : x ∈ M.remainCoords i, M.targetCoord i ⟨x, hx⟩ ∈ S₁ \ B
  have hW_card : W.card = S₁.card - B.card := by
    rw [← Finset.card_sdiff_of_subset hB_sub_S₁]
    refine Finset.card_bij
      (fun x hx ↦ M.targetCoord i ⟨x, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1⟩)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2.2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val ((M.targetCoord i).injective h)) (fun j hj ↦ ?_)
    obtain ⟨u, hu_sdiff, rfl⟩ :=
      M.mem_targetSubFinset.mp (Finset.sdiff_subset (Finset.sdiff_subset hj))
    exact ⟨u.1, Finset.mem_filter.mpr ⟨hu_sdiff, u.2, hj⟩, rfl⟩
  let K : Finset ιI := M.readCoords i ∪ W
  have hdisj_KW : Disjoint (M.readCoords i) W := Finset.disjoint_left.mpr fun _ hxA hxW ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxW).1).2 hxA
  have hK_card : K.card = (M.readCoords i).card + (S₁.card - B.card) := by
    rw [Finset.card_union_of_disjoint hdisj_KW, hW_card]
  have hcompl_S : ((S : Set ιF)ᶜ).ncard < C_tilde.hammingMinDist := by
    have hcompl_eq : (S : Set ιF)ᶜ = (D_rem : Set ιF) := by ext j; simp [S]
    rw [hcompl_eq, Set.ncard_coe_finset, hD_card]; omega
  have hinj := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist (C := C_tilde) hcompl_S
  have hk_le_K : k ≤ K.card := M.le_card_of_eq_on_imp_eq fun m₁ m₂ heqK ↦ by
    let d₁ := M.finalCode.codeword (embSingle z₀ i m₁)
    let d₂ := M.finalCode.codeword (embSingle z₀ i m₂)
    have heq_SB : ∀ j ∈ S \ B, d₁ j = d₂ j := fun j hjSB ↦ by
      refine M.finalCode_embSingle_eq_of_eq_on z₀ i Finset.subset_union_left heqK fun hj_bad ↦ ?_
      obtain ⟨u, hu_sdiff, rfl⟩ := M.mem_targetSubFinset.mp hj_bad
      obtain ⟨hu_rem, hu_notK⟩ := Finset.mem_sdiff.mp hu_sdiff
      have hu_notA : u.1 ∉ M.readCoords i := fun hm ↦ hu_notK (Finset.mem_union_left _ hm)
      have hj_T := M.mem_targetSubFinset.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu_rem, hu_notA⟩, rfl⟩
      have hj_notD := (Finset.mem_sdiff.mp (Finset.sdiff_subset hjSB)).2
      have hj_S₁B : M.targetCoord i u ∈ S₁ \ B :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hj_T, hj_notD⟩, (Finset.mem_sdiff.mp hjSB).2⟩
      exact hu_notK (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu_rem, hu_notA⟩, u.2, hj_S₁B⟩))
    have heq_S : ∀ j ∈ S, d₁ j = d₂ j := fun j hjS ↦ by
      by_cases hjB : j ∈ B
      · exact (hIb_rec j hjB).eq_of_eq_on (M.finalCode.codeword_mem _)
          (M.finalCode.codeword_mem _) fun x hx ↦ heq_SB x (hIb_sub_SB j hjB hx)
      · exact heq_SB j (Finset.mem_sdiff.mpr ⟨hjS, hjB⟩)
    have hc_eq : (⟨d₁, ⟨m₁, rfl⟩⟩ : C_tilde) = ⟨d₂, ⟨m₂, rfl⟩⟩ :=
      hinj <| funext fun j ↦ heq_S j.1 j.2
    exact injective_embSingle z₀ i (M.finalCode.injective_codeword (congrArg Subtype.val hc_eq))
  have hB_le_S₁ : B.card ≤ S₁.card := Finset.card_le_card hB_sub_S₁
  omega

/-- **Per-codeword read-symbol lower bound**: in any merge-regime `(n^I, k; n^F, ζ * k)` convertible
code (`1 ≤ k`) over a nontrivial finite alphabet `F`, for every `r : ℕ` and `i : Fin ζ`,
`#A_i ≥ k` if `Δ_i ≤ 0`, and `#A_i ≥ k - Δ_i + maxRepairIndependentCard M r i` if `0 < Δ_i`. -/
theorem card_readCoords_ge (M : MergeConvertibleCode F ιI ιF k ζ) (hk : 1 ≤ k) (r : ℕ)
    (i : Fin ζ) :
    (if M.readDelta i ≤ 0 then (k : ℤ)
      else (k : ℤ) - M.readDelta i + (M.maxRepairIndependentCard r i : ℤ)) ≤
        ((M.readCoords i).card : ℤ) := by
  split_ifs with hΔ
  · exact_mod_cast M.card_readCoords_ge_of_readDelta_nonpos hk hΔ
  · push Not at hΔ
    obtain ⟨B, hB, hB_eq⟩ := exists_isRepairIndependentIn_card_eq_maxRepairIndependentCard r hΔ.le
    rw [← hB_eq]; exact hB.card_readCoords_ge hk

/-- **High-distance read-symbol lower bound**: when `n^I - k + 1 < d(C^F)` and `1 ≤ k`, every
initial codeword index `i : Fin ζ` satisfies `M.readDelta i ≤ 0` and `k ≤ (M.readCoords i).card`. -/
theorem readDelta_nonpos_and_card_readCoords_ge_of_gt [Fintype ιI]
    (M : MergeConvertibleCode F ιI ιF k ζ) (hk : 1 ≤ k)
    (hd : (Fintype.card ιI : ℤ) - (k : ℤ) + 1 < (M.finalCode.carrier.hammingMinDist : ℤ))
    (i : Fin ζ) : M.readDelta i ≤ 0 ∧ k ≤ (M.readCoords i).card := by
  have hΔ : M.readDelta i ≤ 0 := by
    by_contra hpos; push Not at hpos
    let z₀ : Fin k → F := fun _ ↦ Classical.arbitrary F
    let C_tilde := Set.range (fun m : Fin k → F ↦ M.finalCode.codeword (embSingle z₀ i m))
    have hd_le : M.finalCode.carrier.hammingMinDist ≤ C_tilde.hammingMinDist :=
      M.exists_singleSlice_subcode z₀ hk i
    have hd_pos : 1 ≤ M.finalCode.carrier.hammingMinDist := M.hammingMinDist_finalCode_pos hk i
    have hd_sub : M.finalCode.carrier.hammingMinDist - 1 ≤
        (M.remainCoords i \ M.readCoords i).card := by have := M.readDelta_def i; omega
    obtain ⟨C_set, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hd_sub
    let K : Finset ιI := (M.remainCoords i ∪ M.readCoords i) \ C_set
    have hAK : M.readCoords i ⊆ K := fun x hx ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right _ hx, fun hxC ↦ (Finset.mem_sdiff.mp (hC_sub hxC)).2 hx⟩
    have hrem_sdiff : M.remainCoords i \ K = C_set := by
      ext x; simp only [K, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hxU, hnot⟩ ↦ by_contra fun hxC ↦ hnot ⟨Or.inl hxU, hxC⟩,
        fun hxC ↦ ⟨(Finset.mem_sdiff.mp (hC_sub hxC)).1, fun ⟨_, hnotC⟩ ↦ hnotC hxC⟩⟩
    have hT_card : (M.targetSubFinset i (M.remainCoords i \ K)).card =
        M.finalCode.carrier.hammingMinDist - 1 := by
      rw [hrem_sdiff, M.card_targetSubFinset_of_subset (hC_sub.trans Finset.sdiff_subset), hC_card]
    have hcompl_lt : (((M.targetSubFinset i (M.remainCoords i \ K) : Set ιF)ᶜ)ᶜ).ncard <
        C_tilde.hammingMinDist := by rw [compl_compl, Set.ncard_coe_finset, hT_card]; omega
    have hinj := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist (C := C_tilde) hcompl_lt
    have hk_le_K : k ≤ K.card := M.le_card_of_eq_on_imp_eq fun m₁ m₂ heqK ↦ by
      have hc_eq : (⟨M.finalCode.codeword (embSingle z₀ i m₁), ⟨m₁, rfl⟩⟩ : C_tilde) =
          ⟨M.finalCode.codeword (embSingle z₀ i m₂), ⟨m₂, rfl⟩⟩ :=
        hinj <| funext fun j ↦ M.finalCode_embSingle_eq_of_eq_on z₀ i hAK heqK j.2
      exact injective_embSingle z₀ i (M.finalCode.injective_codeword (congrArg Subtype.val hc_eq))
    have hC_sub_union : C_set ⊆ M.remainCoords i ∪ M.readCoords i :=
      (hC_sub.trans Finset.sdiff_subset).trans Finset.subset_union_left
    have hK_le : K.card ≤ Fintype.card ιI - (M.finalCode.carrier.hammingMinDist - 1) := by
      rw [Finset.card_sdiff_of_subset hC_sub_union, hC_card]
      exact Nat.sub_le_sub_right (Finset.card_le_univ _) _
    have hC_le_nI : M.finalCode.carrier.hammingMinDist - 1 ≤ Fintype.card ιI :=
      hC_card ▸ Finset.card_le_univ C_set
    omega
  exact ⟨hΔ, M.card_readCoords_ge_of_readDelta_nonpos hk hΔ⟩

end ReadProofs

/-- **High-distance total read access cost lower bound**: when `1 ≤ k` and `n^I - k + 1 < d(C^F)`,
`ζ * k ≤ M.readAccessCost`. -/
theorem readAccessCost_ge_of_gt {F ιI ιF : Type*} [Finite F] [DecidableEq F] [Nontrivial F]
    [Fintype ιI] [Fintype ιF] {k ζ : ℕ} (M : MergeConvertibleCode F ιI ιF k ζ) (hk : 1 ≤ k)
    (hd : (Fintype.card ιI : ℤ) - (k : ℤ) + 1 < (M.finalCode.carrier.hammingMinDist : ℤ)) :
    ζ * k ≤ M.readAccessCost := by
  classical
  rw [M.readAccessCost_def]
  calc ζ * k = ∑ _i : Fin ζ, k := by simp
    _ ≤ ∑ i : Fin ζ, (M.readCoords i).card :=
        Finset.sum_le_sum fun i _ ↦ (M.readDelta_nonpos_and_card_readCoords_ge_of_gt hk hd i).2

end MergeConvertibleCode

/-! ### Repair-independent subsets and general access-cost lower bounds -/

/-- **Repair-independent subsets for linear `[n^F, ζ * k, r]`-LRCs**: for any linear code
`CF : LinearCode F ιF` satisfying `IsLinearLRC CF (ζ * k) r` and any `A : Finset ιF`, there exists
`A' ⊆ A` of cardinality `⌈(A.card : ℚ) / (r + 1)⌉₊` such that every `i ∈ A'` admits an
`r`-recovering set in `CF` disjoint from `A'`. -/
theorem exists_repairIndependent_subset_of_linearLRC {F ιF : Type*} [Field F] [Fintype ιF]
    {CF : LinearCode F ιF} {k ζ r : ℕ} (hCF : IsLinearLRC CF (ζ * k) r) (A : Finset ιF) :
    ∃ A' ⊆ A, A'.card = ⌈(A.card : ℚ) / (r + 1)⌉₊ ∧
      ∀ i ∈ A', ∃ I : Finset ιF, IsRecoveringSet (CF : Set (ιF → F)) r i I ∧ Disjoint I A' := by
  rw [isLinearLRC_def] at hCF
  exact hCF.2.2.2.2.exists_subset_disjoint_recoveringSet_of_linearCode A

namespace MergeConvertibleCode

/-- Global read-excess parameter
`Δ = n^F - 2 * d(C^F) - ((ζ - 1) * k + ⌈(ζ - 1) * k / r⌉₊) + 3 : ℤ` for locality `r`. -/
noncomputable def accessCostDelta {F ιI ιF : Type*} [DecidableEq F] [Fintype ιF] {k ζ : ℕ}
    (M : MergeConvertibleCode F ιI ιF k ζ) (r : ℕ) : ℤ :=
  (Fintype.card ιF : ℤ) - 2 * (M.finalCode.carrier.hammingMinDist : ℤ) -
    ((((ζ - 1) * k : ℕ) : ℤ) + (⌈(((ζ - 1) * k : ℕ) : ℚ) / r⌉₊ : ℤ)) + 3
/-- Explicit formula for `MergeConvertibleCode.accessCostDelta`. -/
theorem accessCostDelta_def {F ιI ιF : Type*} [DecidableEq F] [Fintype ιF] {k ζ : ℕ}
    (M : MergeConvertibleCode F ιI ιF k ζ) (r : ℕ) :
    M.accessCostDelta r = (Fintype.card ιF : ℤ) - 2 * (M.finalCode.carrier.hammingMinDist : ℤ) -
      ((((ζ - 1) * k : ℕ) : ℤ) + (⌈(((ζ - 1) * k : ℕ) : ℚ) / r⌉₊ : ℤ)) + 3 := (rfl)

private lemma readAccessCost_ge_of_exists_repairIndependent {F ιI ιF : Type*} [Finite F]
    [DecidableEq F] [Nontrivial F] [Fintype ιF] {k ζ r : ℕ}
    (M : MergeConvertibleCode F ιI ιF k ζ) (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hloc : HasLocality M.finalCode.carrier r)
    (hind : ∀ A : Finset ιF, ∃ A' ⊆ A, A'.card = ⌈(A.card : ℚ) / (r + 1)⌉₊ ∧
      ∀ x ∈ A', ∃ I : Finset ιF, IsRecoveringSet M.finalCode.carrier r x I ∧ Disjoint I A') :
    (if M.accessCostDelta r ≤ 0 then (ζ * k : ℤ)
      else (ζ : ℤ) * ((k : ℤ) - ⌈((r : ℤ) * M.accessCostDelta r : ℚ) / (r + 1)⌉)) ≤
        (M.readAccessCost : ℤ) := by
  classical
  have hΔi_le : ∀ i : Fin ζ, M.readDelta i ≤ M.accessCostDelta r := fun i ↦ by
    have hrem := (M.card_remainCoords_le hζ hk hr hloc i).2
    have hsdiff := Finset.card_le_card (Finset.sdiff_subset : M.remainCoords i \ M.readCoords i ⊆ _)
    rw [M.readDelta_def, M.accessCostDelta_def]; omega
  rw [M.readAccessCost_def, Nat.cast_sum]; split_ifs with hΔ
  · calc (ζ * k : ℤ) = ∑ _i : Fin ζ, (k : ℤ) := by simp
      _ ≤ ∑ i : Fin ζ, ((M.readCoords i).card : ℤ) := Finset.sum_le_sum fun i _ ↦
          Nat.cast_le.mpr (M.card_readCoords_ge_of_readDelta_nonpos hk ((hΔi_le i).trans hΔ))
  · push Not at hΔ
    let lb : ℤ := (k : ℤ) - ⌈((r : ℤ) * M.accessCostDelta r : ℚ) / (r + 1)⌉
    suffices h_each : ∀ i : Fin ζ, lb ≤ ((M.readCoords i).card : ℤ) by
      calc (ζ : ℤ) * lb = ∑ _i : Fin ζ, lb := by simp
        _ ≤ ∑ i : Fin ζ, ((M.readCoords i).card : ℤ) := Finset.sum_le_sum fun i _ ↦ h_each i
    intro i; by_cases hΔi : M.readDelta i ≤ 0
    · have hk_le : (k : ℤ) ≤ ((M.readCoords i).card : ℤ) :=
        Nat.cast_le.mpr (M.card_readCoords_ge_of_readDelta_nonpos hk hΔi)
      have hceil_nonneg : 0 ≤ ⌈((r : ℤ) * M.accessCostDelta r : ℚ) / (r + 1)⌉ :=
        Int.ceil_nonneg (div_nonneg (mul_nonneg (by positivity) (by exact_mod_cast hΔ.le))
          (by positivity))
      dsimp only [lb]; linarith
    · push Not at hΔi
      let T_rem := M.targetSubFinset i (M.remainCoords i \ M.readCoords i)
      have hT_card : T_rem.card = (M.remainCoords i \ M.readCoords i).card :=
        M.card_targetSubFinset_of_subset Finset.sdiff_subset
      have hd_pos : 1 ≤ M.finalCode.carrier.hammingMinDist := M.hammingMinDist_finalCode_pos hk i
      have hΔi_le_T : M.readDelta i ≤ (T_rem.card : ℤ) := by rw [M.readDelta_def, ← hT_card]; omega
      obtain ⟨A', hA'_sub, hA'_card, hA'_rec⟩ := hind T_rem
      let fl : ℤ := ⌊(M.readDelta i : ℚ) / (r + 1)⌋
      have hfl_nonneg : 0 ≤ fl :=
        Int.floor_nonneg.mpr (div_nonneg (by exact_mod_cast hΔi.le) (by positivity))
      have hfl_le_A' : fl.toNat ≤ A'.card := by
        have h1 : fl ≤ ⌊(T_rem.card : ℚ) / (r + 1)⌋ :=
          Int.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast hΔi_le_T) (by positivity))
        have h2 : ⌊(T_rem.card : ℚ) / (r + 1)⌋ ≤ ⌈(T_rem.card : ℚ) / (r + 1)⌉ := by
          exact_mod_cast (Int.floor_le ((T_rem.card : ℚ) / (r + 1))).trans (Int.le_ceil _)
        have h3 : (⌈(T_rem.card : ℚ) / (r + 1)⌉₊ : ℤ) = ⌈(T_rem.card : ℚ) / (r + 1)⌉ :=
          Int.natCast_ceil_eq_ceil (div_nonneg (by positivity) (by positivity))
        rw [hA'_card]; omega
      obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hfl_le_A'
      have hB_card_z : (B.card : ℤ) = fl := by rw [hB_card, Int.toNat_of_nonneg hfl_nonneg]
      have hB_ind : M.IsRepairIndependentIn r i B :=
        ⟨hB_sub.trans hA'_sub, hB_card_z.le, fun b hb ↦ by
          obtain ⟨Ib, hIb, hdisj⟩ := hA'_rec b (hB_sub hb)
          exact ⟨Ib, hIb, hdisj.mono_right hB_sub⟩⟩
      have hge := hB_ind.card_readCoords_ge hk; rw [hB_card_z] at hge
      have hid := int_sub_floor_div_eq_ceil_mul_div (M.readDelta i) r
      have hmono : ⌈((r : ℤ) * M.readDelta i : ℚ) / (r + 1)⌉ ≤
          ⌈((r : ℤ) * M.accessCostDelta r : ℚ) / (r + 1)⌉ :=
        Int.ceil_mono (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hΔi_le i) (by positivity)) (by positivity))
      dsimp only [lb, fl] at hge ⊢; linarith

/-- **General write and read access-cost lower bounds when the final code is linear with locality
`r`** (`2 ≤ ζ`, `1 ≤ k`, `1 ≤ r`, `M.finalCode.carrier = (CF : Set (ιF → F))`). -/
theorem accessCost_bounds_of_linear_finalCode {F ιI ιF : Type*} [Field F] [Finite F]
    [DecidableEq F] [Fintype ιI] [Fintype ιF] {k ζ r : ℕ}
    (M : MergeConvertibleCode F ιI ιF k ζ) (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    {CF : LinearCode F ιF} (hCF : M.finalCode.carrier = (CF : Set (ιF → F)))
    (hloc : HasLocality (CF : Set (ιF → F)) r) :
    (ζ : ℤ) * ((M.finalCode.carrier.hammingMinDist : ℤ) + (((ζ - 1) * k : ℕ) : ℤ) +
        (⌈(((ζ - 1) * k : ℕ) : ℚ) / r⌉₊ : ℤ) - 2) -
      ((ζ - 1 : ℕ) : ℤ) * (Fintype.card ιF : ℤ) ≤ (M.writeAccessCost : ℤ) ∧
      (if M.accessCostDelta r ≤ 0 then (ζ * k : ℤ)
        else (ζ : ℤ) * ((k : ℤ) - ⌈((r : ℤ) * M.accessCostDelta r : ℚ) / (r + 1)⌉)) ≤
          (M.readAccessCost : ℤ) ∧
      ((Fintype.card ιI : ℤ) - (k : ℤ) + 1 < (M.finalCode.carrier.hammingMinDist : ℤ) →
        ζ * k ≤ M.readAccessCost) := by
  have hlocM : HasLocality M.finalCode.carrier r := hCF ▸ hloc
  refine ⟨M.writeAccessCost_ge_of_hasLocality hζ hk hr hlocM, ?_, M.readAccessCost_ge_of_gt hk⟩
  refine M.readAccessCost_ge_of_exists_repairIndependent hζ hk hr hlocM fun A ↦ ?_
  rw [hCF]; exact hloc.exists_subset_disjoint_recoveringSet_of_linearCode A

/-! ### Optimal LRCC, MDS convertible code, and exact optimality criteria -/

namespace IsOptimalLRCC

variable {F ιI ιF : Type*} [Fintype F] [DecidableEq F] [Nontrivial F] [Fintype ιI] [Fintype ιF]
  {k ζ r : ℕ}

private lemma params_of_isOptimalLRCC {M : MergeConvertibleCode F ιI ιF (k * r) ζ}
    (hM : M.IsOptimalLRCC r r) :
    2 ≤ ζ ∧ 1 ≤ k ∧ 1 ≤ r ∧ 2 ≤ ζ * k ∧
      IsOptimalLRC M.finalCode.carrier ((ζ * k) * r) r ∧
      ζ * k * (r + 1) ≤ Fintype.card ιF ∧
      M.finalCode.carrier.hammingMinDist = Fintype.card ιF - ζ * k * (r + 1) + 2 := by
  rw [MergeConvertibleCode.isOptimalLRCC_def] at hM; obtain ⟨hζ, hoptI, hoptF⟩ := hM
  rw [isOptimalLRC_def, isLRC_def] at hoptI; obtain ⟨⟨hr, hr_le_kr, -, -, -⟩, -⟩ := hoptI
  have hk : 1 ≤ k := by
    by_contra hk0; have hk_eq : k = 0 := by omega
    rw [hk_eq, zero_mul] at hr_le_kr; omega
  have hζk : 2 ≤ ζ * k := by nlinarith
  have hoptF' : IsOptimalLRC M.finalCode.carrier ((ζ * k) * r) r :=
    (congrArg (fun n ↦ IsOptimalLRC M.finalCode.carrier n r) (Nat.mul_assoc ζ k r).symm).mp hoptF
  have hoptF_def := hoptF'; rw [isOptimalLRC_def] at hoptF_def; obtain ⟨hlrcF, hdistF⟩ := hoptF_def
  have hnF_ge := hlrcF.add_ceil_div_le_card
  rw [nat_ceil_mul_div_cancel_right hr] at hnF_ge hdistF
  have hring : ζ * k * (r + 1) = (ζ * k) * r + ζ * k := by ring
  refine ⟨hζ, hk, hr, hζk, hoptF', by omega, ?_⟩
  rw [hring, ← Nat.sub_sub]; exact hdistF

/-- Final block-length bound `ζ * k * (r + 1) ≤ Fintype.card ιF` for optimal LRCCs. -/
theorem mul_succ_le_card_final {M : MergeConvertibleCode F ιI ιF (k * r) ζ}
    (hM : M.IsOptimalLRCC r r) : ζ * k * (r + 1) ≤ Fintype.card ιF :=
  (params_of_isOptimalLRCC hM).2.2.2.2.2.1
/-- Automatic divisibility `(r + 1) ∣ Fintype.card ιF` for optimal LRCCs (`2 ≤ ζ * k`). -/
theorem add_one_dvd_card_final {M : MergeConvertibleCode F ιI ιF (k * r) ζ}
    (hM : M.IsOptimalLRCC r r) : (r + 1) ∣ Fintype.card ιF := by
  obtain ⟨-, -, hr, hζk, hoptF, -, hdistF⟩ := params_of_isOptimalLRCC hM
  rw [isOptimalLRC_def, isLRC_def] at hoptF
  exact hoptF.1.2.2.2.2.add_one_dvd_card_of_hammingMinDist_eq_mul hζk hr hoptF.1.2.2.2.1 hdistF

/-- **Write and read access-cost lower bounds for optimal `(n^I, k * r, r; n^F, ζ * (k * r), r)`
LRCCs** (nonlinear; `(r + 1) ∣ n^F` holds automatically for `2 ≤ ζ * k`). -/
theorem accessCost_bounds {M : MergeConvertibleCode F ιI ιF (k * r) ζ}
    (hM : M.IsOptimalLRCC r r) :
    ζ * k * (r + 1) ≤ Fintype.card ιF ∧
      Fintype.card ιF - ζ * k * (r + 1) ≤ M.writeAccessCost ∧
      (if (ζ + 1) * k ≤ Fintype.card ιF / (r + 1) then ζ * k * r
        else ζ * (r * Fintype.card ιF / (r + 1) - ζ * k * r)) ≤ M.readAccessCost ∧
      ((((ζ - 1) * k * r + ζ * k : ℕ) : ℤ) ≤ (Fintype.card ιF : ℤ) - (Fintype.card ιI : ℤ) →
        ζ * k * r ≤ M.readAccessCost) := by
  obtain ⟨hζ, hk, hr, hζk, hoptF, hnF_ge, hdistF⟩ := params_of_isOptimalLRCC hM
  have hkr_pos : 1 ≤ k * r := Nat.mul_pos hk hr
  obtain ⟨qF, hqF_eq⟩ := hM.add_one_dvd_card_final
  have hlocF : HasLocality M.finalCode.carrier r := by
    have h := hoptF; rw [isOptimalLRC_def, isLRC_def] at h; exact h.1.2.2.2.2
  have hceil_zkr : ⌈(((ζ - 1) * (k * r) : ℕ) : ℚ) / r⌉₊ = (ζ - 1) * k := by
    rw [← Nat.mul_assoc]; exact nat_ceil_mul_div_cancel_right hr
  have hw_z := M.writeAccessCost_ge_of_hasLocality hζ hkr_pos hr hlocF
  rw [hdistF, hceil_zkr] at hw_z
  have hζ_sub : ((ζ - 1 : ℕ) : ℤ) = (ζ : ℤ) - 1 := by omega
  have hw_nat : Fintype.card ιF - ζ * k * (r + 1) ≤ M.writeAccessCost := by
    have hcast_sub : ((Fintype.card ιF - ζ * k * (r + 1) : ℕ) : ℤ) =
        (Fintype.card ιF : ℤ) - (ζ : ℤ) * (k : ℤ) * ((r : ℤ) + 1) := by
      rw [Nat.cast_sub hnF_ge]; push_cast; ring
    have hw_lin : (Fintype.card ιF : ℤ) - (ζ : ℤ) * (k : ℤ) * ((r : ℤ) + 1) ≤
        (M.writeAccessCost : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hnF_ge] at hw_z; push_cast at hw_z; rw [hζ_sub] at hw_z
      linarith
    exact Nat.cast_le.mp (hcast_sub.trans_le hw_lin)
  have hrd_gen := M.readAccessCost_ge_of_exists_repairIndependent hζ hkr_pos hr hlocF
    (hoptF.exists_subset_disjoint_recoveringSet_of_mul hζk)
  have hdiv_qF : Fintype.card ιF / (r + 1) = qF := by
    rw [hqF_eq, Nat.mul_div_cancel_left _ (by omega)]
  have hrdiv_qF : r * Fintype.card ιF / (r + 1) = r * qF := by
    have hmul_eq : r * ((r + 1) * qF) = (r * qF) * (r + 1) := by ring
    rw [hqF_eq, hmul_eq, Nat.mul_div_cancel _ (by omega)]
  have hΔ_eq : M.accessCostDelta r = (((ζ + 1) * k : ℤ) - (qF : ℤ)) * ((r : ℤ) + 1) - 1 := by
    rw [M.accessCostDelta_def, hdistF, hceil_zkr, Nat.cast_add, Nat.cast_sub hnF_ge, hqF_eq]
    push_cast; rw [hζ_sub]; ring
  have hζk_le_qF : ζ * k ≤ qF :=
    Nat.le_of_mul_le_mul_right (by linarith [hnF_ge, hqF_eq] : ζ * k * (r + 1) ≤ qF * (r + 1))
      (by omega)
  have hrd_nat : (if (ζ + 1) * k ≤ Fintype.card ιF / (r + 1) then ζ * k * r
      else ζ * (r * Fintype.card ιF / (r + 1) - ζ * k * r)) ≤ M.readAccessCost := by
    rw [hdiv_qF, hrdiv_qF]; split_ifs with hle
    · have hΔ_nonpos : M.accessCostDelta r ≤ 0 := by
        have hle_z : ((ζ + 1) * k : ℤ) ≤ (qF : ℤ) := by exact_mod_cast hle
        rw [hΔ_eq]; nlinarith
      simp only [hΔ_nonpos, ↓reduceIte] at hrd_gen
      have hcast : ((ζ * k * r : ℕ) : ℤ) = (ζ * (k * r) : ℤ) := by push_cast; ring
      exact Nat.cast_le.mp (hcast.trans_le hrd_gen)
    · push Not at hle; let m : ℕ := (ζ + 1) * k - qF
      have hm_pos : 1 ≤ m := by omega
      have hm_z : (m : ℤ) = ((ζ + 1) * k : ℤ) - (qF : ℤ) := by
        dsimp only [m]; rw [Nat.cast_sub hle.le]; push_cast; rfl
      have hΔ_pos : 0 < M.accessCostDelta r := by rw [hΔ_eq, ← hm_z]; nlinarith
      simp only [not_le_of_gt hΔ_pos, ↓reduceIte] at hrd_gen
      have hceil_eq : ⌈((r : ℤ) * M.accessCostDelta r : ℚ) / (r + 1)⌉ = (r * m : ℤ) := by
        have hr1 : (0 : ℚ) < (r : ℚ) + 1 := by positivity
        have hrew : ((r : ℤ) * M.accessCostDelta r : ℚ) / (r + 1) =
            (r * m : ℚ) - (r : ℚ) / ((r : ℚ) + 1) := by
          rw [hΔ_eq, ← hm_z]; push_cast; field_simp [hr1.ne']
        rw [hrew, Int.ceil_eq_iff]
        have hdiv_pos : (0 : ℚ) < (r : ℚ) / ((r : ℚ) + 1) := div_pos (by positivity) hr1
        have hdiv_lt : (r : ℚ) / ((r : ℚ) + 1) < 1 := (div_lt_one hr1).mpr (by linarith)
        push_cast; exact ⟨by linarith, by linarith⟩
      rw [hceil_eq] at hrd_gen
      have hsub_le : ζ * k * r ≤ r * qF := by nlinarith
      have hcast : ((ζ * (r * qF - ζ * k * r) : ℕ) : ℤ) =
          (ζ : ℤ) * ((k * r : ℤ) - (r * m : ℤ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hsub_le]; push_cast; rw [hm_z]; ring
      exact Nat.cast_le.mp (hcast.trans_le hrd_gen)
  refine ⟨hnF_ge, hw_nat, hrd_nat, fun hdiff ↦ ?_⟩
  have hd_gt : (Fintype.card ιI : ℤ) - ((k * r : ℕ) : ℤ) + 1 <
      (M.finalCode.carrier.hammingMinDist : ℤ) := by
    rw [hdistF, Nat.cast_add, Nat.cast_sub hnF_ge]
    push_cast at hdiff ⊢; rw [hζ_sub] at hdiff; linarith
  simpa only [Nat.mul_assoc] using M.readAccessCost_ge_of_gt hkr_pos hd_gt

/-- Natural-number high-distance corollary for optimal LRCCs: if
`Fintype.card ιI + (ζ - 1) * k * r + ζ * k ≤ Fintype.card ιF`, then
`ζ * k * r ≤ M.readAccessCost`. -/
theorem readAccessCost_ge_of_add_le {M : MergeConvertibleCode F ιI ιF (k * r) ζ}
    (hM : M.IsOptimalLRCC r r)
    (hadd : Fintype.card ιI + (ζ - 1) * k * r + ζ * k ≤ Fintype.card ιF) :
    ζ * k * r ≤ M.readAccessCost := hM.accessCost_bounds.2.2.2 (by omega)

end IsOptimalLRCC

/-- **Access-cost lower bounds for nonlinear `(n^I, k; n^F, ζ * k)` MDS convertible codes**. -/
theorem IsMDSConvertible.accessCost_bounds {F ιI ιF : Type*} [Fintype F] [DecidableEq F]
    [Nontrivial F] [Fintype ιI] [Fintype ιF] {k ζ : ℕ}
    {M : MergeConvertibleCode F ιI ιF k ζ} (hM : M.IsMDSConvertible) :
    Fintype.card ιF - ζ * k ≤ M.writeAccessCost ∧
      ζ * min k (Fintype.card ιF - ζ * k) ≤ M.readAccessCost ∧
      (Fintype.card ιI - k < Fintype.card ιF - ζ * k → ζ * k ≤ M.readAccessCost) := by
  rw [MergeConvertibleCode.isMDSConvertible_def] at hM; obtain ⟨hζ, hmdsI, hmdsF⟩ := hM
  rw [isNonlinearMDS_def] at hmdsI hmdsF
  obtain ⟨hk, hk_le_nI, -, -⟩ := hmdsI; obtain ⟨hζk_pos, hζk_le_nF, hcardF, hdistF⟩ := hmdsF
  rcases eq_or_lt_of_le hζk_le_nF with hnF_eq | hnF_lt
  · rw [← hnF_eq, Nat.sub_self, min_eq_right (Nat.zero_le k), Nat.mul_zero]
    exact ⟨Nat.zero_le _, Nat.zero_le _, fun hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
  · classical
    have hoptF := isOptimalLRC_of_hammingMinDist_eq_mds hζk_pos hnF_lt hcardF hdistF
    have hlocF : HasLocality M.finalCode.carrier (ζ * k) := by
      rw [isOptimalLRC_def, isLRC_def] at hoptF; exact hoptF.1.2.2.2.2
    have hceil_mds : ⌈(((ζ - 1) * k : ℕ) : ℚ) / ((ζ * k : ℕ) : ℚ)⌉₊ = 1 := by
      rw [Nat.ceil_eq_iff (by omega), Nat.sub_self, Nat.cast_zero, Nat.cast_one]
      have hpos_num : (0 : ℚ) < (((ζ - 1) * k : ℕ) : ℚ) := by
        exact_mod_cast Nat.mul_pos (by omega) hk
      have hle_num : (((ζ - 1) * k : ℕ) : ℚ) ≤ ((ζ * k : ℕ) : ℚ) := by
        exact_mod_cast Nat.mul_le_mul_right k (by omega)
      have hden_pos : (0 : ℚ) < ((ζ * k : ℕ) : ℚ) := by positivity
      exact ⟨div_pos hpos_num hden_pos, (div_le_one hden_pos).mpr hle_num⟩
    have hU_le : ∀ i : Fin ζ, (M.remainCoords i).card ≤ k := fun i ↦ by
      have hub := (M.card_remainCoords_le hζ hk hζk_pos hlocF i).2
      rw [hdistF, hceil_mds, Nat.cast_add, Nat.cast_sub hζk_le_nF] at hub
      have hζ_sub : ((ζ - 1 : ℕ) : ℤ) = (ζ : ℤ) - 1 := by omega
      push_cast at hub; rw [hζ_sub] at hub
      exact Nat.cast_le.mp (show ((M.remainCoords i).card : ℤ) ≤ (k : ℤ) by linarith)
    have hw_bound : Fintype.card ιF - ζ * k ≤ M.writeAccessCost := by
      have hsum_U : ∑ i : Fin ζ, (M.remainCoords i).card ≤ ζ * k :=
        calc ∑ i : Fin ζ, (M.remainCoords i).card ≤ ∑ _i : Fin ζ, k :=
              Finset.sum_le_sum fun i _ ↦ hU_le i
          _ = ζ * k := by simp
      rw [M.writeAccessCost_def]; exact Nat.sub_le_sub_left hsum_U _
    have hA_le : ∀ i : Fin ζ, min k (Fintype.card ιF - ζ * k) ≤ (M.readCoords i).card := fun i ↦ by
      by_cases hΔ : M.readDelta i ≤ 0
      · exact (min_le_left _ _).trans (M.card_readCoords_ge_of_readDelta_nonpos hk hΔ)
      · push Not at hΔ
        have hge := (isRepairIndependentIn_empty (ζ * k) hΔ.le).card_readCoords_ge hk
        have hsdiff_le : (M.remainCoords i \ M.readCoords i).card ≤ k :=
          (Finset.card_le_card Finset.sdiff_subset).trans (hU_le i)
        have hΔ_ub : M.readDelta i ≤ (k : ℤ) - ((Fintype.card ιF - ζ * k : ℕ) : ℤ) := by
          rw [M.readDelta_def, hdistF]; omega
        rw [Finset.card_empty, Nat.cast_zero, add_zero] at hge
        exact (min_le_right _ _).trans (by omega)
    have hr_bound : ζ * min k (Fintype.card ιF - ζ * k) ≤ M.readAccessCost := by
      rw [M.readAccessCost_def]
      calc ζ * min k (Fintype.card ιF - ζ * k)
          = ∑ _i : Fin ζ, min k (Fintype.card ιF - ζ * k) := by simp
        _ ≤ ∑ i : Fin ζ, (M.readCoords i).card := Finset.sum_le_sum fun i _ ↦ hA_le i
    refine ⟨hw_bound, hr_bound, fun hlt ↦ M.readAccessCost_ge_of_gt hk ?_⟩
    rw [hdistF]; omega

section OptimalityCriteria

universe u v

/-- **Exact MDS access-cost optimality criterion**: if `M` is an MDS convertible code with
`Fintype.card ιF = ζ * k + lF`, `lF ≤ k`, `M.writeAccessCost = lF`, and
`M.readAccessCost = ζ * lF`, then `M.HasOptimalMDSAccessCost`. -/
theorem IsMDSConvertible.hasOptimalMDSAccessCost_of_costs_eq
    {F : Type u} {ιI ιF : Type v} [Fintype F] [DecidableEq F] [Nontrivial F]
    [Fintype ιI] [Fintype ιF] {k ζ lF : ℕ} {M : MergeConvertibleCode F ιI ιF k ζ}
    (hM : M.IsMDSConvertible) (hnF : Fintype.card ιF = ζ * k + lF) (hlF : lF ≤ k)
    (hw : M.writeAccessCost = lF) (hr : M.readAccessCost = ζ * lF) :
    M.HasOptimalMDSAccessCost := by
  rw [M.hasOptimalMDSAccessCost_iff_forall_same_coords]; refine ⟨hM, fun M' hM' ↦ ?_⟩
  obtain ⟨hw', hr', -⟩ := hM'.accessCost_bounds
  rw [hnF, Nat.add_sub_cancel_left] at hw' hr'; rw [min_eq_right hlF] at hr'
  rw [M.accessCost_def, M'.accessCost_def, hw, hr]; exact Nat.add_le_add hr' hw'

/-- **Exact optimal-LRCC access-cost optimality criterion**: if `M` satisfies `M.IsOptimalLRCC r r`
with `Fintype.card ιF = (ζ * k + lF) * (r + 1)`, `lF ≤ k`, `M.writeAccessCost = lF * (r + 1)`, and
`M.readAccessCost = ζ * lF * r`, then `M.HasOptimalLRCCAccessCost r r`. -/
theorem IsOptimalLRCC.hasOptimalLRCCAccessCost_of_costs_eq
    {F : Type u} {ιI ιF : Type v} [Fintype F] [DecidableEq F] [Nontrivial F]
    [Fintype ιI] [Fintype ιF] {k ζ r lF : ℕ} {M : MergeConvertibleCode F ιI ιF (k * r) ζ}
    (hM : M.IsOptimalLRCC r r) (hnF : Fintype.card ιF = (ζ * k + lF) * (r + 1)) (hlF : lF ≤ k)
    (hw : M.writeAccessCost = lF * (r + 1)) (hrd : M.readAccessCost = ζ * lF * r) :
    M.HasOptimalLRCCAccessCost r r := by
  rw [M.hasOptimalLRCCAccessCost_iff_forall_same_coords]; refine ⟨hM, fun M' hM' ↦ ?_⟩
  obtain ⟨-, hw', hr', -⟩ := hM'.accessCost_bounds
  have hw_lb : lF * (r + 1) ≤ M'.writeAccessCost := by
    have hadd : (ζ * k + lF) * (r + 1) = ζ * k * (r + 1) + lF * (r + 1) := by ring
    rwa [hnF, hadd, Nat.add_sub_cancel_left] at hw'
  have hdiv : Fintype.card ιF / (r + 1) = ζ * k + lF := by
    rw [hnF, Nat.mul_div_cancel _ (by omega)]
  have hrdiv : r * Fintype.card ιF / (r + 1) = ζ * k * r + lF * r := by
    have hmul : r * ((ζ * k + lF) * (r + 1)) = (ζ * k * r + lF * r) * (r + 1) := by ring
    rw [hnF, hmul, Nat.mul_div_cancel _ (by omega)]
  have hr_lb : ζ * lF * r ≤ M'.readAccessCost := by
    rw [hdiv, hrdiv] at hr'; split_ifs at hr' with hle
    · have hlF_eq : lF = k := by nlinarith
      subst hlF_eq; exact hr'
    · rwa [Nat.add_sub_cancel_left, ← Nat.mul_assoc] at hr'
  rw [M.accessCost_def, M'.accessCost_def, hw, hrd]; exact Nat.add_le_add hr_lb hw_lb

end OptimalityCriteria

end MergeConvertibleCode

/-! ### Specializations to `LinearMergeConvertibleCode` -/

namespace LinearMergeConvertibleCode

/-- Global read-excess parameter `Δ` of `L : LinearMergeConvertibleCode F ιI ιF k ζ` at `r`. -/
noncomputable def accessCostDelta {F ιI ιF : Type*} [Semiring F] [DecidableEq F] [Fintype ιF]
    {k ζ : ℕ} (L : LinearMergeConvertibleCode F ιI ιF k ζ) (r : ℕ) : ℤ :=
  L.toMergeConvertibleCode.accessCostDelta r
/-- Explicit formula for `LinearMergeConvertibleCode.accessCostDelta`. -/
theorem accessCostDelta_def {F ιI ιF : Type*} [Semiring F] [DecidableEq F] [Fintype ιF] {k ζ : ℕ}
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) (r : ℕ) :
    L.accessCostDelta r =
      (Fintype.card ιF : ℤ) - 2 * ((L.finalCode.code : Set (ιF → F)).hammingMinDist : ℤ) -
        ((((ζ - 1) * k : ℕ) : ℤ) + (⌈(((ζ - 1) * k : ℕ) : ℚ) / r⌉₊ : ℤ)) + 3 := by
  change L.toMergeConvertibleCode.accessCostDelta r = _
  rw [MergeConvertibleCode.accessCostDelta_def, L.toMergeConvertibleCode_finalCode,
    L.finalCode.toEncodedCode_carrier]
@[simp]
theorem accessCostDelta_toMergeConvertibleCode {F ιI ιF : Type*} [Semiring F] [DecidableEq F]
    [Fintype ιF] {k ζ : ℕ} (L : LinearMergeConvertibleCode F ιI ιF k ζ) (r : ℕ) :
    L.toMergeConvertibleCode.accessCostDelta r = L.accessCostDelta r := (rfl)

/-- Specialization of `MergeConvertibleCode.accessCost_bounds_of_linear_finalCode` to `L`. -/
theorem accessCost_bounds {F ιI ιF : Type*} [Field F] [Finite F] [DecidableEq F]
    [Fintype ιI] [Fintype ιF] {k ζ r : ℕ}
    (L : LinearMergeConvertibleCode F ιI ιF k ζ) (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hloc : HasLocality (L.finalCode.code : Set (ιF → F)) r) :
    (ζ : ℤ) * (((L.finalCode.code : Set (ιF → F)).hammingMinDist : ℤ) +
        (((ζ - 1) * k : ℕ) : ℤ) + (⌈(((ζ - 1) * k : ℕ) : ℚ) / r⌉₊ : ℤ) - 2) -
      ((ζ - 1 : ℕ) : ℤ) * (Fintype.card ιF : ℤ) ≤ (L.writeAccessCost : ℤ) ∧
      (if L.accessCostDelta r ≤ 0 then (ζ * k : ℤ)
        else (ζ : ℤ) * ((k : ℤ) - ⌈((r : ℤ) * L.accessCostDelta r : ℚ) / (r + 1)⌉)) ≤
          (L.readAccessCost : ℤ) ∧
      ((Fintype.card ιI : ℤ) - (k : ℤ) + 1 <
        ((L.finalCode.code : Set (ιF → F)).hammingMinDist : ℤ) →
          ζ * k ≤ L.readAccessCost) := by
  have hcar : L.toMergeConvertibleCode.finalCode.carrier = (L.finalCode.code : Set (ιF → F)) := by
    rw [L.toMergeConvertibleCode_finalCode, L.finalCode.toEncodedCode_carrier]
  have h := L.toMergeConvertibleCode.accessCost_bounds_of_linear_finalCode hζ hk hr hcar hloc
  rwa [hcar, L.writeAccessCost_toMergeConvertibleCode, L.readAccessCost_toMergeConvertibleCode,
    L.accessCostDelta_toMergeConvertibleCode] at h

/-- Access-cost lower bounds for optimal linear `(n^I, k * r, r; n^F, ζ * (k * r), r)` LRCCs. -/
theorem IsOptimalLRCC.accessCost_bounds {F ιI ιF : Type*} [Field F] [Finite F] [DecidableEq F]
    [Fintype ιI] [Fintype ιF] {k ζ r : ℕ} {L : LinearMergeConvertibleCode F ιI ιF (k * r) ζ}
    (hL : L.IsOptimalLRCC r r) :
    ζ * k * (r + 1) ≤ Fintype.card ιF ∧
      Fintype.card ιF - ζ * k * (r + 1) ≤ L.writeAccessCost ∧
      (if (ζ + 1) * k ≤ Fintype.card ιF / (r + 1) then ζ * k * r
        else ζ * (r * Fintype.card ιF / (r + 1) - ζ * k * r)) ≤ L.readAccessCost ∧
      ((((ζ - 1) * k * r + ζ * k : ℕ) : ℤ) ≤ (Fintype.card ιF : ℤ) - (Fintype.card ιI : ℤ) →
        ζ * k * r ≤ L.readAccessCost) := by
  let _ := Fintype.ofFinite F
  have h := (L.toMergeConvertibleCode_isOptimalLRCC_iff.mpr hL).accessCost_bounds
  rwa [L.writeAccessCost_toMergeConvertibleCode, L.readAccessCost_toMergeConvertibleCode] at h

/-- **Access-cost lower bounds for linear `[n^I, k; n^F, ζ * k]` MDS convertible codes**. -/
theorem IsMDSConvertible.accessCost_bounds {F ιI ιF : Type*} [Field F] [Finite F] [DecidableEq F]
    [Fintype ιI] [Fintype ιF] {k ζ : ℕ}
    {L : LinearMergeConvertibleCode F ιI ιF k ζ} (hL : L.IsMDSConvertible) :
    Fintype.card ιF - ζ * k ≤ L.writeAccessCost ∧
      ζ * min k (Fintype.card ιF - ζ * k) ≤ L.readAccessCost ∧
      (Fintype.card ιI - k < Fintype.card ιF - ζ * k → ζ * k ≤ L.readAccessCost) := by
  let _ := Fintype.ofFinite F
  have h := (L.toMergeConvertibleCode_isMDSConvertible_iff.mpr hL).accessCost_bounds
  rwa [L.writeAccessCost_toMergeConvertibleCode, L.readAccessCost_toMergeConvertibleCode] at h

section LinearOptimality

universe u v

/-- Linear wrapper for
`MergeConvertibleCode.IsMDSConvertible.hasOptimalMDSAccessCost_of_costs_eq`. -/
theorem IsMDSConvertible.hasOptimalMDSAccessCost_of_costs_eq
    {F : Type u} {ιI ιF : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ιI] [Fintype ιF] {k ζ lF : ℕ} {L : LinearMergeConvertibleCode F ιI ιF k ζ}
    (hL : L.IsMDSConvertible) (hnF : Fintype.card ιF = ζ * k + lF) (hlF : lF ≤ k)
    (hw : L.writeAccessCost = lF) (hr : L.readAccessCost = ζ * lF) :
    L.toMergeConvertibleCode.HasOptimalMDSAccessCost :=
  (L.toMergeConvertibleCode_isMDSConvertible_iff.mpr hL).hasOptimalMDSAccessCost_of_costs_eq
    hnF hlF (L.writeAccessCost_toMergeConvertibleCode.trans hw)
    (L.readAccessCost_toMergeConvertibleCode.trans hr)

/-- Linear wrapper for
`MergeConvertibleCode.IsOptimalLRCC.hasOptimalLRCCAccessCost_of_costs_eq`. -/
theorem IsOptimalLRCC.hasOptimalLRCCAccessCost_of_costs_eq
    {F : Type u} {ιI ιF : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ιI] [Fintype ιF] {k ζ r lF : ℕ} {L : LinearMergeConvertibleCode F ιI ιF (k * r) ζ}
    (hL : L.IsOptimalLRCC r r) (hnF : Fintype.card ιF = (ζ * k + lF) * (r + 1)) (hlF : lF ≤ k)
    (hw : L.writeAccessCost = lF * (r + 1)) (hrd : L.readAccessCost = ζ * lF * r) :
    L.toMergeConvertibleCode.HasOptimalLRCCAccessCost r r :=
  (L.toMergeConvertibleCode_isOptimalLRCC_iff.mpr hL).hasOptimalLRCCAccessCost_of_costs_eq
    hnF hlF (L.writeAccessCost_toMergeConvertibleCode.trans hw)
    (L.readAccessCost_toMergeConvertibleCode.trans hrd)

end LinearOptimality

end LinearMergeConvertibleCode

/-! ### Concrete intended-domain non-vacuity witnesses with strictly positive access bounds -/

section ConcreteNonVacuity

open Polynomial

local instance instFactPrimeSevenAccess : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeThirteenAccess : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Intended-domain non-vacuity witness for MDS convertible code access bounds: over `ZMod 7`,
Reed–Solomon evaluation codes yield a `[5, 2; 5, 4]` linear MDS convertible code with strictly
positive write (`1 ≤ writeAccessCost`) and read (`2 ≤ readAccessCost`) lower bounds. -/
theorem exists_isMDSConvertible_pos_accessCost_bounds_zmod_seven :
    ∃ L : LinearMergeConvertibleCode (ZMod 7) (Fin 5) (Fin 5) 2 2,
      L.IsMDSConvertible ∧ 1 ≤ L.writeAccessCost ∧ 2 ≤ L.readAccessCost := by
  let α : Fin 5 → ZMod 7 := fun i ↦ (i.1 : ZMod 7)
  have hα : Function.Injective α := by decide
  have hmdsI : IsMDS (reedSolomonCode α 2) := isMDS_reedSolomonCode hα (by simp) (by simp)
  have hmdsF : IsMDS (reedSolomonCode α (2 * 2)) := isMDS_reedSolomonCode hα (by simp) (by simp)
  let LI := LinearEncodedCode.ofFinrankEq (reedSolomonCode α 2)
    (finrank_reedSolomonCode hα (by simp))
  let LF := LinearEncodedCode.ofFinrankEq (reedSolomonCode α (2 * 2))
    (finrank_reedSolomonCode hα (by simp))
  let L := defaultLinearMergeConvertibleCode LI LF
  have hL : L.IsMDSConvertible := by
    rw [← L.toMergeConvertibleCode_isMDSConvertible_iff,
      toMergeConvertibleCode_defaultLinearMergeConvertibleCode,
      MergeConvertibleCode.isMDSConvertible_def, defaultMergeConvertibleCode_initialCode,
      defaultMergeConvertibleCode_finalCode, LinearEncodedCode.toEncodedCode_carrier,
      LinearEncodedCode.toEncodedCode_carrier,
      isNonlinearMDS_coe_linearCode_iff LI.finrank_code,
      isNonlinearMDS_coe_linearCode_iff LF.finrank_code,
      LinearEncodedCode.ofFinrankEq_code, LinearEncodedCode.ofFinrankEq_code]
    exact ⟨by omega, hmdsI, hmdsF⟩
  obtain ⟨hw, hr, -⟩ := hL.accessCost_bounds
  rw [Fintype.card_fin] at hw hr; exact ⟨L, hL, by omega, by omega⟩

private def zmodThirteenBlock : Fin 4 → Finset (ZMod 13)
  | 0 => {1, 3, 9} | 1 => {2, 6, 5} | 2 => {4, 12, 10} | 3 => {7, 8, 11}

private lemma isGoodPoly_X_pow_three_zmod_thirteen :
    IsGoodPoly zmodThirteenBlock 2 (X ^ 3 : (ZMod 13)[X]) where
  natDegree_eq := Polynomial.natDegree_X_pow 3
  card_block i := by fin_cases i <;> decide
  pairwiseDisjoint i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  const_on_block i x hx y hy := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X]; revert hx hy x y; fin_cases i <;> decide

private lemma mem_zmodThirteenBlock_of_unit (u : (ZMod 13)ˣ) :
    ∃ t : Fin 4, (u : ZMod 13) ∈ zmodThirteenBlock t := by
  suffices ∀ x : ZMod 13, x ≠ 0 →
      x ∈ ({1, 3, 9} : Finset (ZMod 13)) ∨ x ∈ ({2, 6, 5} : Finset (ZMod 13)) ∨
        x ∈ ({4, 12, 10} : Finset (ZMod 13)) ∨ x ∈ ({7, 8, 11} : Finset (ZMod 13)) by
    rcases this (u : ZMod 13) (Units.ne_zero u) with h0 | h1 | h2 | h3
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  decide

/-- Intended-domain non-vacuity witness for optimal LRCC access bounds: over `ZMod 13`, Tamo–Barg
evaluation codes with `g(X) = X ^ 3` on `(ZMod 13)ˣ` yield a genuine `[12, 2, 2; 12, 4, 2]` optimal
linear LRCC that is strictly **not** MDS convertible (`d(C^F) = 8 < 9`) and satisfies strictly
positive write (`6 ≤ writeAccessCost`) and read (`4 ≤ readAccessCost`) lower bounds. -/
theorem exists_isOptimalLRCC_not_mds_pos_accessCost_bounds_zmod_thirteen :
    ∃ L : LinearMergeConvertibleCode (ZMod 13) (ZMod 13)ˣ (ZMod 13)ˣ (1 * 2) 2,
      L.IsOptimalLRCC 2 2 ∧ ¬ L.IsMDSConvertible ∧
        6 ≤ L.writeAccessCost ∧ 4 ≤ L.readAccessCost := by
  let CI := tamoBargCode (Units.val : (ZMod 13)ˣ → ZMod 13) 1 (X ^ 3) 1 2
  let CF := tamoBargCode (Units.val : (ZMod 13)ˣ → ZMod 13) 1 (X ^ 3) 2 2
  have hcard13 : Fintype.card (ZMod 13)ˣ = 12 := by decide
  have hoptI := isOptimalLinearLRC_tamoBargCode (m := 4) (k := 1) (r := 2) (by omega) (by omega)
    (by omega) isGoodPoly_X_pow_three_zmod_thirteen Units.val_injective
    mem_zmodThirteenBlock_of_unit hcard13 1
  have hoptF := isOptimalLinearLRC_tamoBargCode (m := 4) (k := 2) (r := 2) (by omega) (by omega)
    (by omega) isGoodPoly_X_pow_three_zmod_thirteen Units.val_injective
    mem_zmodThirteenBlock_of_unit hcard13 1
  have hdimI : Module.finrank (ZMod 13) CI = 1 * 2 := by
    rw [isOptimalLinearLRC_def, isLinearLRC_def] at hoptI; exact hoptI.1.2.2.2.1
  have hdimF : Module.finrank (ZMod 13) CF = 2 * (1 * 2) := by
    rw [isOptimalLinearLRC_def, isLinearLRC_def] at hoptF; exact hoptF.1.2.2.2.1
  let LI := LinearEncodedCode.ofFinrankEq CI hdimI
  let LF := LinearEncodedCode.ofFinrankEq CF hdimF
  let L := defaultLinearMergeConvertibleCode LI LF
  have hL : L.IsOptimalLRCC 2 2 := by
    rw [← L.toMergeConvertibleCode_isOptimalLRCC_iff,
      toMergeConvertibleCode_defaultLinearMergeConvertibleCode,
      MergeConvertibleCode.isOptimalLRCC_def, defaultMergeConvertibleCode_initialCode,
      defaultMergeConvertibleCode_finalCode, LinearEncodedCode.toEncodedCode_carrier,
      LinearEncodedCode.toEncodedCode_carrier, LinearEncodedCode.ofFinrankEq_code,
      LinearEncodedCode.ofFinrankEq_code, isOptimalLRC_coe_linearCode_iff,
      isOptimalLRC_coe_linearCode_iff]
    exact ⟨by omega, hoptI, hoptF⟩
  obtain ⟨-, hw, hr, -⟩ := hL.accessCost_bounds
  rw [hcard13] at hw hr; norm_num at hw hr
  refine ⟨L, hL, fun hmds ↦ ?_, hw, hr⟩
  rw [← L.toMergeConvertibleCode_isMDSConvertible_iff,
    toMergeConvertibleCode_defaultLinearMergeConvertibleCode,
    MergeConvertibleCode.isMDSConvertible_def, defaultMergeConvertibleCode_finalCode,
    LinearEncodedCode.toEncodedCode_carrier, LinearEncodedCode.ofFinrankEq_code] at hmds
  have hmdsF := hmds.2.2; rw [isNonlinearMDS_def] at hmdsF
  have hdist_tb : (CF : Set ((ZMod 13)ˣ → ZMod 13)).hammingMinDist = 8 := by
    have h := hammingMinDist_tamoBargCode (m := 4) (k := 2) (r := 2) (by omega) (by omega)
      (by omega) isGoodPoly_X_pow_three_zmod_thirteen Units.val_injective
      mem_zmodThirteenBlock_of_unit hcard13 (1 : (ZMod 13)ˣ → (ZMod 13)ˣ)
    rwa [hcard13] at h
  have hdist_mds := hmdsF.2.2.2; rw [hdist_tb, hcard13] at hdist_mds; omega

end ConcreteNonVacuity

end Papers.arxiv_2308_06802
