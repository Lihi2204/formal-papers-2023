module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Jinhong Yuan, "Segmented
   GRAND: Complexity Reduction through Sub-Pattern Combination", arXiv:2305.14892 (v2),
   https://arxiv.org/abs/2305.14892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14892.Prelims

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Error Pattern Bases, Two-Level Partitioning, and Sub-Weight Tuning

Formalizes Sections V and VI of *Segmented GRAND: Complexity Reduction through Sub-Pattern
Combination* (`arXiv:2305.14892v2`, `main_final_arxiv.tex`): local reliability permutations,
segmented pattern assembly, error pattern bases, Proposition 2 minimum sub-weights, Definition 4
two-level decomposition, worked examples (Examples 5–7, Fig. 6, and `eBCH(64, 45)` table), and
Section VI tuning.

## Main declarations
- `localReliabilityOrder`, `localReliabilityOrder_monotone`, `localReliabilityOrder_eq_iff`
- `segmentedLogisticWeight`, `assembleSegmentedPattern`, `assembleSegmentedPattern_injective`,
  `assembleSegmentedPattern_surjective`, `assembleSegmentedPatternEquiv`,
  `card_supportFinset_inter_assembleSegmentedPattern`, `hammingNorm_assembleSegmentedPattern`
- `isValidPatternBase`, `validPatternBases`, `card_validPatternBases_eq`,
  `card_validPatternBases_bounds`
- `minSubweight`, `minBaseWeight`, `prop2_weight_constraints`,
  `minSubweight_le_logisticWeight`, `exists_logisticWeight_eq_minSubweight`
- `IsValidSubweights`, `patternBaseOf`, `twoLevel_decomposition`, `twoLevel_def4_decomposition`
- `exLocalPermut`, `ex4_bases_and_subweights`, `exTwoSegTwoLev`, `exEbch64SegmentedWeights`
- `tuningOffset`, `tunedInitialSubweight`, `tuning_cancel_identity`, `exTuning_val`,
  `tuning_neg_rho_counterexample`

## Formalization notes
- Section VI (`main_final_arxiv.tex`) states `ρ ≤ 0`, whereas the immediately following example uses
  `ρ = 1 / 2 > 0`; `ρ < 0` yields negative ratios and `Nat.ceil = 0`
  (`tuning_neg_rho_counterexample`).
-/

public section

namespace Papers.arxiv_2305_14892

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [(left; rfl); (right; rfl)]
private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := by decide
private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := by decide

/-- Local reliability permutation `π̇^{(j)} : Fin |S| ≃ S` (`main.tex:725`, `\label{eq:elem-perm}`)
sorting segment coordinates by ascending `|r i|` with stable tie-breaking by `Fin n` index. -/
noncomputable def localReliabilityOrder {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n)) :
    Fin S.card ≃ S :=
  (Tuple.sort fun k ↦ |r (S.orderEmbOfFin rfl k)|).trans (S.orderIsoOfFin rfl).toEquiv

/-- Definitional expansion of `localReliabilityOrder`. -/
theorem localReliabilityOrder_def {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n)) :
    localReliabilityOrder r S =
      (Tuple.sort fun k ↦ |r (S.orderEmbOfFin rfl k)|).trans (S.orderIsoOfFin rfl).toEquiv := by
  rw [localReliabilityOrder]

/-- Evaluation of `localReliabilityOrder` at `k : Fin S.card`. -/
theorem localReliabilityOrder_apply {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n))
    (k : Fin S.card) :
    localReliabilityOrder r S k =
      S.orderIsoOfFin rfl (Tuple.sort (fun j ↦ |r (S.orderEmbOfFin rfl j)|) k) := by
  rw [localReliabilityOrder_def]
  rfl

/-- Ambient `Fin n` coordinate selected by `localReliabilityOrder r S k`. -/
theorem coe_localReliabilityOrder_apply {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n))
    (k : Fin S.card) :
    ((localReliabilityOrder r S k : S) : Fin n) =
      S.orderEmbOfFin rfl (Tuple.sort (fun j ↦ |r (S.orderEmbOfFin rfl j)|) k) := by
  rw [localReliabilityOrder_apply, Finset.coe_orderIsoOfFin_apply]

/-- Monotonicity of received magnitudes `|r ·|` along `localReliabilityOrder`. -/
theorem localReliabilityOrder_monotone {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n)) :
    Monotone fun k ↦ |r (localReliabilityOrder r S k)| := by
  intro i j hij
  simpa [coe_localReliabilityOrder_apply] using
    (Tuple.monotone_sort fun u ↦ |r (S.orderEmbOfFin rfl u)|) hij

/-- Uniqueness characterization of `localReliabilityOrder` via monotonicity of `|r (e ·)|` and
order-preserving tie-breaking on `Fin n` indices. -/
theorem localReliabilityOrder_eq_iff {n : ℕ} (r : Fin n → ℝ) (S : Finset (Fin n))
    (e : Fin S.card ≃ S) :
    localReliabilityOrder r S = e ↔
      Monotone (fun k ↦ |r (e k)|) ∧
        ∀ ⦃i j : Fin S.card⦄, |r (e i)| = |r (e j)| →
          (i ≤ j ↔ (e i : Fin n) ≤ (e j : Fin n)) := by
  have heq : localReliabilityOrder r S = e ↔
      e.trans (S.orderIsoOfFin rfl).toEquiv.symm =
        Tuple.sort (fun u ↦ |r (S.orderEmbOfFin rfl u)|) := by
    rw [localReliabilityOrder_def]
    constructor
    · intro h; subst h; ext k; simp
    · intro h
      refine Equiv.ext fun k ↦ ?_
      have hk := congrArg
        (fun (g : Equiv.Perm (Fin S.card)) ↦ S.orderIsoOfFin rfl (g k)) h.symm
      simpa using hk
  rw [heq, Tuple.eq_sort_iff]
  have hcomp : ((fun u ↦ |r (S.orderEmbOfFin rfl u)|) ∘
      (e.trans (S.orderIsoOfFin rfl).toEquiv.symm)) = fun k ↦ |r (e k)| := by
    ext k
    simp only [Function.comp_apply, Equiv.trans_apply, ← OrderIso.toEquiv_symm,
      OrderIso.coe_toEquiv, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  rw [hcomp]
  refine and_congr Iff.rfl ?_
  rw [Tuple.isStable_iff]
  constructor
  · intro hstab i j hij
    have hle := @hstab ((S.orderIsoOfFin rfl).symm (e i)) ((S.orderIsoOfFin rfl).symm (e j))
      (by simpa only [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply] using hij)
    simp only [Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm,
      OrderIso.coe_toEquiv, OrderIso.apply_symm_apply, Equiv.symm_apply_apply] at hle
    exact hle.symm.trans (S.orderIsoOfFin rfl).symm.le_iff_le
  · intro hstab u v huv
    let i := (e.trans (S.orderIsoOfFin rfl).toEquiv.symm)⁻¹ u
    let j := (e.trans (S.orderIsoOfFin rfl).toEquiv.symm)⁻¹ v
    have hei : e i = S.orderIsoOfFin rfl u := by
      simp only [i, Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm,
        OrderIso.coe_toEquiv, Equiv.apply_symm_apply]
    have hej : e j = S.orderIsoOfFin rfl v := by
      simp only [j, Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm,
        OrderIso.coe_toEquiv, Equiv.apply_symm_apply]
    have h1 := @hstab i j (by simpa only [← Finset.coe_orderIsoOfFin_apply, hei, hej] using huv)
    have huv' : u ≤ v ↔ (e i : Fin n) ≤ (e j : Fin n) := by
      rw [← (S.orderIsoOfFin rfl).le_iff_le, ← hei, ← hej]
      rfl
    exact huv'.trans h1.symm

/-- Total segmented logistic weight `∑ t, logisticWeight (zSeg t)` (`main.tex:692`,
`\label{eq:sub_weights}`). -/
def segmentedLogisticWeight {p : ℕ} {len : Fin p → ℕ}
    (zSeg : ∀ t : Fin p, Fin (len t) → ZMod 2) : ℕ :=
  ∑ t : Fin p, logisticWeight (zSeg t)

/-- Definitional expansion of `segmentedLogisticWeight`. -/
theorem segmentedLogisticWeight_def {p : ℕ} {len : Fin p → ℕ}
    (zSeg : ∀ t : Fin p, Fin (len t) → ZMod 2) :
    segmentedLogisticWeight zSeg = ∑ t : Fin p, logisticWeight (zSeg t) := by
  rw [segmentedLogisticWeight]

/-- The all-zero segmented pattern has segmented logistic weight `0`. -/
@[simp]
theorem segmentedLogisticWeight_zero {p : ℕ} {len : Fin p → ℕ} :
    segmentedLogisticWeight (0 : ∀ t : Fin p, Fin (len t) → ZMod 2) = 0 := by
  simp [segmentedLogisticWeight_def]

/-- Assemble local segment error patterns `zSeg` into an ambient vector in `𝔽₂^n` by inverting
each segment's `localReliabilityOrder` (`main.tex:728-733`). -/
noncomputable def assembleSegmentedPattern {n p : ℕ} (r : Fin n → ℝ)
    (S : Fin p → Finset (Fin n)) (zSeg : ∀ t : Fin p, Fin (S t).card → ZMod 2) :
    Fin n → ZMod 2 :=
  fun i ↦ ∑ t : Fin p,
    if hi : i ∈ S t then zSeg t ((localReliabilityOrder r (S t)).symm ⟨i, hi⟩) else 0

/-- Definitional expansion of `assembleSegmentedPattern`. -/
theorem assembleSegmentedPattern_def {n p : ℕ} (r : Fin n → ℝ)
    (S : Fin p → Finset (Fin n)) (zSeg : ∀ t : Fin p, Fin (S t).card → ZMod 2) :
    assembleSegmentedPattern r S zSeg = fun i ↦ ∑ t : Fin p,
      if hi : i ∈ S t then zSeg t ((localReliabilityOrder r (S t)).symm ⟨i, hi⟩) else 0 := by
  ext i
  rw [assembleSegmentedPattern]

/-- Coordinatewise evaluation of `assembleSegmentedPattern`. -/
@[simp]
theorem assembleSegmentedPattern_apply {n p : ℕ} (r : Fin n → ℝ)
    (S : Fin p → Finset (Fin n)) (zSeg : ∀ t : Fin p, Fin (S t).card → ZMod 2) (i : Fin n) :
    assembleSegmentedPattern r S zSeg i = ∑ t : Fin p,
      if hi : i ∈ S t then zSeg t ((localReliabilityOrder r (S t)).symm ⟨i, hi⟩) else 0 := by
  rw [assembleSegmentedPattern_def]

/-- On pairwise disjoint segments, `assembleSegmentedPattern` reads from the unique segment
containing `i`. -/
theorem assembleSegmentedPattern_apply_of_mem {n p : ℕ} (r : Fin n → ℝ)
    {S : Fin p → Finset (Fin n)} (hDisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (zSeg : ∀ t : Fin p, Fin (S t).card → ZMod 2) {t : Fin p} {i : Fin n} (hi : i ∈ S t) :
    assembleSegmentedPattern r S zSeg i =
      zSeg t ((localReliabilityOrder r (S t)).symm ⟨i, hi⟩) := by
  rw [assembleSegmentedPattern_apply, Finset.sum_eq_single t]
  · simp [hi]
  · intro t' _ hne
    have hnot : i ∉ S t' := Finset.disjoint_left.mp (hDisj hne.symm) hi
    simp [hnot]
  · intro hmem
    exact absurd (Finset.mem_univ t) hmem

/-- On pairwise disjoint segments, evaluating `assembleSegmentedPattern` at a local reliability
index recovers the corresponding segment bit. -/
theorem assembleSegmentedPattern_apply_local {n p : ℕ} (r : Fin n → ℝ)
    {S : Fin p → Finset (Fin n)} (hDisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (zSeg : ∀ t : Fin p, Fin (S t).card → ZMod 2) (t : Fin p) (k : Fin (S t).card) :
    assembleSegmentedPattern r S zSeg (localReliabilityOrder r (S t) k) = zSeg t k := by
  rw [assembleSegmentedPattern_apply_of_mem r hDisj zSeg (localReliabilityOrder r (S t) k).2]
  simp

/-- Any coordinate outside all segments is `0` under `assembleSegmentedPattern`. -/
theorem assembleSegmentedPattern_apply_of_not_mem {n p : ℕ} (r : Fin n → ℝ)
    (S : Fin p → Finset (Fin n)) (zSeg : ∀ t : Fin p, Fin (S t).card → ZMod 2) {i : Fin n}
    (hnot : ∀ t, i ∉ S t) :
    assembleSegmentedPattern r S zSeg i = 0 := by
  rw [assembleSegmentedPattern_apply]
  exact Finset.sum_eq_zero fun t _ ↦ by simp [hnot t]

/-- Assembling the all-zero segment patterns yields the zero error vector. -/
@[simp]
theorem assembleSegmentedPattern_zero {n p : ℕ} (r : Fin n → ℝ)
    (S : Fin p → Finset (Fin n)) :
    assembleSegmentedPattern r S 0 = 0 := by
  ext i
  simp [assembleSegmentedPattern_apply]

/-- `assembleSegmentedPattern` is injective on pairwise disjoint segments. -/
theorem assembleSegmentedPattern_injective {n p : ℕ} (r : Fin n → ℝ)
    {S : Fin p → Finset (Fin n)} (hDisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    Function.Injective (assembleSegmentedPattern r S) := by
  intro z₁ z₂ h
  funext t k
  have hk := congrFun h (localReliabilityOrder r (S t) k).1
  simpa only [assembleSegmentedPattern_apply_local r hDisj] using hk

/-- `assembleSegmentedPattern` is surjective when pairwise disjoint segments cover `Fin n`. -/
theorem assembleSegmentedPattern_surjective {n p : ℕ} (r : Fin n → ℝ)
    {S : Fin p → Finset (Fin n)} (hDisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hCov : Finset.univ.biUnion S = Finset.univ) :
    Function.Surjective (assembleSegmentedPattern r S) := by
  intro e
  refine ⟨fun t k ↦ e (localReliabilityOrder r (S t) k), ?_⟩
  ext i
  have hiCov : i ∈ Finset.univ.biUnion S := hCov ▸ Finset.mem_univ i
  rcases Finset.mem_biUnion.mp hiCov with ⟨t, _, hi⟩
  rw [assembleSegmentedPattern_apply_of_mem r hDisj _ hi]
  simp

/-- Equivalence between segment error patterns and ambient error patterns for a partition `S`. -/
noncomputable def assembleSegmentedPatternEquiv {n p : ℕ} (r : Fin n → ℝ)
    {S : Fin p → Finset (Fin n)} (hDisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hCov : Finset.univ.biUnion S = Finset.univ) :
    (∀ t : Fin p, Fin (S t).card → ZMod 2) ≃ (Fin n → ZMod 2) :=
  Equiv.ofBijective (assembleSegmentedPattern r S)
    ⟨assembleSegmentedPattern_injective r hDisj, assembleSegmentedPattern_surjective r hDisj hCov⟩

/-- Segment error count `(supportFinset e ∩ S t).card` equals `hammingNorm (zSeg t)`. -/
theorem card_supportFinset_inter_assembleSegmentedPattern {n p : ℕ} (r : Fin n → ℝ)
    {S : Fin p → Finset (Fin n)} (hDisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (zSeg : ∀ t : Fin p, Fin (S t).card → ZMod 2) (t : Fin p) :
    (supportFinset (assembleSegmentedPattern r S zSeg) ∩ S t).card = hammingNorm (zSeg t) := by
  rw [← card_supportFinset]
  let f : Fin (S t).card → Fin n := fun k ↦ (localReliabilityOrder r (S t) k : Fin n)
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (localReliabilityOrder r (S t)).injective
  have himg : (supportFinset (zSeg t)).image f =
      supportFinset (assembleSegmentedPattern r S zSeg) ∩ S t := by
    ext i
    simp only [Finset.mem_image, mem_supportFinset, Finset.mem_inter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by simpa only [f, assembleSegmentedPattern_apply_local r hDisj] using hk,
        (localReliabilityOrder r (S t) k).2⟩
    · rintro ⟨he, hi⟩
      refine ⟨(localReliabilityOrder r (S t)).symm ⟨i, hi⟩, ?_, by simp [f]⟩
      rwa [← assembleSegmentedPattern_apply_of_mem r hDisj zSeg hi]
  rw [← himg, Finset.card_image_of_injective _ hf]

/-- Segment parity `(supportFinset e ∩ S t).card mod 2` equals the segment Hamming parity. -/
theorem zmod_card_supportFinset_inter_assembleSegmentedPattern {n p : ℕ} (r : Fin n → ℝ)
    {S : Fin p → Finset (Fin n)} (hDisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (zSeg : ∀ t : Fin p, Fin (S t).card → ZMod 2) (t : Fin p) :
    ((supportFinset (assembleSegmentedPattern r S zSeg) ∩ S t).card : ZMod 2) =
      (hammingNorm (zSeg t) : ZMod 2) := by
  rw [card_supportFinset_inter_assembleSegmentedPattern r hDisj zSeg t]

/-- Total Hamming weight of an assembled pattern over a partition equals the sum of segment
Hamming weights. -/
theorem hammingNorm_assembleSegmentedPattern {n p : ℕ} (r : Fin n → ℝ)
    {S : Fin p → Finset (Fin n)} (hDisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hCov : Finset.univ.biUnion S = Finset.univ)
    (zSeg : ∀ t : Fin p, Fin (S t).card → ZMod 2) :
    hammingNorm (assembleSegmentedPattern r S zSeg) = ∑ t : Fin p, hammingNorm (zSeg t) := by
  let e := assembleSegmentedPattern r S zSeg
  have hunion : supportFinset e = Finset.univ.biUnion fun t : Fin p ↦ supportFinset e ∩ S t := by
    rw [← Finset.inter_biUnion, hCov, Finset.inter_univ]
  rw [← card_supportFinset, hunion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun t _ ↦
      card_supportFinset_inter_assembleSegmentedPattern r hDisj zSeg t
  · intro t₁ _ t₂ _ hne
    exact (hDisj hne).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Validity predicate for an error pattern base `f : Fin p → Bool` (`main.tex:754-760`). -/
def isValidPatternBase {p : ℕ} (s : Fin p → ZMod 2) (f : Fin p → Bool) : Prop :=
  ∀ j : Fin p, s j = 1 → f j = true

/-- Definitional equivalence for `isValidPatternBase`. -/
@[simp]
theorem isValidPatternBase_iff {p : ℕ} (s : Fin p → ZMod 2) (f : Fin p → Bool) :
    isValidPatternBase s f ↔ ∀ j : Fin p, s j = 1 → f j = true := by
  rw [isValidPatternBase]

/-- Finite set of all valid error pattern bases for syndrome `s` (`main.tex:748-762`). -/
def validPatternBases {p : ℕ} (s : Fin p → ZMod 2) : Finset (Fin p → Bool) :=
  Finset.univ.filter fun f ↦ ∀ j : Fin p, s j = 1 → f j = true

/-- Definitional expansion of `validPatternBases`. -/
theorem validPatternBases_def {p : ℕ} (s : Fin p → ZMod 2) :
    validPatternBases s = Finset.univ.filter fun f ↦ ∀ j : Fin p, s j = 1 → f j = true := by
  rw [validPatternBases]

/-- Membership characterization for `validPatternBases`. -/
@[simp]
theorem mem_validPatternBases {p : ℕ} {s : Fin p → ZMod 2} {f : Fin p → Bool} :
    f ∈ validPatternBases s ↔ isValidPatternBase s f := by
  simp [validPatternBases_def, isValidPatternBase_iff]

/-- Exact count `∏ j, 2 ^ (1 - (s j).val)` of valid error pattern bases (`main.tex:761`). -/
theorem card_validPatternBases_eq {p : ℕ} (s : Fin p → ZMod 2) :
    (validPatternBases s).card = ∏ j : Fin p, 2 ^ (1 - (s j).val) := by
  let allowed : ZMod 2 → Finset Bool := fun b ↦ if b = 1 then {true} else Finset.univ
  have hpi : validPatternBases s = Fintype.piFinset fun j ↦ allowed (s j) := by
    ext f
    simp only [mem_validPatternBases, isValidPatternBase_iff, Fintype.mem_piFinset, allowed]
    refine forall_congr' fun j ↦ ?_
    by_cases h : s j = 1 <;> simp [h]
  rw [hpi, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases zmod2_eq_zero_or_one (s j) with h0 | h1
  · simp [allowed, h0]
  · simp [allowed, h1, zmod2_val_one]

/-- Cardinality bounds `1 ≤ (validPatternBases s).card ≤ 2 ^ p` (`main.tex:761`). -/
theorem card_validPatternBases_bounds {p : ℕ} (s : Fin p → ZMod 2) :
    1 ≤ (validPatternBases s).card ∧ (validPatternBases s).card ≤ 2 ^ p := by
  rw [card_validPatternBases_eq]
  refine ⟨Finset.one_le_prod fun j _ ↦ Nat.one_le_pow _ _ (by omega), ?_⟩
  calc ∏ j : Fin p, 2 ^ (1 - (s j).val)
      ≤ ∏ _j : Fin p, 2 := Finset.prod_le_prod fun j _ ↦ by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.sub_le 1 (s j).val)
    _ = 2 ^ p := by simp

/-- Minimum nonzero segment logistic weight `w_L_min(s) = 3 - 2 * s` (`main.tex:773`,
`\label{eq:wL_min}`). -/
def minSubweight (s : ZMod 2) : ℕ :=
  3 - 2 * s.val

/-- Definitional expansion of `minSubweight`. -/
theorem minSubweight_def (s : ZMod 2) : minSubweight s = 3 - 2 * s.val := by
  rw [minSubweight]

/-- Minimum nonzero sub-weight for an even segment (`s = 0`) is `3`. -/
@[simp]
theorem minSubweight_zero : minSubweight 0 = 3 := by
  rw [minSubweight_def, zmod2_val_zero]

/-- Minimum nonzero sub-weight for an odd segment (`s = 1`) is `1`. -/
@[simp]
theorem minSubweight_one : minSubweight 1 = 1 := by
  rw [minSubweight_def, zmod2_val_one]

/-- `minSubweight s` is always at least `1`. -/
theorem one_le_minSubweight (s : ZMod 2) : 1 ≤ minSubweight s := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;> simp

/-- Minimum overall logistic weight `w_L_min(f) = ∑ j, f_j · (3 - 2 * s_j)` (`main.tex:769`,
`\label{eq:wL_min_overall}`). -/
def minBaseWeight {p : ℕ} (s : Fin p → ZMod 2) (f : Fin p → Bool) : ℕ :=
  ∑ j : Fin p, (if f j then 1 else 0) * minSubweight (s j)

/-- Definitional expansion of `minBaseWeight`. -/
theorem minBaseWeight_def {p : ℕ} (s : Fin p → ZMod 2) (f : Fin p → Bool) :
    minBaseWeight s f = ∑ j : Fin p, (if f j then 1 else 0) * minSubweight (s j) := by
  rw [minBaseWeight]

/-- Simplified conditional-sum form of `minBaseWeight`. -/
theorem minBaseWeight_eq_sum_ite {p : ℕ} (s : Fin p → ZMod 2) (f : Fin p → Bool) :
    minBaseWeight s f = ∑ j : Fin p, if f j then minSubweight (s j) else 0 := by
  rw [minBaseWeight_def]
  exact Finset.sum_congr rfl fun j _ ↦ by cases f j <;> simp

/-- Minimum sub-weight constraint bound (`\label{prp:min_weight}`, `\label{eq:wt_constraints}`,
`main.tex:766-782`): if active segments satisfy `minSubweight (s j) ≤ w j`, then `minBaseWeight s f`
bounds the total active sub-weight from below. -/
theorem prop2_weight_constraints {p : ℕ} {s : Fin p → ZMod 2} {f : Fin p → Bool}
    {w : Fin p → ℕ} (hw : ∀ j : Fin p, f j = true → minSubweight (s j) ≤ w j) :
    minBaseWeight s f ≤ ∑ j : Fin p, (if f j then 1 else 0) * w j := by
  rw [minBaseWeight_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : f j = true
  · simpa [hj] using hw j hj
  · simp [Bool.eq_false_iff.mpr hj]

/-- Lower bound `minSubweight s₀ ≤ logisticWeight z` for any nonzero segment error pattern `z`
of parity `s₀` (`main.tex:763-774`). -/
theorem minSubweight_le_logisticWeight {L : ℕ} {z : Fin L → ZMod 2} {s₀ : ZMod 2}
    (hz : z ≠ 0) (hs : (hammingNorm z : ZMod 2) = s₀) :
    minSubweight s₀ ≤ logisticWeight z := by
  rw [logisticWeight_eq_sum_support]
  have hne : (supportFinset z).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hz; ext i; by_contra hi
    have him := mem_supportFinset.mpr hi; rw [h0] at him; simp at him
  rcases zmod2_eq_zero_or_one s₀ with rfl | rfl
  · rw [minSubweight_zero]
    have heven : Even (supportFinset z).card := by
      have h0 : ((supportFinset z).card : ZMod 2) = 0 := by simpa [card_supportFinset] using hs
      rwa [← ZMod.val_eq_zero, ZMod.val_natCast, ← Nat.even_iff] at h0
    have hpos : 0 < (supportFinset z).card := Finset.card_pos.mpr hne
    rcases heven with ⟨m, hm⟩
    have hcard : 2 ≤ (supportFinset z).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    have hsub : ({a, b} : Finset (Fin L)) ⊆ supportFinset z := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset (f := fun x : Fin L ↦ (x : ℕ) + 1) hsub
    rw [Finset.sum_pair hab] at hsum
    have hne_val : (a : ℕ) ≠ (b : ℕ) := fun hval ↦ hab (Fin.ext hval)
    omega
  · rw [minSubweight_one]
    obtain ⟨a, ha⟩ := hne
    have hle := Finset.single_le_sum (f := fun i : Fin L ↦ (i : ℕ) + 1)
      (fun _ _ ↦ Nat.zero_le _) ha
    omega

/-- Sharpness of `minSubweight`: whenever `2 - s₀.val ≤ L`, a nonzero pattern of parity `s₀`
attains `logisticWeight z = minSubweight s₀`. -/
theorem exists_logisticWeight_eq_minSubweight {L : ℕ} (s₀ : ZMod 2) (hL : 2 - s₀.val ≤ L) :
    ∃ z : Fin L → ZMod 2,
      z ≠ 0 ∧ (hammingNorm z : ZMod 2) = s₀ ∧ logisticWeight z = minSubweight s₀ := by
  rcases zmod2_eq_zero_or_one s₀ with rfl | rfl
  · rw [zmod2_val_zero] at hL
    have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 L := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
      rcases hx with rfl | rfl <;> omega
    refine ⟨partToErrorVec L {1, 2}, fun h0 ↦ ?_, ?_, ?_⟩
    · have h00 := congrFun h0 ⟨0, by omega⟩; simp [partToErrorVec_apply] at h00
    · rw [hammingNorm_partToErrorVec hsub]; decide
    · rw [logisticWeight_partToErrorVec hsub, minSubweight_zero]; decide
  · rw [zmod2_val_one] at hL
    have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 L := fun x hx ↦ by
      simp only [Finset.mem_singleton, Finset.mem_Icc] at hx ⊢; omega
    refine ⟨partToErrorVec L {1}, fun h0 ↦ ?_, ?_, ?_⟩
    · have h00 := congrFun h0 ⟨0, by omega⟩; simp [partToErrorVec_apply] at h00
    · rw [hammingNorm_partToErrorVec hsub]; decide
    · rw [logisticWeight_partToErrorVec hsub, minSubweight_one]; decide

/-- Sub-weight admissibility predicate with respect to syndrome `s` and base `f`
(`main.tex:776-778`, `798-806`). -/
def IsValidSubweights {p : ℕ} (s : Fin p → ZMod 2) (f : Fin p → Bool) (w : Fin p → ℕ) : Prop :=
  isValidPatternBase s f ∧ ∀ j : Fin p, if f j then minSubweight (s j) ≤ w j else w j = 0

/-- Definitional equivalence for `IsValidSubweights`. -/
@[simp]
theorem isValidSubweights_iff {p : ℕ} (s : Fin p → ZMod 2) (f : Fin p → Bool) (w : Fin p → ℕ) :
    IsValidSubweights s f w ↔
      isValidPatternBase s f ∧ ∀ j : Fin p, if f j then minSubweight (s j) ≤ w j else w j = 0 := by
  rw [IsValidSubweights]

/-- Canonical pattern base `f t = decide (zSeg t ≠ 0)` induced by a segmented error pattern. -/
def patternBaseOf {p : ℕ} {len : Fin p → ℕ} (zSeg : ∀ t : Fin p, Fin (len t) → ZMod 2) :
    Fin p → Bool :=
  fun t ↦ decide (zSeg t ≠ 0)

/-- Definitional expansion of `patternBaseOf`. -/
theorem patternBaseOf_def {p : ℕ} {len : Fin p → ℕ}
    (zSeg : ∀ t : Fin p, Fin (len t) → ZMod 2) :
    patternBaseOf zSeg = fun t ↦ decide (zSeg t ≠ 0) := by
  ext t
  rw [patternBaseOf]

/-- Entrywise evaluation of `patternBaseOf`. -/
@[simp]
theorem patternBaseOf_apply {p : ℕ} {len : Fin p → ℕ}
    (zSeg : ∀ t : Fin p, Fin (len t) → ZMod 2) (t : Fin p) :
    patternBaseOf zSeg t = decide (zSeg t ≠ 0) := by
  rw [patternBaseOf_def]

/-- `patternBaseOf zSeg` belongs to `validPatternBases s` when segment parities match `s`. -/
theorem patternBaseOf_mem_validPatternBases {p : ℕ} {len : Fin p → ℕ} {s : Fin p → ZMod 2}
    (zSeg : ∀ t : Fin p, Fin (len t) → ZMod 2)
    (hs : ∀ t : Fin p, (hammingNorm (zSeg t) : ZMod 2) = s t) :
    patternBaseOf zSeg ∈ validPatternBases s := by
  rw [mem_validPatternBases, isValidPatternBase_iff]
  intro t hst
  rw [patternBaseOf_apply, decide_eq_true_eq]
  intro hz0
  have h0 : (hammingNorm (zSeg t) : ZMod 2) = 0 := by simp [hz0]
  rw [hs t, hst] at h0
  exact one_ne_zero h0

/-- Two-level decomposition (`main.tex:798-806`): every segmented pattern `zSeg` of segment
parities `s` yields a unique valid base `f ∈ validPatternBases s` for `w t = logisticWeight
(zSeg t)`. -/
theorem twoLevel_decomposition {p : ℕ} {len : Fin p → ℕ} (s : Fin p → ZMod 2)
    (zSeg : ∀ t : Fin p, Fin (len t) → ZMod 2)
    (hs : ∀ t : Fin p, (hammingNorm (zSeg t) : ZMod 2) = s t) :
    ∃! f : Fin p → Bool,
      f ∈ validPatternBases s ∧
        let w : Fin p → ℕ := fun t ↦ logisticWeight (zSeg t)
        (∀ t : Fin p, f t = false → w t = 0) ∧
        (∀ t : Fin p, f t = true → minSubweight (s t) ≤ w t) ∧
        ∑ t : Fin p, w t = segmentedLogisticWeight zSeg := by
  refine ⟨patternBaseOf zSeg, ?_, ?_⟩
  · refine ⟨patternBaseOf_mem_validPatternBases zSeg hs, ?_, ?_, ?_⟩
    · intro t ht
      rw [patternBaseOf_apply, decide_eq_false_iff_not, not_not] at ht; simp [ht]
    · intro t ht
      rw [patternBaseOf_apply, decide_eq_true_eq] at ht
      exact minSubweight_le_logisticWeight ht (hs t)
    · rw [segmentedLogisticWeight_def]
  · rintro f ⟨_, hf0, hf1, _⟩
    dsimp only at hf0 hf1
    ext t
    by_cases hzt : zSeg t = 0
    · have hw0 : logisticWeight (zSeg t) = 0 := by simp [hzt]
      have hfalse : f t = false := by
        cases hft : f t
        · rfl
        · have hle := hf1 t hft; rw [hw0] at hle
          have h1 := one_le_minSubweight (s t); omega
      rw [hfalse, patternBaseOf_apply]; simp [hzt]
    · have hle := minSubweight_le_logisticWeight hzt (hs t)
      have h1 := one_le_minSubweight (s t)
      have htrue : f t = true := by
        cases hft : f t
        · have hw0 := hf0 t hft; omega
        · rfl
      rw [htrue, patternBaseOf_apply]; simp [hzt]

/-- Definition 4 decomposition (`main.tex:800-806`): valid sub-weights split as `κ_t + c_t`
above `minSubweight (s t)` and bound `minBaseWeight s f` from below. -/
theorem twoLevel_def4_decomposition {p : ℕ} {s : Fin p → ZMod 2} {f : Fin p → Bool}
    {w : Fin p → ℕ} (hw : IsValidSubweights s f w) :
    (∑ t : Fin p, (if f t then 1 else 0) * w t = ∑ t : Fin p, w t) ∧
      minBaseWeight s f ≤ ∑ t : Fin p, w t ∧
      ∃ c : Fin p → ℕ, ∀ t : Fin p, f t = true → w t = minSubweight (s t) + c t := by
  have hsum : ∑ t : Fin p, (if f t then 1 else 0) * w t = ∑ t : Fin p, w t := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht := hw.2 t
    cases hft : f t <;> simp_all
  refine ⟨hsum, hsum ▸ prop2_weight_constraints fun t ht ↦ by simpa [ht] using hw.2 t, ?_⟩
  refine ⟨fun t ↦ w t - minSubweight (s t), fun t ht ↦ ?_⟩
  have hle : minSubweight (s t) ≤ w t := by simpa [ht] using hw.2 t
  dsimp only; omega

/-- First segment `{1, 3, 6}` (0-based for `{2, 4, 7}`) from Example `ex:local_permut`
(`main.tex:737`). -/
def exSeg1 : Finset (Fin 8) := {1, 3, 6}

/-- Definitional expansion of `exSeg1`. -/
theorem exSeg1_def : exSeg1 = {1, 3, 6} := by rw [exSeg1]

/-- Second segment `{0, 2, 4, 5, 7}` (0-based for `{1, 3, 5, 6, 8}`) from Example `ex:local_permut`
(`main.tex:737`). -/
def exSeg2 : Finset (Fin 8) := {0, 2, 4, 5, 7}

/-- Definitional expansion of `exSeg2`. -/
theorem exSeg2_def : exSeg2 = {0, 2, 4, 5, 7} := by rw [exSeg2]

/-- Two-segment partition `![exSeg1, exSeg2]` of `Fin 8`. -/
def exSegs : Fin 2 → Finset (Fin 8) := ![exSeg1, exSeg2]

/-- Definitional expansion of `exSegs`. -/
theorem exSegs_def : exSegs = ![exSeg1, exSeg2] := by rw [exSegs]

/-- First entry of `exSegs`. -/
@[simp]
theorem exSegs_zero : exSegs 0 = exSeg1 := by rw [exSegs_def]; rfl

/-- Second entry of `exSegs`. -/
@[simp]
theorem exSegs_one : exSegs 1 = exSeg2 := by rw [exSegs_def]; rfl

/-- `exSeg1` and `exSeg2` form a pairwise disjoint cover of `Fin 8` of sizes `3` and `5`. -/
theorem exSegs_partition :
    (Pairwise fun i j ↦ Disjoint (exSegs i) (exSegs j)) ∧
      Finset.univ.biUnion exSegs = Finset.univ ∧ exSeg1.card = 3 ∧ exSeg2.card = 5 := by
  rw [exSegs_def, exSeg1_def, exSeg2_def]
  refine ⟨fun i j hij ↦ ?_, by decide, by decide, by decide⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Received sequence `[0.5, -1.2, 0.8, 1.8, -1, -0.2, 0.7, -0.9]` (`main.tex:736`). -/
noncomputable def exLocalReceived : Fin 8 → ℝ :=
  ![0.5, -1.2, 0.8, 1.8, -1, -0.2, 0.7, -0.9]

/-- Definitional expansion of `exLocalReceived`. -/
theorem exLocalReceived_def :
    exLocalReceived = ![0.5, -1.2, 0.8, 1.8, -1, -0.2, 0.7, -0.9] := by
  rw [exLocalReceived]

private lemma list_ofFn_cast {α : Type*} {a b : ℕ} (h : a = b) (f : Fin b → α) :
    List.ofFn (fun k : Fin a ↦ f (Fin.cast h k)) = List.ofFn f := by
  subst h; rfl

private theorem localOrder_exSeg1_of_eq {r : Fin 8 → ℝ}
    (hr : r = ![0.5, -1.2, 0.8, 1.8, -1, -0.2, 0.7, -0.9]) :
    List.ofFn (fun k ↦ ((localReliabilityOrder r exSeg1 k : Fin 8) : ℕ)) = [6, 1, 3] := by
  subst hr
  have hcard : exSeg1.card = 3 := exSegs_partition.2.2.1
  let e₀ : Fin 3 ≃ exSeg1 :=
    { toFun := fun k ↦ ⟨![6, 1, 3] k, by fin_cases k <;> simp [exSeg1_def]⟩
      invFun := fun x ↦ ![0, 1, 0, 2, 0, 0, 0, 0] x.1
      left_inv := by intro k; fin_cases k <;> rfl
      right_inv := by rintro ⟨x, hx⟩; rw [exSeg1_def] at hx; fin_cases x <;> simp at hx ⊢ }
  let e : Fin exSeg1.card ≃ exSeg1 := (Fin.castOrderIso hcard).toEquiv.trans e₀
  have hord : localReliabilityOrder ![0.5, -1.2, 0.8, 1.8, -1, -0.2, 0.7, -0.9] exSeg1 = e := by
    rw [localReliabilityOrder_eq_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hval ↦ ?_⟩
    · obtain ⟨i', hi'⟩ := (Fin.castOrderIso hcard.symm).surjective i
      obtain ⟨j', hj'⟩ := (Fin.castOrderIso hcard.symm).surjective j
      subst hi'; subst hj'
      rw [(Fin.castOrderIso hcard.symm).le_iff_le] at hij
      dsimp [e, e₀]
      simp only [Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
      fin_cases i' <;> fin_cases j' <;> first | exact absurd hij (by decide) | norm_num
    · obtain ⟨i', hi'⟩ := (Fin.castOrderIso hcard.symm).surjective i
      obtain ⟨j', hj'⟩ := (Fin.castOrderIso hcard.symm).surjective j
      subst hi'; subst hj'
      rw [(Fin.castOrderIso hcard.symm).le_iff_le]
      dsimp [e, e₀] at hval ⊢
      simp only [Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_refl, id_eq] at hval ⊢
      fin_cases i' <;> fin_cases j' <;> first | decide | (exfalso; norm_num at hval)
  rw [hord]
  exact (list_ofFn_cast hcard (fun x ↦ ((e₀ x : Fin 8) : ℕ))).trans (by decide)

private theorem localOrder_exSeg2_of_eq {r : Fin 8 → ℝ}
    (hr : r = ![0.5, -1.2, 0.8, 1.8, -1, -0.2, 0.7, -0.9]) :
    List.ofFn (fun k ↦ ((localReliabilityOrder r exSeg2 k : Fin 8) : ℕ)) = [5, 0, 2, 7, 4] := by
  subst hr
  have hcard : exSeg2.card = 5 := exSegs_partition.2.2.2
  let e₀ : Fin 5 ≃ exSeg2 :=
    { toFun := fun k ↦ ⟨![5, 0, 2, 7, 4] k, by fin_cases k <;> simp [exSeg2_def]⟩
      invFun := fun x ↦ ![1, 0, 2, 0, 4, 0, 0, 3] x.1
      left_inv := by intro k; fin_cases k <;> rfl
      right_inv := by rintro ⟨x, hx⟩; rw [exSeg2_def] at hx; fin_cases x <;> simp at hx ⊢ }
  let e : Fin exSeg2.card ≃ exSeg2 := (Fin.castOrderIso hcard).toEquiv.trans e₀
  have hord : localReliabilityOrder ![0.5, -1.2, 0.8, 1.8, -1, -0.2, 0.7, -0.9] exSeg2 = e := by
    rw [localReliabilityOrder_eq_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hval ↦ ?_⟩
    · obtain ⟨i', hi'⟩ := (Fin.castOrderIso hcard.symm).surjective i
      obtain ⟨j', hj'⟩ := (Fin.castOrderIso hcard.symm).surjective j
      subst hi'; subst hj'
      rw [(Fin.castOrderIso hcard.symm).le_iff_le] at hij
      dsimp [e, e₀]
      simp only [Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
      fin_cases i' <;> fin_cases j' <;> first | exact absurd hij (by decide) | norm_num
    · obtain ⟨i', hi'⟩ := (Fin.castOrderIso hcard.symm).surjective i
      obtain ⟨j', hj'⟩ := (Fin.castOrderIso hcard.symm).surjective j
      subst hi'; subst hj'
      rw [(Fin.castOrderIso hcard.symm).le_iff_le]
      dsimp [e, e₀] at hval ⊢
      simp only [Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_refl, id_eq] at hval ⊢
      fin_cases i' <;> fin_cases j' <;> first | decide | (exfalso; norm_num at hval)
  rw [hord]
  exact (list_ofFn_cast hcard (fun x ↦ ((e₀ x : Fin 8) : ℕ))).trans (by decide)

/-- Example `ex:local_permut` (`main.tex:735-745`) parameterized over `r = ![...]`:
`localReliabilityOrder` on `exSeg1` and `exSeg2` gives `[6, 1, 3]` and `[5, 0, 2, 7, 4]`
(1-based `[7, 2, 4]` and `[6, 1, 3, 8, 5]`). -/
theorem exLocalPermut_of_eq {r : Fin 8 → ℝ}
    (hr : r = ![0.5, -1.2, 0.8, 1.8, -1, -0.2, 0.7, -0.9]) :
    List.ofFn (fun k ↦ ((localReliabilityOrder r exSeg1 k : Fin 8) : ℕ)) = [6, 1, 3] ∧
      List.ofFn (fun k ↦ ((localReliabilityOrder r exSeg2 k : Fin 8) : ℕ)) = [5, 0, 2, 7, 4] ∧
      List.ofFn (fun k ↦ ((localReliabilityOrder r exSeg1 k : Fin 8) : ℕ) + 1) = [7, 2, 4] ∧
      List.ofFn (fun k ↦ ((localReliabilityOrder r exSeg2 k : Fin 8) : ℕ) + 1) =
        [6, 1, 3, 8, 5] := by
  have h1 := localOrder_exSeg1_of_eq hr
  have h2 := localOrder_exSeg2_of_eq hr
  have hs : ∀ {k : ℕ} (f : Fin k → ℕ),
      List.ofFn (fun i ↦ f i + 1) = (List.ofFn f).map (· + 1) := by
    intro k f; simp [List.map_ofFn, Function.comp_def]
  exact ⟨h1, h2, by rw [hs, h1]; decide, by rw [hs, h2]; decide⟩

/-- Example `ex:local_permut` (`main.tex:735-745`) on `exLocalReceived`. -/
theorem exLocalPermut :
    List.ofFn (fun k ↦ ((localReliabilityOrder exLocalReceived exSeg1 k : Fin 8) : ℕ)) =
        [6, 1, 3] ∧
      List.ofFn (fun k ↦ ((localReliabilityOrder exLocalReceived exSeg2 k : Fin 8) : ℕ)) =
        [5, 0, 2, 7, 4] ∧
      List.ofFn (fun k ↦ ((localReliabilityOrder exLocalReceived exSeg1 k : Fin 8) : ℕ) + 1) =
        [7, 2, 4] ∧
      List.ofFn (fun k ↦ ((localReliabilityOrder exLocalReceived exSeg2 k : Fin 8) : ℕ) + 1) =
        [6, 1, 3, 8, 5] :=
  exLocalPermut_of_eq exLocalReceived_def

/-- Example `ex:4` (`main.tex:784-796`, `fig:scales`): for `s = ![0, 1, 1]`, the two valid bases
have minimum weights `2` and `5`, yielding exact sub-weight vectors for `w_L = 4` and `5`. -/
theorem ex4_bases_and_subweights :
    let s : Fin 3 → ZMod 2 := ![0, 1, 1]
    (validPatternBases s).card = 2 ∧
      validPatternBases s = {![false, true, true], ![true, true, true]} ∧
      minBaseWeight s ![false, true, true] = 2 ∧
      minBaseWeight s ![true, true, true] = 5 ∧
      (∀ w : Fin 3 → ℕ,
        ((∃ f ∈ validPatternBases s, IsValidSubweights s f w) ∧ ∑ j : Fin 3, w j = 4) ↔
          w = ![0, 1, 3] ∨ w = ![0, 2, 2] ∨ w = ![0, 3, 1]) ∧
      (∀ w : Fin 3 → ℕ,
        ((∃ f ∈ validPatternBases s, IsValidSubweights s f w) ∧ ∑ j : Fin 3, w j = 5) ↔
          w = ![0, 1, 4] ∨ w = ![0, 2, 3] ∨ w = ![0, 3, 2] ∨
            w = ![0, 4, 1] ∨ w = ![3, 1, 1]) := by
  intro s
  have hvb : validPatternBases s = {![false, true, true], ![true, true, true]} := by
    ext f; rw [mem_validPatternBases, isValidPatternBase_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hf; have h1 := hf 1 (by decide); have h2 := hf 2 (by decide)
      cases h0 : f 0
      · left; ext i; fin_cases i <;> simp [h0, h1, h2]
      · right; ext i; fin_cases i <;> simp [h0, h1, h2]
    · rintro (rfl | rfl) <;> intro j hj <;> fin_cases j <;> simp [s] at hj ⊢
  have h01 : ∀ b c : ℕ, 1 ≤ b → 1 ≤ c →
      IsValidSubweights s ![false, true, true] ![0, b, c] := fun b c hb hc ↦
    ⟨fun j hj ↦ by fin_cases j <;> simp [s] at hj ⊢,
      fun j ↦ by fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one, hb, hc]⟩
  have h11 : ∀ a b c : ℕ, 3 ≤ a → 1 ≤ b → 1 ≤ c →
      IsValidSubweights s ![true, true, true] ![a, b, c] := fun a b c ha hb hc ↦
    ⟨fun j hj ↦ by fin_cases j <;> simp [s] at hj ⊢,
      fun j ↦ by fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one, ha, hb, hc]⟩
  refine ⟨by rw [card_validPatternBases_eq]; decide, hvb,
    by rw [minBaseWeight_def]; simp [s, minSubweight_def, zmod2_val_one, Fin.sum_univ_three],
    by rw [minBaseWeight_def]; simp [s, minSubweight_def, zmod2_val_one, Fin.sum_univ_three],
    ?_, ?_⟩
  · intro w
    simp only [Fin.sum_univ_three, add_assoc]
    constructor
    · rintro ⟨⟨f, hf, hsw⟩, hsum⟩
      rw [hvb] at hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · have h0 := hsw.2 0; have h1 := hsw.2 1; have h2 := hsw.2 2
        simp [s, minSubweight_def, zmod2_val_one] at h0 h1 h2
        have hw1 : w 1 = 1 ∨ w 1 = 2 ∨ w 1 = 3 := by omega
        rcases hw1 with hw1 | hw1 | hw1
        · left; ext i; fin_cases i <;> simp <;> omega
        · right; left; ext i; fin_cases i <;> simp <;> omega
        · right; right; ext i; fin_cases i <;> simp <;> omega
      · have h0 := hsw.2 0; have h1 := hsw.2 1; have h2 := hsw.2 2
        simp [s, minSubweight_def, zmod2_val_one] at h0 h1 h2; omega
    · rintro (rfl | rfl | rfl) <;>
        exact ⟨⟨![false, true, true], by rw [hvb]; simp,
          h01 _ _ (by omega) (by omega)⟩, by simp⟩
  · intro w
    simp only [Fin.sum_univ_three, add_assoc]
    constructor
    · rintro ⟨⟨f, hf, hsw⟩, hsum⟩
      rw [hvb] at hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · have h0 := hsw.2 0; have h1 := hsw.2 1; have h2 := hsw.2 2
        simp [s, minSubweight_def, zmod2_val_one] at h0 h1 h2
        have hw1 : w 1 = 1 ∨ w 1 = 2 ∨ w 1 = 3 ∨ w 1 = 4 := by omega
        rcases hw1 with hw1 | hw1 | hw1 | hw1
        · left; ext i; fin_cases i <;> simp <;> omega
        · right; left; ext i; fin_cases i <;> simp <;> omega
        · right; right; left; ext i; fin_cases i <;> simp <;> omega
        · right; right; right; left; ext i; fin_cases i <;> simp <;> omega
      · have h0 := hsw.2 0; have h1 := hsw.2 1; have h2 := hsw.2 2
        simp [s, minSubweight_def, zmod2_val_one] at h0 h1 h2
        right; right; right; right; ext i; fin_cases i <;> simp <;> omega
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨![false, true, true], by rw [hvb]; simp,
          h01 1 4 (by omega) (by omega)⟩, by simp⟩
      · exact ⟨⟨![false, true, true], by rw [hvb]; simp,
          h01 2 3 (by omega) (by omega)⟩, by simp⟩
      · exact ⟨⟨![false, true, true], by rw [hvb]; simp,
          h01 3 2 (by omega) (by omega)⟩, by simp⟩
      · exact ⟨⟨![false, true, true], by rw [hvb]; simp,
          h01 4 1 (by omega) (by omega)⟩, by simp⟩
      · exact ⟨⟨![true, true, true], by rw [hvb]; simp,
          h11 3 1 1 (by omega) (by omega) (by omega)⟩, by simp⟩

/-- Two-level sub-patterns `[2]` and `[1, 3]` for `w_L = 6`, `[w_L^(1), w_L^(2)] = [2, 4]`
in `fig:two_level_part` (`main.tex:821-828`). -/
def exTwoLevZSeg : ∀ t : Fin 2, Fin (exSegs t).card → ZMod 2
  | ⟨0, _⟩ => partToErrorVec (exSegs 0).card {2}
  | ⟨1, _⟩ => partToErrorVec (exSegs 1).card {1, 3}

/-- Value of `exTwoLevZSeg` on segment `0`. -/
@[simp]
theorem exTwoLevZSeg_zero : exTwoLevZSeg 0 = partToErrorVec (exSegs 0).card {2} := by
  rw [exTwoLevZSeg.eq_def]

/-- Value of `exTwoLevZSeg` on segment `1`. -/
@[simp]
theorem exTwoLevZSeg_one : exTwoLevZSeg 1 = partToErrorVec (exSegs 1).card {1, 3} := by
  rw [exTwoLevZSeg.eq_def]

private lemma distinctPartitions_eq_filter (w : ℕ) :
    distinctPartitions w = (Finset.Icc 1 w).powerset.filter fun J ↦ ∑ j ∈ J, j = w := by
  ext I; simp [mem_distinctPartitions]

/-- Example `ex:two_seg_two_lev` (`main.tex:808-829`, `fig:two_level_part`) and `w_L = 8`,
`[0, 3, 5]` compositions (`main.tex:717-719`), parameterized over `r = ![...]`. -/
theorem exTwoSegTwoLev_of_eq {r : Fin 8 → ℝ}
    (hr : r = ![0.5, -1.2, 0.8, 1.8, -1, -0.2, 0.7, -0.9]) :
    let s : Fin 2 → ZMod 2 := ![1, 0]
    (validPatternBases s).card = 2 ∧
      validPatternBases s = {![true, false], ![true, true]} ∧
      minBaseWeight s ![true, false] = 1 ∧
      minBaseWeight s ![true, true] = 4 ∧
      logisticWeight (exTwoLevZSeg 0) = 2 ∧
      logisticWeight (exTwoLevZSeg 1) = 4 ∧
      (hammingNorm (exTwoLevZSeg 0) : ZMod 2) = 1 ∧
      (hammingNorm (exTwoLevZSeg 1) : ZMod 2) = 0 ∧
      segmentedLogisticWeight exTwoLevZSeg = 6 ∧
      assembleSegmentedPattern r exSegs exTwoLevZSeg = ![0, 1, 1, 0, 0, 1, 0, 0] ∧
      (distinctPartitions 0 ×ˢ (distinctPartitions 3 ×ˢ distinctPartitions 5)).card = 6 ∧
      ∀ q ∈ distinctPartitions 0 ×ˢ (distinctPartitions 3 ×ˢ distinctPartitions 5),
        (∑ x ∈ q.1, x) + (∑ x ∈ q.2.1, x) + (∑ x ∈ q.2.2, x) = 8 := by
  intro s
  have hvb : validPatternBases s = {![true, false], ![true, true]} := by
    ext f; rw [mem_validPatternBases, isValidPatternBase_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hf; have h0 := hf 0 (by decide)
      cases h1 : f 1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl) <;> intro j hj <;> fin_cases j <;> simp [s] at hj ⊢
  have hc0 : (exSegs 0).card = 3 := by simpa using exSegs_partition.2.2.1
  have hc1 : (exSegs 1).card = 5 := by simpa using exSegs_partition.2.2.2
  have hsub0 : ({2} : Finset ℕ) ⊆ Finset.Icc 1 (exSegs 0).card := by rw [hc0]; decide
  have hsub1 : ({1, 3} : Finset ℕ) ⊆ Finset.Icc 1 (exSegs 1).card := by rw [hc1]; decide
  have hw0 : logisticWeight (exTwoLevZSeg 0) = 2 := by
    rw [exTwoLevZSeg_zero, logisticWeight_partToErrorVec hsub0]; decide
  have hw1 : logisticWeight (exTwoLevZSeg 1) = 4 := by
    rw [exTwoLevZSeg_one, logisticWeight_partToErrorVec hsub1]; decide
  have hasm : assembleSegmentedPattern r exSegs exTwoLevZSeg = ![0, 1, 1, 0, 0, 1, 0, 0] := by
    have hDisj := exSegs_partition.1
    have hk1 : ∀ k : Fin (exSegs 0).card,
        ((localReliabilityOrder r (exSegs 0) k : Fin 8) : ℕ) =
          [6, 1, 3][k.1]'(k.isLt.trans_eq hc0) := by
      intro k
      have h1 : List.ofFn (fun j ↦ ((localReliabilityOrder r (exSegs 0) j : Fin 8) : ℕ)) =
          [6, 1, 3] := by
        rw [exSegs_zero]; exact localOrder_exSeg1_of_eq hr
      have hklt : k.1 < ([6, 1, 3] : List ℕ).length := k.isLt.trans_eq hc0
      have hget := congrArg (fun l : List ℕ ↦ l[k.1]?) h1
      simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte,
        List.getElem?_eq_getElem hklt, Option.some.injEq] at hget
      exact hget
    have hk2 : ∀ k : Fin (exSegs 1).card,
        ((localReliabilityOrder r (exSegs 1) k : Fin 8) : ℕ) =
          [5, 0, 2, 7, 4][k.1]'(k.isLt.trans_eq hc1) := by
      intro k
      have h2 : List.ofFn (fun j ↦ ((localReliabilityOrder r (exSegs 1) j : Fin 8) : ℕ)) =
          [5, 0, 2, 7, 4] := by
        rw [exSegs_one]; exact localOrder_exSeg2_of_eq hr
      have hklt : k.1 < ([5, 0, 2, 7, 4] : List ℕ).length := k.isLt.trans_eq hc1
      have hget := congrArg (fun l : List ℕ ↦ l[k.1]?) h2
      simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte,
        List.getElem?_eq_getElem hklt, Option.some.injEq] at hget
      exact hget
    have hbd0 : ∀ kf : Fin 3, [6, 1, 3][kf.1] < 8 := fun kf ↦ by fin_cases kf <;> decide
    have hbd1 : ∀ kf : Fin 5, [5, 0, 2, 7, 4][kf.1] < 8 := fun kf ↦ by fin_cases kf <;> decide
    have hseg0 : ∀ (k : ℕ) (hk : k < (exSegs 0).card),
        assembleSegmentedPattern r exSegs exTwoLevZSeg
            ⟨[6, 1, 3][k]'(hk.trans_eq hc0), hbd0 ⟨k, hk.trans_eq hc0⟩⟩ =
          exTwoLevZSeg 0 ⟨k, hk⟩ := fun k hk ↦ by
      have hloc := assembleSegmentedPattern_apply_local r hDisj exTwoLevZSeg 0 ⟨k, hk⟩
      have heq : (localReliabilityOrder r (exSegs 0) ⟨k, hk⟩ : Fin 8) =
          ⟨[6, 1, 3][k]'(hk.trans_eq hc0), hbd0 ⟨k, hk.trans_eq hc0⟩⟩ :=
        Fin.ext (hk1 ⟨k, hk⟩)
      rwa [heq] at hloc
    have hseg1 : ∀ (k : ℕ) (hk : k < (exSegs 1).card),
        assembleSegmentedPattern r exSegs exTwoLevZSeg
            ⟨[5, 0, 2, 7, 4][k]'(hk.trans_eq hc1), hbd1 ⟨k, hk.trans_eq hc1⟩⟩ =
          exTwoLevZSeg 1 ⟨k, hk⟩ := fun k hk ↦ by
      have hloc := assembleSegmentedPattern_apply_local r hDisj exTwoLevZSeg 1 ⟨k, hk⟩
      have heq : (localReliabilityOrder r (exSegs 1) ⟨k, hk⟩ : Fin 8) =
          ⟨[5, 0, 2, 7, 4][k]'(hk.trans_eq hc1), hbd1 ⟨k, hk.trans_eq hc1⟩⟩ :=
        Fin.ext (hk2 ⟨k, hk⟩)
      rwa [heq] at hloc
    ext j; fin_cases j
    · simpa [exTwoLevZSeg_one, partToErrorVec_apply] using hseg1 1 (by omega)
    · simpa [exTwoLevZSeg_zero, partToErrorVec_apply] using hseg0 1 (by omega)
    · simpa [exTwoLevZSeg_one, partToErrorVec_apply] using hseg1 2 (by omega)
    · simpa [exTwoLevZSeg_zero, partToErrorVec_apply] using hseg0 2 (by omega)
    · simpa [exTwoLevZSeg_one, partToErrorVec_apply] using hseg1 4 (by omega)
    · simpa [exTwoLevZSeg_one, partToErrorVec_apply] using hseg1 0 (by omega)
    · simpa [exTwoLevZSeg_zero, partToErrorVec_apply] using hseg0 0 (by omega)
    · simpa [exTwoLevZSeg_one, partToErrorVec_apply] using hseg1 3 (by omega)
  refine ⟨by rw [card_validPatternBases_eq]; decide, hvb,
    by rw [minBaseWeight_def]; simp [s, minSubweight_def, zmod2_val_one, Fin.sum_univ_two],
    by rw [minBaseWeight_def]; simp [s, minSubweight_def, zmod2_val_one, Fin.sum_univ_two],
    hw0, hw1,
    by rw [exTwoLevZSeg_zero, hammingNorm_partToErrorVec hsub0]; decide,
    by rw [exTwoLevZSeg_one, hammingNorm_partToErrorVec hsub1]; decide,
    by rw [segmentedLogisticWeight_def, Fin.sum_univ_two, hw0, hw1], hasm, ?_, ?_⟩
  · rw [distinctPartitions_eq_filter 0, distinctPartitions_eq_filter 3,
      distinctPartitions_eq_filter 5]; decide
  · intro q hq
    rw [distinctPartitions_eq_filter 0, distinctPartitions_eq_filter 3,
      distinctPartitions_eq_filter 5] at hq
    revert hq q; decide

/-- Example `ex:two_seg_two_lev` (`main.tex:808-829`, `fig:two_level_part`) and `w_L = 8`,
`[0, 3, 5]` compositions (`main.tex:717-719`) on `exLocalReceived`. -/
theorem exTwoSegTwoLev :
    let s : Fin 2 → ZMod 2 := ![1, 0]
    (validPatternBases s).card = 2 ∧
      validPatternBases s = {![true, false], ![true, true]} ∧
      minBaseWeight s ![true, false] = 1 ∧
      minBaseWeight s ![true, true] = 4 ∧
      logisticWeight (exTwoLevZSeg 0) = 2 ∧
      logisticWeight (exTwoLevZSeg 1) = 4 ∧
      (hammingNorm (exTwoLevZSeg 0) : ZMod 2) = 1 ∧
      (hammingNorm (exTwoLevZSeg 1) : ZMod 2) = 0 ∧
      segmentedLogisticWeight exTwoLevZSeg = 6 ∧
      assembleSegmentedPattern exLocalReceived exSegs exTwoLevZSeg = ![0, 1, 1, 0, 0, 1, 0, 0] ∧
      (distinctPartitions 0 ×ˢ (distinctPartitions 3 ×ˢ distinctPartitions 5)).card = 6 ∧
      ∀ q ∈ distinctPartitions 0 ×ˢ (distinctPartitions 3 ×ˢ distinctPartitions 5),
        (∑ x ∈ q.1, x) + (∑ x ∈ q.2.1, x) + (∑ x ∈ q.2.2, x) = 8 :=
  exTwoSegTwoLev_of_eq exLocalReceived_def

/-- Verification of the seven segmented logistic weight pairs
`[(1, 0), (2, 0), (3, 0), (4, 0), (1, 3), (5, 0), (2, 3)]` (`main.tex:868-886`) for
`s = ![1, 0]`. -/
theorem exEbch64SegmentedWeights :
    let s : Fin 2 → ZMod 2 := ![1, 0]
    let pairs : List (ℕ × ℕ) := [(1, 0), (2, 0), (3, 0), (4, 0), (1, 3), (5, 0), (2, 3)]
    (∀ q ∈ pairs, ∃ f ∈ validPatternBases s, IsValidSubweights s f ![q.1, q.2]) ∧
      pairs.map (fun q ↦ q.1 + q.2) = [1, 2, 3, 4, 4, 5, 5] := by
  intro s pairs
  have hf0 : ![true, false] ∈ validPatternBases s := by
    rw [mem_validPatternBases, isValidPatternBase_iff]
    intro j hj; fin_cases j <;> simp [s] at hj ⊢
  have hf1 : ![true, true] ∈ validPatternBases s := by
    rw [mem_validPatternBases, isValidPatternBase_iff]
    intro j hj; fin_cases j <;> simp [s] at hj ⊢
  refine ⟨fun q hq ↦ ?_, by decide⟩
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨![true, false], hf0, fun j hj ↦ by fin_cases j <;> simp [s] at hj ⊢,
      fun j ↦ by fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one]⟩
  · exact ⟨![true, false], hf0, fun j hj ↦ by fin_cases j <;> simp [s] at hj ⊢,
      fun j ↦ by fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one]⟩
  · exact ⟨![true, false], hf0, fun j hj ↦ by fin_cases j <;> simp [s] at hj ⊢,
      fun j ↦ by fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one]⟩
  · exact ⟨![true, false], hf0, fun j hj ↦ by fin_cases j <;> simp [s] at hj ⊢,
      fun j ↦ by fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one]⟩
  · exact ⟨![true, true], hf1, fun j hj ↦ by fin_cases j <;> simp [s] at hj ⊢,
      fun j ↦ by fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one]⟩
  · exact ⟨![true, false], hf0, fun j hj ↦ by fin_cases j <;> simp [s] at hj ⊢,
      fun j ↦ by fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one]⟩
  · exact ⟨![true, true], hf1, fun j hj ↦ by fin_cases j <;> simp [s] at hj ⊢,
      fun j ↦ by fin_cases j <;> simp [s, minSubweight_def, zmod2_val_one]⟩

/-- Sub-weight tuning offset `τ_j = ⌈(max a - a_j) / (ρ * μ)⌉₊` (`main.tex:909-911`). -/
noncomputable def tuningOffset (aMax aJ ρ μ : ℝ) : ℕ :=
  Nat.ceil ((aMax - aJ) / (ρ * μ))

/-- Definitional expansion of `tuningOffset`. -/
theorem tuningOffset_def (aMax aJ ρ μ : ℝ) :
    tuningOffset aMax aJ ρ μ = Nat.ceil ((aMax - aJ) / (ρ * μ)) := by
  rw [tuningOffset]

/-- Tuned initial sub-weight `κ_j = w_L_min(s₀) + τ_j` (`main.tex:909`). -/
noncomputable def tunedInitialSubweight (s₀ : ZMod 2) (aMax aJ ρ μ : ℝ) : ℕ :=
  minSubweight s₀ + tuningOffset aMax aJ ρ μ

/-- Definitional expansion of `tunedInitialSubweight`. -/
theorem tunedInitialSubweight_def (s₀ : ZMod 2) (aMax aJ ρ μ : ℝ) :
    tunedInitialSubweight s₀ aMax aJ ρ μ = minSubweight s₀ + tuningOffset aMax aJ ρ μ := by
  rw [tunedInitialSubweight]

/-- Offset cancellation identity (`main.tex:914`): subtracting `τ` from
`(minSubweight s₀ + τ) + c` recovers `minSubweight s₀ + c`. -/
theorem tuning_cancel_identity (s₀ : ZMod 2) (τ c : ℕ) :
    minSubweight s₀ + τ + c - τ = minSubweight s₀ + c := by
  omega

/-- Subtracting tuning offset `τ` from `w ≥ minSubweight s₀ + τ` produces a valid level-2
sub-weight `w - τ ≥ minSubweight s₀` (`main.tex:914-916`). -/
theorem tuning_offset_sub_add {s₀ : ZMod 2} {τ w : ℕ} (hw : minSubweight s₀ + τ ≤ w) :
    minSubweight s₀ ≤ w - τ ∧ w - τ + τ = w := by
  omega

/-- Section VI tuning example (`main.tex:915-917`): `L = 32, μ = 8, a₁ = 11, a₂ = 3, ρ = 1 / 2`,
`s = ![1, 0]` gives `τ₂ = 2` and `κ₂ = 5`. -/
theorem exTuning_val :
    tuningOffset 11 11 (1 / 2 : ℝ) 8 = 0 ∧
      tunedInitialSubweight 1 11 11 (1 / 2 : ℝ) 8 = 1 ∧
      tuningOffset 11 3 (1 / 2 : ℝ) 8 = 2 ∧
      tunedInitialSubweight 0 11 3 (1 / 2 : ℝ) 8 = 5 := by
  have ht1 : tuningOffset 11 11 (1 / 2 : ℝ) 8 = 0 := by
    rw [tuningOffset_def]; have h0 : (11 - 11 : ℝ) / ((1 / 2 : ℝ) * 8) = 0 := by norm_num
    rw [h0, Nat.ceil_zero]
  have ht2 : tuningOffset 11 3 (1 / 2 : ℝ) 8 = 2 := by
    rw [tuningOffset_def]; have h2 : (11 - 3 : ℝ) / ((1 / 2 : ℝ) * 8) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Nat.ceil_natCast]
  exact ⟨ht1, by rw [tunedInitialSubweight_def, ht1, minSubweight_one], ht2,
    by rw [tunedInitialSubweight_def, ht2, minSubweight_zero]⟩

/-- Counterexample to the `ρ ≤ 0` sign typo at `main.tex:911`: `ρ = -1 / 2 < 0` gives
`(11 - 3) / ((-1 / 2) * 8) < 0` and `Nat.ceil = 0`, whereas `ρ = 1 / 2 > 0` yields `τ₂ = 2` and
`κ₂ = 5` (`exTuning_val`). -/
theorem tuning_neg_rho_counterexample :
    (11 - 3 : ℝ) / ((-1 / 2 : ℝ) * 8) < 0 ∧
      tuningOffset 11 3 (-1 / 2 : ℝ) 8 = 0 ∧
      (∀ aMax aJ ρ μ : ℝ, aJ < aMax → ρ < 0 → 0 < μ →
        (aMax - aJ) / (ρ * μ) < 0 ∧ tuningOffset aMax aJ ρ μ = 0) ∧
      tuningOffset 11 3 (1 / 2 : ℝ) 8 = 2 ∧
      tunedInitialSubweight 0 11 3 (1 / 2 : ℝ) 8 = 5 := by
  have hneg : (11 - 3 : ℝ) / ((-1 / 2 : ℝ) * 8) < 0 := by norm_num
  have hgen : ∀ aMax aJ ρ μ : ℝ, aJ < aMax → ρ < 0 → 0 < μ →
      (aMax - aJ) / (ρ * μ) < 0 ∧ tuningOffset aMax aJ ρ μ = 0 := fun aMax aJ ρ μ ha hρ hμ ↦ by
    have hdiv := div_neg_of_pos_of_neg (sub_pos.mpr ha) (mul_neg_of_neg_of_pos hρ hμ)
    exact ⟨hdiv, by rw [tuningOffset_def]; exact Nat.ceil_eq_zero.mpr hdiv.le⟩
  exact ⟨hneg, (hgen 11 3 (-1 / 2) 8 (by norm_num) (by norm_num) (by norm_num)).2, hgen,
    exTuning_val.2.2.1, exTuning_val.2.2.2⟩

end Papers.arxiv_2305_14892

end
