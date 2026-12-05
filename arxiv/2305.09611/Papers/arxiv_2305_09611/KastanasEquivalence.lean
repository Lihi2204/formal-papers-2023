module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián C. Cano, Carlos A. Di Prisco,
   "Topological games in Ramsey spaces", arXiv:2305.09611 (v2),
   https://arxiv.org/abs/2305.09611v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09611.EllentuckSpace
public import Papers.arxiv_2305_09611.SelectiveSpaces

/-!
# Matet's Game Lemma, Kastanas Game Equivalence, and Kastanas's Theorem on `InfSubNat`

Proves the Matet-style diagonalization game lemma unconditionally on the Ellentuck space
`Descriptive.InfSubNat`, establishes the exact strategy-preserving correspondence between the
classical Kastanas game `J(A, N, s)` and the abstract Kastanas game on `[s, s ∪ (N / s)]`, and
deduces Kastanas's theorem (`kastanas_theorem`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_09611.game_lemma_infSubNat`
- `Papers.arxiv_2305_09611.strategy_II_infSubNat`
- `Papers.arxiv_2305_09611.abstract_kastanas_infSubNat`
- `Papers.arxiv_2305_09611.playerIHasWinningStrategyKastanas_iff_abs`
- `Papers.arxiv_2305_09611.playerIIHasWinningStrategyKastanas_iff_abs`
- `Papers.arxiv_2305_09611.isDeterminedKastanas_iff_abs`
- `Papers.arxiv_2305_09611.kastanas_theorem`
- `Papers.arxiv_2305_09611.kastanas_theorem_unrestricted`

## Source correspondence

- `Topological_games_in_Ramsey_spaces__final_version_.tex`
  (`arXiv:2305.09611v2`), Section 2 (Theorem 2.5, lines 334–346) and Section 5.2
  (lines 960–1199; Matet-style game lemma and Abstract Kastanas Theorem specialized to `[ℕ]^ω`).
-/

public section

namespace Papers.arxiv_2305_09611

open _root_.Descriptive PaperLib.SetTheory.Ramsey
  PaperLib.SetTheory.Ramsey.TopologicalRamseySpace Set

/-! ### 1. Combinatorial Helpers on `InfSubNat` -/

section InfSubNatHelpers

private lemma approx_card_eq_of_isNatInitialSegment {s : Finset ℕ} {X : InfSubNat}
    (h : IsNatInitialSegment s (X : Set ℕ)) : approx s.card X = s := by
  rw [approx_infSubNat]
  apply Finset.coe_injective
  rw [InfSubNat.coe_initialFinset, ← isNatInitialSegment_coe_iff_eq_image_enum_Iio.mp h]

private lemma isNatInitialSegment_iff_approx_card {s : Finset ℕ} {X : InfSubNat} :
    IsNatInitialSegment s (X : Set ℕ) ↔ approx s.card X = s := by
  refine ⟨approx_card_eq_of_isNatInitialSegment, fun h ↦ ?_⟩
  rw [approx_infSubNat] at h
  exact h ▸ InfSubNat.isNatInitialSegment_initialFinset X s.card

private lemma lengthAR_infSubNat (s : Finset ℕ) : lengthAR InfSubNat s = s.card := by
  let X := InfSubNat.appendFinset s (InfSubNat.univ.dropFinset s)
  have hinit : IsNatInitialSegment s (X : Set ℕ) :=
    InfSubNat.isNatInitialSegment_appendFinset (InfSubNat.univ.finsetLtInfSub_dropFinset s)
  exact (eq_lengthAR_of_approx_eq (approx_card_eq_of_isNatInitialSegment hinit)).symm

private lemma initialFinset_succ_eq_insert (X : InfSubNat) (n : ℕ) :
    X.initialFinset (n + 1) = insert (X.enum n) (X.initialFinset n) := by
  rw [InfSubNat.initialFinset_def, InfSubNat.initialFinset_def, Finset.range_add_one,
    Finset.map_insert]
  rfl

private lemma finsetLtInfSub_insert_of_subset_dropUpTo {t : Finset ℕ} {x : ℕ} {M N' : InfSubNat}
    (hlt : ∀ a ∈ t, a < x) (hN' : (N' : Set ℕ) ⊆ M.dropUpTo x) :
    FinsetLtInfSub (insert x t) N' := by
  rw [finsetLtInfSub_iff]
  intro a ha b hb
  have hxb : x < b := (InfSubNat.mem_dropUpTo_iff.mp (hN' hb)).2
  rcases Finset.mem_insert.mp ha with rfl | hat
  · exact hxb
  · exact (hlt a hat).trans hxb

private lemma isStrictInitSegAR_succ_infSubNat_iff {s t : Finset ℕ} :
    (IsStrictInitSegAR InfSubNat s t ∧ lengthAR InfSubNat t = lengthAR InfSubNat s + 1) ↔
      ∃ x : ℕ, (∀ a ∈ s, a < x) ∧ t = insert x s := by
  constructor
  · rintro ⟨hseg, hlen⟩
    obtain ⟨n, m, B, -, hnB, hmB⟩ := isStrictInitSegAR_iff_exists_lt.mp hseg
    have hn : n = s.card := (eq_lengthAR_of_approx_eq hnB).trans (lengthAR_infSubNat s)
    have hm : m = t.card := (eq_lengthAR_of_approx_eq hmB).trans (lengthAR_infSubNat t)
    rw [lengthAR_infSubNat, lengthAR_infSubNat] at hlen
    subst hn hm
    rw [approx_infSubNat] at hnB hmB
    refine ⟨B.enum s.card, fun a ha ↦ ?_, by rw [← hmB, hlen, initialFinset_succ_eq_insert, hnB]⟩
    rw [← hnB, InfSubNat.mem_initialFinset] at ha
    exact ha.2
  · rintro ⟨x, hlt, rfl⟩
    let Z := InfSubNat.univ.dropUpTo x
    let B := InfSubNat.appendFinset (insert x s) Z
    have htB : IsNatInitialSegment (insert x s) (B : Set ℕ) :=
      InfSubNat.isNatInitialSegment_appendFinset
        (finsetLtInfSub_insert_of_subset_dropUpTo hlt Set.Subset.rfl)
    have hsB : IsNatInitialSegment s (B : Set ℕ) := by
      rw [isNatInitialSegment_coe_iff_exists]
      refine ⟨x, InfSubNat.mem_appendFinset_iff.mpr (Or.inl (Finset.mem_insert_self x s)), ?_⟩
      ext y
      simp only [Finset.mem_coe, Set.mem_ofPred_eq, B, InfSubNat.mem_appendFinset_iff,
        Finset.mem_insert, Z, InfSubNat.mem_dropUpTo_iff]
      refine ⟨fun hys ↦ ⟨Or.inl (Or.inr hys), hlt y hys⟩, ?_⟩
      rintro ⟨(rfl | hys) | ⟨-, hxy⟩, hyx⟩
      · exact absurd hyx (lt_irrefl _)
      · exact hys
      · exact absurd (hxy.trans hyx) (lt_irrefl _)
    have hcard : (insert x s).card = s.card + 1 :=
      Finset.card_insert_of_notMem fun hxs ↦ lt_irrefl x (hlt x hxs)
    refine ⟨isStrictInitSegAR_iff_exists_lt.mpr
        ⟨s.card, (insert x s).card, B, by omega,
          approx_card_eq_of_isNatInitialSegment hsB,
          approx_card_eq_of_isNatInitialSegment htB⟩, ?_⟩
    rw [lengthAR_infSubNat, lengthAR_infSubNat, hcard]

private lemma appendFinset_dropFinset_eq_self {t : Finset ℕ} {X : InfSubNat}
    (h : IsNatInitialSegment t (X : Set ℕ)) :
    InfSubNat.appendFinset t (X.dropFinset t) = X := by
  refine SetLike.ext fun x ↦ ?_
  rw [InfSubNat.mem_appendFinset_iff, InfSubNat.mem_dropFinset_iff]
  refine ⟨fun hx ↦ hx.elim (fun hxt ↦ h.subset hxt) And.left, fun hxX ↦ ?_⟩
  by_cases hxt : x ∈ t
  · exact Or.inl hxt
  · exact Or.inr ⟨hxX, fun a ha ↦ h.lt_of_notMem ha hxX hxt⟩

private lemma dropFinset_appendFinset_eq_self {t : Finset ℕ} {M : InfSubNat}
    (h : FinsetLtInfSub t M) :
    (InfSubNat.appendFinset t M).dropFinset t = M := by
  refine SetLike.ext fun x ↦ ?_
  rw [InfSubNat.mem_dropFinset_iff, InfSubNat.mem_appendFinset_iff]
  refine ⟨fun ⟨hx, hgt⟩ ↦ hx.elim (fun hxt ↦ absurd (hgt x hxt) (lt_irrefl x)) id,
    fun hxM ↦ ⟨Or.inr hxM, fun a ha ↦ (finsetLtInfSub_iff.mp h) a ha x hxM⟩⟩

private lemma sup_sdiff_insert_eq {t : Finset ℕ} {x : ℕ} (h : ∀ a ∈ t, a < x) :
    ((insert x t) \ t).sup id = x := by
  have hxnt : x ∉ t := fun hxt ↦ lt_irrefl x (h x hxt)
  have hsdiff : (insert x t) \ t = {x} := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hy, hynt⟩ ↦ hy.elim id (fun hyt ↦ absurd hyt hynt),
      fun hy ↦ ⟨Or.inl hy, hy ▸ hxnt⟩⟩
  rw [hsdiff, Finset.sup_singleton, id_eq]

private lemma mem_matSet_infSubNat_iff {t : Finset ℕ} {X Y : InfSubNat} :
    X ∈ matSet t Y ↔ IsNatInitialSegment t (X : Set ℕ) ∧ (X : Set ℕ) ⊆ ↑Y := by
  rw [matSet_infSubNat_eq]
  rfl

private lemma appendFinset_mem_matSet_of_subset_dropFinset {t : Finset ℕ} {Y M : InfSubNat}
    (htY : IsNatInitialSegment t (Y : Set ℕ)) (hM : (M : Set ℕ) ⊆ Y.dropFinset t) :
    InfSubNat.appendFinset t M ∈ matSet t Y := by
  rw [mem_matSet_infSubNat_iff]
  refine ⟨InfSubNat.isNatInitialSegment_appendFinset
    ((Y.finsetLtInfSub_dropFinset t).mono_right hM), ?_⟩
  rw [InfSubNat.coe_appendFinset]
  exact Set.union_subset htY.subset (hM.trans (Y.dropFinset_subset t))

end InfSubNatHelpers

/-! ### 2. Matet-Style Game Lemma and Abstract Kastanas Theorem on `InfSubNat` -/

section GameLemmaInfSubNat

/-- Unconditional Matet-style diagonalization game lemma on the Ellentuck space `InfSubNat`. -/
theorem game_lemma_infSubNat (s : Finset ℕ) (B : InfSubNat)
    (hsB : approx (lengthAR InfSubNat s) B = s)
    (f : InfSubNat → Finset ℕ) (g : InfSubNat → InfSubNat)
    (hf_seg : ∀ A ∈ matSet s B, IsStrictInitSegAR InfSubNat s (f A))
    (hf_len : ∀ A ∈ matSet s B, lengthAR InfSubNat (f A) = lengthAR InfSubNat s + 1)
    (hg : ∀ A ∈ matSet s B, g A ∈ matSet (f A) A) :
    ∃ E ∈ matSet s B, ∀ q ∈ approxImage (lengthAR InfSubNat s + 1) s E,
      ∃ A ∈ matSet s B, f A = q ∧ (matSet q E).Nonempty ∧ matSet q E ⊆ matSet q (g A) := by
  classical
  have hsB_init : IsNatInitialSegment s (B : Set ℕ) :=
    isNatInitialSegment_iff_approx_card.mpr (lengthAR_infSubNat s ▸ hsB)
  let St := {Z : InfSubNat // (Z : Set ℕ) ⊆ B.dropFinset s}
  let AOf (st : St) : InfSubNat := InfSubNat.appendFinset s st.1
  have hAOf_mem (st : St) : AOf st ∈ matSet s B :=
    appendFinset_mem_matSet_of_subset_dropFinset hsB_init st.2
  have hex_x (st : St) :
      ∃ x : ℕ, (∀ a ∈ s, a < x) ∧ f (AOf st) = insert x s ∧ x ∈ st.1 := by
    have hA := hAOf_mem st
    obtain ⟨x, hlt, hf_eq⟩ := isStrictInitSegAR_succ_infSubNat_iff.mp ⟨hf_seg _ hA, hf_len _ hA⟩
    have hg_mem := mem_matSet_infSubNat_iff.mp (hg _ hA)
    have hx_in_A : x ∈ AOf st :=
      hg_mem.2 (hg_mem.1.subset (by rw [hf_eq]; exact Finset.mem_insert_self x s))
    have hx_in_st : x ∈ st.1 :=
      (InfSubNat.mem_appendFinset_iff.mp hx_in_A).elim
        (fun hxs ↦ absurd (hlt x hxs) (lt_irrefl x)) id
    exact ⟨x, hlt, hf_eq, hx_in_st⟩
  let xOf (st : St) : ℕ := Classical.choose (hex_x st)
  have hxOf_spec (st : St) := Classical.choose_spec (hex_x st)
  have hdrop_sub (st : St) :
      ((g (AOf st)).dropUpTo (xOf st) : Set ℕ) ⊆ st.1.dropUpTo (xOf st) := by
    intro y hy
    obtain ⟨hyg, hxy⟩ := InfSubNat.mem_dropUpTo_iff.mp hy
    have hyA : y ∈ AOf st := (mem_matSet_infSubNat_iff.mp (hg _ (hAOf_mem st))).2 hyg
    rcases InfSubNat.mem_appendFinset_iff.mp hyA with hys | hyst
    · exact absurd (((hxOf_spec st).1 y hys).trans hxy) (lt_irrefl y)
    · exact InfSubNat.mem_dropUpTo_iff.mpr ⟨hyst, hxy⟩
  let step (st : St) : St :=
    ⟨(g (AOf st)).dropUpTo (xOf st),
      (hdrop_sub st).trans ((st.1.dropUpTo_subset (xOf st)).trans st.2)⟩
  let stSeq : ℕ → St := Nat.rec ⟨B.dropFinset s, Set.Subset.rfl⟩ (fun _ prev ↦ step prev)
  let Z (k : ℕ) : InfSubNat := (stSeq k).1
  let A (k : ℕ) : InfSubNat := AOf (stSeq k)
  let x (k : ℕ) : ℕ := xOf (stSeq k)
  have hZ_step (k : ℕ) : Z (k + 1) = (g (A k)).dropUpTo (x k) := rfl
  have hZ_anti : ∀ {k j : ℕ}, k ≤ j → (Z j : Set ℕ) ⊆ Z k := by
    intro k j hkj
    induction j with
    | zero => exact (Nat.le_zero.mp hkj) ▸ Set.Subset.rfl
    | succ j ih =>
      rcases Nat.le_succ_iff.mp hkj with hlt | rfl
      · exact ((hdrop_sub (stSeq j)).trans (InfSubNat.dropUpTo_subset _ _)).trans (ih hlt)
      · exact Set.Subset.rfl
  have hx_strict : StrictMono x := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hmem : x (k + 1) ∈ (Z k).dropUpTo (x k) :=
      hdrop_sub (stSeq k) (hxOf_spec (stSeq (k + 1))).2.2
    exact (InfSubNat.mem_dropUpTo_iff.mp hmem).2
  let X := InfSubNat.ofStrictMono x hx_strict
  let E := InfSubNat.appendFinset s X
  have hE_mem : E ∈ matSet s B := by
    refine appendFinset_mem_matSet_of_subset_dropFinset hsB_init fun y hy ↦ ?_
    obtain ⟨k, rfl⟩ := InfSubNat.mem_ofStrictMono.mp hy
    exact (stSeq k).2 (hxOf_spec (stSeq k)).2.2
  refine ⟨E, hE_mem, fun q hq ↦ ?_⟩
  obtain ⟨C, hCE, rfl⟩ := mem_approxImage_iff.mp hq
  have hCE' := mem_matSet_infSubNat_iff.mp hCE
  have hq_seg : IsStrictInitSegAR InfSubNat s (approx (lengthAR InfSubNat s + 1) C) :=
    isStrictInitSegAR_iff_exists_lt.mpr
      ⟨lengthAR InfSubNat s, lengthAR InfSubNat s + 1, C, Nat.lt_succ_self _,
        (mem_matSet_iff_le_and_approx_lengthAR.mp hCE).2, rfl⟩
  obtain ⟨y, hy_gt, hq_eq⟩ :=
    isStrictInitSegAR_succ_infSubNat_iff.mp ⟨hq_seg, lengthAR_approx _ _⟩
  have hC_qE : C ∈ matSet (approx (lengthAR InfSubNat s + 1) C) E :=
    mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨InfSubNat.le_iff_subset.mpr hCE'.2,
      by rw [lengthAR_approx]⟩
  have hy_in_E : y ∈ E :=
    hCE'.2 ((mem_matSet_infSubNat_iff.mp hC_qE).1.subset
      (by rw [hq_eq]; exact Finset.mem_insert_self y s))
  have hy_in_X : y ∈ X :=
    (InfSubNat.mem_appendFinset_iff.mp hy_in_E).elim
      (fun hys ↦ absurd (hy_gt y hys) (lt_irrefl y)) id
  obtain ⟨k, rfl⟩ := InfSubNat.mem_ofStrictMono.mp hy_in_X
  have hf_eq : f (A k) = approx (lengthAR InfSubNat s + 1) C :=
    (hxOf_spec (stSeq k)).2.1.trans hq_eq.symm
  refine ⟨A k, hAOf_mem (stSeq k), hf_eq, ⟨C, hC_qE⟩, fun D hDE ↦ ?_⟩
  obtain ⟨hD_init, hD_sub⟩ := mem_matSet_infSubNat_iff.mp hDE
  refine mem_matSet_infSubNat_iff.mpr ⟨hD_init, fun m hmD ↦ ?_⟩
  by_cases hmq : m ∈ approx (lengthAR InfSubNat s + 1) C
  · exact (mem_matSet_infSubNat_iff.mp (hg (A k) (hAOf_mem (stSeq k)))).1.subset (hf_eq.symm ▸ hmq)
  · have hxk_q : x k ∈ approx (lengthAR InfSubNat s + 1) C := by
      rw [hq_eq]; exact Finset.mem_insert_self (x k) s
    have hxk_lt_m : x k < m := hD_init.lt_of_notMem hxk_q hmD hmq
    have hm_X : m ∈ X := (InfSubNat.mem_appendFinset_iff.mp (hD_sub hmD)).elim
      (fun hms ↦ absurd (by rw [hq_eq]; exact Finset.mem_insert_of_mem hms) hmq) id
    obtain ⟨j, rfl⟩ := InfSubNat.mem_ofStrictMono.mp hm_X
    have hxj_Z : x j ∈ Z (k + 1) :=
      hZ_anti (Nat.succ_le_of_lt (hx_strict.lt_iff_lt.mp hxk_lt_m)) (hxOf_spec (stSeq j)).2.2
    rw [hZ_step k] at hxj_Z
    exact (InfSubNat.mem_dropUpTo_iff.mp hxj_Z).1

/-- Unconditional characterization of Player II winning strategies in the abstract Kastanas game on
`InfSubNat`. -/
theorem strategy_II_infSubNat {X : Set InfSubNat} {s : Finset ℕ} {M : InfSubNat} :
    PlayerIIHasWinningStrategyAbs s M X ↔
      ∀ N ∈ matSet s M, ∃ H ∈ matSet s N, Disjoint (matSet s H) X :=
  strategy_II_of_game_lemma game_lemma_infSubNat

/-- Unconditional Abstract Kastanas Theorem on the Ellentuck space `InfSubNat`. -/
theorem abstract_kastanas_infSubNat (X : Set InfSubNat) :
    IsCompletelyRamsey X ↔
      ∀ (s : Finset ℕ) (A : InfSubNat), (matSet s A).Nonempty → IsDeterminedAbs s A X :=
  abstract_kastanas_of_game_lemma game_lemma_infSubNat X

end GameLemmaInfSubNat

/-! ### 3. Bijection Between Classical and Abstract Kastanas Games -/

section KastanasAbsCorrespondence

private def kastanasPrefixFinset (s : Finset ℕ) :
    List (InfSubNat × ℕ × InfSubNat) → Finset ℕ
  | [] => s
  | (_, n, _) :: h => insert n (kastanasPrefixFinset s h)

private def toAbsHist (s : Finset ℕ) :
    List (InfSubNat × ℕ × InfSubNat) → List (InfSubNat × Finset ℕ × InfSubNat)
  | [] => []
  | (M, n, N') :: h =>
      let t := kastanasPrefixFinset s h
      let a' := insert n t
      (InfSubNat.appendFinset t M, a', InfSubNat.appendFinset a' N') :: toAbsHist s h

private def toKastHist (s : Finset ℕ) :
    List (InfSubNat × Finset ℕ × InfSubNat) → List (InfSubNat × ℕ × InfSubNat)
  | [] => []
  | (A', a', B') :: H =>
      let t := absLastApprox s H
      (A'.dropFinset t, (a' \ t).sup id, B'.dropFinset a') :: toKastHist s H

private lemma absLastApprox_toAbsHist (s : Finset ℕ) (h : List (InfSubNat × ℕ × InfSubNat)) :
    absLastApprox s (toAbsHist s h) = kastanasPrefixFinset s h := by
  cases h <;> simp [toAbsHist, kastanasPrefixFinset]

private lemma absLastObj_toAbsHist (N : InfSubNat) (s : Finset ℕ)
    (h : List (InfSubNat × ℕ × InfSubNat)) :
    absLastObj (InfSubNat.appendFinset s (N.dropFinset s)) (toAbsHist s h) =
      InfSubNat.appendFinset (kastanasPrefixFinset s h) (kastanasBound N s h) := by
  cases h with
  | nil => simp [toAbsHist, kastanasPrefixFinset]
  | cons p h => rcases p with ⟨M, n, N'⟩; simp [toAbsHist, kastanasPrefixFinset]

private lemma finsetLtInfSub_kastanasBound {N : InfSubNat} {s : Finset ℕ}
    {h : List (InfSubNat × ℕ × InfSubNat)} (hh : IsLegalKastanasHistory N s h) :
    FinsetLtInfSub (kastanasPrefixFinset s h) (kastanasBound N s h) := by
  induction h with
  | nil =>
    rw [kastanasPrefixFinset, kastanasBound_nil]
    exact N.finsetLtInfSub_dropFinset s
  | cons p h ih =>
    rcases p with ⟨M, n, N'⟩
    obtain ⟨hh', hM, hnM, hN'⟩ := (isLegalKastanasHistory_cons N s M N' n h).mp hh
    have hltM : FinsetLtInfSub (kastanasPrefixFinset s h) M := (ih hh').mono_right hM
    rw [kastanasPrefixFinset, kastanasBound_cons]
    exact finsetLtInfSub_insert_of_subset_dropUpTo
      (fun a hat ↦ (finsetLtInfSub_iff.mp hltM) a hat n hnM) hN'

private lemma isNatInitialSegment_absLastObj {N : InfSubNat} {s : Finset ℕ}
    {H : List (InfSubNat × Finset ℕ × InfSubNat)}
    (hH : IsLegalAbsHistory s (InfSubNat.appendFinset s (N.dropFinset s)) H) :
    IsNatInitialSegment (absLastApprox s H)
      ((absLastObj (InfSubNat.appendFinset s (N.dropFinset s)) H : InfSubNat) : Set ℕ) := by
  cases H with
  | nil =>
    rw [absLastApprox_nil, absLastObj_nil]
    exact InfSubNat.isNatInitialSegment_appendFinset (N.finsetLtInfSub_dropFinset s)
  | cons p H =>
    rcases p with ⟨A', a', B'⟩
    rw [absLastApprox_cons, absLastObj_cons]
    exact (mem_matSet_infSubNat_iff.mp ((isLegalAbsHistory_cons s _ A' a' B' H).mp hH).2.2.2.2).1

private lemma kastanasBound_toKastHist {N : InfSubNat} {s : Finset ℕ}
    {H : List (InfSubNat × Finset ℕ × InfSubNat)} :
    kastanasBound N s (toKastHist s H) =
      (absLastObj (InfSubNat.appendFinset s (N.dropFinset s)) H).dropFinset
        (absLastApprox s H) := by
  cases H with
  | nil =>
    rw [toKastHist, kastanasBound_nil, absLastApprox_nil, absLastObj_nil]
    exact (dropFinset_appendFinset_eq_self (N.finsetLtInfSub_dropFinset s)).symm
  | cons p H =>
    rcases p with ⟨A', a', B'⟩
    simp [toKastHist]

private lemma kastanasPrefixFinset_toKastHist {N : InfSubNat} {s : Finset ℕ}
    {H : List (InfSubNat × Finset ℕ × InfSubNat)}
    (hH : IsLegalAbsHistory s (InfSubNat.appendFinset s (N.dropFinset s)) H) :
    kastanasPrefixFinset s (toKastHist s H) = absLastApprox s H := by
  induction H with
  | nil => simp [toKastHist, kastanasPrefixFinset]
  | cons p H ih =>
    rcases p with ⟨A', a', B'⟩
    obtain ⟨hH', -, hseg, hlen, -⟩ := (isLegalAbsHistory_cons s _ A' a' B' H).mp hH
    obtain ⟨x, hlt, ha'⟩ := isStrictInitSegAR_succ_infSubNat_iff.mp ⟨hseg, hlen⟩
    simp only [toKastHist, kastanasPrefixFinset, absLastApprox_cons, ih hH']
    rw [ha', sup_sdiff_insert_eq hlt]

private lemma toAbsHist_legal {N : InfSubNat} {s : Finset ℕ}
    {h : List (InfSubNat × ℕ × InfSubNat)} (hh : IsLegalKastanasHistory N s h) :
    IsLegalAbsHistory s (InfSubNat.appendFinset s (N.dropFinset s)) (toAbsHist s h) := by
  induction h with
  | nil => exact isLegalAbsHistory_nil s _
  | cons p h ih =>
    rcases p with ⟨M, n, N'⟩
    obtain ⟨hh', hM, hnM, hN'⟩ := (isLegalKastanasHistory_cons N s M N' n h).mp hh
    have hltB := finsetLtInfSub_kastanasBound hh'
    have hng : ∀ a ∈ kastanasPrefixFinset s h, a < n := fun a ha ↦
      (finsetLtInfSub_iff.mp (hltB.mono_right hM)) a ha n hnM
    have hseg_len := isStrictInitSegAR_succ_infSubNat_iff.mpr ⟨n, hng, rfl⟩
    have hltN' := finsetLtInfSub_insert_of_subset_dropUpTo hng hN'
    rw [toAbsHist, isLegalAbsHistory_cons, absLastApprox_toAbsHist, absLastObj_toAbsHist]
    refine ⟨ih hh', ?_, hseg_len.1, hseg_len.2, mem_matSet_infSubNat_iff.mpr
      ⟨InfSubNat.isNatInitialSegment_appendFinset hltN', fun x hx ↦ ?_⟩⟩
    · refine appendFinset_mem_matSet_of_subset_dropFinset
        (InfSubNat.isNatInitialSegment_appendFinset hltB) ?_
      rwa [dropFinset_appendFinset_eq_self hltB]
    · rw [SetLike.mem_coe, InfSubNat.mem_appendFinset_iff] at hx ⊢
      rcases hx with hxins | hxN'
      · exact (Finset.mem_insert.mp hxins).elim (fun h ↦ Or.inr (h ▸ hnM)) Or.inl
      · exact Or.inr (M.dropUpTo_subset n (hN' hxN'))

private lemma toKastHist_legal {N : InfSubNat} {s : Finset ℕ}
    {H : List (InfSubNat × Finset ℕ × InfSubNat)}
    (hH : IsLegalAbsHistory s (InfSubNat.appendFinset s (N.dropFinset s)) H) :
    IsLegalKastanasHistory N s (toKastHist s H) := by
  induction H with
  | nil => exact isLegalKastanasHistory_nil N s
  | cons p H ih =>
    rcases p with ⟨A', a', B'⟩
    obtain ⟨hH', hA', hseg, hlen, hB'⟩ := (isLegalAbsHistory_cons s _ A' a' B' H).mp hH
    obtain ⟨x, hlt, ha'⟩ := isStrictInitSegAR_succ_infSubNat_iff.mp ⟨hseg, hlen⟩
    have hsup : (a' \ absLastApprox s H).sup id = x := ha' ▸ sup_sdiff_insert_eq hlt
    rw [toKastHist, isLegalKastanasHistory_cons, kastanasBound_toKastHist, hsup]
    have hB'_mem := mem_matSet_infSubNat_iff.mp hB'
    refine ⟨ih hH', InfSubNat.dropFinset_mono_left (mem_matSet_infSubNat_iff.mp hA').2 _,
      InfSubNat.mem_dropFinset_iff.mpr
        ⟨hB'_mem.2 (hB'_mem.1.subset (ha' ▸ Finset.mem_insert_self x _)), hlt⟩, fun y hy ↦ ?_⟩
    obtain ⟨hyB', hygt⟩ := InfSubNat.mem_dropFinset_iff.mp hy
    exact InfSubNat.mem_dropUpTo_iff.mpr
      ⟨InfSubNat.mem_dropFinset_iff.mpr
        ⟨hB'_mem.2 hyB', fun a ha ↦ hygt a (ha' ▸ Finset.mem_insert_of_mem ha)⟩,
        hygt x (ha' ▸ Finset.mem_insert_self x _)⟩

private lemma kastanasOutcome_eq_absOutcome {N : InfSubNat} {s : Finset ℕ}
    {M : ℕ → InfSubNat} {n : ℕ → ℕ} {N' : ℕ → InfSubNat}
    {A' : ℕ → InfSubNat} {a' : ℕ → Finset ℕ} {B' : ℕ → InfSubNat}
    (hrunK : IsLegalKastanasRun N s M n N')
    (hrunA : IsLegalAbsRun s (InfSubNat.appendFinset s (N.dropFinset s)) A' a' B')
    (ha0 : a' 0 = s) (ha_succ : ∀ k : ℕ, a' (k + 1) = insert (n k) (a' k)) :
    kastanasOutcome s n (kastanasRun_strictMono_n hrunK) = absOutcome hrunA := by
  have hstrict := kastanasRun_strictMono_n hrunK
  have ha_mem : ∀ (k : ℕ) (x : ℕ), x ∈ a' k ↔ x ∈ s ∨ ∃ j < k, n j = x := by
    intro k
    induction k with
    | zero => intro x; simp [ha0]
    | succ k ih =>
      intro x
      rw [ha_succ k, Finset.mem_insert, ih x]
      refine ⟨?_, ?_⟩
      · rintro (rfl | hxs | ⟨j, hjk, rfl⟩)
        · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact Or.inl hxs
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hjk, rfl⟩
      · rintro (hxs | ⟨j, hjk, rfl⟩)
        · exact Or.inr (Or.inl hxs)
        · exact (Nat.lt_succ_iff_lt_or_eq.mp hjk).elim
            (fun hlt ↦ Or.inr (Or.inr ⟨j, hlt, rfl⟩)) (fun h ↦ Or.inl (h ▸ rfl))
  refine absOutcome_eq_of_forall_approx hrunA fun k ↦ ?_
  rw [lengthAR_infSubNat]
  refine approx_card_eq_of_isNatInitialSegment ?_
  rw [isNatInitialSegment_coe_iff_exists]
  refine ⟨n k, mem_kastanasOutcome_iff.mpr (Or.inr ⟨k, rfl⟩), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_kastanasOutcome_iff, ha_mem k x]
  refine ⟨?_, ?_⟩
  · rintro (hxs | ⟨j, hjk, rfl⟩)
    · exact ⟨Or.inl hxs, (finsetLtInfSub_iff.mp (kastanasRun_finsetLtInfSub hrunK)) x hxs (n k)
        (InfSubNat.mem_ofStrictMono.mpr ⟨k, rfl⟩)⟩
    · exact ⟨Or.inr ⟨j, rfl⟩, hstrict hjk⟩
  · rintro ⟨hxs | ⟨j, rfl⟩, hlt⟩
    · exact Or.inl hxs
    · exact Or.inr ⟨j, hstrict.lt_iff_lt.mp hlt, rfl⟩

private lemma kastanasRun_to_absRun {N : InfSubNat} {s : Finset ℕ}
    {M : ℕ → InfSubNat} {n : ℕ → ℕ} {N' : ℕ → InfSubNat}
    (hrun : IsLegalKastanasRun N s M n N') :
    let B₀ := InfSubNat.appendFinset s (N.dropFinset s)
    let a' : ℕ → Finset ℕ := Nat.rec s (fun k prev ↦ insert (n k) prev)
    let A' : ℕ → InfSubNat := fun k ↦ match k with
      | 0 => B₀
      | j + 1 => InfSubNat.appendFinset (a' j) (M j)
    let B' : ℕ → InfSubNat := fun k ↦ match k with
      | 0 => B₀
      | j + 1 => InfSubNat.appendFinset (a' (j + 1)) (N' j)
    IsLegalAbsRun s B₀ A' a' B' ∧
      (∀ k : ℕ, absPrefix A' a' B' k = toAbsHist s (kastanasPrefix M n N' k)) ∧
      (∀ k : ℕ, a' k = kastanasPrefixFinset s (kastanasPrefix M n N' k)) := by
  intro B₀ a' A' B'
  have ha_eq : ∀ k : ℕ, a' k = kastanasPrefixFinset s (kastanasPrefix M n N' k) := by
    intro k
    induction k with
    | zero => simp [a', kastanasPrefixFinset]
    | succ k ih => simp only [a', kastanasPrefix_succ, kastanasPrefixFinset, ih]
  have hpref : ∀ k : ℕ, absPrefix A' a' B' k = toAbsHist s (kastanasPrefix M n N' k) := by
    intro k
    induction k with
    | zero => simp [toAbsHist]
    | succ k ih => rw [absPrefix_succ, kastanasPrefix_succ, toAbsHist, ih, ← ha_eq k]
  refine ⟨isLegalAbsRun_of_absPrefix_legal rfl rfl fun k ↦ ?_, hpref, ha_eq⟩
  rw [hpref (k + 1)]
  exact toAbsHist_legal (kastanasPrefix_legal hrun (k + 1))

private lemma absRun_to_kastanasRun {N : InfSubNat} {s : Finset ℕ}
    {A' : ℕ → InfSubNat} {a' : ℕ → Finset ℕ} {B' : ℕ → InfSubNat}
    (hrun : IsLegalAbsRun s (InfSubNat.appendFinset s (N.dropFinset s)) A' a' B') :
    let M : ℕ → InfSubNat := fun k ↦ (A' (k + 1)).dropFinset (a' k)
    let n : ℕ → ℕ := fun k ↦ (a' (k + 1) \ a' k).sup id
    let N' : ℕ → InfSubNat := fun k ↦ (B' (k + 1)).dropFinset (a' (k + 1))
    IsLegalKastanasRun N s M n N' ∧
      (∀ k : ℕ, kastanasPrefix M n N' k = toKastHist s (absPrefix A' a' B' k)) ∧
      (∀ k : ℕ, a' (k + 1) = insert (n k) (a' k)) := by
  intro M n N'
  obtain ⟨ha0, -, hstep⟩ := isLegalAbsRun_iff.mp hrun
  have hpref : ∀ k : ℕ, kastanasPrefix M n N' k = toKastHist s (absPrefix A' a' B' k) := by
    intro k
    induction k with
    | zero => simp [toKastHist]
    | succ k ih =>
      rw [kastanasPrefix_succ, absPrefix_succ, toKastHist, absLastApprox_absPrefix ha0 k, ih]
  have ha_succ : ∀ k : ℕ, a' (k + 1) = insert (n k) (a' k) := by
    intro k
    obtain ⟨-, hseg, hlen, -⟩ := hstep k
    obtain ⟨x, hlt, hx⟩ := isStrictInitSegAR_succ_infSubNat_iff.mp ⟨hseg, hlen⟩
    have hn_eq : n k = x := by dsimp only [n]; rw [hx]; exact sup_sdiff_insert_eq hlt
    rw [hn_eq, hx]
  have hleg_cons (k : ℕ) :=
    (isLegalKastanasHistory_cons N s (M k) (N' k) (n k) (kastanasPrefix M n N' k)).mp
      (kastanasPrefix_succ M n N' k ▸ hpref (k + 1) ▸
        toKastHist_legal (absPrefix_legal hrun (k + 1)))
  refine ⟨isLegalKastanasRun_iff.mpr ⟨?_, fun k ↦ ⟨(hleg_cons k).2.2.1, (hleg_cons k).2.2.2, ?_⟩⟩,
    hpref, ha_succ⟩
  · simpa only [kastanasPrefix_zero, kastanasBound_nil] using (hleg_cons 0).2.1
  · simpa only [kastanasPrefix_succ, kastanasBound_cons] using (hleg_cons (k + 1)).2.1

/-- Player I has a winning strategy in the classical Kastanas game `J(A, N, s)` if and only if
Player I has a winning strategy in the abstract Kastanas game on `[s, s ∪ (N / s)]` for `A`. -/
theorem playerIHasWinningStrategyKastanas_iff_abs (A : Set InfSubNat) (N : InfSubNat)
    (s : Finset ℕ) :
    PlayerIHasWinningStrategyKastanas A N s ↔
      PlayerIHasWinningStrategyAbs s (InfSubNat.appendFinset s (N.dropFinset s)) A := by
  constructor
  · intro hI
    obtain ⟨σ, hσ_leg, hσ_win⟩ := playerIHasWinningStrategyKastanas_iff.mp hI
    let σ_abs (H : List (InfSubNat × Finset ℕ × InfSubNat)) : InfSubNat :=
      InfSubNat.appendFinset (absLastApprox s H) (σ (toKastHist s H))
    refine playerIHasWinningStrategyAbs_iff.mpr ⟨σ_abs,
      isLegalAbsStrategyI_iff.mpr fun H hH ↦ ?_, fun A' a' B' hrunA hfolA ↦ ?_⟩
    · have hM := (isLegalKastanasStrategyI_iff.mp hσ_leg) (toKastHist s H) (toKastHist_legal hH)
      rw [kastanasBound_toKastHist] at hM
      exact appendFinset_mem_matSet_of_subset_dropFinset (isNatInitialSegment_absLastObj hH) hM
    · let M (k : ℕ) := (A' (k + 1)).dropFinset (a' k)
      let n (k : ℕ) := (a' (k + 1) \ a' k).sup id
      let N' (k : ℕ) := (B' (k + 1)).dropFinset (a' (k + 1))
      obtain ⟨hrunK, hpref, ha_succ⟩ := absRun_to_kastanasRun hrunA
      have ha0 := (isLegalAbsRun_iff.mp hrunA).1
      have hfolK : RunFollowsKastanasI M n N' σ := by
        refine runFollowsKastanasI_iff.mpr fun k ↦ ?_
        have hk_leg := kastanasPrefix_legal hrunK k
        have hpf : kastanasPrefixFinset s (kastanasPrefix M n N' k) = a' k := by
          rw [hpref k, kastanasPrefixFinset_toKastHist (absPrefix_legal hrunA k),
            absLastApprox_absPrefix ha0 k]
        have hlt : FinsetLtInfSub (a' k) (σ (kastanasPrefix M n N' k)) :=
          (hpf ▸ finsetLtInfSub_kastanasBound hk_leg).mono_right
            ((isLegalKastanasStrategyI_iff.mp hσ_leg) _ hk_leg)
        change (A' (k + 1)).dropFinset (a' k) = _
        rw [(runFollowsAbsStrategyI_iff.mp hfolA) k, hpref k]
        simpa only [σ_abs, absLastApprox_absPrefix ha0 k, ← hpref k] using
          dropFinset_appendFinset_eq_self hlt
      exact (kastanasOutcome_eq_absOutcome hrunK hrunA ha0 ha_succ) ▸ hσ_win M n N' hrunK hfolK
  · intro hI
    obtain ⟨σ_abs, hσ_leg, hσ_win⟩ := playerIHasWinningStrategyAbs_iff.mp hI
    let σ (h : List (InfSubNat × ℕ × InfSubNat)) : InfSubNat :=
      (σ_abs (toAbsHist s h)).dropFinset (kastanasPrefixFinset s h)
    refine playerIHasWinningStrategyKastanas_iff.mpr ⟨σ,
      isLegalKastanasStrategyI_iff.mpr fun h hh ↦ ?_, fun M n N' hrunK hfolK ↦ ?_⟩
    · have hmem := (isLegalAbsStrategyI_iff.mp hσ_leg) (toAbsHist s h) (toAbsHist_legal hh)
      rw [absLastApprox_toAbsHist, absLastObj_toAbsHist] at hmem
      have hsub := InfSubNat.dropFinset_mono_left (mem_matSet_infSubNat_iff.mp hmem).2
        (kastanasPrefixFinset s h)
      rwa [dropFinset_appendFinset_eq_self (finsetLtInfSub_kastanasBound hh)] at hsub
    · let B₀ := InfSubNat.appendFinset s (N.dropFinset s)
      let a' : ℕ → Finset ℕ := Nat.rec s (fun k prev ↦ insert (n k) prev)
      let A' : ℕ → InfSubNat := fun k ↦ match k with
        | 0 => B₀
        | j + 1 => InfSubNat.appendFinset (a' j) (M j)
      let B' : ℕ → InfSubNat := fun k ↦ match k with
        | 0 => B₀
        | j + 1 => InfSubNat.appendFinset (a' (j + 1)) (N' j)
      obtain ⟨hrunA, hpref, ha_eq⟩ := kastanasRun_to_absRun hrunK
      have hfolA : RunFollowsAbsStrategyI A' a' B' σ_abs := by
        refine runFollowsAbsStrategyI_iff.mpr fun k ↦ ?_
        have hinit : IsNatInitialSegment (kastanasPrefixFinset s (kastanasPrefix M n N' k))
            (σ_abs (toAbsHist s (kastanasPrefix M n N' k)) : Set ℕ) := by
          have h1 := (mem_matSet_infSubNat_iff.mp
            ((isLegalAbsStrategyI_iff.mp hσ_leg) _ (absPrefix_legal hrunA k))).1
          rwa [hpref k, absLastApprox_toAbsHist] at h1
        have ha_eq' : a' k = kastanasPrefixFinset s (kastanasPrefix M n N' k) := ha_eq k
        have hpref' : absPrefix A' a' B' k = toAbsHist s (kastanasPrefix M n N' k) := hpref k
        change InfSubNat.appendFinset (a' k) (M k) = σ_abs (absPrefix A' a' B' k)
        rw [(runFollowsKastanasI_iff.mp hfolK) k, ha_eq', hpref']
        exact appendFinset_dropFinset_eq_self hinit
      exact (kastanasOutcome_eq_absOutcome hrunK hrunA rfl (fun _ ↦ rfl)).symm ▸
        hσ_win A' a' B' hrunA hfolA

/-- Player II has a winning strategy in the classical Kastanas game `J(A, N, s)` if and only if
Player II has a winning strategy in the abstract Kastanas game on `[s, s ∪ (N / s)]` for `A`. -/
theorem playerIIHasWinningStrategyKastanas_iff_abs (A : Set InfSubNat) (N : InfSubNat)
    (s : Finset ℕ) :
    PlayerIIHasWinningStrategyKastanas A N s ↔
      PlayerIIHasWinningStrategyAbs s (InfSubNat.appendFinset s (N.dropFinset s)) A := by
  let B₀ := InfSubNat.appendFinset s (N.dropFinset s)
  constructor
  · intro hII
    obtain ⟨τ, hτ_leg, hτ_win⟩ := playerIIHasWinningStrategyKastanas_iff.mp hII
    let τ_abs (H : List (InfSubNat × Finset ℕ × InfSubNat)) (A' : InfSubNat) :
        Finset ℕ × InfSubNat :=
      let t := absLastApprox s H
      let p := τ (toKastHist s H) (A'.dropFinset t)
      (insert p.1 t, InfSubNat.appendFinset (insert p.1 t) p.2)
    refine playerIIHasWinningStrategyAbs_iff.mpr ⟨τ_abs,
      isLegalAbsStrategyII_iff.mpr fun H A' hH hA' ↦ ?_, fun A' a' B' hrunA hfolA ↦ ?_⟩
    · have hM_sub : (A'.dropFinset (absLastApprox s H) : Set ℕ) ⊆
          kastanasBound N s (toKastHist s H) := by
        rw [kastanasBound_toKastHist]
        exact InfSubNat.dropFinset_mono_left (mem_matSet_infSubNat_iff.mp hA').2 _
      obtain ⟨hp1, hp2⟩ :=
        (isLegalKastanasStrategyII_iff.mp hτ_leg) _ _ (toKastHist_legal hH) hM_sub
      obtain ⟨hp1_A', hp1_gt⟩ := InfSubNat.mem_dropFinset_iff.mp hp1
      have hseg_len := isStrictInitSegAR_succ_infSubNat_iff.mpr ⟨_, hp1_gt, rfl⟩
      have hlt2 := finsetLtInfSub_insert_of_subset_dropUpTo hp1_gt hp2
      refine ⟨hseg_len.1, hseg_len.2, mem_matSet_infSubNat_iff.mpr
        ⟨InfSubNat.isNatInitialSegment_appendFinset hlt2, fun x hx ↦ ?_⟩⟩
      rcases InfSubNat.mem_appendFinset_iff.mp hx with hxins | hxp2
      · exact (Finset.mem_insert.mp hxins).elim (fun h ↦ h ▸ hp1_A')
          (fun hxt ↦ (mem_matSet_infSubNat_iff.mp hA').1.subset hxt)
      · exact A'.dropFinset_subset _ ((A'.dropFinset _).dropUpTo_subset _ (hp2 hxp2))
    · obtain ⟨hrunK, hpref, ha_succ⟩ := absRun_to_kastanasRun hrunA
      have ha0 := (isLegalAbsRun_iff.mp hrunA).1
      have hfolK : RunFollowsKastanasII (fun k ↦ (A' (k + 1)).dropFinset (a' k))
          (fun k ↦ (a' (k + 1) \ a' k).sup id)
          (fun k ↦ (B' (k + 1)).dropFinset (a' (k + 1))) τ := by
        refine runFollowsKastanasII_iff.mpr fun k ↦ ?_
        have hstepA := (runFollowsAbsStrategyII_iff.mp hfolA) k
        have hha : a' (k + 1) =
            insert (τ (toKastHist s (absPrefix A' a' B' k)) ((A' (k + 1)).dropFinset (a' k))).1
              (a' k) := by
          simpa only [τ_abs, absLastApprox_absPrefix ha0 k] using congrArg Prod.fst hstepA
        have hhB : B' (k + 1) = InfSubNat.appendFinset (a' (k + 1))
            (τ (toKastHist s (absPrefix A' a' B' k)) ((A' (k + 1)).dropFinset (a' k))).2 := by
          simpa only [τ_abs, absLastApprox_absPrefix ha0 k, ← hha] using congrArg Prod.snd hstepA
        have hk1 := (isLegalKastanasHistory_cons N s _ _ _ _).mp
          (kastanasPrefix_succ _ _ _ k ▸ kastanasPrefix_legal hrunK (k + 1))
        obtain ⟨hp1, hp2⟩ :=
          (isLegalKastanasStrategyII_iff.mp hτ_leg) _ _ (kastanasPrefix_legal hrunK k) hk1.2.1
        rw [hpref k] at hp1 hp2 ⊢
        have hp1_gt := (InfSubNat.mem_dropFinset_iff.mp hp1).2
        refine Prod.ext (by rw [hha, sup_sdiff_insert_eq hp1_gt]) ?_
        rw [hhB, dropFinset_appendFinset_eq_self
          (hha ▸ finsetLtInfSub_insert_of_subset_dropUpTo hp1_gt hp2)]
      exact (kastanasOutcome_eq_absOutcome hrunK hrunA ha0 ha_succ) ▸ hτ_win _ _ _ hrunK hfolK
  · intro hII
    obtain ⟨τ_abs, hτ_leg, hτ_win⟩ := playerIIHasWinningStrategyAbs_iff.mp hII
    let τ (h : List (InfSubNat × ℕ × InfSubNat)) (M : InfSubNat) : ℕ × InfSubNat :=
      let t := kastanasPrefixFinset s h
      let q := τ_abs (toAbsHist s h) (InfSubNat.appendFinset t M)
      ((q.1 \ t).sup id, q.2.dropFinset q.1)
    refine playerIIHasWinningStrategyKastanas_iff.mpr ⟨τ,
      isLegalKastanasStrategyII_iff.mpr fun h M hh hM ↦ ?_, fun M n N' hrunK hfolK ↦ ?_⟩
    · have hltB := finsetLtInfSub_kastanasBound hh
      have hA_mem : InfSubNat.appendFinset (kastanasPrefixFinset s h) M ∈
          matSet (absLastApprox s (toAbsHist s h)) (absLastObj B₀ (toAbsHist s h)) := by
        rw [absLastApprox_toAbsHist, absLastObj_toAbsHist]
        refine appendFinset_mem_matSet_of_subset_dropFinset
          (InfSubNat.isNatInitialSegment_appendFinset hltB) ?_
        rwa [dropFinset_appendFinset_eq_self hltB]
      obtain ⟨hseg, hlen, hB'⟩ :=
        (isLegalAbsStrategyII_iff.mp hτ_leg) _ _ (toAbsHist_legal hh) hA_mem
      rw [absLastApprox_toAbsHist] at hseg hlen
      obtain ⟨x, hlt, hx⟩ := isStrictInitSegAR_succ_infSubNat_iff.mp ⟨hseg, hlen⟩
      have hsup : ((τ_abs (toAbsHist s h) _).1 \ kastanasPrefixFinset s h).sup id = x :=
        hx ▸ sup_sdiff_insert_eq hlt
      have hB'_mem := mem_matSet_infSubNat_iff.mp hB'
      have hx_M : x ∈ M :=
        (InfSubNat.mem_appendFinset_iff.mp
          (hB'_mem.2 (hB'_mem.1.subset (hx ▸ Finset.mem_insert_self x _)))).elim
          (fun hxt ↦ absurd (hlt x hxt) (lt_irrefl x)) id
      refine ⟨by simpa only [τ, hsup] using hx_M, fun y hy ↦ ?_⟩
      simp only [τ, hsup] at hy ⊢
      obtain ⟨hyB', hygt⟩ := InfSubNat.mem_dropFinset_iff.mp hy
      have hyx : x < y := hygt x (hx ▸ Finset.mem_insert_self x _)
      have hyM : y ∈ M := (InfSubNat.mem_appendFinset_iff.mp (hB'_mem.2 hyB')).elim
        (fun hyt ↦ absurd ((hlt y hyt).trans hyx) (lt_irrefl y)) id
      exact InfSubNat.mem_dropUpTo_iff.mpr ⟨hyM, hyx⟩
    · let a' : ℕ → Finset ℕ := Nat.rec s (fun k prev ↦ insert (n k) prev)
      let A' : ℕ → InfSubNat := fun k ↦ match k with
        | 0 => B₀
        | j + 1 => InfSubNat.appendFinset (a' j) (M j)
      let B' : ℕ → InfSubNat := fun k ↦ match k with
        | 0 => B₀
        | j + 1 => InfSubNat.appendFinset (a' (j + 1)) (N' j)
      obtain ⟨hrunA, hpref, ha_eq⟩ := kastanasRun_to_absRun hrunK
      have hfolA : RunFollowsAbsStrategyII A' a' B' τ_abs := by
        refine runFollowsAbsStrategyII_iff.mpr fun k ↦ ?_
        have hstepK := (runFollowsKastanasII_iff.mp hfolK) k
        have ha0 : a' 0 = s := rfl
        have hB0 : B' 0 = B₀ := rfl
        have hA_mem : A' (k + 1) ∈ matSet (a' k) (B' k) := ((isLegalAbsRun_iff.mp hrunA).2.2 k).1
        rw [← absLastApprox_absPrefix ha0 k, ← absLastObj_absPrefix hB0 k] at hA_mem
        obtain ⟨hseg, hlen, hB'⟩ :=
          (isLegalAbsStrategyII_iff.mp hτ_leg) _ _ (absPrefix_legal hrunA k) hA_mem
        rw [absLastApprox_absPrefix ha0 k] at hseg hlen
        obtain ⟨x, hlt, hx⟩ := isStrictInitSegAR_succ_infSubNat_iff.mp ⟨hseg, hlen⟩
        have hn_eq : n k = x := by
          have h1 := congrArg Prod.fst hstepK
          dsimp only [τ] at h1
          rw [← ha_eq k, ← hpref k] at h1
          exact h1.trans (hx ▸ sup_sdiff_insert_eq hlt)
        have hN'_eq : N' k = (τ_abs (absPrefix A' a' B' k) (A' (k + 1))).2.dropFinset
            (τ_abs (absPrefix A' a' B' k) (A' (k + 1))).1 := by
          have h2 := congrArg Prod.snd hstepK
          dsimp only [τ] at h2
          rwa [← ha_eq k, ← hpref k] at h2
        have ha1_eq : a' (k + 1) = (τ_abs (absPrefix A' a' B' k) (A' (k + 1))).1 := by
          change insert (n k) (a' k) = _
          rw [hn_eq, ← hx]
        refine Prod.ext ha1_eq ?_
        change InfSubNat.appendFinset (a' (k + 1)) (N' k) = _
        rw [ha1_eq, hN'_eq]
        exact appendFinset_dropFinset_eq_self (mem_matSet_infSubNat_iff.mp hB').1
      exact (kastanasOutcome_eq_absOutcome hrunK hrunA rfl (fun _ ↦ rfl)).symm ▸
        hτ_win A' a' B' hrunA hfolA

/-- Determinacy of the classical Kastanas game `J(A, N, s)` is equivalent to determinacy of the
abstract Kastanas game on `[s, s ∪ (N / s)]` for `A`. -/
theorem isDeterminedKastanas_iff_abs (A : Set InfSubNat) (N : InfSubNat) (s : Finset ℕ) :
    IsDeterminedKastanas A N s ↔
      IsDeterminedAbs s (InfSubNat.appendFinset s (N.dropFinset s)) A := by
  rw [isDeterminedKastanas_iff, isDeterminedAbs_iff,
    playerIHasWinningStrategyKastanas_iff_abs, playerIIHasWinningStrategyKastanas_iff_abs]

end KastanasAbsCorrespondence

/-! ### 4. Kastanas's Theorem -/

section KastanasTheorem

private lemma isDeterminedAbs_congr_matSet {A : Set InfSubNat} {s : Finset ℕ}
    {B₁ B₂ : InfSubNat} (hmat : matSet s B₁ = matSet s B₂) :
    IsDeterminedAbs s B₁ A ↔ IsDeterminedAbs s B₂ A := by
  simp only [isDeterminedAbs_iff, strategy_I, strategy_II_infSubNat, hmat]

/-- Kastanas's theorem: a subset `A ⊆ InfSubNat` is Ramsey if and only if for every
`N : InfSubNat` and finite subset `s ⊆ N`, the Kastanas game `J(A, N, s)` is determined. -/
theorem kastanas_theorem (A : Set InfSubNat) :
    IsPaperRamsey A ↔
      ∀ (N : InfSubNat) (s : Finset ℕ), (s : Set ℕ) ⊆ ↑N → IsDeterminedKastanas A N s := by
  rw [isPaperRamsey_iff_isCompletelyRamsey, abstract_kastanas_infSubNat]
  constructor
  · intro hdet N s _
    rw [isDeterminedKastanas_iff_abs]
    let B := InfSubNat.appendFinset s (N.dropFinset s)
    exact hdet s B ⟨B, mem_matSet_infSubNat_iff.mpr
      ⟨InfSubNat.isNatInitialSegment_appendFinset (N.finsetLtInfSub_dropFinset s), Subset.rfl⟩⟩
  · intro hdet s B hne
    obtain ⟨X, hXB⟩ := hne
    have hsB : (s : Set ℕ) ⊆ ↑B :=
      (mem_matSet_infSubNat_iff.mp hXB).1.subset.trans (mem_matSet_infSubNat_iff.mp hXB).2
    have hmat : matSet s B = matSet s (InfSubNat.appendFinset s (B.dropFinset s)) := by
      rw [← paperBasicOpen_eq_matSet, paperBasicOpen_eq_ellentuckSet_of_subset hsB,
        ellentuckSet_eq_ellentuckSet_dropFinset, matSet_infSubNat_appendFinset]
    exact (isDeterminedAbs_congr_matSet hmat).mpr
      ((isDeterminedKastanas_iff_abs A B s).mp (hdet B s hsB))

/-- Unrestricted form of Kastanas's theorem: `A ⊆ InfSubNat` is Ramsey if and only if
`J(A, N, s)` is determined for all `N : InfSubNat` and all `s : Finset ℕ`. -/
theorem kastanas_theorem_unrestricted (A : Set InfSubNat) :
    IsPaperRamsey A ↔ ∀ (N : InfSubNat) (s : Finset ℕ), IsDeterminedKastanas A N s := by
  refine ⟨fun hA N s ↦ ?_, fun hdet ↦ (kastanas_theorem A).mpr fun N s _ ↦ hdet N s⟩
  have hram := (abstract_kastanas_infSubNat A).mp (isPaperRamsey_iff_isCompletelyRamsey.mp hA)
  rw [isDeterminedKastanas_iff_abs]
  let B := InfSubNat.appendFinset s (N.dropFinset s)
  exact hram s B ⟨B, mem_matSet_infSubNat_iff.mpr
    ⟨InfSubNat.isNatInitialSegment_appendFinset (N.finsetLtInfSub_dropFinset s), Subset.rfl⟩⟩

end KastanasTheorem

end Papers.arxiv_2305_09611
