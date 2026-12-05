module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pacôme Perrotin, Sylvain Sené, "Turning
   block-sequential automata networks into smaller parallel networks with isomorphic limit
   dynamics", arXiv:2304.13550, https://arxiv.org/abs/2304.13550. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13550.TangentialCycleChains

import Mathlib.Data.List.GetD

/-!
# Tangential Cycle Contracted Predecessor and Holonomy Specification (Section 4.1)

This module constructs `ContractedSpec`, establishing the exact backward-source predecessor graph
and cycle-holonomy telescoping for `parallelize F Δ` on a tangential cycle under hypothesis (H1),
together with the global source classification for all non-central-duplicate vertices and the
uniqueness of the central-duplicate `≥`-edge source when `tc.numCycles = 1`.

## Main definitions

* `ContractedSpec`: packaged predecessor and holonomy specification of the contracted graph.

## Main results

* `build_contractedSpec`: constructs `ContractedSpec tc Δ hbij` under hypothesis (H1).
* `backSource_mem_surviving_or_dup`: every non-central-duplicate vertex has `backSource` in
  `survivingNonCentral ∪ IsCentralDup`.
* `centralSrc_mem_surviving_or_dup`: every `centralSrc tc Δ i` lies in
  `survivingNonCentral ∪ IsCentralDup`.
* `exists_unique_centralDup_source_of_one`: uniqueness of the `IsCentralDup` source of `≥`-edges
  when `tc.numCycles = 1`.
-/

public section

namespace Papers.arxiv_2304_13550

universe u v

/-- Summary of the structural contraction induced by `parallelize F Δ` on `tc` under (H1)–(H2):
every surviving tangent-tail / branch vertex is non-`CentralDup` with explicit `backSource` along
the contracted lists, `centralSrc i` matches the contracted branch end, and cycle holonomy is
preserved. -/
structure ContractedSpec {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective) where
  /-- Every element of `survivingNonCentral` is NOT a central duplicate. -/
  not_dup_surviving : ∀ s ∈ survivingNonCentral tc Δ, ¬ IsCentralDup tc Δ s
  /-- The first vertex of `survivingTangentTail` has a central duplicate as `backSource`. -/
  tangent_head_src : ∀ (h : 0 < (survivingTangentTail tc Δ).length),
    IsCentralDup tc Δ (backSource tc Δ ((survivingTangentTail tc Δ)[0]'h))
  /-- Successive vertices of `survivingTangentTail` link via `backSource`. -/
  tangent_succ_src : ∀ (j : ℕ) (hj : j + 1 < (survivingTangentTail tc Δ).length),
    backSource tc Δ ((survivingTangentTail tc Δ)[j + 1]'hj) =
      (survivingTangentTail tc Δ)[j]'(by omega)
  /-- The first vertex of `survivingBranch i` has `backSource` equal to a central duplicate (if
  `survivingTangentTail = []`) or `(survivingTangentTail).getLast`. -/
  branch_head_src : ∀ (i : Fin tc.numCycles) (h : 0 < (survivingBranch tc Δ i).length),
    if ht : survivingTangentTail tc Δ = [] then
      IsCentralDup tc Δ (backSource tc Δ ((survivingBranch tc Δ i)[0]'h))
    else
      backSource tc Δ ((survivingBranch tc Δ i)[0]'h) =
        (survivingTangentTail tc Δ).getLast ht
  /-- Successive vertices of `survivingBranch i` link via `backSource`. -/
  branch_succ_src : ∀ (i : Fin tc.numCycles) (j : ℕ)
      (hj : j + 1 < (survivingBranch tc Δ i).length),
    backSource tc Δ ((survivingBranch tc Δ i)[j + 1]'hj) =
      (survivingBranch tc Δ i)[j]'(by omega)
  /-- `centralSrc i` is the last vertex of `survivingBranch i`, or of `survivingTangentTail`, or
  a central duplicate when both are empty. -/
  centralSrc_spec : ∀ i : Fin tc.numCycles,
    if hb : survivingBranch tc Δ i = [] then
      if ht : survivingTangentTail tc Δ = [] then
        IsCentralDup tc Δ (centralSrc tc Δ i)
      else
        centralSrc tc Δ i = (survivingTangentTail tc Δ).getLast ht
    else
      centralSrc tc Δ i = (survivingBranch tc Δ i).getLast hb
  /-- Holonomy preservation along every cycle `i`. -/
  holonomy : ∀ i : Fin tc.numCycles,
    let segEq (L : List S) : A ≃ A :=
      L.foldl (fun acc s ↦ acc.trans (chainEquiv tc Δ hbij s)) (Equiv.refl A)
    let startEq : A ≃ A :=
      if h : 0 < (survivingTangentTail tc Δ).length then
        chainEquiv tc Δ hbij (backSource tc Δ ((survivingTangentTail tc Δ)[0]'h))
      else if hb : 0 < (survivingBranch tc Δ i).length then
        chainEquiv tc Δ hbij (backSource tc Δ ((survivingBranch tc Δ i)[0]'hb))
      else
        chainEquiv tc Δ hbij (centralSrc tc Δ i)
    (startEq.trans (segEq (survivingTangentTail tc Δ))).trans
      ((segEq (survivingBranch tc Δ i)).trans (centralEquiv tc Δ hbij i)) =
      cyclePathEquiv tc hbij i

/-- Helper: when `geIndices Δ tc.tangent ≠ []`, hypothesis (H1) forces index `0` to be the head
of `geIndices Δ (tc.branchPath i)`. -/
private theorem geIndices_branchPath_head_zero {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hne_t : geIndices Δ tc.tangent ≠ []) (i : Fin tc.numCycles) :
    ((geIndices Δ (tc.branchPath i)).head (geIndices_branchPath_ne_nil tc Δ htan i)).val = 0 := by
  have hne_i := geIndices_branchPath_ne_nil tc Δ htan i
  have hno_lt : ∀ j : Fin tc.numCycles,
      Δ.blockIdx (tc.branchFirst j) ≤ Δ.blockIdx tc.tangentEnd := by
    rcases htan with ht_all | hno
    · exfalso
      have hsum := length_geIndices_add_pathLtCount Δ tc.tangent
      have hpos := List.length_pos_of_ne_nil hne_t
      rw [tc.tangentLength_eq, tc.tangentLtCount_eq] at ht_all
      omega
    · exact hno
  have h0_mem : (⟨0, by rw [tc.length_branchPath]; omega⟩ :
      Fin ((tc.branchPath i).length - 1)) ∈ geIndices Δ (tc.branchPath i) := by
    rw [mem_geIndices_iff]
    simpa [TangentialCycle.branchPath_getElem_zero, tc.branchFirst_eq] using hno_lt i
  by_contra hpos0
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h0_mem
  have h0 : (geIndices Δ (tc.branchPath i))[0]'(List.length_pos_of_ne_nil hne_i) =
      (geIndices Δ (tc.branchPath i)).head hne_i :=
    (List.head_eq_getElem hne_i).symm
  cases idx with
  | zero => rw [h0] at hget; exact hpos0 (congrArg Fin.val hget)
  | succ idx' =>
    have hlt := List.pairwise_iff_getElem.mp (pairwise_lt_geIndices Δ (tc.branchPath i))
      0 (idx' + 1) (List.length_pos_of_ne_nil hne_i) hidx (by omega)
    rw [h0, hget] at hlt
    exact Nat.not_lt_zero _ hlt

/-- Exact identification of `centralSrc tc Δ i` and `centralEquiv tc Δ hbij i` with the last
`≥`-edge index of `tc.branchPath i`. -/
private theorem centralSrc_and_centralEquiv_eq_getLast {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbij : tc.IsNonCentralBijective) (i : Fin tc.numCycles) :
    let hne_i := geIndices_branchPath_ne_nil tc Δ htan i
    let hlast_i := (geIndices Δ (tc.branchPath i)).getLast hne_i
    centralSrc tc Δ i = (tc.branchPath i)[hlast_i.val]'(by have := hlast_i.isLt; omega) ∧
    centralEquiv tc Δ hbij i =
      (pathEquiv tc hbij (branchPrefix tc i) (branchPrefix_noncentral tc i) hlast_i.val
        (by
          have hlen_bp := tc.length_branchPath i
          have hlen_pre := length_branchPrefix tc i
          have hlt := hlast_i.isLt
          omega)).symm.trans
        (pathEquiv tc hbij (branchPrefix tc i) (branchPrefix_noncentral tc i)
          (tc.branches i).length (by rw [length_branchPrefix]; omega)) := by
  dsimp only
  have hne_i := geIndices_branchPath_ne_nil tc Δ htan i
  have hlen_bp := tc.length_branchPath i
  have hlen_pre := length_branchPrefix tc i
  rw [centralSrc_eq, centralEquiv_eq]
  by_cases hlt_c : Δ.blockIdx (tc.branchLast i) < Δ.blockIdx tc.central
  · simp only [hlt_c, ↓reduceIte]
    have hnot_last : (⟨(tc.branches i).length, by omega⟩ :
        Fin ((tc.branchPath i).length - 1)) ∉ geIndices Δ (tc.branchPath i) := by
      rw [notMem_geIndices_iff]
      simpa [tc.branchLast_eq, tc.branchPath_getElem_last i] using hlt_c
    have hlt_last :
        ((geIndices Δ (tc.branchPath i)).getLast hne_i).val < (tc.branches i).length := by
      have hle : ((geIndices Δ (tc.branchPath i)).getLast hne_i).val ≤ (tc.branches i).length := by
        have := ((geIndices Δ (tc.branchPath i)).getLast hne_i).isLt; omega
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso; apply hnot_last
        have : (⟨(tc.branches i).length, by omega⟩ : Fin ((tc.branchPath i).length - 1)) =
            (geIndices Δ (tc.branchPath i)).getLast hne_i := by ext; exact heq.symm
        rw [this]; exact List.getLast_mem hne_i
    have hge_last :
        Δ.blockIdx ((branchPrefix tc i)[((geIndices Δ (tc.branchPath i)).getLast hne_i).val + 1]'(by
          omega)) ≤
        Δ.blockIdx ((branchPrefix tc i)[((geIndices Δ (tc.branchPath i)).getLast hne_i).val]'(by
          omega)) := by
      rw [branchPrefix_getElem tc i (by omega), branchPrefix_getElem tc i (by omega)]
      exact (mem_geIndices_iff Δ (tc.branchPath i) _).mp (List.getLast_mem hne_i)
    have hlt_after : ∀ m (hm : ((geIndices Δ (tc.branchPath i)).getLast hne_i).val + 1 ≤ m ∧
          m < (tc.branches i).length),
        Δ.blockIdx ((branchPrefix tc i)[m]'(by omega)) <
          Δ.blockIdx ((branchPrefix tc i)[m + 1]'(by omega)) := by
      intro m hm
      rw [branchPrefix_getElem tc i (by omega), branchPrefix_getElem tc i (by omega)]
      exact lt_after_geIndices_getLast Δ hne_i (by omega) (by omega)
    have hres := not_isCentralDup_and_backSource_along_ltChain tc Δ hbij (branchPrefix tc i)
      (branchPrefix_noncentral tc i) (branchPrefix_pred tc i) hlt_last (by omega)
      hge_last hlt_after
    rw [branchPrefix_getElem tc i (by omega), branchPrefix_getElem tc i (by omega)] at hres
    exact ⟨hres.2.1, hres.2.2⟩
  · simp only [hlt_c, ↓reduceIte]
    have hmem_last : (⟨(tc.branches i).length, by omega⟩ :
        Fin ((tc.branchPath i).length - 1)) ∈ geIndices Δ (tc.branchPath i) := by
      rw [mem_geIndices_iff]
      have : Δ.blockIdx tc.central ≤ Δ.blockIdx (tc.branchLast i) := by omega
      simpa [tc.branchLast_eq, tc.branchPath_getElem_last i] using this
    have hlast_val :
        ((geIndices Δ (tc.branchPath i)).getLast hne_i).val = (tc.branches i).length := by
      have hle : ((geIndices Δ (tc.branchPath i)).getLast hne_i).val ≤ (tc.branches i).length := by
        have := ((geIndices Δ (tc.branchPath i)).getLast hne_i).isLt; omega
      by_contra hne_val
      have hlt := lt_after_geIndices_getLast Δ hne_i (m := (tc.branches i).length)
        (by omega) (by omega)
      exact (notMem_geIndices_iff Δ (tc.branchPath i)
        ⟨(tc.branches i).length, by omega⟩).mpr hlt hmem_last
    refine ⟨?_, ?_⟩
    · simp only [tc.branchLast_eq, hlast_val]
    · ext t
      simp [hlast_val]

/-- Fold `chainEquiv` over consecutive `≥`-indices along a valid non-central path `L` telescopes
to a single `pathEquiv` ratio. -/
private theorem foldl_chainEquiv_valid {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S) (hbij : tc.IsNonCentralBijective)
    (L : List S) (hne : ∀ k (hk : k + 1 < L.length), L[k + 1]'hk ≠ tc.central)
    (hpred : ∀ k (hk : k + 1 < L.length), tc.uniquePred (L[k + 1]'hk) (hne k hk) = L[k]'(by omega))
    {M : ℕ} (l : List (Fin M)) (hl : l ≠ [])
    (hlt_len : ∀ k ∈ l, k.val < L.length)
    (hinc : ∀ a (ha : a + 1 < l.length), (l[a]'(by omega)).val < (l[a + 1]'ha).val)
    (hstep : ∀ a (ha : a + 1 < l.length),
      Δ.blockIdx (L[(l[a]'(by omega)).val + 1]'(by
        have := hinc a ha; have := hlt_len (l[a + 1]'ha) (List.getElem_mem ha); omega)) ≤
        Δ.blockIdx (L[(l[a]'(by omega)).val]'(hlt_len _ (List.getElem_mem (by omega)))) ∧
      ∀ m (hm : (l[a]'(by omega)).val + 1 ≤ m ∧ m < (l[a + 1]'ha).val),
        Δ.blockIdx (L[m]'(by have := hlt_len (l[a + 1]'ha) (List.getElem_mem ha); omega)) <
          Δ.blockIdx (L[m + 1]'(by
            have := hlt_len (l[a + 1]'ha) (List.getElem_mem ha); omega))) :
    (l.tail.attach.map fun k ↦
        L[k.val.val]'(hlt_len k.val (List.mem_of_mem_tail k.property))).foldl
        (fun acc s ↦ acc.trans (chainEquiv tc Δ hbij s)) (Equiv.refl A) =
      (pathEquiv tc hbij L hne (l.head hl).val (hlt_len _ (List.head_mem hl))).symm.trans
        (pathEquiv tc hbij L hne (l.getLast hl).val (hlt_len _ (List.getLast_mem hl))) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons k₀ rest ih =>
    cases rest with
    | nil => ext t; simp
    | cons k₁ rest' =>
      have hinc0 : k₀.val < k₁.val := hinc 0 (by simp)
      have hs0 := hstep 0 (by simp)
      have hk1_lt : k₁.val < L.length := hlt_len k₁ (by simp)
      have hge0 : Δ.blockIdx (L[k₀.val + 1]'(by omega)) ≤
          Δ.blockIdx (L[k₀.val]'(hlt_len k₀ (by simp))) := hs0.1
      have hlt0 : ∀ m (hm : k₀.val + 1 ≤ m ∧ m < k₁.val),
          Δ.blockIdx (L[m]'(by omega)) < Δ.blockIdx (L[m + 1]'(by omega)) := hs0.2
      have hce1 := (not_isCentralDup_and_backSource_along_ltChain tc Δ hbij L hne hpred
        hinc0 hk1_lt hge0 hlt0).2.2
      have hih := ih (by simp) (fun k hk ↦ hlt_len k (List.mem_cons_of_mem k₀ hk))
        (fun a ha ↦ hinc (a + 1) (by simpa using ha))
        (fun a ha ↦ hstep (a + 1) (by simpa using ha))
      have hmap_eq : ((k₀ :: k₁ :: rest').tail.attach.map fun k ↦
            L[k.val.val]'(hlt_len k.val (List.mem_of_mem_tail k.property))) =
          L[k₁.val]'hk1_lt :: ((k₁ :: rest').tail.attach.map fun k ↦
            L[k.val.val]'(hlt_len k.val
              (List.mem_cons_of_mem k₀ (List.mem_of_mem_tail k.property)))) := by
        simp [List.attach_cons]
      rw [hmap_eq, List.foldl_cons, Equiv.refl_trans,
        foldl_trans_shift (chainEquiv tc Δ hbij), hih, hce1]
      ext t; simp

/-- Helper: when `geIndices Δ tc.tangent = []`, `tc.tangentEnd` is a central duplicate with
`chainEquiv` equal to the full tangent `pathEquiv`. -/
private theorem tangentEnd_isCentralDup_of_geIndices_nil {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (hbij : tc.IsNonCentralBijective) (hemp : geIndices Δ tc.tangent = []) :
    IsCentralDup tc Δ tc.tangentEnd ∧
      chainEquiv tc Δ hbij tc.tangentEnd =
        pathEquiv tc hbij tc.tangent (tangent_noncentral tc) (tc.tangent.length - 1)
          (by have := List.length_pos_of_ne_nil tc.tangent_nonempty; omega) := by
  have hpos : 0 < tc.tangent.length := List.length_pos_of_ne_nil tc.tangent_nonempty
  have h0_dup : IsCentralDup tc Δ (tc.tangent[0]'hpos) := by
    rw [(List.head_eq_getElem tc.tangent_nonempty).symm]; exact IsCentralDup.central
  have hlt_all : ∀ m (hm : 0 ≤ m ∧ m < tc.tangent.length - 1),
      Δ.blockIdx (tc.tangent[m]'(by omega)) < Δ.blockIdx (tc.tangent[m + 1]'(by omega)) := by
    intro m hm
    rw [← notMem_geIndices_iff Δ tc.tangent ⟨m, hm.2⟩, hemp]; simp
  have hres := isCentralDup_along_ltChain tc Δ hbij tc.tangent (tangent_noncentral tc)
    (tangent_pred tc) (Nat.zero_le _) (by omega) h0_dup hlt_all
  have hlast : tc.tangent[tc.tangent.length - 1]'(by omega) = tc.tangentEnd :=
    (List.getLast_eq_getElem tc.tangent_nonempty).symm
  have hc0 : tc.tangent[0]'hpos = tc.central := (List.head_eq_getElem tc.tangent_nonempty).symm
  rw [hlast] at hres
  refine ⟨hres.1, ?_⟩
  rw [← hres.2, hc0, chainEquiv_central]
  ext t; simp

/-- Construct `ContractedSpec tc Δ hbij` under hypothesis (H1). -/
theorem build_contractedSpec {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbij : tc.IsNonCentralBijective) :
    ContractedSpec tc Δ hbij := by
  -- Branch `geIndices` consecutive properties:
  have hbp_props : ∀ i : Fin tc.numCycles,
      let gi := geIndices Δ (tc.branchPath i)
      gi ≠ [] ∧
      (∀ k ∈ gi, k.val < (branchPrefix tc i).length) ∧
      (∀ a (ha : a + 1 < gi.length),
        ¬ IsCentralDup tc Δ
            ((tc.branchPath i)[(gi[a + 1]'ha).val]'(by
              have hlen := tc.length_branchPath i; have hlt := (gi[a + 1]'ha).isLt; omega)) ∧
        backSource tc Δ
            ((tc.branchPath i)[(gi[a + 1]'ha).val]'(by
              have hlen := tc.length_branchPath i; have hlt := (gi[a + 1]'ha).isLt; omega)) =
          (tc.branchPath i)[(gi[a]'(by omega)).val]'(by
            have hlen := tc.length_branchPath i; have hlt := (gi[a]'(by omega)).isLt; omega)) := by
    intro i
    have hne := geIndices_branchPath_ne_nil tc Δ htan i
    have hlen_bp := tc.length_branchPath i
    have hlen_pre := length_branchPrefix tc i
    refine ⟨hne, fun k _ ↦ by have := k.isLt; omega, fun a ha ↦ ?_⟩
    set hka := (geIndices Δ (tc.branchPath i))[a]'(by omega)
    set hka1 := (geIndices Δ (tc.branchPath i))[a + 1]'ha
    have hlt_idx : hka.val < hka1.val :=
      List.pairwise_iff_getElem.mp (pairwise_lt_geIndices Δ (tc.branchPath i)) a (a + 1)
        (by omega) ha (by omega)
    have hka1_lt : hka1.val < (branchPrefix tc i).length := by have := hka1.isLt; omega
    have hge_a : Δ.blockIdx ((branchPrefix tc i)[hka.val + 1]'(by omega)) ≤
        Δ.blockIdx ((branchPrefix tc i)[hka.val]'(by omega)) := by
      rw [branchPrefix_getElem tc i (by omega), branchPrefix_getElem tc i (by omega)]
      exact (mem_geIndices_iff Δ (tc.branchPath i) hka).mp (List.getElem_mem (by omega))
    have hlt_mid : ∀ m (hm : hka.val + 1 ≤ m ∧ m < hka1.val),
        Δ.blockIdx ((branchPrefix tc i)[m]'(by omega)) <
          Δ.blockIdx ((branchPrefix tc i)[m + 1]'(by omega)) := by
      intro m hm
      rw [branchPrefix_getElem tc i (by omega), branchPrefix_getElem tc i (by omega)]
      exact lt_between_geIndices Δ ha (by omega) hm.2
    have hres := not_isCentralDup_and_backSource_along_ltChain tc Δ hbij (branchPrefix tc i)
      (branchPrefix_noncentral tc i) (branchPrefix_pred tc i) hlt_idx hka1_lt hge_a hlt_mid
    rw [branchPrefix_getElem tc i hka1_lt, branchPrefix_getElem tc i (by omega)] at hres
    exact ⟨hres.1, hres.2.1⟩
  -- Tangent non-empty `geIndices` properties:
  have htan_ne_props : ∀ hne : geIndices Δ tc.tangent ≠ [],
      let gt := geIndices Δ tc.tangent
      let tail := survivingTangentTail tc Δ
      tail = (gt.tail.map fun k ↦ tc.tangent[k.val]'(by omega)) ++ [tc.tangentEnd] ∧
      IsCentralDup tc Δ (tc.tangent[(gt.head hne).val]'(by have := (gt.head hne).isLt; omega)) ∧
      chainEquiv tc Δ hbij
          (tc.tangent[(gt.head hne).val]'(by have := (gt.head hne).isLt; omega)) =
        pathEquiv tc hbij tc.tangent (tangent_noncentral tc) (gt.head hne).val
          (by have := (gt.head hne).isLt; omega) ∧
      (∀ s ∈ tail, ¬ IsCentralDup tc Δ s) ∧
      (∀ (h : 0 < tail.length),
        backSource tc Δ (tail[0]'h) =
          tc.tangent[(gt.head hne).val]'(by have := (gt.head hne).isLt; omega)) ∧
      (∀ j (hj : j + 1 < tail.length),
        backSource tc Δ (tail[j + 1]'hj) = tail[j]'(by omega)) ∧
      (∀ ht : tail ≠ [], tail.getLast ht = tc.tangentEnd) ∧
      (tail.foldl (fun acc s ↦ acc.trans (chainEquiv tc Δ hbij s)) (Equiv.refl A) =
        (pathEquiv tc hbij tc.tangent (tangent_noncentral tc) (gt.head hne).val
          (by have := (gt.head hne).isLt; omega)).symm.trans
          (pathEquiv tc hbij tc.tangent (tangent_noncentral tc) (tc.tangent.length - 1)
            (by have := List.length_pos_of_ne_nil tc.tangent_nonempty; omega))) := by
    intro hne
    have hgs_ne : geSources Δ tc.tangent ≠ [] := by rw [ne_eq, geSources_eq_nil_iff]; exact hne
    have htail_eq : survivingTangentTail tc Δ =
        ((geIndices Δ tc.tangent).tail.map fun k ↦ tc.tangent[k.val]'(by omega)) ++
          [tc.tangentEnd] := by
      rw [survivingTangentTail_eq]
      simp only [hgs_ne, ↓reduceIte]
      simp [geSources_eq_map, List.map_tail]
    have hpos : 0 < tc.tangent.length := List.length_pos_of_ne_nil tc.tangent_nonempty
    have h0_dup : IsCentralDup tc Δ (tc.tangent[0]'hpos) := by
      rw [(List.head_eq_getElem tc.tangent_nonempty).symm]; exact IsCentralDup.central
    have hhead_chain := isCentralDup_along_ltChain tc Δ hbij tc.tangent (tangent_noncentral tc)
      (tangent_pred tc) (Nat.zero_le _)
      (by have := ((geIndices Δ tc.tangent).head hne).isLt; omega)
      h0_dup (fun m hm ↦ lt_before_geIndices_head Δ hne hm.2)
    have hhead_ce : chainEquiv tc Δ hbij
        (tc.tangent[((geIndices Δ tc.tangent).head hne).val]'(by
          have := ((geIndices Δ tc.tangent).head hne).isLt; omega)) =
        pathEquiv tc hbij tc.tangent (tangent_noncentral tc)
          ((geIndices Δ tc.tangent).head hne).val
          (by have := ((geIndices Δ tc.tangent).head hne).isLt; omega) := by
      rw [← hhead_chain.2]
      have hc0 : tc.tangent[0]'hpos = tc.central := (List.head_eq_getElem tc.tangent_nonempty).symm
      rw [hc0, chainEquiv_central]
      ext t; simp
    set hlast_idx := (geIndices Δ tc.tangent).getLast hne
    have hlast_ge : Δ.blockIdx (tc.tangent[hlast_idx.val + 1]'(by omega)) ≤
        Δ.blockIdx (tc.tangent[hlast_idx.val]'(by omega)) :=
      (mem_geIndices_iff Δ tc.tangent hlast_idx).mp (List.getLast_mem hne)
    have hlast_chain := not_isCentralDup_and_backSource_along_ltChain tc Δ hbij tc.tangent
      (tangent_noncentral tc) (tangent_pred tc) (by have := hlast_idx.isLt; omega)
      (by omega) hlast_ge (fun m hm ↦ lt_after_geIndices_getLast Δ hne (by omega) hm.2)
    have htend_eq : tc.tangent[tc.tangent.length - 1]'(by omega) = tc.tangentEnd :=
      (List.getLast_eq_getElem tc.tangent_nonempty).symm
    rw [htend_eq] at hlast_chain
    have hinter : ∀ a (ha : a + 1 < (geIndices Δ tc.tangent).length),
        ¬ IsCentralDup tc Δ (tc.tangent[((geIndices Δ tc.tangent)[a + 1]'ha).val]'(by omega)) ∧
        backSource tc Δ (tc.tangent[((geIndices Δ tc.tangent)[a + 1]'ha).val]'(by omega)) =
          tc.tangent[((geIndices Δ tc.tangent)[a]'(by omega)).val]'(by omega) := by
      intro a ha
      have h1 := List.pairwise_iff_getElem.mp (pairwise_lt_geIndices Δ tc.tangent) a (a + 1)
        (by omega) ha (by omega)
      have hge_a := (mem_geIndices_iff Δ tc.tangent
        ((geIndices Δ tc.tangent)[a]'(by omega))).mp (List.getElem_mem (by omega))
      have hres := not_isCentralDup_and_backSource_along_ltChain tc Δ hbij tc.tangent
        (tangent_noncentral tc) (tangent_pred tc) h1 (by omega) hge_a
        (fun m hm ↦ lt_between_geIndices Δ ha (by omega) hm.2)
      exact ⟨hres.1, hres.2.1⟩
    refine ⟨htail_eq, hhead_chain.1, hhead_ce, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rw [htail_eq, List.mem_append, List.mem_singleton] at hs
      rcases hs with hmid | rfl
      · simp only [List.mem_map] at hmid
        rcases hmid with ⟨k, hk, rfl⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk
        have ht : (geIndices Δ tc.tangent).tail[idx]'hidx =
            (geIndices Δ tc.tangent)[idx + 1]'(by rw [List.length_tail] at hidx; omega) :=
          List.getElem_tail (i := idx) (h := hidx)
        rw [ht] at hget
        rw [← hget]
        exact (hinter idx (by rw [List.length_tail] at hidx; omega)).1
      · exact hlast_chain.1
    · intro h
      have hlen_pos : 0 < (geIndices Δ tc.tangent).length := List.length_pos_of_ne_nil hne
      by_cases hlen1 : (geIndices Δ tc.tangent).length = 1
      · have htail_nil : (geIndices Δ tc.tangent).tail = [] := by
          rw [← List.length_eq_zero_iff, List.length_tail]; omega
        have htail1 : survivingTangentTail tc Δ = [tc.tangentEnd] := by
          rw [htail_eq, htail_nil]; rfl
        have h0 : (survivingTangentTail tc Δ)[0]'h = tc.tangentEnd := by simp [htail1]
        have hhl : hlast_idx = (geIndices Δ tc.tangent).head hne := by
          change (geIndices Δ tc.tangent).getLast hne = (geIndices Δ tc.tangent).head hne
          rw [List.getLast_eq_getElem, List.head_eq_getElem]; congr 1; omega
        rw [h0, hlast_chain.2.1, hhl]
      · have hge2 : 2 ≤ (geIndices Δ tc.tangent).length := by omega
        have h0_eq : (survivingTangentTail tc Δ)[0]'h =
            tc.tangent[((geIndices Δ tc.tangent)[1]'(by omega)).val]'(by omega) := by
          simp only [htail_eq]
          rw [List.getElem_append_left (by simp [List.length_tail]; omega), List.getElem_map,
            List.getElem_tail]
        rw [h0_eq, (hinter 0 (by omega)).2]
        congr 2
        exact (List.head_eq_getElem hne).symm
    · intro j hj
      have hlen_tail : (survivingTangentTail tc Δ).length = (geIndices Δ tc.tangent).length := by
        rw [htail_eq]; simp [List.length_tail]
        have := List.length_pos_of_ne_nil hne; omega
      by_cases hlast_j : j + 1 = (geIndices Δ tc.tangent).length - 1
      · have hj1 : (survivingTangentTail tc Δ)[j + 1]'hj = tc.tangentEnd := by
          simp only [htail_eq]
          rw [List.getElem_append_right (by simp [List.length_tail]; omega)]
          simp
        have hj0 : (survivingTangentTail tc Δ)[j]'(by omega) =
            tc.tangent[((geIndices Δ tc.tangent).getLast hne).val]'(by
              have := ((geIndices Δ tc.tangent).getLast hne).isLt; omega) := by
          simp only [htail_eq]
          rw [List.getElem_append_left (by simp [List.length_tail]; omega), List.getElem_map,
            List.getElem_tail]
          congr 1
          have := (List.getLast_eq_getElem hne).symm
          simpa [hlast_j] using congrArg Fin.val this
        rw [hj1, hj0, hlast_chain.2.1]
      · have hj1 : (survivingTangentTail tc Δ)[j + 1]'hj =
            tc.tangent[((geIndices Δ tc.tangent)[j + 2]'(by omega)).val]'(by omega) := by
          simp only [htail_eq]
          rw [List.getElem_append_left (by simp [List.length_tail]; omega), List.getElem_map,
            List.getElem_tail]
        have hj0 : (survivingTangentTail tc Δ)[j]'(by omega) =
            tc.tangent[((geIndices Δ tc.tangent)[j + 1]'(by omega)).val]'(by omega) := by
          simp only [htail_eq]
          rw [List.getElem_append_left (by simp [List.length_tail]; omega), List.getElem_map,
            List.getElem_tail]
        rw [hj1, hj0]
        exact (hinter (j + 1) (by omega)).2
    · intro _; simp [htail_eq]
    · rw [htail_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmap_att : ((geIndices Δ tc.tangent).tail.map fun k ↦ tc.tangent[k.val]'(by omega)) =
          ((geIndices Δ tc.tangent).tail.attach.map fun k ↦ tc.tangent[k.val.val]'(by omega)) := by
        apply List.ext_getElem (by simp)
        intro idx h₁ h₂
        simp
      rw [hmap_att, foldl_chainEquiv_valid tc Δ hbij tc.tangent (tangent_noncentral tc)
        (tangent_pred tc) (geIndices Δ tc.tangent) hne (fun k _ ↦ by omega)
        (fun a ha ↦ List.pairwise_iff_getElem.mp (pairwise_lt_geIndices Δ tc.tangent) a (a + 1)
          (by omega) ha (by omega))
        (fun a ha ↦ ⟨(mem_geIndices_iff Δ tc.tangent
            ((geIndices Δ tc.tangent)[a]'(by omega))).mp (List.getElem_mem (by omega)),
          fun m hm ↦ lt_between_geIndices Δ ha (by omega) hm.2⟩),
        hlast_chain.2.2]
      ext t; simp [hlast_idx]
  -- Assemble all fields of `ContractedSpec`:
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `not_dup_surviving`
    intro s hs
    rw [survivingNonCentral_eq] at hs
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hs
    rcases hs with hst | ⟨i, hsb⟩
    · have hne : geIndices Δ tc.tangent ≠ [] := by
        intro hemp
        have : survivingTangentTail tc Δ = [] := by
          simp [survivingTangentTail_eq, geSources_eq_map, hemp]
        rw [this] at hst; simp at hst
      exact (htan_ne_props hne).2.2.2.1 s hst
    · rw [survivingBranch_eq, geSources_eq_map] at hsb
      rw [← List.map_tail] at hsb
      simp only [List.mem_map] at hsb
      rcases hsb with ⟨k, hk, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk
      have ht : (geIndices Δ (tc.branchPath i)).tail[idx]'hidx =
          (geIndices Δ (tc.branchPath i))[idx + 1]'(by rw [List.length_tail] at hidx; omega) :=
        List.getElem_tail (i := idx) (h := hidx)
      rw [ht] at hget
      rw [← hget]
      exact ((hbp_props i).2.2 idx (by rw [List.length_tail] at hidx; omega)).1
  · -- `tangent_head_src`
    intro h
    have hne : geIndices Δ tc.tangent ≠ [] := by
      intro hemp
      have : survivingTangentTail tc Δ = [] := by
        simp [survivingTangentTail_eq, geSources_eq_map, hemp]
      rw [this] at h; simp at h
    rw [(htan_ne_props hne).2.2.2.2.1 h]
    exact (htan_ne_props hne).2.1
  · -- `tangent_succ_src`
    intro j hj
    have hne : geIndices Δ tc.tangent ≠ [] := by
      intro hemp
      have : survivingTangentTail tc Δ = [] := by
        simp [survivingTangentTail_eq, geSources_eq_map, hemp]
      rw [this] at hj; simp at hj
    exact (htan_ne_props hne).2.2.2.2.2.1 j hj
  · -- `branch_head_src`
    intro i h
    have hne_i := (hbp_props i).1
    have hlen_bp := tc.length_branchPath i
    have hlen_pre := length_branchPrefix tc i
    have hlen_i : 1 < (geIndices Δ (tc.branchPath i)).length := by
      rw [survivingBranch_eq, geSources_eq_map] at h
      simp [List.length_tail] at h; omega
    have h0_eq : (survivingBranch tc Δ i)[0]'h =
        (tc.branchPath i)[((geIndices Δ (tc.branchPath i))[1]'hlen_i).val]'(by
          have := ((geIndices Δ (tc.branchPath i))[1]'hlen_i).isLt; omega) := by
      simp [survivingBranch_eq, geSources_eq_map, List.getElem_tail]
    have hbs0 := ((hbp_props i).2.2 0 hlen_i).2
    rw [h0_eq, hbs0]
    split_ifs with ht
    · have hgt_emp : geIndices Δ tc.tangent = [] := by
        by_contra hne_t
        have hlen := length_survivingTangentTail tc Δ
        rw [ht] at hlen
        have hsum := length_geIndices_add_pathLtCount Δ tc.tangent
        have hpos := List.length_pos_of_ne_nil hne_t
        simp only [List.length_nil, TangentialCycle.tangentLength_eq,
          TangentialCycle.tangentLtCount_eq] at hlen
        omega
      have htend_dup := (tangentEnd_isCentralDup_of_geIndices_nil tc Δ hbij hgt_emp).1
      set hk0 := (geIndices Δ (tc.branchPath i))[0]'(by omega)
      have hk0_lt : hk0.val < (branchPrefix tc i).length :=
        (hbp_props i).2.1 hk0 (List.getElem_mem _)
      have h0_dup : IsCentralDup tc Δ ((branchPrefix tc i)[0]'(by omega)) := by
        simpa [branchPrefix_eq] using htend_dup
      have hlt_pre : ∀ m (hm : 0 ≤ m ∧ m < hk0.val),
          Δ.blockIdx ((branchPrefix tc i)[m]'(by omega)) <
            Δ.blockIdx ((branchPrefix tc i)[m + 1]'(by omega)) := by
        intro m hm
        rw [branchPrefix_getElem tc i (by omega), branchPrefix_getElem tc i (by omega)]
        have hhead : (geIndices Δ (tc.branchPath i)).head hne_i = hk0 :=
          List.head_eq_getElem hne_i
        exact lt_before_geIndices_head Δ hne_i (by rw [hhead]; exact hm.2)
      have hdup_k0 := (isCentralDup_along_ltChain tc Δ hbij (branchPrefix tc i)
        (branchPrefix_noncentral tc i) (branchPrefix_pred tc i) (Nat.zero_le _) hk0_lt h0_dup
        hlt_pre).1
      rwa [branchPrefix_getElem tc i hk0_lt] at hdup_k0
    · have hne_t : geIndices Δ tc.tangent ≠ [] := by
        intro hemp; apply ht; simp [survivingTangentTail_eq, geSources_eq_map, hemp]
      have hgi0 : ((geIndices Δ (tc.branchPath i))[0]'(by omega)).val = 0 := by
        have hhead := geIndices_branchPath_head_zero tc Δ htan hne_t i
        rwa [List.head_eq_getElem] at hhead
      rw [(htan_ne_props hne_t).2.2.2.2.2.2.1 ht]
      simp [hgi0, tc.branchPath_getElem_zero i]
  · -- `branch_succ_src`
    intro i j hj
    have hlen_i : j + 2 < (geIndices Δ (tc.branchPath i)).length := by
      rw [survivingBranch_eq, geSources_eq_map] at hj
      simp [List.length_tail] at hj; omega
    have hj1 : (survivingBranch tc Δ i)[j + 1]'hj =
        (tc.branchPath i)[((geIndices Δ (tc.branchPath i))[j + 2]'hlen_i).val]'(by
          have := ((geIndices Δ (tc.branchPath i))[j + 2]'hlen_i).isLt; omega) := by
      simp [survivingBranch_eq, geSources_eq_map, List.getElem_tail]
    have hj0 : (survivingBranch tc Δ i)[j]'(by omega) =
        (tc.branchPath i)[((geIndices Δ (tc.branchPath i))[j + 1]'(by omega)).val]'(by
          have := ((geIndices Δ (tc.branchPath i))[j + 1]'(by omega)).isLt; omega) := by
      simp [survivingBranch_eq, geSources_eq_map, List.getElem_tail]
    rw [hj1, hj0]
    exact ((hbp_props i).2.2 (j + 1) hlen_i).2
  · -- `centralSrc_spec`
    intro i
    have hne_i := (hbp_props i).1
    have hlen_bp := tc.length_branchPath i
    have hlen_pre := length_branchPrefix tc i
    rw [(centralSrc_and_centralEquiv_eq_getLast tc Δ htan hbij i).1]
    split_ifs with hb ht
    · have hlen1 : (geIndices Δ (tc.branchPath i)).length = 1 := by
        have hpos := List.length_pos_of_ne_nil hne_i
        have h0 : (survivingBranch tc Δ i).length = 0 := by rw [hb]; rfl
        rw [survivingBranch_eq, geSources_eq_map] at h0
        simp [List.length_tail] at h0; omega
      have hgt_emp : geIndices Δ tc.tangent = [] := by
        by_contra hne_t
        have hlen := length_survivingTangentTail tc Δ
        rw [ht] at hlen
        have hsum := length_geIndices_add_pathLtCount Δ tc.tangent
        have hpos := List.length_pos_of_ne_nil hne_t
        simp only [List.length_nil, TangentialCycle.tangentLength_eq,
          TangentialCycle.tangentLtCount_eq] at hlen
        omega
      have htend_dup := (tangentEnd_isCentralDup_of_geIndices_nil tc Δ hbij hgt_emp).1
      have hlast_eq_head :
          (geIndices Δ (tc.branchPath i)).getLast hne_i =
            (geIndices Δ (tc.branchPath i)).head hne_i := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem]; congr 1; omega
      have hk0_lt : ((geIndices Δ (tc.branchPath i)).getLast hne_i).val <
          (branchPrefix tc i).length :=
        (hbp_props i).2.1 _ (List.getLast_mem hne_i)
      have h0_dup : IsCentralDup tc Δ ((branchPrefix tc i)[0]'(by omega)) := by
        simpa [branchPrefix_eq] using htend_dup
      have hlt_pre : ∀ m (hm : 0 ≤ m ∧ m < ((geIndices Δ (tc.branchPath i)).getLast hne_i).val),
          Δ.blockIdx ((branchPrefix tc i)[m]'(by omega)) <
            Δ.blockIdx ((branchPrefix tc i)[m + 1]'(by omega)) := by
        intro m hm
        rw [branchPrefix_getElem tc i (by omega), branchPrefix_getElem tc i (by omega)]
        exact lt_before_geIndices_head Δ hne_i (by rw [← hlast_eq_head]; exact hm.2)
      have hdup := (isCentralDup_along_ltChain tc Δ hbij (branchPrefix tc i)
        (branchPrefix_noncentral tc i) (branchPrefix_pred tc i) (Nat.zero_le _) hk0_lt h0_dup
        hlt_pre).1
      rwa [branchPrefix_getElem tc i hk0_lt] at hdup
    · have hne_t : geIndices Δ tc.tangent ≠ [] := by
        intro hemp; apply ht; simp [survivingTangentTail_eq, geSources_eq_map, hemp]
      have hlen1 : (geIndices Δ (tc.branchPath i)).length = 1 := by
        have hpos := List.length_pos_of_ne_nil hne_i
        have h0 : (survivingBranch tc Δ i).length = 0 := by rw [hb]; rfl
        rw [survivingBranch_eq, geSources_eq_map] at h0
        simp [List.length_tail] at h0; omega
      have hlast_zero : ((geIndices Δ (tc.branchPath i)).getLast hne_i).val = 0 := by
        have hhead := geIndices_branchPath_head_zero tc Δ htan hne_t i
        have hhl : (geIndices Δ (tc.branchPath i)).getLast hne_i =
            (geIndices Δ (tc.branchPath i)).head hne_i := by
          rw [List.getLast_eq_getElem, List.head_eq_getElem]; congr 1; omega
        rwa [hhl]
      rw [(htan_ne_props hne_t).2.2.2.2.2.2.1 ht]
      simp only [hlast_zero, tc.branchPath_getElem_zero i]
    · have hlen_ge2 : 2 ≤ (geIndices Δ (tc.branchPath i)).length := by
        rw [survivingBranch_eq, geSources_eq_map] at hb
        have hpos := List.length_pos_of_ne_nil hb
        simp [List.length_tail] at hpos; omega
      have hgl : (survivingBranch tc Δ i).getLast hb =
          (tc.branchPath i)[((geIndices Δ (tc.branchPath i)).getLast hne_i).val]'(by
            have := ((geIndices Δ (tc.branchPath i)).getLast hne_i).isLt; omega) := by
        rw [List.getLast_eq_getElem]
        simp only [survivingBranch_eq, geSources_eq_map, List.length_tail, List.length_map,
          List.getElem_tail, List.getElem_map]
        have hsub : (geIndices Δ (tc.branchPath i)).length - 1 - 1 + 1 =
            (geIndices Δ (tc.branchPath i)).length - 1 := by omega
        have hlast_get : (geIndices Δ (tc.branchPath i)).getLast hne_i =
            (geIndices Δ (tc.branchPath i))[(geIndices Δ (tc.branchPath i)).length - 1]'(by
              omega) :=
          List.getLast_eq_getElem hne_i
        congr 1
        simpa [hsub] using congrArg Fin.val hlast_get.symm
      exact hgl.symm
  · -- `holonomy`
    intro i
    dsimp only
    have hne_i := (hbp_props i).1
    have hlen_bp := tc.length_branchPath i
    have hlen_pre := length_branchPrefix tc i
    have hbranch_fold :
        (survivingBranch tc Δ i).foldl (fun acc s ↦ acc.trans (chainEquiv tc Δ hbij s))
            (Equiv.refl A) =
          (pathEquiv tc hbij (branchPrefix tc i) (branchPrefix_noncentral tc i)
            ((geIndices Δ (tc.branchPath i)).head hne_i).val
            ((hbp_props i).2.1 _ (List.head_mem hne_i))).symm.trans
            (pathEquiv tc hbij (branchPrefix tc i) (branchPrefix_noncentral tc i)
              ((geIndices Δ (tc.branchPath i)).getLast hne_i).val
              ((hbp_props i).2.1 _ (List.getLast_mem hne_i))) := by
      have hmap_att : survivingBranch tc Δ i =
          ((geIndices Δ (tc.branchPath i)).tail.attach.map fun k ↦
            (branchPrefix tc i)[k.val.val]'((hbp_props i).2.1 k.val
              (List.mem_of_mem_tail k.property))) := by
        rw [survivingBranch_eq, geSources_eq_map]
        rw [← List.map_tail]
        apply List.ext_getElem (by simp)
        intro idx h₁ h₂
        simp only [List.getElem_map, List.getElem_attach]
        exact (branchPrefix_getElem tc i _).symm
      rw [hmap_att]
      apply foldl_chainEquiv_valid tc Δ hbij (branchPrefix tc i) (branchPrefix_noncentral tc i)
        (branchPrefix_pred tc i) (geIndices Δ (tc.branchPath i)) hne_i (hbp_props i).2.1
        (fun a ha ↦ List.pairwise_iff_getElem.mp (pairwise_lt_geIndices Δ (tc.branchPath i)) a
          (a + 1) (by omega) ha (by omega))
      intro a ha
      refine ⟨?_, ?_⟩
      · rw [branchPrefix_getElem tc i _, branchPrefix_getElem tc i _]
        exact (mem_geIndices_iff Δ (tc.branchPath i)
          ((geIndices Δ (tc.branchPath i))[a]'(by omega))).mp (List.getElem_mem (by omega))
      · intro m hm
        rw [branchPrefix_getElem tc i _, branchPrefix_getElem tc i _]
        exact lt_between_geIndices Δ ha (by omega) hm.2
    have hcent_eq := (centralSrc_and_centralEquiv_eq_getLast tc Δ htan hbij i).2
    by_cases hgt_emp : geIndices Δ tc.tangent = []
    · have htail_nil : survivingTangentTail tc Δ = [] := by
        simp [survivingTangentTail_eq, geSources_eq_map, hgt_emp]
      have h0_not : ¬ 0 < (survivingTangentTail tc Δ).length := by simp [htail_nil]
      have hstart_eq :
          (if h : 0 < (survivingTangentTail tc Δ).length then
            chainEquiv tc Δ hbij (backSource tc Δ ((survivingTangentTail tc Δ)[0]'h))
          else if hb : 0 < (survivingBranch tc Δ i).length then
            chainEquiv tc Δ hbij (backSource tc Δ ((survivingBranch tc Δ i)[0]'hb))
          else
            chainEquiv tc Δ hbij (centralSrc tc Δ i)) =
          chainEquiv tc Δ hbij
            ((tc.branchPath i)[((geIndices Δ (tc.branchPath i)).head hne_i).val]'(by
              have := ((geIndices Δ (tc.branchPath i)).head hne_i).isLt; omega)) := by
        simp only [h0_not, ↓reduceDIte]
        split_ifs with hb
        · have hlen_i : 1 < (geIndices Δ (tc.branchPath i)).length := by
            rw [survivingBranch_eq, geSources_eq_map] at hb
            simp [List.length_tail] at hb; omega
          have h0_eq : (survivingBranch tc Δ i)[0]'hb =
              (tc.branchPath i)[((geIndices Δ (tc.branchPath i))[1]'hlen_i).val]'(by
                have := ((geIndices Δ (tc.branchPath i))[1]'hlen_i).isLt; omega) := by
            simp [survivingBranch_eq, geSources_eq_map, List.getElem_tail]
          have hbs0 := ((hbp_props i).2.2 0 hlen_i).2
          rw [h0_eq, hbs0]
          congr 2
          exact congrArg Fin.val (List.head_eq_getElem hne_i).symm
        · have hlen1 : (geIndices Δ (tc.branchPath i)).length = 1 := by
            rw [survivingBranch_eq, geSources_eq_map] at hb
            have hpos := List.length_pos_of_ne_nil hne_i
            simp [List.length_tail] at hb; omega
          have hhl : (geIndices Δ (tc.branchPath i)).getLast hne_i =
              (geIndices Δ (tc.branchPath i)).head hne_i := by
            rw [List.getLast_eq_getElem, List.head_eq_getElem]; congr 1; omega
          rw [(centralSrc_and_centralEquiv_eq_getLast tc Δ htan hbij i).1]
          simp only [hhl]
      have hhead_ce : chainEquiv tc Δ hbij
          ((tc.branchPath i)[((geIndices Δ (tc.branchPath i)).head hne_i).val]'(by
            have := ((geIndices Δ (tc.branchPath i)).head hne_i).isLt; omega)) =
          (pathEquiv tc hbij tc.tangent (tangent_noncentral tc) (tc.tangent.length - 1)
            (by have := List.length_pos_of_ne_nil tc.tangent_nonempty; omega)).trans
            (pathEquiv tc hbij (branchPrefix tc i) (branchPrefix_noncentral tc i)
              ((geIndices Δ (tc.branchPath i)).head hne_i).val
              ((hbp_props i).2.1 _ (List.head_mem hne_i))) := by
        have htend := tangentEnd_isCentralDup_of_geIndices_nil tc Δ hbij hgt_emp
        have h0_dup : IsCentralDup tc Δ ((branchPrefix tc i)[0]'(by omega)) := by
          simpa [branchPrefix_eq] using htend.1
        have hhead_lt : ((geIndices Δ (tc.branchPath i)).head hne_i).val <
            (branchPrefix tc i).length :=
          (hbp_props i).2.1 _ (List.head_mem hne_i)
        have hlt_pre : ∀ m (hm : 0 ≤ m ∧ m < ((geIndices Δ (tc.branchPath i)).head hne_i).val),
            Δ.blockIdx ((branchPrefix tc i)[m]'(by omega)) <
              Δ.blockIdx ((branchPrefix tc i)[m + 1]'(by omega)) := by
          intro m hm
          rw [branchPrefix_getElem tc i (by omega), branchPrefix_getElem tc i (by omega)]
          exact lt_before_geIndices_head Δ hne_i hm.2
        have hch := (isCentralDup_along_ltChain tc Δ hbij (branchPrefix tc i)
          (branchPrefix_noncentral tc i) (branchPrefix_pred tc i) (Nat.zero_le _) hhead_lt
          h0_dup hlt_pre).2
        rw [branchPrefix_getElem tc i hhead_lt] at hch
        rw [← hch]
        have h0_te : (branchPrefix tc i)[0]'(by omega) = tc.tangentEnd := rfl
        rw [h0_te, htend.2]
        ext t; simp
      rw [hstart_eq, hhead_ce, htail_nil, List.foldl_nil, hbranch_fold, hcent_eq]
      rw [cyclePathEquiv_eq]
      ext t; simp
    · have hprops := htan_ne_props hgt_emp
      have htail_pos : 0 < (survivingTangentTail tc Δ).length := by rw [hprops.1]; simp
      have hhead_zero := geIndices_branchPath_head_zero tc Δ htan hgt_emp i
      simp only [htail_pos, ↓reduceDIte]
      rw [hprops.2.2.2.2.1 htail_pos, hprops.2.2.1, hprops.2.2.2.2.2.2.2,
        hbranch_fold, hcent_eq]
      rw [cyclePathEquiv_eq]
      ext t
      simp [hhead_zero]

/-! ### Global source classification for all non-central-duplicate vertices -/

/-- Every `≥`-edge source `(p, q)` of `tc` with `q ≠ tc.central` belongs either to
`survivingNonCentral tc Δ` or to `IsCentralDup tc Δ`. -/
private theorem ge_edge_source_mem_surviving_or_dup {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbij : tc.IsNonCentralBijective)
    {p q : S} (hq : q ≠ tc.central) (hpq : (interactionDigraph F).Adj p q)
    (hge : Δ.blockIdx q ≤ Δ.blockIdx p) :
    p ∈ survivingNonCentral tc Δ ∨ IsCentralDup tc Δ p := by
  have hadj := (tc.adj_iff_branchPath p q).mp hpq
  simp only [pathEdge_iff] at hadj
  rcases hadj with ⟨k, hk, rfl, rfl⟩ | ⟨i, k, hk, rfl, rfl⟩
  · -- Edge along `tc.tangent`:
    have hk_mem : (⟨k, by omega⟩ : Fin (tc.tangent.length - 1)) ∈ geIndices Δ tc.tangent := by
      rw [mem_geIndices_iff]; exact hge
    have hne_t : geIndices Δ tc.tangent ≠ [] := List.ne_nil_of_mem hk_mem
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk_mem
    cases idx with
    | zero =>
      right
      have hhead : (geIndices Δ tc.tangent).head hne_t = ⟨k, by omega⟩ := by
        rw [List.head_eq_getElem, hget]
      have h0_dup : IsCentralDup tc Δ
          (tc.tangent[0]'(List.length_pos_of_ne_nil tc.tangent_nonempty)) := by
        rw [(List.head_eq_getElem tc.tangent_nonempty).symm]; exact IsCentralDup.central
      exact (isCentralDup_along_ltChain tc Δ hbij tc.tangent (tangent_noncentral tc)
        (tangent_pred tc) (Nat.zero_le k) (by omega) h0_dup
        (fun m hm ↦ lt_before_geIndices_head Δ hne_t (by rw [hhead]; exact hm.2))).1
    | succ idx' =>
      left
      have hmem_tail : tc.tangent[k]'(by omega) ∈ (geSources Δ tc.tangent).tail := by
        rw [geSources_eq_map]
        rw [← List.map_tail, List.mem_map]
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        rw [← hget]
        have hlt_tail : idx' < (geIndices Δ tc.tangent).tail.length := by
          rw [List.length_tail]; omega
        rw [← List.getElem_tail (i := idx') (h := hlt_tail)]
        exact List.getElem_mem hlt_tail
      have hgs_ne : geSources Δ tc.tangent ≠ [] := by rw [ne_eq, geSources_eq_nil_iff]; exact hne_t
      rw [survivingNonCentral_eq, survivingTangentTail_eq]
      simp only [Finset.mem_union, List.mem_toFinset, hgs_ne, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inl hmem_tail)
  · -- Edge along `tc.branchPath i` with `q ≠ tc.central`:
    have hlen_bp := tc.length_branchPath i
    have hlen_pre := length_branchPrefix tc i
    have hk_lt_b : k < (tc.branches i).length := by
      by_contra hge_b
      have hkeq : k = (tc.branches i).length := by omega
      apply hq
      have hlast := tc.branchPath_getElem_last i
      simpa [hkeq] using hlast
    have hk_mem : (⟨k, by omega⟩ : Fin ((tc.branchPath i).length - 1)) ∈
        geIndices Δ (tc.branchPath i) := by
      rw [mem_geIndices_iff]; exact hge
    have hne_i : geIndices Δ (tc.branchPath i) ≠ [] := List.ne_nil_of_mem hk_mem
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk_mem
    cases idx with
    | zero =>
      by_cases hgt_emp : geIndices Δ tc.tangent = []
      · right
        have htend_dup := (tangentEnd_isCentralDup_of_geIndices_nil tc Δ hbij hgt_emp).1
        have hhead : (geIndices Δ (tc.branchPath i)).head hne_i = ⟨k, by omega⟩ := by
          rw [List.head_eq_getElem, hget]
        have hk_lt_bp : k < (branchPrefix tc i).length := by omega
        have h0_dup_bp : IsCentralDup tc Δ ((branchPrefix tc i)[0]'(by omega)) := by
          simpa [branchPrefix_eq] using htend_dup
        have hlt_pre : ∀ m (hm : 0 ≤ m ∧ m < k),
            Δ.blockIdx ((branchPrefix tc i)[m]'(by omega)) <
              Δ.blockIdx ((branchPrefix tc i)[m + 1]'(by omega)) := by
          intro m hm
          rw [branchPrefix_getElem tc i (by omega), branchPrefix_getElem tc i (by omega)]
          exact lt_before_geIndices_head Δ hne_i (by rw [hhead]; exact hm.2)
        have hdup := (isCentralDup_along_ltChain tc Δ hbij (branchPrefix tc i)
          (branchPrefix_noncentral tc i) (branchPrefix_pred tc i) (Nat.zero_le k) hk_lt_bp
          h0_dup_bp hlt_pre).1
        rwa [branchPrefix_getElem tc i hk_lt_bp] at hdup
      · left
        have hhead0 := geIndices_branchPath_head_zero tc Δ htan hgt_emp i
        have hk0 : k = 0 := by
          rw [List.head_eq_getElem, hget] at hhead0
          exact hhead0
        have hgs_ne : geSources Δ tc.tangent ≠ [] := by
          rw [ne_eq, geSources_eq_nil_iff]; exact hgt_emp
        rw [survivingNonCentral_eq, survivingTangentTail_eq]
        simp only [Finset.mem_union, List.mem_toFinset, hgs_ne, ↓reduceIte, List.mem_append,
          List.mem_singleton, hk0, tc.branchPath_getElem_zero i]
        exact Or.inl (Or.inr trivial)
    | succ idx' =>
      left
      have hmem_sb : (tc.branchPath i)[k]'(by omega) ∈ survivingBranch tc Δ i := by
        rw [survivingBranch_eq, geSources_eq_map]
        rw [← List.map_tail, List.mem_map]
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        rw [← hget]
        have hlt_tail : idx' < (geIndices Δ (tc.branchPath i)).tail.length := by
          rw [List.length_tail]; omega
        rw [← List.getElem_tail (i := idx') (h := hlt_tail)]
        exact List.getElem_mem hlt_tail
      rw [survivingNonCentral_eq]
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨i, hmem_sb⟩

/-- Under (H1)–(H2), EVERY non-`CentralDup` vertex `w : S` (whether surviving or dead!) has
`backSource tc Δ w ∈ survivingNonCentral tc Δ ∨ IsCentralDup tc Δ (backSource tc Δ w)`. -/
theorem backSource_mem_surviving_or_dup {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbij : tc.IsNonCentralBijective)
    {w : S} (hnd : ¬ IsCentralDup tc Δ w) :
    backSource tc Δ w ∈ survivingNonCentral tc Δ ∨ IsCentralDup tc Δ (backSource tc Δ w) := by
  have haux : ∀ k (v : S), Δ.blockIdx v = k → ¬ IsCentralDup tc Δ v →
      backSource tc Δ v ∈ survivingNonCentral tc Δ ∨ IsCentralDup tc Δ (backSource tc Δ v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hvk hndv
      have hvne : v ≠ tc.central := fun h ↦ hndv (h ▸ IsCentralDup.central)
      by_cases hlt : Δ.blockIdx (tc.uniquePred v hvne) < Δ.blockIdx v
      · have hndp : ¬ IsCentralDup tc Δ (tc.uniquePred v hvne) :=
          fun hp ↦ hndv (IsCentralDup.step hvne hlt hp)
        rw [backSource_of_lt tc Δ hvne hlt]
        exact ih (Δ.blockIdx (tc.uniquePred v hvne)) (by omega) _ rfl hndp
      · have hge : Δ.blockIdx v ≤ Δ.blockIdx (tc.uniquePred v hvne) := by omega
        rw [backSource_of_ge tc Δ hvne hge]
        have hadj : (interactionDigraph F).Adj (tc.uniquePred v hvne) v := by
          rw [interactionDigraph_adj, tc.influences_noncentral_iff hvne]
        exact ge_edge_source_mem_surviving_or_dup tc Δ htan hbij hvne hadj hge
  exact haux (Δ.blockIdx w) w rfl hnd

/-- Every `centralSrc tc Δ i` lies in `survivingNonCentral tc Δ ∨ IsCentralDup tc Δ`. -/
theorem centralSrc_mem_surviving_or_dup {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    {hbij : tc.IsNonCentralBijective} (spec : ContractedSpec tc Δ hbij)
    (i : Fin tc.numCycles) :
    centralSrc tc Δ i ∈ survivingNonCentral tc Δ ∨ IsCentralDup tc Δ (centralSrc tc Δ i) := by
  have hc := spec.centralSrc_spec i
  split_ifs at hc with hb ht
  · exact Or.inr hc
  · rw [hc]
    left
    rw [survivingNonCentral_eq]
    simp only [Finset.mem_union, List.mem_toFinset]
    exact Or.inl (List.getLast_mem ht)
  · rw [hc]
    left
    rw [survivingNonCentral_eq]
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, List.getLast_mem hb⟩

/-- When `tc.numCycles = 1`, there is a UNIQUE `IsCentralDup` vertex `s₀ : S` that can appear as
`backSource tc Δ w` (for any non-`CentralDup` `w`) or as `centralSrc tc Δ i`. -/
theorem exists_unique_centralDup_source_of_one {S : Type u} {A : Type v} [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F) (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbij : tc.IsNonCentralBijective) (spec : ContractedSpec tc Δ hbij)
    (hk1 : tc.numCycles = 1) :
    ∃ s₀ : S, IsCentralDup tc Δ s₀ ∧
      (∀ w : S, ¬ IsCentralDup tc Δ w → IsCentralDup tc Δ (backSource tc Δ w) →
        backSource tc Δ w = s₀) ∧
      (∀ i : Fin tc.numCycles, IsCentralDup tc Δ (centralSrc tc Δ i) →
        centralSrc tc Δ i = s₀) := by
  let i0 : Fin tc.numCycles := ⟨0, tc.numCycles_pos⟩
  have hi_eq : ∀ i : Fin tc.numCycles, i = i0 := fun i ↦ by ext; have := i.isLt; omega
  have hge_edge_eq : ∀ (s₀ : S),
      (∀ {p q : S}, q ≠ tc.central → (interactionDigraph F).Adj p q →
        Δ.blockIdx q ≤ Δ.blockIdx p → IsCentralDup tc Δ p → p = s₀) →
      (∀ w : S, ¬ IsCentralDup tc Δ w → IsCentralDup tc Δ (backSource tc Δ w) →
        backSource tc Δ w = s₀) := by
    intro s₀ hstep w hnd hdup_bs
    have haux : ∀ k (v : S), Δ.blockIdx v = k → ¬ IsCentralDup tc Δ v →
        IsCentralDup tc Δ (backSource tc Δ v) → backSource tc Δ v = s₀ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro v hvk hndv hdupv
        have hvne : v ≠ tc.central := fun h ↦ hndv (h ▸ IsCentralDup.central)
        by_cases hlt : Δ.blockIdx (tc.uniquePred v hvne) < Δ.blockIdx v
        · have hndp : ¬ IsCentralDup tc Δ (tc.uniquePred v hvne) :=
            fun hp ↦ hndv (IsCentralDup.step hvne hlt hp)
          rw [backSource_of_lt tc Δ hvne hlt] at hdupv ⊢
          exact ih (Δ.blockIdx (tc.uniquePred v hvne)) (by omega) _ rfl hndp hdupv
        · have hge : Δ.blockIdx v ≤ Δ.blockIdx (tc.uniquePred v hvne) := by omega
          rw [backSource_of_ge tc Δ hvne hge] at hdupv ⊢
          have hadj : (interactionDigraph F).Adj (tc.uniquePred v hvne) v := by
            rw [interactionDigraph_adj, tc.influences_noncentral_iff hvne]
          exact hstep hvne hadj hge hdupv
    exact haux (Δ.blockIdx w) w rfl hnd hdup_bs
  by_cases hgt_emp : geIndices Δ tc.tangent = []
  · have hne_0 := geIndices_branchPath_ne_nil tc Δ htan i0
    have hlen_bp := tc.length_branchPath i0
    have hlen_pre := length_branchPrefix tc i0
    let k₀ := (geIndices Δ (tc.branchPath i0)).head hne_0
    let s₀ := (tc.branchPath i0)[k₀.val]'(by have := k₀.isLt; omega)
    have hs₀_dup : IsCentralDup tc Δ s₀ := by
      have htend_dup := (tangentEnd_isCentralDup_of_geIndices_nil tc Δ hbij hgt_emp).1
      have hk₀_lt : k₀.val < (branchPrefix tc i0).length := by have := k₀.isLt; omega
      have h0_dup_bp : IsCentralDup tc Δ ((branchPrefix tc i0)[0]'(by omega)) := by
        simpa [branchPrefix_eq] using htend_dup
      have hlt_pre : ∀ m (hm : 0 ≤ m ∧ m < k₀.val),
          Δ.blockIdx ((branchPrefix tc i0)[m]'(by omega)) <
            Δ.blockIdx ((branchPrefix tc i0)[m + 1]'(by omega)) := by
        intro m hm
        rw [branchPrefix_getElem tc i0 (by omega), branchPrefix_getElem tc i0 (by omega)]
        exact lt_before_geIndices_head Δ hne_0 hm.2
      have h := (isCentralDup_along_ltChain tc Δ hbij (branchPrefix tc i0)
        (branchPrefix_noncentral tc i0) (branchPrefix_pred tc i0) (Nat.zero_le _) hk₀_lt
        h0_dup_bp hlt_pre).1
      rwa [branchPrefix_getElem tc i0 hk₀_lt] at h
    refine ⟨s₀, hs₀_dup, hge_edge_eq s₀ ?_, ?_⟩
    · intro p q hq hpq hge hp_dup
      have hadj := (tc.adj_iff_branchPath p q).mp hpq
      simp only [pathEdge_iff] at hadj
      rcases hadj with ⟨k, hk, rfl, rfl⟩ | ⟨i, k, hk, rfl, rfl⟩
      · exfalso
        have hmem : (⟨k, by omega⟩ : Fin (tc.tangent.length - 1)) ∈ geIndices Δ tc.tangent := by
          rw [mem_geIndices_iff]; exact hge
        rw [hgt_emp] at hmem; simp at hmem
      · have hi0 := hi_eq i; subst hi0
        have hk_mem : (⟨k, by omega⟩ : Fin ((tc.branchPath i0).length - 1)) ∈
            geIndices Δ (tc.branchPath i0) := by
          rw [mem_geIndices_iff]; exact hge
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk_mem
        cases idx with
        | zero =>
          have hhead : (geIndices Δ (tc.branchPath i0)).head hne_0 = ⟨k, by omega⟩ := by
            rw [List.head_eq_getElem, hget]
          simp [s₀, k₀, hhead]
        | succ idx' =>
          exfalso
          apply spec.not_dup_surviving _ _ hp_dup
          rw [survivingNonCentral_eq]
          simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ,
            true_and]
          right; refine ⟨i0, ?_⟩
          rw [survivingBranch_eq, geSources_eq_map]
          rw [← List.map_tail, List.mem_map]
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          rw [← hget]
          have hlt_tail : idx' < (geIndices Δ (tc.branchPath i0)).tail.length := by
            rw [List.length_tail]; omega
          rw [← List.getElem_tail (i := idx') (h := hlt_tail)]
          exact List.getElem_mem hlt_tail
    · intro i hdup_cs
      have hi0 := hi_eq i; subst hi0
      rw [(centralSrc_and_centralEquiv_eq_getLast tc Δ htan hbij i0).1] at hdup_cs ⊢
      have hlen1 : (geIndices Δ (tc.branchPath i0)).length = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ (geIndices Δ (tc.branchPath i0)).length := by
          have := List.length_pos_of_ne_nil hne_0; omega
        apply spec.not_dup_surviving _ _ hdup_cs
        rw [survivingNonCentral_eq]
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        right; refine ⟨i0, ?_⟩
        rw [survivingBranch_eq, geSources_eq_map]
        rw [← List.map_tail, List.mem_map]
        refine ⟨(geIndices Δ (tc.branchPath i0)).getLast hne_0, ?_, rfl⟩
        have hlast_eq : (geIndices Δ (tc.branchPath i0)).getLast hne_0 =
            (geIndices Δ (tc.branchPath i0))[(geIndices Δ (tc.branchPath i0)).length - 1]'(by
              omega) :=
          List.getLast_eq_getElem hne_0
        have hlt_tail : (geIndices Δ (tc.branchPath i0)).length - 2 <
            (geIndices Δ (tc.branchPath i0)).tail.length := by
          rw [List.length_tail]; omega
        have hsub : (geIndices Δ (tc.branchPath i0)).length - 2 + 1 =
            (geIndices Δ (tc.branchPath i0)).length - 1 := by omega
        have hmem_t : (geIndices Δ (tc.branchPath i0)).tail[
            (geIndices Δ (tc.branchPath i0)).length - 2]'hlt_tail ∈
            (geIndices Δ (tc.branchPath i0)).tail := List.getElem_mem hlt_tail
        rw [List.getElem_tail] at hmem_t
        simpa [hlast_eq, hsub] using hmem_t
      have hhl : (geIndices Δ (tc.branchPath i0)).getLast hne_0 =
          (geIndices Δ (tc.branchPath i0)).head hne_0 := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem]; congr 1; omega
      simp only [s₀, k₀, hhl]
  · let k₀ := (geIndices Δ tc.tangent).head hgt_emp
    let s₀ := tc.tangent[k₀.val]'(by have := k₀.isLt; omega)
    have hs₀_dup : IsCentralDup tc Δ s₀ := by
      have h0_dup : IsCentralDup tc Δ
          (tc.tangent[0]'(List.length_pos_of_ne_nil tc.tangent_nonempty)) := by
        rw [(List.head_eq_getElem tc.tangent_nonempty).symm]; exact IsCentralDup.central
      exact (isCentralDup_along_ltChain tc Δ hbij tc.tangent (tangent_noncentral tc)
        (tangent_pred tc) (Nat.zero_le _) (by have := k₀.isLt; omega) h0_dup
        (fun m hm ↦ lt_before_geIndices_head Δ hgt_emp hm.2)).1
    have htail_ne : survivingTangentTail tc Δ ≠ [] := by
      have hgs_ne : geSources Δ tc.tangent ≠ [] := by
        rw [ne_eq, geSources_eq_nil_iff]; exact hgt_emp
      rw [survivingTangentTail_eq]; simp [hgs_ne]
    refine ⟨s₀, hs₀_dup, hge_edge_eq s₀ ?_, ?_⟩
    · intro p q hq hpq hge hp_dup
      have hadj := (tc.adj_iff_branchPath p q).mp hpq
      simp only [pathEdge_iff] at hadj
      rcases hadj with ⟨k, hk, rfl, rfl⟩ | ⟨i, k, hk, rfl, rfl⟩
      · have hk_mem : (⟨k, by omega⟩ : Fin (tc.tangent.length - 1)) ∈ geIndices Δ tc.tangent := by
          rw [mem_geIndices_iff]; exact hge
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk_mem
        cases idx with
        | zero =>
          have hhead : (geIndices Δ tc.tangent).head hgt_emp = ⟨k, by omega⟩ := by
            rw [List.head_eq_getElem, hget]
          simp [s₀, k₀, hhead]
        | succ idx' =>
          exfalso
          apply spec.not_dup_surviving _ _ hp_dup
          have hgs_ne : geSources Δ tc.tangent ≠ [] := by
            rw [ne_eq, geSources_eq_nil_iff]; exact hgt_emp
          rw [survivingNonCentral_eq, survivingTangentTail_eq]
          simp only [Finset.mem_union, List.mem_toFinset, hgs_ne, ↓reduceIte, List.mem_append]
          left; left
          rw [geSources_eq_map]
          rw [← List.map_tail, List.mem_map]
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          rw [← hget]
          have hlt_tail : idx' < (geIndices Δ tc.tangent).tail.length := by
            rw [List.length_tail]; omega
          rw [← List.getElem_tail (i := idx') (h := hlt_tail)]
          exact List.getElem_mem hlt_tail
      · exfalso
        have hk_mem : (⟨k, by omega⟩ : Fin ((tc.branchPath i).length - 1)) ∈
            geIndices Δ (tc.branchPath i) := by
          rw [mem_geIndices_iff]; exact hge
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk_mem
        cases idx with
        | zero =>
          have hhead0 := geIndices_branchPath_head_zero tc Δ htan hgt_emp i
          have hk0 : k = 0 := by rw [List.head_eq_getElem, hget] at hhead0; exact hhead0
          apply spec.not_dup_surviving _ _ hp_dup
          have hgs_ne : geSources Δ tc.tangent ≠ [] := by
            rw [ne_eq, geSources_eq_nil_iff]; exact hgt_emp
          rw [survivingNonCentral_eq, survivingTangentTail_eq]
          simp only [Finset.mem_union, List.mem_toFinset, hgs_ne, ↓reduceIte, List.mem_append,
            List.mem_singleton, hk0, tc.branchPath_getElem_zero i]
          exact Or.inl (Or.inr trivial)
        | succ idx' =>
          apply spec.not_dup_surviving _ _ hp_dup
          rw [survivingNonCentral_eq]
          simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ,
            true_and]
          right; refine ⟨i, ?_⟩
          rw [survivingBranch_eq, geSources_eq_map]
          rw [← List.map_tail, List.mem_map]
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          rw [← hget]
          have hlt_tail : idx' < (geIndices Δ (tc.branchPath i)).tail.length := by
            rw [List.length_tail]; omega
          rw [← List.getElem_tail (i := idx') (h := hlt_tail)]
          exact List.getElem_mem hlt_tail
    · intro i hdup_cs
      exfalso
      have hc := spec.centralSrc_spec i
      by_cases hb : survivingBranch tc Δ i = []
      · simp only [hb, ↓reduceDIte, htail_ne] at hc
        apply spec.not_dup_surviving (centralSrc tc Δ i) _ hdup_cs
        rw [hc]
        rw [survivingNonCentral_eq]
        simp only [Finset.mem_union, List.mem_toFinset]
        exact Or.inl (List.getLast_mem htail_ne)
      · simp only [hb, ↓reduceDIte] at hc
        apply spec.not_dup_surviving (centralSrc tc Δ i) _ hdup_cs
        rw [hc]
        rw [survivingNonCentral_eq]
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        exact Or.inr ⟨i, List.getLast_mem hb⟩

end Papers.arxiv_2304_13550

end
