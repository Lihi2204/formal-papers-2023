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

public import Papers.arxiv_2304_13550.TangentialCycleInv

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Tangential Cycle Size Reduction under Algorithm 3 (Section 4.1, Theorem 3)

This module formalizes the sharp repaired Theorem 3 (,
`main.tex:1012-1078`) of Pacôme Perrotin and Sylvain Sené, *Turning block-sequential automata
networks into smaller parallel networks with isomorphic limit dynamics* (`arXiv:2304.13550`).

As shown by the compiling counterexamples in `TangentialCycleCounterexamples.lean`, the literal
statement of Theorem 3 requires three sharp structural conditions (all satisfied automatically in
the paper's primary setting of Boolean tangential cycles with zero-length tangent and at most one
reduced unit cycle, including Figure 4 and non-degenerate disjunctive double cycles):

1. Either the entire tangent consists of `<`-edges (`tc.tangentLtCount Δ = tc.tangentLength`,
   automatic when `tc.tangentLength = 0`), or no `<`-edge leaves `tc.tangentEnd`.
2. Every non-central local function is bijective in its unique input (`tc.IsNonCentralBijective`)
   and the central local function is surjective onto `A` (both automatic for Boolean networks
   `A = Bool`).
3. At most one cycle reduces to the bare reduced tangent length (`tc.branchLtCount Δ i =
   (tc.branches i).length` for at most one `i`), preventing two branches from colliding on the
   same edge `tangentEnd' → central'`.

## Main results

* `theorem_size_reduction`: Under the three sharp conditions above, every Algorithm 3 normal form
  `N'` reached from `parallelize F Δ` satisfies `N'.carrier.card + ltEdgeCount F Δ = Fintype.card S`
  (exact size reduction equal to the number of `<`-edges), has parallel limit dynamics isomorphic
  to `F_Δ`, and carries a `TangentialCycle N'.net` structure with reduced tangent length
  `tc.tangentLength - tc.tangentLtCount Δ`, reduced cycle lengths
  `tc.cycleLength i - tc.cycleLtCount Δ i`, and preserved cycle-holonomy bijections.
* `theorem_size_reduction_bool_zero_tangent`: Clean specialization to Boolean tangential cycles
  with zero-length tangent (requiring only that at most one cycle reduces to length `1`).
-/

public section

namespace Papers.arxiv_2304_13550

universe u v

/-! ### `PathEdge` structural helpers -/

private theorem pathEdge_mem_tail_right {T : Type u} {a : T} {rest : List T} {u v : T}
    (h : PathEdge (a :: rest) u v) : v ∈ rest := by
  rcases (pathEdge_iff _ _ _).mp h with ⟨i, hi, _, rfl⟩
  exact List.getElem_mem (by simp at hi; omega)

private theorem not_pathEdge_head {T : Type u} {L : List T} (hnd : L.Nodup) (hne : L ≠ [])
    (u : T) : ¬ PathEdge L u (L.head hne) := by
  intro h
  rcases (pathEdge_iff _ _ _).mp h with ⟨i, hi, _, hv⟩
  have h0 : L[0]'(List.length_pos_of_ne_nil hne) = L.head hne := (List.head_eq_getElem hne).symm
  have := (List.Nodup.getElem_inj_iff hnd).mp (hv.trans h0.symm)
  omega

private theorem pathEdge_getElem_succ_iff {T : Type u} {L : List T} (hnd : L.Nodup)
    {j : ℕ} (hj : j + 1 < L.length) (u : T) :
    PathEdge L u (L[j + 1]'hj) ↔ u = L[j]'(by omega) := by
  rw [pathEdge_iff]
  constructor
  · rintro ⟨i, hi, rfl, hv⟩
    have hij : i + 1 = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp hv
    have heq : i = j := by omega
    subst heq
    rfl
  · rintro rfl
    exact ⟨j, hj, rfl, rfl⟩

private theorem pathEdge_branch_last_iff {T : Type u} (a c : T) (B : List T)
    (hnd : (B ++ [c]).Nodup) (u : T) :
    PathEdge (a :: B ++ [c]) u c ↔ u = (a :: B).getLast (List.cons_ne_nil a B) := by
  rw [pathEdge_iff]
  constructor
  · rintro ⟨i, hi, rfl, hv⟩
    have hi_lt : i < (B ++ [c]).length := by simp at hi ⊢; omega
    have hget : (a :: B ++ [c])[i + 1]'hi = (B ++ [c])[i]'hi_lt := by simp
    have hclast : (B ++ [c])[B.length]'(by simp) = c := by simp
    have hv' : (B ++ [c])[i]'hi_lt = (B ++ [c])[B.length]'(by simp) :=
      hget.symm.trans (hv.trans hclast.symm)
    have hieq : i = B.length := (List.Nodup.getElem_inj_iff hnd).mp hv'
    subst hieq
    have hgl : (a :: B).getLast (List.cons_ne_nil a B) = (a :: B)[B.length]'(by simp) := by
      rw [List.getLast_eq_getElem]; simp
    rw [hgl]
    change ((a :: B) ++ [c])[B.length]'(by simp; omega) = (a :: B)[B.length]'(by simp)
    exact List.getElem_append_left (by simp)
  · rintro rfl
    refine ⟨B.length, by simp, ?_, by simp⟩
    have hgl : (a :: B).getLast (List.cons_ne_nil a B) = (a :: B)[B.length]'(by simp) := by
      rw [List.getLast_eq_getElem]; simp
    rw [hgl]
    change ((a :: B) ++ [c])[B.length]'(by simp; omega) = (a :: B)[B.length]'(by simp)
    exact List.getElem_append_left (by simp)

private theorem pathEdge_branch_elem_iff {T : Type u} (a c : T) (B : List T)
    (hnd : (B ++ [c]).Nodup) {j : ℕ} (hj : j < B.length) (u : T) :
    PathEdge (a :: B ++ [c]) u (B[j]'hj) ↔ u = (a :: B)[j]'(by simp; omega) := by
  rw [pathEdge_iff]
  constructor
  · rintro ⟨i, hi, rfl, hv⟩
    have hi_lt : i < (B ++ [c]).length := by simp at hi ⊢; omega
    have hj_lt : j < (B ++ [c]).length := by simp; omega
    have hget1 : (a :: B ++ [c])[i + 1]'hi = (B ++ [c])[i]'hi_lt := by simp
    have hget2 : (B ++ [c])[j]'hj_lt = B[j]'hj := List.getElem_append_left hj
    have hv' : (B ++ [c])[i]'hi_lt = (B ++ [c])[j]'hj_lt :=
      hget1.symm.trans (hv.trans hget2.symm)
    have hieq : i = j := (List.Nodup.getElem_inj_iff hnd).mp hv'
    subst hieq
    change ((a :: B) ++ [c])[i]'(by simp; omega) = (a :: B)[i]'(by simp; omega)
    exact List.getElem_append_left (by simp; omega)
  · rintro rfl
    refine ⟨j, by simp; omega, ?_, ?_⟩
    · change ((a :: B) ++ [c])[j]'(by simp; omega) = (a :: B)[j]'(by simp; omega)
      exact List.getElem_append_left (by simp; omega)
    · simp [List.getElem_append_left hj]

/-! ### **Theorem 3** -/

/-- **Theorem 3 (Repaired, Full Generality)** (,
`main.tex:1012-1078`): Let `F` be a tangential cycle and `Δ` a block-sequential update schedule
satisfying the three sharp hypotheses:
1. either all tangent edges are `<`-edges (`tc.tangentLtCount Δ = tc.tangentLength`) or no
   `<`-edge leaves `tc.tangentEnd`;
2. every non-central local function is bijective in its unique input (`tc.IsNonCentralBijective`)
   and the central local function is surjective onto `A` (both automatic for Boolean networks);
3. at most one branch has all its internal nodes eliminated (`tc.branchLtCount Δ i =
   (tc.branches i).length` for at most one `i`).

Then every Algorithm 3 normal form `N'` reached from `parallelize F Δ` satisfies:
* exact size reduction `N'.carrier.card + ltEdgeCount F Δ = Fintype.card S`;
* `LimitDynamicsIso (scheduleUpdate F Δ.blocks) N'.net`;
* there is a `TangentialCycle N'.net` structure `tc'` with `tc'.numCycles = tc.numCycles`,
  `tc'.tangentLength = tc.tangentLength - tc.tangentLtCount Δ`,
  `tc'.cycleLength = tc.cycleLength - tc.cycleLtCount Δ`, bijective non-central local maps, and
  explicit central-function / cycle-holonomy preservation. -/
theorem theorem_size_reduction {S : Type u} {A : Type v}
    [Fintype S] [Finite A] [Nontrivial A] [DecidableEq S]
    {F : AutomataNetwork S A} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S)
    (htan : tc.tangentLtCount Δ = tc.tangentLength ∨
      ∀ i : Fin tc.numCycles, Δ.blockIdx (tc.branchFirst i) ≤ Δ.blockIdx tc.tangentEnd)
    (hbij : tc.IsNonCentralBijective)
    (hsurj : Function.Surjective (fun x : S → A ↦ F x tc.central))
    (hbare : ∀ i j : Fin tc.numCycles,
      tc.branchLtCount Δ i = (tc.branches i).length →
      tc.branchLtCount Δ j = (tc.branches j).length → i = j)
    {N' : SubNetwork S A}
    (hreach : AlgoTCRedReach (SubNetwork.ofFull (parallelize F Δ)) N')
    (hnf : IsAlgoTCNormalForm N') :
    N'.carrier.card + ltEdgeCount F Δ = Fintype.card S ∧
    LimitDynamicsIso (scheduleUpdate F Δ.blocks) N'.net ∧
    ∃ (tc' : TangentialCycle N'.net) (hnum : tc'.numCycles = tc.numCycles)
      (hbij' : tc'.IsNonCentralBijective) (eCent : A ≃ A)
      (cEq : Fin tc.numCycles → (A ≃ A)),
      tc'.tangentLength = tc.tangentLength - tc.tangentLtCount Δ ∧
      (∀ i : Fin tc.numCycles,
        tc'.cycleLength (Fin.cast hnum.symm i) = tc.cycleLength i - tc.cycleLtCount Δ i) ∧
      (∀ (a₀ : A) (x : N'.carrier → A),
        N'.net x tc'.central = eCent (F (fun s ↦
          if h : ∃ i : Fin tc.numCycles, s = tc.branchLast i then
            cEq h.choose (x (tc'.branchLast (Fin.cast hnum.symm h.choose)))
          else a₀) tc.central)) ∧
      (∀ i : Fin tc.numCycles,
        eCent.trans ((cyclePathEquiv tc' hbij' (Fin.cast hnum.symm i)).trans (cEq i)) =
          cyclePathEquiv tc hbij i) := by
  classical
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have spec := build_contractedSpec tc Δ htan hbij
  have hinv := algoTCInv_reach tc Δ htan hbare spec hsurj
    (algoTCInv_init tc Δ htan spec a₀) hreach
  rcases hinv with ⟨hsub, hdup_ex, rep, hrep_dup, _hrep_self, hcent, hnoncent⟩
  have hnc_A : ∀ (e : A ≃ A), ∃ a₁ a₂ : A, e a₁ ≠ e a₂ := by
    intro e
    obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A
    exact ⟨a₁, a₂, fun h ↦ hne (e.injective h)⟩
  -- Step 1: Identify the UNIQUE alive `CentralDup` vertex `r` in normal form `N'`.
  have hex_uniq_dup : ∃ r : N'.carrier, IsCentralDup tc Δ r.val ∧
      ∀ u : N'.carrier, IsCentralDup tc Δ u.val → u = r := by
    by_cases hk : 2 ≤ tc.numCycles
    · obtain ⟨r, hr_dup⟩ := hdup_ex
      refine ⟨r, hr_dup, fun u hu ↦ ?_⟩
      by_contra hur
      have hmult_r : HasMultipleInNeighbors N'.net r := by
        have hinf := (algoTCInv_central_influences_and_surj tc Δ htan hbare spec hsurj hsub rep
          hrep_dup (hcent r hr_dup)).1
        have htinj := target_centralSrc_inj tc Δ htan hbare spec hsub rep hrep_dup
        let i0 : Fin tc.numCycles := ⟨0, by omega⟩
        let i1 : Fin tc.numCycles := ⟨1, by omega⟩
        have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        refine ⟨_, _, fun h ↦ hne01 (htinj h), (hinf _).mpr ⟨i0, rfl⟩, (hinf _).mpr ⟨i1, rfl⟩⟩
      let g : A → A := (chainEquiv tc Δ hbij r.val).symm.trans (chainEquiv tc Δ hbij u.val)
      have heq : ∀ x, N'.net x u = g (N'.net x r) := by
        intro x; rw [hcent u hu x, hcent r hr_dup x]; simp [g]
      exact (isAlgoTCNormalForm_iff N').mp hnf _
        (AlgoTCRedStep.mergeDelete u r g hur heq (Or.inr hmult_r))
    · have hk1 : tc.numCycles = 1 := by have := tc.numCycles_pos; omega
      obtain ⟨s₀, hs₀_dup, hs₀_bs, hs₀_cs⟩ :=
        exists_unique_centralDup_source_of_one tc Δ htan hbij spec hk1
      let r : N'.carrier := rep ⟨s₀, hs₀_dup⟩
      have hr_dup : IsCentralDup tc Δ r.val := hrep_dup ⟨s₀, hs₀_dup⟩
      refine ⟨r, hr_dup, fun u hu ↦ ?_⟩
      by_contra hur
      apply (isAlgoTCNormalForm_iff N').mp hnf _ (AlgoTCRedStep.delete u a₀ ?_)
      intro w hinf
      by_cases hwd : IsCentralDup tc Δ w.val
      · have hci := ((algoTCInv_central_influences_and_surj tc Δ htan hbare spec hsurj hsub rep
          hrep_dup (hcent w hwd)).1 u).mp hinf
        rcases hci with ⟨i, heq⟩
        dsimp only at heq
        split_ifs at heq with hdi
        · have hcs_eq := hs₀_cs i hdi
          apply hur
          rw [heq]
          congr 1
          exact Subtype.ext hcs_eq
        · have hmem := (centralSrc_mem_surviving_or_dup tc Δ spec i).resolve_right hdi
          have hval : u.val = centralSrc tc Δ i := congrArg Subtype.val heq
          exact spec.not_dup_surviving _ hmem (hval ▸ hu)
      · have hfn : (fun x ↦ N'.net x w) = fun x ↦
            ((if hd : IsCentralDup tc Δ (backSource tc Δ w.val) then
                (chainEquiv tc Δ hbij (rep ⟨backSource tc Δ w.val, hd⟩).val).symm.trans
                  (chainEquiv tc Δ hbij (backSource tc Δ w.val))
              else Equiv.refl A).trans (chainEquiv tc Δ hbij w.val))
              (x (if hd : IsCentralDup tc Δ (backSource tc Δ w.val) then
                rep ⟨backSource tc Δ w.val, hd⟩
              else ⟨backSource tc Δ w.val,
                hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij hwd).resolve_right hd)⟩)) :=
          funext (hnoncent w hwd)
        rw [influences_iff_dependsOnCoord, hfn] at hinf
        have heq := (dependsOnCoord_comp_eval (hnc_A _) u _).mp hinf
        split_ifs at heq with hdb
        · have hbs_eq := hs₀_bs w.val hwd hdb
          apply hur
          rw [heq]
          congr 1
          exact Subtype.ext hbs_eq
        · have hmem := (backSource_mem_surviving_or_dup tc Δ htan hbij hwd).resolve_right hdb
          have hval : u.val = backSource tc Δ w.val := congrArg Subtype.val heq
          exact spec.not_dup_surviving _ hmem (hval ▸ hu)
  obtain ⟨r, hr_dup, huniq_dup⟩ := hex_uniq_dup
  have hrep_eq_r : ∀ s : { s : S // IsCentralDup tc Δ s }, rep s = r :=
    fun s ↦ huniq_dup (rep s) (hrep_dup s)
  -- Step 2: Every alive non-`CentralDup` vertex lies in `survivingNonCentral tc Δ`.
  have hsurv_only : ∀ u : N'.carrier, ¬ IsCentralDup tc Δ u.val →
      u.val ∈ survivingNonCentral tc Δ := by
    intro u hnd
    by_contra hns
    apply (isAlgoTCNormalForm_iff N').mp hnf _ (AlgoTCRedStep.delete u a₀ ?_)
    intro w hinf
    by_cases hwd : IsCentralDup tc Δ w.val
    · have hci := ((algoTCInv_central_influences_and_surj tc Δ htan hbare spec hsurj hsub rep
        hrep_dup (hcent w hwd)).1 u).mp hinf
      rcases hci with ⟨i, heq⟩
      dsimp only at heq
      split_ifs at heq with hdi
      · exact hnd (by rw [heq]; exact hrep_dup _)
      · have hval : u.val = centralSrc tc Δ i := congrArg Subtype.val heq
        exact hns (hval ▸ (centralSrc_mem_surviving_or_dup tc Δ spec i).resolve_right hdi)
    · have hfn : (fun x ↦ N'.net x w) = fun x ↦
          ((if hd : IsCentralDup tc Δ (backSource tc Δ w.val) then
              (chainEquiv tc Δ hbij (rep ⟨backSource tc Δ w.val, hd⟩).val).symm.trans
                (chainEquiv tc Δ hbij (backSource tc Δ w.val))
            else Equiv.refl A).trans (chainEquiv tc Δ hbij w.val))
            (x (if hd : IsCentralDup tc Δ (backSource tc Δ w.val) then
              rep ⟨backSource tc Δ w.val, hd⟩
            else ⟨backSource tc Δ w.val,
              hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij hwd).resolve_right hd)⟩)) :=
        funext (hnoncent w hwd)
      rw [influences_iff_dependsOnCoord, hfn] at hinf
      have heq := (dependsOnCoord_comp_eval (hnc_A _) u _).mp hinf
      split_ifs at heq with hdb
      · exact hnd (by rw [heq]; exact hrep_dup _)
      · have hval : u.val = backSource tc Δ w.val := congrArg Subtype.val heq
        exact hns (hval ▸ (backSource_mem_surviving_or_dup tc Δ htan hbij hwd).resolve_right hdb)
  have hr_not_surv : r.val ∉ survivingNonCentral tc Δ :=
    fun hmem ↦ spec.not_dup_surviving r.val hmem hr_dup
  have hcarrier_eq : N'.carrier = insert r.val (survivingNonCentral tc Δ) := by
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hx
      by_cases hxd : IsCentralDup tc Δ x
      · left; exact congrArg Subtype.val (huniq_dup ⟨x, hx⟩ hxd)
      · right; exact hsurv_only ⟨x, hx⟩ hxd
    · rintro (rfl | hx)
      · exact r.property
      · exact hsub hx
  have hcard : N'.carrier.card + ltEdgeCount F Δ = Fintype.card S := by
    rw [hcarrier_eq, Finset.card_insert_of_notMem hr_not_surv]
    have hc := card_survivingNonCentral tc Δ htan
    omega
  have hiso : LimitDynamicsIso (scheduleUpdate F Δ.blocks) N'.net :=
    (algoTCRedReach_sound F Δ hreach).2
  -- Step 3: Build the reduced `TangentialCycle N'.net` structure `tc'`.
  let tanTail' : List N'.carrier :=
    (survivingTangentTail tc Δ).attach.map fun s ↦
      ⟨s.val, hsub ((mem_survivingNonCentral_iff tc Δ s.val).mpr (Or.inl s.property))⟩
  let tan' : List N'.carrier := r :: tanTail'
  let br' : Fin tc.numCycles → List N'.carrier := fun i ↦
    (survivingBranch tc Δ i).attach.map fun s ↦
      ⟨s.val, hsub ((mem_survivingNonCentral_iff tc Δ s.val).mpr (Or.inr ⟨i, s.property⟩))⟩
  have htanTail'_map : tanTail'.map Subtype.val = survivingTangentTail tc Δ := by simp [tanTail']
  have htan'_map : tan'.map Subtype.val = r.val :: survivingTangentTail tc Δ := by
    simp [tan', htanTail'_map]
  have hbr'_map : ∀ i, (br' i).map Subtype.val = survivingBranch tc Δ i := fun i ↦ by simp [br']
  have htanTail'_len : tanTail'.length = (survivingTangentTail tc Δ).length := by simp [tanTail']
  have hbr'_len : ∀ i, (br' i).length = (survivingBranch tc Δ i).length := fun i ↦ by simp [br']
  have htan'_nd : tan'.Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [htan'_map, List.nodup_cons]
    exact ⟨fun hmem ↦ hr_not_surv ((mem_survivingNonCentral_iff tc Δ r.val).mpr (Or.inl hmem)),
      nodup_survivingTangentTail tc Δ⟩
  have hbr'_nd : ∀ i, (br' i).Nodup := by
    intro i
    apply List.Nodup.of_map Subtype.val
    rw [hbr'_map i]
    exact nodup_survivingBranch tc Δ i
  have hdisj_tb' : ∀ i, ∀ x ∈ tan', x ∉ br' i := by
    intro i x hxt hxb
    have hxt' : x.val ∈ r.val :: survivingTangentTail tc Δ := by
      rw [← htan'_map]; exact List.mem_map_of_mem hxt
    have hxb' : x.val ∈ survivingBranch tc Δ i := by
      rw [← hbr'_map i]; exact List.mem_map_of_mem hxb
    rcases List.mem_cons.mp hxt' with hxr | hxt_tail
    · apply hr_not_surv
      rw [← hxr, mem_survivingNonCentral_iff]
      exact Or.inr ⟨i, hxb'⟩
    · exact tc.tangent_disjoint_branch i x.val
        (mem_tangent_of_mem_survivingTangentTail tc Δ hxt_tail)
        (mem_branches_of_mem_survivingBranch tc Δ i hxb')
  have hdisj_bb' : ∀ i j, i ≠ j → ∀ x ∈ br' i, x ∉ br' j := by
    intro i j hij x hxi hxj
    have hxi' : x.val ∈ survivingBranch tc Δ i := by
      rw [← hbr'_map i]; exact List.mem_map_of_mem hxi
    have hxj' : x.val ∈ survivingBranch tc Δ j := by
      rw [← hbr'_map j]; exact List.mem_map_of_mem hxj
    exact tc.branches_pairwise_disjoint i j hij x.val
      (mem_branches_of_mem_survivingBranch tc Δ i hxi')
      (mem_branches_of_mem_survivingBranch tc Δ j hxj')
  have hat_most_one' : ∀ i j, br' i = [] → br' j = [] → i = j := by
    intro i j hi hj
    have hi0 : (survivingBranch tc Δ i).length = 0 := by rw [← hbr'_len i, hi]; rfl
    have hj0 : (survivingBranch tc Δ j).length = 0 := by rw [← hbr'_len j, hj]; rfl
    rw [length_survivingBranch tc Δ htan i] at hi0
    rw [length_survivingBranch tc Δ htan j] at hj0
    have hlei := branchLtCount_le_length tc Δ htan i
    have hlej := branchLtCount_le_length tc Δ htan j
    exact hbare i j (by omega) (by omega)
  have hcovers' : ∀ u : N'.carrier, u ∈ tan' ∨ ∃ i : Fin tc.numCycles, u ∈ br' i := by
    intro u
    by_cases hud : IsCentralDup tc Δ u.val
    · left; rw [huniq_dup u hud]; simp [tan']
    · have hmem := hsurv_only u hud
      rw [mem_survivingNonCentral_iff] at hmem
      rcases hmem with hst | ⟨i, hsb⟩
      · left
        rw [List.mem_cons]
        right
        simp only [tanTail', List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨u.val, hst, Subtype.ext rfl⟩
      · right
        refine ⟨i, ?_⟩
        simp only [br', List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨u.val, hsb, Subtype.ext rfl⟩
  have hbr_c_nd : ∀ i, (br' i ++ [r]).Nodup := by
    intro i
    rw [List.nodup_append]
    refine ⟨hbr'_nd i, List.nodup_singleton r, fun x hx y hy heq ↦ ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy; subst heq
    exact hdisj_tb' i x (by simp [tan']) hx
  have htan'_getLast : ∀ ht : survivingTangentTail tc Δ ≠ [],
      (tan'.getLast (List.cons_ne_nil r tanTail')).val =
        (survivingTangentTail tc Δ).getLast ht := by
    intro ht
    have hne' : tanTail' ≠ [] := fun h ↦ ht (by rw [← htanTail'_map, h]; rfl)
    have h1 : tan'.getLast (List.cons_ne_nil r tanTail') = tanTail'.getLast hne' :=
      List.getLast_cons hne'
    rw [h1, List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp [tanTail']
  have hbrLast'_eq : ∀ i : Fin tc.numCycles,
      (tan'.getLast (List.cons_ne_nil r tanTail') :: br' i).getLast (List.cons_ne_nil _ _) =
        if hd : IsCentralDup tc Δ (centralSrc tc Δ i) then rep ⟨centralSrc tc Δ i, hd⟩
        else ⟨centralSrc tc Δ i,
          hsub ((centralSrc_mem_surviving_or_dup tc Δ spec i).resolve_right hd)⟩ := by
    intro i
    have hcs := spec.centralSrc_spec i
    by_cases hbi : survivingBranch tc Δ i = []
    · have hbi' : br' i = [] := by
        rw [← List.length_eq_zero_iff, hbr'_len i, hbi]; rfl
      simp only [hbi, ↓reduceDIte] at hcs
      by_cases hti : survivingTangentTail tc Δ = []
      · have hti' : tanTail' = [] := by
          rw [← List.length_eq_zero_iff, htanTail'_len, hti]; rfl
        simp only [hti, ↓reduceDIte] at hcs
        simp only [hcs, ↓reduceDIte, hrep_eq_r]
        simp [tan', hti', hbi']
      · simp only [hti, ↓reduceDIte] at hcs
        have hnd : ¬ IsCentralDup tc Δ (centralSrc tc Δ i) := by
          apply spec.not_dup_surviving
          rw [hcs, mem_survivingNonCentral_iff]
          exact Or.inl (List.getLast_mem hti)
        simp only [hnd, ↓reduceDIte]
        apply Subtype.ext
        simp only [hbi', List.getLast_singleton]
        rw [htan'_getLast hti, hcs]
    · have hbi' : br' i ≠ [] := fun h ↦ hbi (by rw [← hbr'_map i, h]; rfl)
      simp only [hbi, ↓reduceDIte] at hcs
      have hnd : ¬ IsCentralDup tc Δ (centralSrc tc Δ i) := by
        apply spec.not_dup_surviving
        rw [hcs, mem_survivingNonCentral_iff]
        exact Or.inr ⟨i, List.getLast_mem hbi⟩
      simp only [hnd, ↓reduceDIte]
      apply Subtype.ext
      rw [List.getLast_cons hbi']
      change ((br' i).getLast hbi').val = centralSrc tc Δ i
      rw [List.getLast_eq_getElem, hcs, List.getLast_eq_getElem]
      simp [br']
  have hadj' : ∀ u v : N'.carrier,
      (interactionDigraph N'.net).Adj u v ↔
        PathEdge tan' u v ∨
        ∃ i : Fin tc.numCycles,
          PathEdge (tan'.getLast (List.cons_ne_nil r tanTail') :: br' i ++
            [tan'.head (List.cons_ne_nil r tanTail')]) u v := by
    intro u v
    rw [interactionDigraph_adj]
    by_cases hvr : v = r
    · subst v
      have hinf := (algoTCInv_central_influences_and_surj tc Δ htan hbare spec hsurj hsub rep
        hrep_dup (hcent r hr_dup)).1 u
      rw [hinf]
      have hnot_tan : ¬ PathEdge tan' u r := not_pathEdge_head htan'_nd (List.cons_ne_nil _ _) u
      simp only [hnot_tan, false_or]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i, (pathEdge_branch_last_iff _ r (br' i) (hbr_c_nd i) u).mpr ?_⟩
        rw [hbrLast'_eq i]
        exact hi
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        rw [← hbrLast'_eq i]
        exact (pathEdge_branch_last_iff _ r (br' i) (hbr_c_nd i) u).mp hi
    · have hv_nd : ¬ IsCentralDup tc Δ v.val := fun h ↦ hvr (huniq_dup v h)
      have hv_inf : Influences N'.net u v ↔
          u = if hd : IsCentralDup tc Δ (backSource tc Δ v.val) then
            rep ⟨backSource tc Δ v.val, hd⟩
          else ⟨backSource tc Δ v.val,
            hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij hv_nd).resolve_right hd)⟩ := by
        rw [influences_iff_dependsOnCoord]
        have hfn : (fun x ↦ N'.net x v) = fun x ↦
            ((if hd : IsCentralDup tc Δ (backSource tc Δ v.val) then
                (chainEquiv tc Δ hbij (rep ⟨backSource tc Δ v.val, hd⟩).val).symm.trans
                  (chainEquiv tc Δ hbij (backSource tc Δ v.val))
              else Equiv.refl A).trans (chainEquiv tc Δ hbij v.val))
              (x (if hd : IsCentralDup tc Δ (backSource tc Δ v.val) then
                rep ⟨backSource tc Δ v.val, hd⟩
              else ⟨backSource tc Δ v.val,
                hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij hv_nd).resolve_right hd)⟩)) :=
          funext (hnoncent v hv_nd)
        rw [hfn]
        exact dependsOnCoord_comp_eval (hnc_A _) u _
      rw [hv_inf]
      have hv_surv := hsurv_only v hv_nd
      rw [mem_survivingNonCentral_iff] at hv_surv
      rcases hv_surv with hvt | ⟨i, hvb⟩
      · have hnot_br : ∀ j : Fin tc.numCycles,
            ¬ PathEdge (tan'.getLast (List.cons_ne_nil r tanTail') :: br' j ++
              [tan'.head (List.cons_ne_nil r tanTail')]) u v := by
          intro j hpe
          have hv_mem := pathEdge_mem_tail_right hpe
          change v ∈ br' j ++ [r] at hv_mem
          rw [List.mem_append, List.mem_singleton] at hv_mem
          rcases hv_mem with hvb' | hveq
          · have hv_tan : v ∈ tan' := by
              rw [List.mem_cons]; right
              simp only [tanTail', List.mem_map, List.mem_attach, true_and, Subtype.exists]
              exact ⟨v.val, hvt, Subtype.ext rfl⟩
            exact hdisj_tb' j v hv_tan hvb'
          · exact hvr hveq
        simp only [hnot_br, exists_false, or_false]
        obtain ⟨j, hj, hv_eq⟩ := List.getElem_of_mem hvt
        have hv_get : v = tan'[j + 1]'(by simpa [tan', tanTail'] using hj) := by
          apply Subtype.ext; simp [tan', tanTail', hv_eq]
        have hpe_v : PathEdge tan' u v ↔ u = tan'[j]'(by simp [tan', tanTail']; omega) := by
          rw [hv_get, pathEdge_getElem_succ_iff htan'_nd]
        rw [hpe_v]
        have htarget_eq :
            (if hd : IsCentralDup tc Δ (backSource tc Δ v.val) then
              rep ⟨backSource tc Δ v.val, hd⟩
            else ⟨backSource tc Δ v.val,
              hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij hv_nd).resolve_right hd)⟩) =
            tan'[j]'(by simp [tan', tanTail']; omega) := by
          have hval : v.val = (survivingTangentTail tc Δ)[j]'hj := hv_eq.symm
          cases j with
          | zero =>
            have hdup : IsCentralDup tc Δ (backSource tc Δ v.val) := by
              rw [hval]; exact spec.tangent_head_src hj
            simp only [hdup, ↓reduceDIte, hrep_eq_r]
            rfl
          | succ j' =>
            have hbs : backSource tc Δ v.val =
                (survivingTangentTail tc Δ)[j']'(by omega) := by
              rw [hval]; exact spec.tangent_succ_src j' hj
            have hnd_bs : ¬ IsCentralDup tc Δ (backSource tc Δ v.val) := by
              rw [hbs]
              exact spec.not_dup_surviving _
                ((mem_survivingNonCentral_iff tc Δ _).mpr (Or.inl (List.getElem_mem (by omega))))
            simp only [hnd_bs, ↓reduceDIte]
            apply Subtype.ext
            simp [hbs, tan', tanTail']
        rw [htarget_eq]
      · have hv_br : v ∈ br' i := by
          simp only [br', List.mem_map, List.mem_attach, true_and, Subtype.exists]
          exact ⟨v.val, hvb, Subtype.ext rfl⟩
        have hnot_tan : ¬ PathEdge tan' u v := fun hpe ↦
          hdisj_tb' i v (pathEdge_mem_right hpe) hv_br
        have hnot_other : ∀ j : Fin tc.numCycles, j ≠ i →
            ¬ PathEdge (tan'.getLast (List.cons_ne_nil r tanTail') :: br' j ++
              [tan'.head (List.cons_ne_nil r tanTail')]) u v := by
          intro j hji hpe
          have hv_mem := pathEdge_mem_tail_right hpe
          change v ∈ br' j ++ [r] at hv_mem
          rw [List.mem_append, List.mem_singleton] at hv_mem
          rcases hv_mem with hvj | hveq
          · exact hdisj_bb' j i hji v hvj hv_br
          · exact hvr hveq
        obtain ⟨j, hj, hv_eq⟩ := List.getElem_of_mem hvb
        have hv_get : v = (br' i)[j]'(by rw [hbr'_len i]; exact hj) := by
          apply Subtype.ext; simp [br', hv_eq]
        have htarget_eq :
            (if hd : IsCentralDup tc Δ (backSource tc Δ v.val) then
              rep ⟨backSource tc Δ v.val, hd⟩
            else ⟨backSource tc Δ v.val,
              hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij hv_nd).resolve_right hd)⟩) =
            (tan'.getLast (List.cons_ne_nil r tanTail') :: br' i)[j]'(by
              simp [hbr'_len i]; omega) := by
          cases j with
          | zero =>
            have h0 := spec.branch_head_src i hj
            have hv0 : v.val = (survivingBranch tc Δ i)[0]'hj := hv_eq.symm
            by_cases ht : survivingTangentTail tc Δ = []
            · simp only [ht, ↓reduceDIte] at h0
              have hdup : IsCentralDup tc Δ (backSource tc Δ v.val) := by rw [hv0]; exact h0
              simp only [hdup, ↓reduceDIte, hrep_eq_r]
              have hti' : tanTail' = [] := by
                rw [← List.length_eq_zero_iff, htanTail'_len, ht]; rfl
              simp [tan', hti']
            · simp only [ht, ↓reduceDIte] at h0
              have hbs : backSource tc Δ v.val = (survivingTangentTail tc Δ).getLast ht := by
                rw [hv0]; exact h0
              have hnd_bs : ¬ IsCentralDup tc Δ (backSource tc Δ v.val) := by
                rw [hbs]
                exact spec.not_dup_surviving _
                  ((mem_survivingNonCentral_iff tc Δ _).mpr (Or.inl (List.getLast_mem ht)))
              simp only [hnd_bs, ↓reduceDIte]
              apply Subtype.ext
              simp only [List.getElem_cons_zero]
              rw [htan'_getLast ht, hbs]
          | succ j' =>
            have hbs : backSource tc Δ v.val = (survivingBranch tc Δ i)[j']'(by omega) := by
              rw [← hv_eq]; exact spec.branch_succ_src i j' hj
            have hnd_bs : ¬ IsCentralDup tc Δ (backSource tc Δ v.val) := by
              rw [hbs]
              apply spec.not_dup_surviving
              rw [mem_survivingNonCentral_iff]
              exact Or.inr ⟨i, List.getElem_mem (by omega)⟩
            simp only [hnd_bs, ↓reduceDIte]
            apply Subtype.ext
            simp [hbs, br']
        rw [htarget_eq]
        constructor
        · intro hu
          right
          refine ⟨i, ?_⟩
          simp only [tan', List.head_cons]
          rw [hv_get, pathEdge_branch_elem_iff _ r (br' i) (hbr_c_nd i)
            (by rw [hbr'_len i]; exact hj)]
          exact hu
        · rintro (hpe | ⟨j, hpe⟩)
          · exact absurd hpe hnot_tan
          · by_cases hji : j = i
            · subst hji
              simp only [tan', List.head_cons] at hpe
              rw [hv_get, pathEdge_branch_elem_iff _ r (br' j) (hbr_c_nd j)
                (by rw [hbr'_len j]; exact hj)] at hpe
              exact hpe
            · exact absurd hpe (hnot_other j hji)
  let tc' : TangentialCycle N'.net :=
    { numCycles := tc.numCycles
      numCycles_pos := tc.numCycles_pos
      tangent := tan'
      tangent_nonempty := List.cons_ne_nil r tanTail'
      tangent_nodup := htan'_nd
      branches := br'
      branches_nodup := hbr'_nd
      tangent_disjoint_branch := hdisj_tb'
      branches_pairwise_disjoint := hdisj_bb'
      at_most_one_empty_branch := hat_most_one'
      covers := hcovers'
      adj_iff := hadj' }
  -- Step 4: Verify `tc'.IsNonCentralBijective`, lengths, central equation, and cycle holonomy.
  have hbij' : tc'.IsNonCentralBijective := by
    intro v hv
    have hv_nd : ¬ IsCentralDup tc Δ v.val := fun h ↦ hv (huniq_dup v h)
    let e : A ≃ A :=
      (if hd : IsCentralDup tc Δ (backSource tc Δ v.val) then
          (chainEquiv tc Δ hbij (rep ⟨backSource tc Δ v.val, hd⟩).val).symm.trans
            (chainEquiv tc Δ hbij (backSource tc Δ v.val))
        else Equiv.refl A).trans (chainEquiv tc Δ hbij v.val)
    let p : N'.carrier :=
      if hd : IsCentralDup tc Δ (backSource tc Δ v.val) then rep ⟨backSource tc Δ v.val, hd⟩
      else ⟨backSource tc Δ v.val,
        hsub ((backSource_mem_surviving_or_dup tc Δ htan hbij hv_nd).resolve_right hd)⟩
    have hp_eq : p = tc'.uniquePred v hv := by
      rw [← tc'.influences_noncentral_iff hv, influences_iff_dependsOnCoord]
      have hfn : (fun x ↦ N'.net x v) = fun x ↦ e (x p) := funext (hnoncent v hv_nd)
      rw [hfn]
      exact (dependsOnCoord_comp_eval (hnc_A e) p p).mpr rfl
    refine ⟨e, e.bijective, fun x ↦ ?_⟩
    rw [← hp_eq]
    exact hnoncent v hv_nd x
  let eCent : A ≃ A := chainEquiv tc Δ hbij r.val
  let cEq : Fin tc.numCycles → (A ≃ A) := fun i ↦
    (if hd : IsCentralDup tc Δ (centralSrc tc Δ i) then
      (chainEquiv tc Δ hbij r.val).symm.trans (chainEquiv tc Δ hbij (centralSrc tc Δ i))
    else Equiv.refl A).trans (centralEquiv tc Δ hbij i)
  refine ⟨hcard, hiso, tc', rfl, hbij', eCent, cEq, ?_, ?_, ?_, ?_⟩
  · change tan'.length - 1 = tc.tangentLength - tc.tangentLtCount Δ
    simp [tan', htanTail'_len, length_survivingTangentTail tc Δ]
  · intro i
    change tan'.length + (br' i).length =
      (tc.tangent.length + (tc.branches i).length) -
        (tc.tangentLtCount Δ + tc.branchLtCount Δ i)
    have htl := length_survivingTangentTail tc Δ
    have hbl := length_survivingBranch tc Δ htan i
    have htle : tc.tangentLtCount Δ ≤ tc.tangent.length - 1 := pathLtCount_le Δ tc.tangent
    have hble : tc.branchLtCount Δ i ≤ (tc.branches i).length := branchLtCount_le_length tc Δ htan i
    have htpos : 1 ≤ tc.tangent.length := List.length_pos_of_ne_nil tc.tangent_nonempty
    rw [tc.tangentLength_eq] at htl
    simp only [tan', List.length_cons, htanTail'_len, hbr'_len i, htl, hbl]
    omega
  · intro b₀ x
    change N'.net x r = _
    rw [hcent r hr_dup x]
    congr 1
    apply eq_of_eq_on_influences
    intro s hs
    obtain ⟨i, rfl⟩ := (tc.influences_central_iff s).mp hs
    have hex : ∃ j : Fin tc.numCycles, tc.branchLast i = tc.branchLast j := ⟨i, rfl⟩
    have hch : hex.choose = i := (tc.branchLast_injective hex.choose_spec).symm
    simp only [hex, ↓reduceDIte, hch]
    have hbl_eq : tc'.branchLast i =
        (tan'.getLast (List.cons_ne_nil r tanTail') :: br' i).getLast (List.cons_ne_nil _ _) := by
      change ((tan'.getLast _ :: br' i) ++ [r])[(br' i).length]'(by simp; omega) = _
      rw [List.getElem_append_left (by simp)]
      exact (List.getLast_eq_getElem (List.cons_ne_nil _ _)).symm
    have hcast : Fin.cast (rfl : tc'.numCycles = tc.numCycles).symm i = i := rfl
    rw [hcast, hbl_eq, hbrLast'_eq i]
    by_cases hd : IsCentralDup tc Δ (centralSrc tc Δ i)
    · simp only [cEq, hd, ↓reduceDIte, hrep_eq_r]
    · simp only [cEq, hd, ↓reduceDIte]
  · intro i
    have hnce_eq : ∀ (v : N'.carrier) (hv : v ≠ tc'.central),
        nonCentralEquiv tc' hbij' v hv =
          (if hd : IsCentralDup tc Δ (backSource tc Δ v.val) then
            eCent.symm.trans (chainEquiv tc Δ hbij (backSource tc Δ v.val))
          else Equiv.refl A).trans (chainEquiv tc Δ hbij v.val) := by
      intro v hv
      have hv_nd : ¬ IsCentralDup tc Δ v.val := fun h ↦ hv (huniq_dup v h)
      ext a
      have h1 := apply_nonCentralEquiv tc' hbij' hv (fun _ ↦ a)
      have h2 := hnoncent v hv_nd (fun _ ↦ a)
      rw [h1] at h2
      rw [h2]
      by_cases hd : IsCentralDup tc Δ (backSource tc Δ v.val)
      · simp only [hd, ↓reduceDIte, hrep_eq_r, eCent]
      · simp only [hd, ↓reduceDIte]
    have hfold_val : ∀ (L : List N'.carrier) (f : S → (A ≃ A)),
        L.foldl (fun acc w ↦ acc.trans (f w.val)) (Equiv.refl A) =
          (L.map Subtype.val).foldl (fun acc s ↦ acc.trans (f s)) (Equiv.refl A) := by
      intro L f
      have haux : ∀ (init : A ≃ A) (xs : List N'.carrier),
          xs.foldl (fun acc w ↦ acc.trans (f w.val)) init =
            (xs.map Subtype.val).foldl (fun acc s ↦ acc.trans (f s)) init := by
        intro init xs
        induction xs generalizing init with
        | nil => rfl
        | cons y ys ih => simp [ih]
      exact haux (Equiv.refl A) L
    let effEq (s : S) : A ≃ A :=
      (if hd : IsCentralDup tc Δ (backSource tc Δ s) then
        eCent.symm.trans (chainEquiv tc Δ hbij (backSource tc Δ s))
      else Equiv.refl A).trans (chainEquiv tc Δ hbij s)
    have htan_fold :
        pathEquiv tc' hbij' tc'.tangent (tangent_noncentral tc') (tc'.tangent.length - 1)
          (by have := List.length_pos_of_ne_nil tc'.tangent_nonempty; omega) =
        (survivingTangentTail tc Δ).foldl (fun acc s ↦ acc.trans (effEq s)) (Equiv.refl A) := by
      have h1 := pathEquiv_cons_eq_foldl tc' hbij' r tanTail' (tangent_noncentral tc')
        (fun w ↦ effEq w.val) (fun k hk ↦ hnce_eq _ _)
      have h2 : pathEquiv tc' hbij' tc'.tangent (tangent_noncentral tc') (tc'.tangent.length - 1)
            (by have := List.length_pos_of_ne_nil tc'.tangent_nonempty; omega) =
          pathEquiv tc' hbij' (r :: tanTail') (tangent_noncentral tc') tanTail'.length
            (by simp) := by
        simp [tc', tan']
      rw [h2, h1, hfold_val tanTail' effEq, htanTail'_map]
    have hbr_fold :
        pathEquiv tc' hbij' (branchPrefix tc' i) (branchPrefix_noncentral tc' i)
          (tc'.branches i).length (by rw [length_branchPrefix]; omega) =
        (survivingBranch tc Δ i).foldl (fun acc s ↦ acc.trans (effEq s)) (Equiv.refl A) := by
      have h1 := pathEquiv_cons_eq_foldl tc' hbij' tc'.tangentEnd (br' i)
        (branchPrefix_noncentral tc' i) (fun w ↦ effEq w.val) (fun k hk ↦ hnce_eq _ _)
      change pathEquiv tc' hbij' (tc'.tangentEnd :: br' i) (branchPrefix_noncentral tc' i)
        (br' i).length (by simp) = _
      rw [h1, hfold_val (br' i) effEq, hbr'_map i]
    have hfold_chain_of_nd : ∀ (L : List S),
        (∀ s ∈ L, ¬ IsCentralDup tc Δ (backSource tc Δ s)) →
        L.foldl (fun acc s ↦ acc.trans (effEq s)) (Equiv.refl A) =
          L.foldl (fun acc s ↦ acc.trans (chainEquiv tc Δ hbij s)) (Equiv.refl A) := by
      intro L hndL
      have haux : ∀ (init : A ≃ A) (xs : List S),
          (∀ s ∈ xs, ¬ IsCentralDup tc Δ (backSource tc Δ s)) →
          xs.foldl (fun acc s ↦ acc.trans (effEq s)) init =
            xs.foldl (fun acc s ↦ acc.trans (chainEquiv tc Δ hbij s)) init := by
        intro init xs hxs
        induction xs generalizing init with
        | nil => rfl
        | cons y ys ih =>
          have hy : effEq y = chainEquiv tc Δ hbij y := by simp [effEq, hxs y (by simp)]
          simp only [List.foldl_cons, hy]
          exact ih _ (fun s hs ↦ hxs s (List.mem_cons_of_mem y hs))
      exact haux (Equiv.refl A) L hndL
    have hhol := spec.holonomy i
    dsimp only at hhol
    change eCent.trans ((cyclePathEquiv tc' hbij' i).trans (cEq i)) = cyclePathEquiv tc hbij i
    rw [← hhol, cyclePathEquiv_eq]
    rw [htan_fold, hbr_fold]
    by_cases htan_pos : 0 < (survivingTangentTail tc Δ).length
    · have ht_ne : survivingTangentTail tc Δ ≠ [] := List.ne_nil_of_length_pos htan_pos
      simp only [htan_pos, ↓reduceDIte]
      obtain ⟨t₀, trest, htc⟩ := List.exists_cons_of_ne_nil ht_ne
      have h0_dup : IsCentralDup tc Δ (backSource tc Δ t₀) := by
        have := spec.tangent_head_src htan_pos; simpa [htc] using this
      have htrest_nd : ∀ s ∈ trest, ¬ IsCentralDup tc Δ (backSource tc Δ s) := by
        intro s hs
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        have hbs := spec.tangent_succ_src j (by rw [htc]; simp; omega)
        simp only [htc, List.getElem_cons_succ] at hbs
        rw [hbs]
        have hmem_t : (t₀ :: trest)[j]'(by simp; omega) ∈ survivingTangentTail tc Δ := by
          rw [htc]; exact List.getElem_mem (by simp; omega)
        exact spec.not_dup_surviving _ ((mem_survivingNonCentral_iff tc Δ _).mpr (Or.inl hmem_t))
      have hbr_nd : ∀ s ∈ survivingBranch tc Δ i, ¬ IsCentralDup tc Δ (backSource tc Δ s) := by
        intro s hs
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        cases j with
        | zero =>
          have h0 := spec.branch_head_src i hj
          simp only [ht_ne, ↓reduceDIte] at h0
          rw [h0]
          exact spec.not_dup_surviving _
            ((mem_survivingNonCentral_iff tc Δ _).mpr (Or.inl (List.getLast_mem ht_ne)))
        | succ j' =>
          have hbs := spec.branch_succ_src i j' hj
          rw [hbs]
          apply spec.not_dup_surviving
          rw [mem_survivingNonCentral_iff]
          exact Or.inr ⟨i, List.getElem_mem (by omega)⟩
      have hcs_nd : ¬ IsCentralDup tc Δ (centralSrc tc Δ i) := by
        have hcs := spec.centralSrc_spec i
        by_cases hb : survivingBranch tc Δ i = []
        · simp only [hb, ht_ne, ↓reduceDIte] at hcs
          rw [hcs]; exact spec.not_dup_surviving _
            ((mem_survivingNonCentral_iff tc Δ _).mpr (Or.inl (List.getLast_mem ht_ne)))
        · simp only [hb, ↓reduceDIte] at hcs
          rw [hcs]; apply spec.not_dup_surviving
          rw [mem_survivingNonCentral_iff]
          exact Or.inr ⟨i, List.getLast_mem hb⟩
      have hcEq_i : cEq i = centralEquiv tc Δ hbij i := by simp [cEq, hcs_nd]
      have heff0 : effEq t₀ =
          (eCent.symm.trans (chainEquiv tc Δ hbij (backSource tc Δ t₀))).trans
            (chainEquiv tc Δ hbij t₀) := by simp [effEq, h0_dup]
      simp only [htc, List.getElem_cons_zero, List.foldl_cons, Equiv.refl_trans]
      rw [foldl_trans_shift effEq, foldl_trans_shift (chainEquiv tc Δ hbij),
        hfold_chain_of_nd trest htrest_nd,
        hfold_chain_of_nd (survivingBranch tc Δ i) hbr_nd, hcEq_i, heff0]
      ext a; simp
    · have htan_nil : survivingTangentTail tc Δ = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      simp only [htan_pos, ↓reduceDIte]
      simp only [htan_nil, List.foldl_nil, Equiv.refl_trans]
      by_cases hbr_pos : 0 < (survivingBranch tc Δ i).length
      · have hb_ne : survivingBranch tc Δ i ≠ [] := List.ne_nil_of_length_pos hbr_pos
        simp only [hbr_pos, ↓reduceDIte]
        obtain ⟨b₀, brest, hbc⟩ := List.exists_cons_of_ne_nil hb_ne
        have h0_dup : IsCentralDup tc Δ (backSource tc Δ b₀) := by
          have h0 := spec.branch_head_src i hbr_pos
          simp only [htan_nil, ↓reduceDIte] at h0
          simpa [hbc] using h0
        have hbrest_nd : ∀ s ∈ brest, ¬ IsCentralDup tc Δ (backSource tc Δ s) := by
          intro s hs
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
          have hbs := spec.branch_succ_src i j (by rw [hbc]; simp; omega)
          simp only [hbc, List.getElem_cons_succ] at hbs
          rw [hbs]
          apply spec.not_dup_surviving
          rw [mem_survivingNonCentral_iff]
          have hm : (b₀ :: brest)[j]'(by simp; omega) ∈ survivingBranch tc Δ i := by
            rw [hbc]; exact List.getElem_mem (by simp; omega)
          exact Or.inr ⟨i, hm⟩
        have hcs_nd : ¬ IsCentralDup tc Δ (centralSrc tc Δ i) := by
          have hcs := spec.centralSrc_spec i
          simp only [hb_ne, ↓reduceDIte] at hcs
          rw [hcs]
          apply spec.not_dup_surviving
          rw [mem_survivingNonCentral_iff]
          exact Or.inr ⟨i, List.getLast_mem hb_ne⟩
        have hcEq_i : cEq i = centralEquiv tc Δ hbij i := by simp [cEq, hcs_nd]
        have heff0 : effEq b₀ =
            (eCent.symm.trans (chainEquiv tc Δ hbij (backSource tc Δ b₀))).trans
              (chainEquiv tc Δ hbij b₀) := by simp [effEq, h0_dup]
        simp only [hbc, List.getElem_cons_zero, List.foldl_cons, Equiv.refl_trans]
        rw [foldl_trans_shift effEq, foldl_trans_shift (chainEquiv tc Δ hbij),
          hfold_chain_of_nd brest hbrest_nd, hcEq_i, heff0]
        ext a; simp
      · have hbr_nil : survivingBranch tc Δ i = [] :=
          List.eq_nil_of_length_eq_zero (by omega)
        have hcs_dup : IsCentralDup tc Δ (centralSrc tc Δ i) := by
          have hcs := spec.centralSrc_spec i
          simpa [hbr_nil, htan_nil] using hcs
        simp only [hbr_pos, ↓reduceDIte]
        simp only [hbr_nil, List.foldl_nil, Equiv.refl_trans]
        have hcEq_i : cEq i =
            (eCent.symm.trans (chainEquiv tc Δ hbij (centralSrc tc Δ i))).trans
              (centralEquiv tc Δ hbij i) := by simp [cEq, hcs_dup, eCent]
        rw [hcEq_i]
        ext a; simp

/-- **Theorem 3 (Boolean Zero-Tangent Specialization)**: For any Boolean tangential cycle `F`
with zero-length tangent (`tc.tangentLength = 0`) and any block-sequential schedule `Δ` under
which at most one cycle reduces to length `1`, every Algorithm 3 normal form `N'` of
`parallelize F Δ` has exact size `Fintype.card S - ltEdgeCount F Δ`, isomorphic limit dynamics,
and a `TangentialCycle N'.net` structure with preserved cycle holonomies. -/
theorem theorem_size_reduction_bool_zero_tangent {S : Type u} [Fintype S] [DecidableEq S]
    {F : AutomataNetwork S Bool} (tc : TangentialCycle F)
    (Δ : BlockSequentialSchedule S)
    (ht0 : tc.tangentLength = 0)
    (hbare : ∀ i j : Fin tc.numCycles,
      tc.branchLtCount Δ i = (tc.branches i).length →
      tc.branchLtCount Δ j = (tc.branches j).length → i = j)
    {N' : SubNetwork S Bool}
    (hreach : AlgoTCRedReach (SubNetwork.ofFull (parallelize F Δ)) N')
    (hnf : IsAlgoTCNormalForm N') :
    N'.carrier.card + ltEdgeCount F Δ = Fintype.card S ∧
    LimitDynamicsIso (scheduleUpdate F Δ.blocks) N'.net ∧
    ∃ (tc' : TangentialCycle N'.net) (hnum : tc'.numCycles = tc.numCycles)
      (hbij' : tc'.IsNonCentralBijective) (eCent : Bool ≃ Bool)
      (cEq : Fin tc.numCycles → (Bool ≃ Bool)),
      tc'.tangentLength = 0 ∧
      (∀ i : Fin tc.numCycles,
        tc'.cycleLength (Fin.cast hnum.symm i) = tc.cycleLength i - tc.cycleLtCount Δ i) ∧
      (∀ (a₀ : Bool) (x : N'.carrier → Bool),
        N'.net x tc'.central = eCent (F (fun s ↦
          if h : ∃ i : Fin tc.numCycles, s = tc.branchLast i then
            cEq h.choose (x (tc'.branchLast (Fin.cast hnum.symm h.choose)))
          else a₀) tc.central)) ∧
      (∀ i : Fin tc.numCycles,
        eCent.trans ((cyclePathEquiv tc' hbij' (Fin.cast hnum.symm i)).trans (cEq i)) =
          cyclePathEquiv tc tc.isNonCentralBijective_of_bool i) := by
  have htan : tc.tangentLtCount Δ = tc.tangentLength := by
    have hle := pathLtCount_le Δ tc.tangent
    rw [tc.tangentLtCount_eq, tc.tangentLength_eq] at *
    omega
  have hres := theorem_size_reduction tc Δ (Or.inl htan) tc.isNonCentralBijective_of_bool
    tc.surjective_central_of_bool hbare hreach hnf
  rcases hres with ⟨hcard, hiso, tc', hnum, hbij', eCent, cEq, htl, hcl, hcent, hhol⟩
  refine ⟨hcard, hiso, tc', hnum, hbij', eCent, cEq, by omega, hcl, hcent, hhol⟩

end Papers.arxiv_2304_13550

end
