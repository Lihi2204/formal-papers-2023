module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Webster, "The Recursive Arrival
   Problem", arXiv:2310.01004, https://arxiv.org/abs/2310.01004, DOI:
   https://doi.org/10.4204/EPTCS.390.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.UnambiguousTime
public import PaperLib.Computability.Complexity.UniqueEOPL
public import Papers.arxiv_2310_01004.FlowCheckPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Section 4 (Part 3d): Theorems 4.3 (`UP ∩ coUP`, `NP ∩ coNP`) and 4.4 (`UEOPL`)

Proves the main complexity upper bounds of Section 4 (`local-rec-arrival.tex`, lines 351–409) of
Thomas Webster, *The Recursive Arrival Problem* (`arXiv:2310.01004`):

* **Theorem 4.3 (`thm:ra-in-np-conp`)**: `recursiveArrival_mem_UP_inter_coUP`,
  `recursiveArrival_mem_NP_inter_coNP`, `twoExitRecursiveArrival_mem_UP_inter_coUP`, and
  `twoExitRecursiveArrival_mem_NP_inter_coNP`.
* **Theorem 4.4 (`srecarrivalinueopl`)**: `searchRecursiveArrival_mem_UEOPL`,
  `searchRecursiveArrival_searchReducible_UniqueEOPL`, and `EOPL`, `PLS ∩ PPAD`, `SOPL`, and `TFNP`
  corollaries.
* Unconditional non-degenerate witness theorems `recursiveArrival_nonvacuity` and
  `emptyExitGraph_nonvacuity`.
-/

public section

namespace Papers.arxiv_2310_01004

open Cslib.Complexity Cslib.BitString PaperLib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 2. Theorem 4.3 (`RecursiveArrival ∈ UP ∩ coUP ⊆ NP ∩ coNP`) -/

/-- Witness length bounding polynomial `12 · (X + 1)^5` for `SearchRecursiveArrival`. -/
noncomputable def flowWitnessPoly : Polynomial ℕ :=
  12 * (Polynomial.X + 1) ^ 5

private theorem flowBitWidth_le_eval (I : RecursiveArrivalInstance) :
    I.flowBitWidth ≤ flowWitnessPoly.eval (encRecursiveArrival I).length := by
  simpa only [flowWitnessPoly, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using I.flowBitWidth_poly_le

private theorem graphFlowBitWidth_le_eval (G : RecArrivalGraphInstance) :
    G.flowBitWidth ≤ flowWitnessPoly.eval (encRecArrivalGraph G).length := by
  simpa only [flowWitnessPoly, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using G.flowBitWidth_poly_le

/-- **Theorem 4.3 (`thm:ra-in-np-conp`, `local-rec-arrival.tex:351-359`, `UP ∩ coUP` form):**
`Recursive Arrival` lies in `UP ∩ coUP` — every instance `I` admits a unique polynomially bounded
finished run-like recursive switching flow `X* ∈ 𝒳 ∩ ℱ^N`, verifiable in polynomial time, which
unambiguously certifies both termination at target exit `d` (`UP`) and non-termination or
termination at `d' ≠ d` (`coUP`). -/
theorem recursiveArrival_mem_UP_inter_coUP :
    RecursiveArrival ∈ UP encRecursiveArrival ∩ coUP encRecursiveArrival :=
  mem_UP_inter_coUP_of_totalUniqueWitness Decoder.bits (p := flowWitnessPoly)
    computableInPolyTime_isFinishedWitness
    computableInPolyTime_acceptTarget
    (fun I w₁ w₂ h₁ h₂ => by
      obtain ⟨_, -, hu⟩ := searchRecursiveArrival_existsUnique I.toGraphInst
      exact (hu w₁ ((I.toGraphInst.rawCheckFinishedWitness_iff w₁).mp h₁)).trans
        (hu w₂ ((I.toGraphInst.rawCheckFinishedWitness_iff w₂).mp h₂)).symm)
    (fun I => by
      obtain ⟨X₀, ⟨hrl₀, hfin₀⟩, -⟩ := I.toGraph.existsUnique_finished_runLikeRSF
      refine ⟨I.encodeFlow X₀,
        (I.toGraphInst.rawCheckFinishedWitness_iff _).mpr ⟨X₀, hrl₀, hfin₀, rfl⟩, ?_⟩
      simpa only [encBits_apply, I.length_encodeFlow] using flowBitWidth_le_eval I)
    (fun I w hw => (I.rawCheckAcceptTarget_iff
      ((I.toGraphInst.rawCheckFinishedWitness_iff w).mp hw)).symm)

/-- **Theorem 4.3 (`thm:ra-in-np-conp`, `local-rec-arrival.tex:351-359`, `NP ∩ coNP` form):**
`Recursive Arrival` lies in `NP ∩ coNP`. -/
theorem recursiveArrival_mem_NP_inter_coNP :
    RecursiveArrival ∈ NP encRecursiveArrival ∩ coNP encRecursiveArrival :=
  ⟨UP_subset_NP recursiveArrival_mem_UP_inter_coUP.1,
   coUP_subset_coNP recursiveArrival_mem_UP_inter_coUP.2⟩

/-- Decidable check for the `2-exit` syntactic promise `∀ l, |Ex_l| = 2`. -/
def checkIsTwoExit (I : RecursiveArrivalInstance) : Bool :=
  I.raw.1.all fun c => decide ((rawExits c).length = 2)

theorem checkIsTwoExit_iff (I : RecursiveArrivalInstance) :
    checkIsTwoExit I = true ↔ I.IsTwoExit := by
  simp only [checkIsTwoExit, List.all_eq_true, decide_eq_true_eq,
    RecursiveArrivalInstance.isTwoExit_iff]
  exact ⟨fun h l => (I.exits_card_eq l).trans (h (I.comp l) (List.getElem_mem l.isLt)),
    fun h c hc => by
      obtain ⟨lv, hlv, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (I.exits_card_eq ⟨lv, hlv⟩).symm.trans (h ⟨lv, hlv⟩)⟩

theorem computableInPolyTime_checkIsTwoExit :
    ComputableInPolyTime checkIsTwoExit encRecursiveArrival encBool :=
  allWith (decide_eq' ((length_list encNat).comp (poly_rawExits.comp (snd encBool encRawComponent)))
      (const 2))
    (const false) poly_instComps

/-- Corollary of Theorem 4.3: `2-exit Recursive Arrival` also lies in `UP ∩ coUP`. -/
theorem twoExitRecursiveArrival_mem_UP_inter_coUP :
    TwoExitRecursiveArrival ∈ UP encRecursiveArrival ∩ coUP encRecursiveArrival :=
  mem_UP_inter_coUP_of_totalUniqueWitness Decoder.bits (p := flowWitnessPoly)
    computableInPolyTime_isFinishedWitness
    (bool_and' (computableInPolyTime_checkIsTwoExit.comp (fst _ _))
      computableInPolyTime_acceptTarget)
    (fun I w₁ w₂ h₁ h₂ => by
      obtain ⟨_, -, hu⟩ := searchRecursiveArrival_existsUnique I.toGraphInst
      exact (hu w₁ ((I.toGraphInst.rawCheckFinishedWitness_iff w₁).mp h₁)).trans
        (hu w₂ ((I.toGraphInst.rawCheckFinishedWitness_iff w₂).mp h₂)).symm)
    (fun I => by
      obtain ⟨X₀, ⟨hrl₀, hfin₀⟩, -⟩ := I.toGraph.existsUnique_finished_runLikeRSF
      refine ⟨I.encodeFlow X₀,
        (I.toGraphInst.rawCheckFinishedWitness_iff _).mpr ⟨X₀, hrl₀, hfin₀, rfl⟩, ?_⟩
      simpa only [encBits_apply, I.length_encodeFlow] using flowBitWidth_le_eval I)
    (fun I w hw => by
      simp only [twoExitRecursiveArrival_eq, Set.mem_ofPred, Function.comp_apply, Bool.and_eq_true,
        checkIsTwoExit_iff,
        I.rawCheckAcceptTarget_iff ((I.toGraphInst.rawCheckFinishedWitness_iff w).mp hw)])

/-- Corollary of Theorem 4.3: `2-exit Recursive Arrival` lies in `NP ∩ coNP`. -/
theorem twoExitRecursiveArrival_mem_NP_inter_coNP :
    TwoExitRecursiveArrival ∈ NP encRecursiveArrival ∩ coNP encRecursiveArrival :=
  ⟨UP_subset_NP twoExitRecursiveArrival_mem_UP_inter_coUP.1,
   coUP_subset_coNP twoExitRecursiveArrival_mem_UP_inter_coUP.2⟩

/-! ### 3. Theorem 4.4 (`SearchRecursiveArrival ∈ UEOPL`) and TFNP Subclass Corollaries -/

/-- `SearchRecursiveArrival` lies in `FNP`. -/
theorem searchRecursiveArrival_mem_FNP : SearchRecursiveArrival ∈ FNP encRecArrivalGraph :=
  ⟨⟨flowWitnessPoly, fun G _ h => by
      obtain ⟨X, -, -, rfl⟩ := h
      simpa only [G.length_encodeFlow] using graphFlowBitWidth_le_eval G⟩,
    fun p => rawCheckFinishedWitness p.1.raw p.2,
    computableInPolyTime_graphFinishedWitness,
    fun G w => (G.rawCheckFinishedWitness_iff w).symm⟩

/-- **Theorem 4.4 (`srecarrivalinueopl`, `local-rec-arrival.tex:374-409`):** the total search
problem `Search Recursive Arrival` lies in **`UEOPL`** (Unique End of Potential Line), via the
single active line on `ℱ^N` with successor `Adv`, predecessor `Prev`, and odometer `Val`. -/
theorem searchRecursiveArrival_mem_UEOPL : SearchRecursiveArrival ∈ UEOPL encRecArrivalGraph := by
  have hz_enc : ∀ G : RecArrivalGraphInstance,
      zeroVertex G.flowBitWidth = G.encodeFlow G.toGraph.zeroFlow :=
    fun G => G.encodeFlow_zeroFlow.symm
  have hz_bnd : ∀ G : RecArrivalGraphInstance,
      G.toGraph.IsBoundedFlow G.toGraph.maxFlowBound G.toGraph.zeroFlow :=
    fun G => ⟨fun _ _ _ => rfl, fun _ _ _ => Nat.zero_le _⟩
  refine mem_UEOPL_of_singleLine
    searchRecursiveArrival_mem_FNP
    computableInPolyTime_graphFlowBitWidth
    computableInPolyTime_graphPrevFlowBits
    computableInPolyTime_graphAdvFlowBits
    computableInPolyTime_graphValFlowBits
    (snd encRecArrivalGraph encBits)
    (fun G w hw => length_rawPrevFlow G.raw w hw)
    (fun G w hw => length_rawAdvFlow G.raw w hw)
    (fun G => by
      rw [hz_enc G, G.rawPrevFlow_eq_of_valid _ (G.isValidFlowBits_encodeFlow (hz_bnd G)),
        G.unpackFlow_encodeFlow (hz_bnd G), G.toGraph.prevFlow_zeroFlow])
    (fun G => by
      rw [hz_enc G, G.rawValFlow_eq _ (G.isValidFlowBits_encodeFlow (hz_bnd G)),
        G.unpackFlow_encodeFlow (hz_bnd G), G.toGraph.flowVal_zeroFlow])
    (fun G w _ hne => by
      cases hv : G.isValidFlowBits w with
      | false => exact (hne (G.rawAdvFlow_eq_self_of_invalid w hv).symm).elim
      | true =>
        obtain ⟨hb, henc⟩ := G.unpackFlow_isBoundedFlow_and_encode hv
        have hadv_eq := G.rawAdvFlow_eq_of_valid w hv
        have hb' := G.toGraph.advFlow_isBoundedFlow hb
        have hXne : G.toGraph.advFlow (G.unpackFlow w) ≠ G.unpackFlow w :=
          fun he => hne (by rw [hadv_eq, he, henc])
        rw [hadv_eq, G.rawValFlow_eq _ (G.isValidFlowBits_encodeFlow hb'),
          G.unpackFlow_encodeFlow hb', G.rawValFlow_eq w hv,
          G.toGraph.flowVal_advFlow_of_ne hXne])
    (fun G w _ hnz => by
      cases hv : G.isValidFlowBits w with
      | false =>
        rw [G.rawPrevFlow_eq_self_of_invalid w hv, G.rawAdvFlow_eq_self_of_invalid w hv]
      | true =>
        obtain ⟨hb, henc⟩ := G.unpackFlow_isBoundedFlow_and_encode hv
        have hXnz : G.unpackFlow w ≠ G.toGraph.zeroFlow :=
          fun hz => hnz (by rw [← henc, hz, ← hz_enc G])
        have hbP := G.toGraph.prevFlow_isBoundedFlow hb
        rw [G.rawPrevFlow_eq_of_valid w hv,
          G.rawAdvFlow_eq_of_valid _ (G.isValidFlowBits_encodeFlow hbP),
          G.unpackFlow_encodeFlow hbP, G.toGraph.advFlow_prevFlow_eq_self hXnz, henc])
    (fun G x y _ _ hxS hyS hVeq => by
      cases hvx : G.isValidFlowBits x with
      | false => exact (hxS (G.rawAdvFlow_eq_self_of_invalid x hvx).symm).elim
      | true =>
        cases hvy : G.isValidFlowBits y with
        | false => exact (hyS (G.rawAdvFlow_eq_self_of_invalid y hvy).symm).elim
        | true =>
          have hrl_of : ∀ z (hv : G.isValidFlowBits z = true),
              z ≠ rawAdvFlow G.raw z → G.toGraph.IsRunLikeRSF (G.unpackFlow z) := by
            intro z hv hne
            classical
            obtain ⟨_, henc⟩ := G.unpackFlow_isBoundedFlow_and_encode hv
            rw [G.rawAdvFlow_eq_of_valid z hv] at hne
            by_contra hnrl
            have : G.toGraph.advFlow (G.unpackFlow z) = G.unpackFlow z := by
              simp only [RecArrivalGraph.advFlow_apply]; simp [hnrl]
            exact hne (by rw [this, henc])
          have hxrl := hrl_of x hvx hxS
          have hyrl := hrl_of y hvy hyS
          rw [G.rawValFlow_eq x hvx, G.rawValFlow_eq y hvy] at hVeq
          have hXY := G.toGraph.isRunLikeRSF_eq_of_flowVal_eq hxrl hyrl hVeq
          rw [← (G.unpackFlow_isBoundedFlow_and_encode hvx).2,
            ← (G.unpackFlow_isBoundedFlow_and_encode hvy).2, hXY])
    (fun G x _ hend => by
      rcases hend with hU1 | ⟨rfl, hfix0⟩
      · cases hv : G.isValidFlowBits x with
        | false =>
          rw [G.rawAdvFlow_eq_self_of_invalid x hv, G.rawPrevFlow_eq_self_of_invalid x hv] at hU1
          exact (hU1 rfl).elim
        | true =>
          obtain ⟨hb, henc⟩ := G.unpackFlow_isBoundedFlow_and_encode hv
          have hbA := G.toGraph.advFlow_isBoundedFlow hb
          have hPA : G.toGraph.prevFlow (G.toGraph.advFlow (G.unpackFlow x)) ≠ G.unpackFlow x :=
            fun he => hU1 (by
              rw [G.rawAdvFlow_eq_of_valid x hv,
                G.rawPrevFlow_eq_of_valid _ (G.isValidFlowBits_encodeFlow hbA),
                G.unpackFlow_encodeFlow hbA, he, henc])
          obtain ⟨-, hrl, hfin⟩ := G.toGraph.prevFlow_advFlow_ne_iff.mp hPA
          exact ⟨G.unpackFlow x, hrl, hfin, henc.symm⟩
      · have hv0 := G.isValidFlowBits_encodeFlow (hz_bnd G)
        rw [hz_enc G, G.rawAdvFlow_eq_of_valid _ hv0, G.unpackFlow_encodeFlow (hz_bnd G)] at hfix0
        have hadv0 : G.toGraph.advFlow G.toGraph.zeroFlow = G.toGraph.zeroFlow :=
          G.encodeFlow_injective (G.toGraph.advFlow_isBoundedFlow (hz_bnd G)) (hz_bnd G) hfix0
        have hrl0 : G.toGraph.IsRunLikeRSF G.toGraph.zeroFlow := G.toGraph.zeroFlow_isRunLikeRSF
        have hno0 : ¬G.toGraph.IsOverflowing G.toGraph.zeroFlow :=
          G.toGraph.not_isOverflowing_zeroFlow
        have hcl0 : G.toGraph.IsCompleteRSF G.toGraph.zeroFlow ∨
            G.toGraph.IsLassoedRSF G.toGraph.zeroFlow := by
          classical
          by_contra hncl
          obtain ⟨hnc, hnl⟩ := not_or.mp hncl
          obtain ⟨p, hp, hpm, -, -⟩ := hrl0.computeIncPair_spec.2 ⟨hnc, hnl⟩
          have hfv := congrArg G.toGraph.flowVal hadv0
          simp only [RecArrivalGraph.advFlow_apply] at hfv
          simp only [hrl0, hnc, hnl, hno0, not_false_eq_true, and_self, ↓reduceIte, hp,
            G.toGraph.flowVal_add_unit _ hpm, G.toGraph.flowVal_zeroFlow] at hfv
          omega
        have hfin0 : G.toGraph.IsFinishedRSF G.toGraph.zeroFlow :=
          hcl0.elim .inl (.inr ∘ .inl)
        exact ⟨G.toGraph.zeroFlow, hrl0, hfin0, hz_enc G⟩)

/-- **Theorem 4.4 (circuit reduction form):** `Search Recursive Arrival` is polynomial-time
search-reducible to canonical Boolean-circuit `UniqueEOPL`. -/
theorem searchRecursiveArrival_searchReducible_UniqueEOPL :
    SearchReducible encRecArrivalGraph encUniqueEOPL SearchRecursiveArrival UniqueEOPL :=
  (mem_UEOPL_iff_searchReducible_UniqueEOPL.mp searchRecursiveArrival_mem_UEOPL).2

/-- Corollary of Theorem 4.4: `Search Recursive Arrival ∈ EOPL`. -/
theorem searchRecursiveArrival_mem_EOPL : SearchRecursiveArrival ∈ EOPL encRecArrivalGraph :=
  UEOPL_subset_EOPL searchRecursiveArrival_mem_UEOPL

/-- Corollary of Theorem 4.4: `Search Recursive Arrival ∈ PLS ∩ PPAD`. -/
theorem searchRecursiveArrival_mem_PLS_inter_PPAD :
    SearchRecursiveArrival ∈ PLS encRecArrivalGraph ∩ PPAD encRecArrivalGraph :=
  UEOPL_subset_PLS_inter_PPAD searchRecursiveArrival_mem_UEOPL

/-- Corollary of Theorem 4.4: `Search Recursive Arrival ∈ SOPL`. -/
theorem searchRecursiveArrival_mem_SOPL : SearchRecursiveArrival ∈ SOPL encRecArrivalGraph :=
  UEOPL_subset_SOPL searchRecursiveArrival_mem_UEOPL

/-- Corollary of Theorem 4.4: `Search Recursive Arrival ∈ TFNP`. -/
theorem searchRecursiveArrival_mem_TFNP : SearchRecursiveArrival ∈ TFNP encRecArrivalGraph :=
  UEOPL_subset_TFNP searchRecursiveArrival_mem_UEOPL

/-! ### 4. Non-Degenerate Multi-Component Joint-Hypothesis Witnesses -/

/-- Non-degenerate 2-component `2-exit Recursive Arrival` instance whose component `G¹` flips its
entry switch, invokes box `b_0` labelled `G²`, returns at exit `1` of `G²`, and terminates at target
exit `1` of `G¹`. -/
def terminatingTwoExitWitness : RecursiveArrivalInstance where
  raw :=
    ([mkRawComponent 3 0 [1, 2] [1] [(0, ((true, 0), (false, 2)))]
        [((0, 1), ((false, 1), (false, 1))), ((0, 2), ((false, 2), (false, 2)))],
      mkRawComponent 3 0 [1, 2] [] [(0, ((false, 1), (false, 2)))] []], 1)
  wf := by decide

/-- Non-degenerate 2-component mutually recursive `2-exit` instance whose run enters a genuine
recursive lasso `G¹ → G² → G¹` and never terminates. -/
def lassoedTwoExitWitness : RecursiveArrivalInstance where
  raw :=
    ([mkRawComponent 3 0 [1, 2] [1] [(0, ((true, 0), (false, 1)))]
        [((0, 1), ((false, 1), (false, 1))), ((0, 2), ((false, 2), (false, 2)))],
      mkRawComponent 3 0 [1, 2] [0] [(0, ((true, 0), (false, 1)))]
        [((0, 1), ((false, 1), (false, 1))), ((0, 2), ((false, 2), (false, 2)))]], 1)
  wf := by decide

/-- Non-degenerate 2-component `2-exit` instance whose run enters `G²` (`0 → 3`) and cycles inside
`G²` (`3 ↔ 4`), finishing via a just-overflowing recursive switching flow. -/
def overflowingTwoExitWitness : RecursiveArrivalInstance where
  raw :=
    ([mkRawComponent 3 0 [1, 2] [1] [(0, ((true, 0), (false, 1)))]
        [((0, 1), ((false, 1), (false, 1))), ((0, 2), ((false, 2), (false, 2)))],
      mkRawComponent 5 0 [1, 2] []
        [(0, ((false, 3), (false, 3))), (3, ((false, 4), (false, 4))),
         (4, ((false, 3), (false, 3)))] []], 1)
  wf := by decide

private theorem mem_exits_of_decide {I : RecursiveArrivalInstance} (l : Fin I.numComps)
    (n : I.toGraph.Node l) (h : decide (n.val ∈ rawExits (I.comp l)) = true) :
    n ∈ I.toGraph.exits l :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ n, of_decide_eq_true h⟩

private theorem notMem_exits_of_decide {I : RecursiveArrivalInstance} (l : Fin I.numComps)
    (n : I.toGraph.Node l) (h : decide (n.val ∈ rawExits (I.comp l)) = false) :
    n ∉ I.toGraph.exits l :=
  fun hm => Bool.false_ne_true (h.symm.trans (decide_eq_true (Finset.mem_filter.mp hm).2))

/-- Unconditional non-vacuity theorem certifying non-trivial positive (`TwoExitRecursiveArrival`)
and negative (recursive lasso and intra-component overflow) multi-component instances. -/
theorem recursiveArrival_nonvacuity :
    terminatingTwoExitWitness.numComps = 2 ∧
    terminatingTwoExitWitness ∈ TwoExitRecursiveArrival ∧
    terminatingTwoExitWitness ∈ RecursiveArrival ∧
    lassoedTwoExitWitness.numComps = 2 ∧
    lassoedTwoExitWitness.IsTwoExit ∧
    ¬lassoedTwoExitWitness.toGraph.Terminates ∧
    lassoedTwoExitWitness ∉ RecursiveArrival ∧
    overflowingTwoExitWitness.numComps = 2 ∧
    overflowingTwoExitWitness.IsTwoExit ∧
    ¬overflowingTwoExitWitness.toGraph.Terminates ∧
    overflowingTwoExitWitness ∉ RecursiveArrival := by
  have hterm : terminatingTwoExitWitness ∈ RecursiveArrival := by
    let G := terminatingTwoExitWitness.toGraph
    let b0 : G.Box 0 := ⟨0, by decide⟩
    have hnx0 : G.entry 0 ∉ G.exits 0 := notMem_exits_of_decide 0 _ (by decide)
    have hnx1 : G.entry (G.boxLabel 0 b0) ∉ G.exits (G.boxLabel 0 b0) :=
      notMem_exits_of_decide (G.boxLabel 0 b0) _ (by decide)
    let q₁ := G.flip 0 ⟨.node (G.entry 0), hnx0⟩ (G.initSwitch 0)
    let d1 : G.Node (G.boxLabel 0 b0) := ⟨1, by decide⟩
    have hd1 : d1 ∈ G.exits (G.boxLabel 0 b0) :=
      mem_exits_of_decide (G.boxLabel 0 b0) d1 (by decide)
    have h1 : G.compRun 0 1 = ⟨0, .nil, .callPort b0, q₁⟩ := by
      rw [G.compRun_succ, G.compRun_zero, RecArrivalGraph.initState_eq_mk,
        G.step_node_of_notMem .nil hnx0]; rfl
    have h2 : G.compRun 0 2 = ⟨G.boxLabel 0 b0, RecArrivalGraph.CallStack.nil.snoc b0 q₁,
        .node (G.entry (G.boxLabel 0 b0)), G.initSwitch (G.boxLabel 0 b0)⟩ := by
      rw [G.compRun_succ, h1]; rfl
    have h3 : ∃ q', G.compRun 0 3 = ⟨G.boxLabel 0 b0, RecArrivalGraph.CallStack.nil.snoc b0 q₁,
        .node d1, q'⟩ := by
      rw [G.compRun_succ, h2, G.step_node_of_notMem _ hnx1]; exact ⟨_, rfl⟩
    obtain ⟨q', h3⟩ := h3
    have h4 : G.compRun 0 4 = ⟨0, .nil, .retPort b0 ⟨d1, hd1⟩, q₁⟩ := by
      rw [G.compRun_succ, h3, G.step_node_snoc_of_mem .nil b0 q₁ hd1 q']
    have h5 : ∃ q₅, G.compRun 0 5 =
        ⟨0, .nil, .node terminatingTwoExitWitness.targetExit.1, q₅⟩ := by
      rw [G.compRun_succ, h4]; dsimp only [RecArrivalGraph.step_apply]
      cases q₁ ⟨.retPort b0 ⟨d1, hd1⟩, trivial⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨q₅, h5⟩ := h5
    have hre : (G.compRun 0 5).IsRootExit := by
      rw [h5]; exact ⟨rfl, terminatingTwoExitWitness.targetExit.2⟩
    refine ⟨terminatingTwoExitWitness.targetExit.2, 5, fun i hi => ⟨q₅, ?_⟩⟩
    have heq : G.compRun 0 i = G.compRun 0 5 := by
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ m _ ih => rw [G.compRun_succ, ih, G.step_eq_self_of_isRootExit hre]
    exact heq.trans h5
  have ht2 : terminatingTwoExitWitness.IsTwoExit :=
    (checkIsTwoExit_iff terminatingTwoExitWitness).mp (by decide)
  have hl2 : lassoedTwoExitWitness.IsTwoExit :=
    (checkIsTwoExit_iff lassoedTwoExitWitness).mp (by decide)
  have hnt_lasso : ¬lassoedTwoExitWitness.toGraph.Terminates := by
    let G := lassoedTwoExitWitness.toGraph
    let b0 : G.Box 0 := ⟨0, by decide⟩
    let b1 : G.Box 1 := ⟨0, by decide⟩
    have hnx0 : G.entry 0 ∉ G.exits 0 := notMem_exits_of_decide 0 _ (by decide)
    have hnx1 : G.entry 1 ∉ G.exits 1 := notMem_exits_of_decide 1 _ (by decide)
    let q₁ := G.flip 0 ⟨.node (G.entry 0), hnx0⟩ (G.initSwitch 0)
    let s₁ : G.CallStack 0 1 := RecArrivalGraph.CallStack.nil.snoc b0 q₁
    let q₃ := G.flip 1 ⟨.node (G.entry 1), hnx1⟩ (G.initSwitch 1)
    let s₂ : G.CallStack 0 0 := s₁.snoc b1 q₃
    have h1 : G.mainRun 1 = ⟨0, .nil, .callPort b0, q₁⟩ := by
      rw [RecArrivalGraph.mainRun_eq_compRun, G.compRun_succ, G.compRun_zero,
        RecArrivalGraph.initState_eq_mk,
        G.step_node_of_notMem .nil hnx0]; rfl
    have h2 : G.mainRun 2 = ⟨1, s₁, .node (G.entry 1), G.initSwitch 1⟩ := by
      rw [RecArrivalGraph.mainRun_eq_compRun, G.compRun_succ, show G.compRun 0 1 =
        G.mainRun 1 from rfl, h1]
      rfl
    have h3 : G.mainRun 3 = ⟨1, s₁, .callPort b1, q₃⟩ := by
      rw [RecArrivalGraph.mainRun_eq_compRun, G.compRun_succ, show G.compRun 0 2 =
        G.mainRun 2 from rfl, h2,
        G.step_node_of_notMem s₁ hnx1]; rfl
    have h4 : G.mainRun 4 = ⟨0, s₂, .node (G.entry 0), G.initSwitch 0⟩ := by
      rw [RecArrivalGraph.mainRun_eq_compRun, G.compRun_succ, show G.compRun 0 3 =
        G.mainRun 3 from rfl, h3]
      rfl
    refine G.rec_depth_bound (γ := G.mainRun 4) ⟨4, rfl⟩ ?_
    have hd4 : (G.mainRun 4).stack.depth = 2 := by
      rw [h4]; exact rfl
    rw [hd4]; decide
  have ho2 : overflowingTwoExitWitness.IsTwoExit :=
    (checkIsTwoExit_iff overflowingTwoExitWitness).mp (by decide)
  have hnt_ov : ¬overflowingTwoExitWitness.toGraph.Terminates := by
    let G := overflowingTwoExitWitness.toGraph
    let b0 : G.Box 0 := ⟨0, by decide⟩
    let n3 : G.Node 1 := ⟨3, by decide⟩
    let n4 : G.Node 1 := ⟨4, by decide⟩
    have hnx00 : G.entry 0 ∉ G.exits 0 := notMem_exits_of_decide 0 _ (by decide)
    have hnx10 : G.entry 1 ∉ G.exits 1 := notMem_exits_of_decide 1 _ (by decide)
    have hnx3 : n3 ∉ G.exits 1 := notMem_exits_of_decide 1 n3 (by decide)
    have hnx4 : n4 ∉ G.exits 1 := notMem_exits_of_decide 1 n4 (by decide)
    let q₁ := G.flip 0 ⟨.node (G.entry 0), hnx00⟩ (G.initSwitch 0)
    let s₁ : G.CallStack 0 1 := RecArrivalGraph.CallStack.nil.snoc b0 q₁
    have h1 : G.mainRun 1 = ⟨0, .nil, .callPort b0, q₁⟩ := by
      rw [RecArrivalGraph.mainRun_eq_compRun, G.compRun_succ, G.compRun_zero,
        RecArrivalGraph.initState_eq_mk,
        G.step_node_of_notMem .nil hnx00]; rfl
    have h2 : G.mainRun 2 = ⟨1, s₁, .node (G.entry 1), G.initSwitch 1⟩ := by
      rw [RecArrivalGraph.mainRun_eq_compRun, G.compRun_succ, show G.compRun 0 1 =
        G.mainRun 1 from rfl, h1]
      rfl
    have h3 : ∃ q, G.mainRun 3 = ⟨1, s₁, .node n3, q⟩ := by
      rw [RecArrivalGraph.mainRun_eq_compRun, G.compRun_succ, show G.compRun 0 2 =
        G.mainRun 2 from rfl, h2,
        G.step_node_of_notMem s₁ hnx10]
      exact ⟨_, rfl⟩
    have hinv : ∀ m : ℕ, ∃ q : G.SwitchPos 1, G.mainRun (m + 3) =
        ⟨1, s₁, .node (if m % 2 = 0 then n3 else n4), q⟩ := by
      intro m; induction m with
      | zero => exact h3
      | succ m ih =>
        obtain ⟨q, hq⟩ := ih
        have hms : G.mainRun (m + 1 + 3) = G.step (G.mainRun (m + 3)) := G.compRun_succ 0 (m + 3)
        rw [hms, hq]
        by_cases hev : m % 2 = 0
        · have hodd : (m + 1) % 2 ≠ 0 := by omega
          simp only [hev, ↓reduceIte, hodd, G.step_node_of_notMem s₁ hnx3]
          cases q ⟨.node n3, hnx3⟩ <;> exact ⟨_, rfl⟩
        · have hev' : (m + 1) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte, hev', G.step_node_of_notMem s₁ hnx4]
          cases q ⟨.node n4, hnx4⟩ <;> exact ⟨_, rfl⟩
    rintro ⟨d, -, t, ht⟩
    obtain ⟨q₀, hq₀⟩ := ht (t + 3) (by omega)
    obtain ⟨q₂, hq₂⟩ := hinv t
    have hdep := congrArg (fun γ : G.State 0 => γ.stack.depth) (hq₀.symm.trans hq₂)
    exact Nat.zero_ne_one hdep
  exact ⟨rfl, ⟨ht2, hterm⟩, hterm, rfl, hl2, hnt_lasso, fun h => hnt_lasso ⟨_, h⟩,
    rfl, ho2, hnt_ov, fun h => hnt_ov ⟨_, h⟩⟩

/-- Non-degenerate `RecArrivalGraphInstance` with `Ex_1 = ∅` (demonstrating that
`SearchRecursiveArrival` accepts graphs without a target exit in `Ex_1`). -/
def emptyExitGraphWitness : RecArrivalGraphInstance where
  raw :=
    [mkRawComponent 3 0 [] []
      [(0, ((false, 1), (false, 1))), (1, ((false, 2), (false, 2))),
       (2, ((false, 1), (false, 1)))] []]
  wf := by decide

/-- Unconditional non-vacuity theorem for `SearchRecursiveArrival` when `Ex_1 = ∅`:
`emptyExitGraphWitness` has empty exit set `Ex_1 = ∅`, does not terminate, and admits a unique
finished run-like RSF witness which is necessarily just-overflowing. -/
theorem emptyExitGraph_nonvacuity :
    emptyExitGraphWitness.toGraph.exits 0 = ∅ ∧
    ¬emptyExitGraphWitness.toGraph.Terminates ∧
    ∃! w : List Bool, SearchRecursiveArrival emptyExitGraphWitness w ∧
      ∃ X, emptyExitGraphWitness.toGraph.IsRunLikeRSF X ∧
        emptyExitGraphWitness.toGraph.IsJustOverflowing X ∧
        w = emptyExitGraphWitness.encodeFlow X := by
  have hex : emptyExitGraphWitness.toGraph.exits 0 = ∅ :=
    Finset.card_eq_zero.mp (emptyExitGraphWitness.exits_card_eq 0)
  have hnt : ¬emptyExitGraphWitness.toGraph.Terminates := by
    rintro ⟨d, hd, -⟩; rw [hex] at hd; exact Finset.notMem_empty _ hd
  obtain ⟨w, hw, hu⟩ := searchRecursiveArrival_existsUnique emptyExitGraphWitness
  obtain ⟨X, hrl, hfin, rfl⟩ := hw
  have hnc : ¬emptyExitGraphWitness.toGraph.IsCompleteRSF X := by
    intro hc
    rw [RecArrivalGraph.isCompleteRSF_iff, RecArrivalGraph.mem_completeComps_iff] at hc
    cases hcv : emptyExitGraphWitness.toGraph.currVertex 0 (X 0) <;> rw [hcv] at hc
    · rw [CompVertex.isExit_node, hex] at hc; exact Finset.notMem_empty _ hc
    · exact hc
    · exact hc
  have hnl : ¬emptyExitGraphWitness.toGraph.IsLassoedRSF X := by
    intro hl
    have hact : emptyExitGraphWitness.toGraph.activeComp X = 0 :=
      Fin.ext (Nat.lt_one_iff.mp (emptyExitGraphWitness.toGraph.activeComp X).isLt)
    rw [RecArrivalGraph.isLassoedRSF_iff, RecArrivalGraph.mem_pendingComps_iff, hact] at hl
    cases hcv : emptyExitGraphWitness.toGraph.currVertex 0 (X 0) <;> rw [hcv] at hl
    · exact hl
    · exact Fin.elim0 ‹_›
    · exact hl
  have hjo : emptyExitGraphWitness.toGraph.IsJustOverflowing X := by
    rcases hfin with hc | hl | hjo
    · exact absurd hc hnc
    · exact absurd hl hnl
    · exact hjo
  refine ⟨hex, hnt, emptyExitGraphWitness.encodeFlow X,
    ⟨⟨X, hrl, hfin, rfl⟩, X, hrl, hjo, rfl⟩, fun w' ⟨hw', _⟩ => hu w' hw'⟩

attribute [nolint defsWithUnderscore] flowWitnessPoly checkIsTwoExit lassoedTwoExitWitness
  overflowingTwoExitWitness emptyExitGraphWitness

end Papers.arxiv_2310_01004
