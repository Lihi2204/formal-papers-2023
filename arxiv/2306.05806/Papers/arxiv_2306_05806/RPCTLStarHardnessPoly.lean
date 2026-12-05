module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.RPCTLStarHardnessDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificate for the `HWord → PCTL*(◇,□) / rPCTL*` Reduction (Theorem 3)

Proves `ComputableInPolyTime` for `hardDAG`, `hwordToPCTLStar`, and `hwordToRPCTLStar` on
`HWord.Instance q` under `HWord.encInstance q`.

## Main results

* `Papers.arxiv_2306_05806.hardDAG_poly`
* `Papers.arxiv_2306_05806.hwordToPCTLStar_poly`
* `Papers.arxiv_2306_05806.hwordToRPCTLStar_poly`
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Cslib.Complexity.NCL
open scoped Papers.arxiv_2306_05806 Cslib.Complexity.NCL.HWord

section PolyTimeHardness

private theorem mkNode_poly' {α : Type} {encIn : α ↪ List Bool}
    (k : StarDAGNodeKind) {a b : α → ℕ} {op : α → CompOp} {lam : α → ℚ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hop : ComputableInPolyTime op encIn encCompOp)
    (hlam : ComputableInPolyTime lam encIn encRat) :
    ComputableInPolyTime (fun x => StarDAGNode.ofFields (k, a x, b x, op x, lam x))
      encIn encStarDAGNode := by
  have hof : ComputableInPolyTime StarDAGNode.ofFields encStarDAGNodeFields encStarDAGNode := by
    let br : StarDAGNodeKind → StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ →
        StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ := fun kd p =>
      match kd with
      | .stateAtom => (.stateAtom, p.2.1, 0, .ge, 0)
      | .stateNeg => (.stateNeg, p.2.1, 0, .ge, 0)
      | .stateAnd => (.stateAnd, p.2.1, p.2.2.1, .ge, 0)
      | .stateOr => (.stateOr, p.2.1, p.2.2.1, .ge, 0)
      | .stateImp => (.stateImp, p.2.1, p.2.2.1, .ge, 0)
      | .stateProb => (.stateProb, p.2.1, 0, p.2.2.2.1, p.2.2.2.2)
      | .pathOfState => (.pathOfState, p.2.1, 0, .ge, 0)
      | .pathNeg => (.pathNeg, p.2.1, 0, .ge, 0)
      | .pathAnd => (.pathAnd, p.2.1, p.2.2.1, .ge, 0)
      | .pathOr => (.pathOr, p.2.1, p.2.2.1, .ge, 0)
      | .pathImp => (.pathImp, p.2.1, p.2.2.1, .ge, 0)
      | .pathNext => (.pathNext, p.2.1, 0, .ge, 0)
      | .pathEventually => (.pathEventually, p.2.1, 0, .ge, 0)
      | .pathAlways => (.pathAlways, p.2.1, 0, .ge, 0)
    have h : ComputableInPolyTime (fun p : StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ => br p.1 p)
        encStarDAGNodeFields encStarDAGNodeFields := by
      refine finite_cases (input := encStarDAGNodeFields) (output := encStarDAGNodeFields)
        (tag := fun p => p.1) (branch := br) (fst _ _) fun kd => ?_
      have hi : ComputableInPolyTime (fun p : StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ => p.2.1)
          encStarDAGNodeFields encUnary := (fst _ _).comp (snd _ _)
      have hj : ComputableInPolyTime (fun p : StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ => p.2.2.1)
          encStarDAGNodeFields encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
      have ho : ComputableInPolyTime (fun p : StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ => p.2.2.2.1)
          encStarDAGNodeFields encCompOp :=
        (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
      have hl : ComputableInPolyTime (fun p : StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ => p.2.2.2.2)
          encStarDAGNodeFields encRat :=
        (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
      cases kd <;> dsimp only [br]
      · exact (const StarDAGNodeKind.stateAtom).prod
          (hi.prod ((const 0).prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.stateNeg).prod
          (hi.prod ((const 0).prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.stateAnd).prod
          (hi.prod (hj.prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.stateOr).prod
          (hi.prod (hj.prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.stateImp).prod
          (hi.prod (hj.prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.stateProb).prod (hi.prod ((const 0).prod (ho.prod hl)))
      · exact (const StarDAGNodeKind.pathOfState).prod
          (hi.prod ((const 0).prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.pathNeg).prod
          (hi.prod ((const 0).prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.pathAnd).prod
          (hi.prod (hj.prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.pathOr).prod
          (hi.prod (hj.prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.pathImp).prod
          (hi.prod (hj.prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.pathNext).prod
          (hi.prod ((const 0).prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.pathEventually).prod
          (hi.prod ((const 0).prod ((const CompOp.ge).prod (const 0))))
      · exact (const StarDAGNodeKind.pathAlways).prod
          (hi.prod ((const 0).prod ((const CompOp.ge).prod (const 0))))
    exact h.of_enc_eq fun p => congrArg encStarDAGNodeFields (by
      rcases p with ⟨kd, a, b, op, lam⟩
      cases kd <;> rfl)
  exact hof.comp ((const k).prod (ha.prod (hb.prod (hop.prod hlam))))

private theorem pushNode_poly {α : Type} {encIn : α ↪ List Bool}
    {nds : α → List StarDAGNode} {nd : α → StarDAGNode}
    (hnds : ComputableInPolyTime nds encIn (encList encStarDAGNode))
    (hnd : ComputableInPolyTime nd encIn encStarDAGNode) :
    ComputableInPolyTime (fun x => pushNode (nds x) (nd x)) encIn
      (encPair (encList encStarDAGNode) encUnary) :=
  ((listAppend encStarDAGNode).comp
    (hnds.prod ((cons encStarDAGNode).comp (hnd.prod (const []))))).prod
    ((ComputableInPolyTime.length encStarDAGNode).comp hnds)

private theorem pushChain_poly {α : Type} {encIn : α ↪ List Bool}
    (k : StarDAGNodeKind) (op : ℕ → ℕ → StarDAGNode)
    (hop : ∀ a b, op a b = StarDAGNode.ofFields (k, a, b, .ge, 0))
    {nds : α → List StarDAGNode} {init : α → ℕ} {xs : α → List ℕ}
    (hnds : ComputableInPolyTime nds encIn (encList encStarDAGNode))
    (hinit : ComputableInPolyTime init encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => pushChain (nds x) op (init x) (xs x)) encIn
      (encPair (encList encStarDAGNode) encUnary) := by
  have hbase := (ComputableInPolyTime.length encStarDAGNode).comp hnds
  have hxlen := (ComputableInPolyTime.length encUnary).comp hxs
  have hch : ComputableInPolyTime
      (fun x => chainFrom op (nds x).length (init x) (xs x)) encIn (encList encStarDAGNode) := by
    refine mapWithInput (unary_range' hxlen) ?_
    let encP := encPair encIn encUnary
    have hx : ComputableInPolyTime (fun p : α × ℕ => p.1) encP encIn := fst _ _
    have hi : ComputableInPolyTime (fun p : α × ℕ => p.2) encP encUnary := snd _ _
    have hprev := (unary_eq' hi (const 0)).ite (hinit.comp hx)
      (unary_sub' (unary_add' (hbase.comp hx) hi) (const 1))
    have hcur := listGetDWithInput (hxs.comp hx) hi 0
    exact (mkNode_poly' k hprev hcur (const .ge) (const 0)).of_enc_eq fun p =>
      congrArg encStarDAGNode (by
        dsimp only [Function.comp_apply]
        rw [hop]
        by_cases h0 : p.2 = 0 <;> simp [h0])
  have hroot : ComputableInPolyTime
      (fun x => chainRoot (nds x).length (init x) (xs x)) encIn encUnary :=
    ((unary_eq' hxlen (const 0)).ite hinit
      (unary_sub' (unary_add' hbase hxlen) (const 1))).of_enc_eq fun x =>
      congrArg encUnary (by rw [chainRoot_eq]; by_cases h0 : (xs x).length = 0 <;> simp [h0])
  exact ((listAppend encStarDAGNode).comp (hnds.prod hch)).prod hroot

private theorem foldl_const_list_poly {α β ι : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (l : List ι) {init : α → β} {step : ι → α → β → β}
    (hinit : ComputableInPolyTime init encA encB)
    (hstep : ∀ u ∈ l,
      ComputableInPolyTime (fun p : α × β => step u p.1 p.2) (encPair encA encB) encB) :
    ComputableInPolyTime (fun x => l.foldl (fun acc u => step u x acc) (init x)) encA encB := by
  induction l generalizing init with
  | nil => exact hinit
  | cons u us ih =>
    exact ih ((hstep u (by simp)).comp (id'.prod hinit)) fun v hv => hstep v (by simp [hv])

private theorem length_encStarDAGNode_le (nd : StarDAGNode) {M : ℕ}
    (h1 : nd.toFields.2.1 ≤ M) (h2 : nd.toFields.2.2.1 ≤ M) (hlam : nd.toFields.2.2.2.2 = 0) :
    (encStarDAGNode nd).length ≤ 10 * M + 80 := by
  have h : (encStarDAGNode nd).length = (encStarDAGNodeFields nd.toFields).length := rfl
  rw [h]
  rcases htf : nd.toFields with ⟨kd, a, b, op, lam⟩
  rw [htf] at h1 h2 hlam
  dsimp only at h1 h2 hlam
  subst hlam
  have hkd : (encStarDAGNodeKind kd).length ≤ 14 := by cases kd <;> decide
  have hop : (encCompOp op).length ≤ 5 := by cases op <;> decide
  have hrat0 : (encRat 0).length = 4 := by decide
  change (encPair encStarDAGNodeKind (encPair encUnary (encPair encUnary
    (encPair encCompOp encRat))) (kd, a, b, op, 0)).length ≤ 10 * M + 80
  simp only [length_encPair, encUnary_apply, List.length_replicate, hrat0]
  omega

attribute [local irreducible] encRat encIntBin encNat encUnary encRatDTMC
  encStarDAGNode encPCTLStarDAG encPCTLStarMCInstance encRPCTLStarMCInstance

private theorem length_encList_encStarDAGNode_le (l : List StarDAGNode) {B : ℕ}
    (h : ∀ nd ∈ l, (encStarDAGNode nd).length ≤ B) :
    (encList encStarDAGNode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil =>
    change ([] : List Bool).length ≤ 0 * (2 * B + 1)
    simp
  | cons nd l ih =>
    have hcons : (encList encStarDAGNode (nd :: l)).length =
        2 * (encStarDAGNode nd).length + 1 + (encList encStarDAGNode l).length := by
      change (Turing.MultiTapeTM.frame (encStarDAGNode nd) ++ encList encStarDAGNode l).length = _
      rw [List.length_append, length_frame]
    have hnd := h nd (by simp)
    have hl := ih fun x hx => h x (by simp [hx])
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem length_encList_encUnary_le (l : List ℕ) {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil =>
    change ([] : List Bool).length ≤ 0 * (2 * B + 1)
    simp
  | cons a l ih =>
    have hcons : (encList encUnary (a :: l)).length =
        2 * (encUnary a).length + 1 + (encList encUnary l).length := by
      change (Turing.MultiTapeTM.frame (encUnary a) ++ encList encUnary l).length = _
      rw [List.length_append, length_frame]
    have ha : (encUnary a).length ≤ B := by
      simpa only [encUnary_apply, List.length_replicate] using h a (by simp)
    have hl := ih fun x hx => h x (by simp [hx])
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem foldl_nodes_poly {α : Type} {encIn : α ↪ List Bool}
    {count : α → ℕ} {initNds : α → List StarDAGNode}
    {step : α → List StarDAGNode × List ℕ → ℕ → List StarDAGNode × List ℕ}
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime initNds encIn (encList encStarDAGNode))
    (hstep : ComputableInPolyTime
      (fun p : (α × List StarDAGNode × List ℕ) × ℕ => step p.1.1 p.1.2 p.2)
      (encPair (encPair encIn (encPair (encList encStarDAGNode) (encList encUnary))) encUnary)
      (encPair (encList encStarDAGNode) (encList encUnary)))
    (gN gI : α → ℕ)
    (hgN : PolyBounded (fun x => (encIn x).length) gN)
    (hgI : PolyBounded (fun x => (encIn x).length) gI)
    (hgrow : ∀ x i, i ≤ count x →
      let st := (List.range i).foldl (step x) (initNds x, [])
      st.1.length ≤ gN x ∧ st.2.length ≤ gI x ∧
      (∀ nd ∈ st.1, nd.toFields.2.1 ≤ gN x ∧ nd.toFields.2.2.1 ≤ gN x ∧
        nd.toFields.2.2.2.2 = 0) ∧
      (∀ idx ∈ st.2, idx ≤ gN x)) :
    ComputableInPolyTime
      (fun x => (List.range (count x)).foldl (step x) (initNds x, []))
      encIn (encPair (encList encStarDAGNode) (encList encUnary)) := by
  let B : α → ℕ := fun x =>
    2 * (gN x * (2 * (10 * gN x + 80) + 1)) + 1 + gI x * (2 * gN x + 1)
  have hB : PolyBounded (fun x => (encIn x).length) B := by
    have h1 : PolyBounded (fun x => (encIn x).length) (fun x => 2 * (10 * gN x + 80) + 1) :=
      ((PolyBounded.const 2).mul
        (((PolyBounded.const 10).mul hgN).add (PolyBounded.const 80))).add (PolyBounded.const 1)
    have h2 : PolyBounded (fun x => (encIn x).length) (fun x => 2 * gN x + 1) :=
      ((PolyBounded.const 2).mul hgN).add (PolyBounded.const 1)
    exact (((PolyBounded.const 2).mul (hgN.mul h1)).add (PolyBounded.const 1)).add (hgI.mul h2)
  refine foldlWith (encP := encIn) (encA := encUnary) (encL := encList encUnary)
    (par := id) (list := fun x => List.range (count x))
    (init := fun x => (initNds x, [])) (step := step)
    id' (unary_range' hcount) (hinit.prod (const [])) hstep (B := B) hB ?_
  intro x i hi
  have htake : (List.range (count x)).take i = List.range i := by
    have hil : i ≤ count x := by simpa using hi
    apply List.ext_getElem (by simp [hil])
    intro j hj _; simp
  rw [htake]
  obtain ⟨hN, hI, hnds, hidxs⟩ := hgrow x i (by simpa using hi)
  set st := (List.range i).foldl (step x) (initNds x, [])
  have hlen1 : (encList encStarDAGNode st.1).length ≤ gN x * (2 * (10 * gN x + 80) + 1) :=
    (length_encList_encStarDAGNode_le st.1 fun nd hnd =>
      length_encStarDAGNode_le nd (hnds nd hnd).1 (hnds nd hnd).2.1 (hnds nd hnd).2.2).trans
      (Nat.mul_le_mul_right _ hN)
  have hlen2 : (encList encUnary st.2).length ≤ gI x * (2 * gN x + 1) :=
    (length_encList_encUnary_le st.2 hidxs).trans (Nat.mul_le_mul_right _ hI)
  rw [length_encPair]
  dsimp only [B, id_eq]
  change 2 * (encList encStarDAGNode st.1).length + 1 + (encList encUnary st.2).length ≤ _
  omega

/-- Uniform node/field bound invariant used to bound intermediate DAG sizes in polynomial time. -/
private def BoundAll (nds : List StarDAGNode) (M : ℕ) : Prop :=
  nds.length ≤ M ∧ ∀ nd ∈ nds, nd.toFields.2.1 ≤ M ∧ nd.toFields.2.2.1 ≤ M ∧
    nd.toFields.2.2.2.2 = 0

private theorem boundAll_mono {nds : List StarDAGNode} {M₁ M₂ : ℕ}
    (h : BoundAll nds M₁) (hle : M₁ ≤ M₂) : BoundAll nds M₂ :=
  ⟨h.1.trans hle, fun nd hnd =>
    let ⟨a, b, c⟩ := h.2 nd hnd
    ⟨a.trans hle, b.trans hle, c⟩⟩

private theorem boundAll_pushNode {nds : List StarDAGNode} {nd : StarDAGNode} {M : ℕ}
    (h : BoundAll nds M) (h1 : nd.toFields.2.1 ≤ M + 1) (h2 : nd.toFields.2.2.1 ≤ M + 1)
    (hlam : nd.toFields.2.2.2.2 = 0) :
    BoundAll (pushNode nds nd).1 (M + 1) := by
  have hl := h.1
  refine ⟨by simp; omega, fun x hx => ?_⟩
  simp only [pushNode_fst, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · obtain ⟨a, b, c⟩ := h.2 x hx; exact ⟨by omega, by omega, c⟩
  · exact ⟨h1, h2, hlam⟩

private theorem boundAll_pushChain (op : ℕ → ℕ → StarDAGNode)
    (hop : ∀ a b, (op a b).toFields.2.1 = a ∧ (op a b).toFields.2.2.1 = b ∧
      (op a b).toFields.2.2.2.2 = 0)
    {nds : List StarDAGNode} {init : ℕ} {xs : List ℕ} {M : ℕ}
    (h : BoundAll nds M) (hinit : init ≤ M) (hxs : ∀ x ∈ xs, x ≤ M) :
    BoundAll (pushChain nds op init xs).1 (M + xs.length) ∧
      (pushChain nds op init xs).2 ≤ M + xs.length := by
  have hl := h.1
  refine ⟨⟨by simp [chainFrom_eq]; omega, fun x hx => ?_⟩, ?_⟩
  · simp only [pushChain_fst, chainFrom_eq, List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with hx | ⟨i, hi, rfl⟩
    · obtain ⟨a, b, c⟩ := h.2 x hx; exact ⟨by omega, by omega, c⟩
    · obtain ⟨h1, h2, h3⟩ := hop _ _
      have hxi : xs.getD i 0 ≤ M :=
        hxs _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      refine ⟨by rw [h1]; split_ifs <;> omega, by rw [h2]; omega, h3⟩
  · simp only [pushChain_snd, chainRoot_eq]
    split_ifs <;> omega

private theorem boundAll_hardBaseNodes (q m : ℕ) :
    BoundAll (hardBaseNodes q m) ((2 * m + 4) * (q + 2) + 6) := by
  have hlen : (hardBaseNodes q m).length = 6 + (q + 2) + (2 * (m + 1) + 1) * (q + 2) :=
    (hardBaseNodes_ok q m).2.1
  refine ⟨by rw [hlen]; nlinarith, fun nd hnd => ?_⟩
  rw [hardBaseNodes_eq] at hnd
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hnd
  rcases hnd with ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨a, ha, rfl⟩) | ⟨idx, hidx, rfl⟩
  · exact ⟨by simp, by simp, rfl⟩
  · exact ⟨by simp, by simp, rfl⟩
  · exact ⟨by simp, by simp, rfl⟩
  · exact ⟨by simp, by simp, rfl⟩
  · exact ⟨by simp, by simp, rfl⟩
  · exact ⟨by simp, by simp, rfl⟩
  · exact ⟨by simp; nlinarith, by simp, rfl⟩
  · split_ifs with hr0
    · refine ⟨?_, by simp, rfl⟩
      simp only [StarDAGNode.toFields_pathOfState]
      have : idx % (q + 2) < q + 2 := Nat.mod_lt _ (by omega)
      nlinarith
    · refine ⟨?_, by simp, rfl⟩
      simp only [StarDAGNode.toFields_pathNext]
      rw [hardIdxAt_eq]
      have hdm := Nat.div_add_mod idx (q + 2)
      have hrpos : 1 ≤ idx / (q + 2) := Nat.pos_of_ne_zero hr0
      have h1 : (idx / (q + 2) - 1) * (q + 2) + idx % (q + 2) ≤ idx := by
        have : (idx / (q + 2) - 1) * (q + 2) ≤ (q + 2) * (idx / (q + 2)) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      nlinarith

private abbrev hardM0 (q m : ℕ) : ℕ := (2 * m + 4) * (q + 2) + 6

private theorem hardM0_ge_five (q m : ℕ) : 5 ≤ hardM0 q m := by
  dsimp [hardM0]; omega

private theorem hardIdxAt_le_M0 (q m r a : ℕ) (hr : r ≤ 2 * (m + 1)) (ha : a < q + 2) :
    hardIdxAt q r a ≤ hardM0 q m := by
  rw [hardIdxAt_eq]
  dsimp only [hardM0]
  have hmul : r * (q + 2) ≤ (2 * m + 2) * (q + 2) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

private theorem hardIdxAt_poly {α : Type} {encIn : α ↪ List Bool} (q : ℕ) {r a : α → ℕ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => hardIdxAt q (r x) (a x)) encIn encUnary :=
  unary_add' (unary_add' (const (6 + (q + 2))) (unary_mul' hr (const (q + 2)))) ha

private theorem hwordSource_poly (q : ℕ) :
    ComputableInPolyTime (fun x : HWord.Instance q => x.source)
      (HWord.encInstance q) (HWord.encWord q) :=
  HWord.encInstance_source_polyTime q id'

private theorem hwordLen_poly (q : ℕ) :
    ComputableInPolyTime (fun x : HWord.Instance q => x.source.length)
      (HWord.encInstance q) encUnary :=
  (ComputableInPolyTime.length (encFinEnum (Fin q))).comp (hwordSource_poly q)

private theorem hwordLen_polyBounded (q : ℕ) :
    PolyBounded (fun x : HWord.Instance q => (HWord.encInstance q x).length)
      (fun x => x.source.length) := by
  simpa only [encUnary_apply, List.length_replicate] using (hwordLen_poly q).polyBounded_length

private abbrev encHardStep (q : ℕ) :
    ((HWord.Instance q × List StarDAGNode × List ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair (HWord.encInstance q) (encPair (encList encStarDAGNode) (encList encUnary)))
    encUnary

private theorem hardStep_inst_poly (q : ℕ) :
    ComputableInPolyTime
      (fun p : (HWord.Instance q × List StarDAGNode × List ℕ) × ℕ => p.1.1)
      (encHardStep q) (HWord.encInstance q) :=
  (fst _ _).comp (fst _ _)

private theorem hardStep_nds_poly (q : ℕ) :
    ComputableInPolyTime
      (fun p : (HWord.Instance q × List StarDAGNode × List ℕ) × ℕ => p.1.2.1)
      (encHardStep q) (encList encStarDAGNode) :=
  (fst _ _).comp ((snd _ _).comp (fst _ _))

private theorem hardStep_idxs_poly (q : ℕ) :
    ComputableInPolyTime
      (fun p : (HWord.Instance q × List StarDAGNode × List ℕ) × ℕ => p.1.2.2)
      (encHardStep q) (encList encUnary) :=
  (snd _ _).comp ((snd _ _).comp (fst _ _))

private theorem hardStep_idx_poly (q : ℕ) :
    ComputableInPolyTime
      (fun p : (HWord.Instance q × List StarDAGNode × List ℕ) × ℕ => p.2)
      (encHardStep q) encUnary :=
  snd _ _

private theorem hardStage12_bound (q : ℕ) (s : List ℕ) (hs : ∀ j < s.length, s.getD j 0 < q + 2) :
    let r := hardStage12 q s
    BoundAll r.1 (hardM0 q s.length + s.length + 4) ∧ r.2.1 ≤ hardM0 q s.length := by
  dsimp only
  rw [hardStage12_eq]
  dsimp only
  let m := s.length
  let M0 := hardM0 q m
  have hb0 : BoundAll (hardBaseNodes q m) M0 := boundAll_hardBaseNodes q m
  have hb1 : BoundAll (pushNode (hardBaseNodes q m) (.pathNeg (hardIdxAt q 0 q))).1 (M0 + 1) :=
    boundAll_pushNode hb0
      (by simp only [StarDAGNode.toFields_pathNeg]
          exact (hardIdxAt_le_M0 q m 0 q (by omega) (by omega)).trans (by omega))
      (by simp) rfl
  have hb2 : BoundAll (pushNode (pushNode (hardBaseNodes q m) (.pathNeg (hardIdxAt q 0 q))).1
      (.pathEventually (hardIdxAt q 0 (q + 1)))).1 (M0 + 2) :=
    boundAll_pushNode hb1
      (by simp only [StarDAGNode.toFields_pathEventually]
          exact (hardIdxAt_le_M0 q m 0 (q + 1) (by omega) (by omega)).trans (by omega))
      (by simp) rfl
  let startList := [hardIdxAt q 0 q, hardIdxAt q (m + 1) q] ++
    (List.range m).map fun j => hardIdxAt q (j + 1) (s.getD j 0)
  have hst_len : startList.length = m + 2 := by simp [startList]
  have hst_le : ∀ v ∈ startList, v ≤ M0 + 2 := by
    intro v hv
    simp only [startList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hv
    rcases hv with (rfl | rfl) | ⟨j, hj, rfl⟩
    · exact (hardIdxAt_le_M0 q m 0 q (by omega) (by omega)).trans (by omega)
    · exact (hardIdxAt_le_M0 q m (m + 1) q (by omega) (by omega)).trans (by omega)
    · exact (hardIdxAt_le_M0 q m (j + 1) _ (by omega) (hs j hj)).trans (by omega)
  have hb3 := (boundAll_pushChain StarDAGNode.pathAnd (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (init := 4) hb2 (by have := hardM0_ge_five q m; omega) hst_le).1
  exact ⟨boundAll_mono hb3 (by rw [hst_len]; dsimp [M0, m]; omega), hb0.1⟩

private theorem hardStage12_poly (q : ℕ) :
    ComputableInPolyTime (fun x : HWord.Instance q => hardStage12 q (x.source.map Fin.val))
      (HWord.encInstance q)
      (encPair (encList encStarDAGNode) (encPair encUnary (encPair encUnary encUnary))) := by
  let encIn := HWord.encInstance q
  have hval : ComputableInPolyTime (Fin.val : Fin q → ℕ) (encFinEnum (Fin q)) encUnary :=
    .of_finite _
  have hs : ComputableInPolyTime (fun x : HWord.Instance q => x.source.map Fin.val)
      encIn (encList encUnary) := hval.map.comp (hwordSource_poly q)
  have hm := hwordLen_poly q
  have hB : ComputableInPolyTime (fun x : HWord.Instance q => x.source.length + 1) encIn encUnary :=
    unary_add' hm (const 1)
  have hn0 : ComputableInPolyTime (fun x : HWord.Instance q => hardBaseNodes q x.source.length)
      encIn (encList encStarDAGNode) := by
    have hconst : ComputableInPolyTime
        (fun _ : HWord.Instance q =>
          [.stateAtom 0, .stateNeg 0, .stateOr 0 1, .stateAnd 0 1,
           .pathOfState 2, .pathOfState 3] ++ (List.range (q + 2)).map StarDAGNode.stateAtom)
        encIn (encList encStarDAGNode) := const _
    have hcnt : ComputableInPolyTime
        (fun x : HWord.Instance q => (2 * (x.source.length + 1) + 1) * (q + 2)) encIn encUnary :=
      unary_mul' (unary_add' (unary_mul' (const 2) hB) (const 1)) (const (q + 2))
    have hshift : ComputableInPolyTime
        (fun x : HWord.Instance q =>
          (List.range ((2 * (x.source.length + 1) + 1) * (q + 2))).map fun idx =>
            let r := idx / (q + 2)
            let a := idx % (q + 2)
            if r = 0 then .pathOfState (6 + a) else .pathNext (hardIdxAt q (r - 1) a))
        encIn (encList encStarDAGNode) := by
      refine mapWithInput (unary_range' hcnt) ?_
      have hidx : ComputableInPolyTime (fun z : HWord.Instance q × ℕ => z.2)
          (encPair encIn encUnary) encUnary := snd _ _
      have hr := unary_div' hidx (const (q + 2))
      have ha := unary_mod' hidx (const (q + 2))
      have hbr1 := mkNode_poly' .pathOfState (unary_add' (const 6) ha)
        (const 0) (const .ge) (const 0)
      have hprev := hardIdxAt_poly q (unary_sub' hr (const 1)) ha
      have hbr2 := mkNode_poly' .pathNext hprev (const 0) (const .ge) (const 0)
      exact ((unary_eq' hr (const 0)).ite hbr1 hbr2).of_enc_eq fun z =>
        congrArg encStarDAGNode (by
          dsimp only [Function.comp_apply]
          by_cases h0 : z.2 / (q + 2) = 0 <;> simp [h0])
    exact (listAppend encStarDAGNode).comp (hconst.prod hshift)
  have hp1 := pushNode_poly hn0 (const (StarDAGNode.pathNeg (hardIdxAt q 0 q)))
  have hp2 := pushNode_poly ((fst _ _).comp hp1)
    (const (StarDAGNode.pathEventually (hardIdxAt q 0 (q + 1))))
  have hBidx_q := hardIdxAt_poly q hB (const q)
  have hstart : ComputableInPolyTime
      (fun x : HWord.Instance q =>
        [hardIdxAt q 0 q, hardIdxAt q (x.source.length + 1) q] ++
          (List.range x.source.length).map fun j =>
            hardIdxAt q (j + 1) ((x.source.map Fin.val).getD j 0))
      encIn (encList encUnary) := by
    have hhead := (cons encUnary).comp ((const (hardIdxAt q 0 q)).prod
      ((cons encUnary).comp (hBidx_q.prod (const []))))
    have htail : ComputableInPolyTime
        (fun x : HWord.Instance q =>
          (List.range x.source.length).map fun j =>
            hardIdxAt q (j + 1) ((x.source.map Fin.val).getD j 0))
        encIn (encList encUnary) := by
      refine mapWithInput (unary_range' hm) ?_
      have hx : ComputableInPolyTime (fun z : HWord.Instance q × ℕ => z.1)
          (encPair encIn encUnary) encIn := fst _ _
      have hj : ComputableInPolyTime (fun z : HWord.Instance q × ℕ => z.2)
          (encPair encIn encUnary) encUnary := snd _ _
      exact hardIdxAt_poly q (unary_add' hj (const 1)) (listGetDWithInput (hs.comp hx) hj 0)
    exact (listAppend encUnary).comp (hhead.prod htail)
  have hp3 := pushChain_poly .pathAnd StarDAGNode.pathAnd (fun _ _ => rfl)
    ((fst _ _).comp hp2) (const 4) hstart
  have hres := ((fst _ _).comp hp3).prod
    (((snd _ _).comp hp1).prod (((snd _ _).comp hp2).prod ((snd _ _).comp hp3)))
  exact hres.of_enc_eq fun x => congrArg _ (by
    rw [hardStage12_eq]; simp only [Function.comp_apply, List.length_map])

private theorem hardStage3_loop_grow (q m M3 : ℕ) (n3 : List StarDAGNode)
    (hM0 : hardM0 q m ≤ M3) (hb3 : BoundAll n3 M3) :
    let step4 : List StarDAGNode × List ℕ → ℕ → List StarDAGNode × List ℕ := fun acc j =>
      let p := pushChain acc.1 StarDAGNode.pathOr 5
        ((List.range q).map fun a => hardIdxAt q (j + 1) a)
      (p.1, acc.2 ++ [p.2])
    ∀ i ≤ m,
      let st := (List.range i).foldl step4 (n3, [])
      BoundAll st.1 (M3 + i * q) ∧ st.2.length = i ∧ ∀ idx ∈ st.2, idx ≤ M3 + i * q := by
  intro step4 i hi
  induction i with
  | zero => exact ⟨by simpa using hb3, rfl, by simp⟩
  | succ i ih =>
    obtain ⟨hb_i, hlen_i, hidx_i⟩ := ih (by omega)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range i).foldl step4 (n3, [])
    have hxs : ∀ v ∈ (List.range q).map (fun a => hardIdxAt q (i + 1) a), v ≤ M3 + i * q := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      have ha' : a < q := List.mem_range.mp ha
      exact (hardIdxAt_le_M0 q m (i + 1) a (by omega) (by omega)).trans (by omega)
    obtain ⟨hb', hr'⟩ := boundAll_pushChain StarDAGNode.pathOr (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (init := 5) hb_i (by have := hardM0_ge_five q m; omega) hxs
    have hmul : M3 + i * q + ((List.range q).map (fun a => hardIdxAt q (i + 1) a)).length =
        M3 + (i + 1) * q := by simp; ring
    refine ⟨by dsimp [step4]; exact hmul ▸ hb', by dsimp [step4]; simp [hlen_i], fun u hu => ?_⟩
    dsimp only [step4] at hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact (hidx_i u hu).trans (by nlinarith)
    · exact hmul ▸ hr'

private theorem hardStage3_bound (q m M3 : ℕ) (n3 : List StarDAGNode) (nh : ℕ)
    (hM0 : hardM0 q m ≤ M3) (hb3 : BoundAll n3 M3) (hnh : nh ≤ M3) :
    BoundAll (hardStage3 q m n3 nh).1 (M3 + m * q + m + 4) := by
  rw [hardStage3_eq]
  dsimp only
  obtain ⟨hb4, hlen4, hidx4⟩ := hardStage3_loop_grow q m M3 n3 hM0 hb3 m le_rfl
  let p4 := (List.range m).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
    let p := pushChain acc.1 StarDAGNode.pathOr 5
      ((List.range q).map fun a => hardIdxAt q (j + 1) a)
    (p.1, acc.2 ++ [p.2])) (n3, [])
  change BoundAll p4.1 (M3 + m * q) at hb4
  change p4.2.length = m at hlen4
  have hxs5 : ∀ v ∈ hardIdxAt q (m + 1) q :: p4.2, v ≤ M3 + m * q := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hardIdxAt_le_M0 q m (m + 1) q (by omega) (by omega)).trans (by omega)
    · exact hidx4 v hv
  obtain ⟨hb5, hr5⟩ := boundAll_pushChain StarDAGNode.pathAnd (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (init := 4) hb4 (by have := hardM0_ge_five q m; omega) hxs5
  have hlen5 : (hardIdxAt q (m + 1) q :: p4.2).length = m + 1 := by simp [hlen4]
  rw [hlen5] at hb5 hr5
  let p5 := pushChain p4.1 StarDAGNode.pathAnd 4 (hardIdxAt q (m + 1) q :: p4.2)
  let p6 := pushNode p5.1 (.pathOr (hardIdxAt q 1 (q + 1)) p5.2)
  let p7 := pushNode p6.1 (.pathOr nh p6.2)
  have hb6 : BoundAll p6.1 (M3 + m * q + (m + 1) + 1) := boundAll_pushNode hb5
    (by simp only [StarDAGNode.toFields_pathOr]
        exact (hardIdxAt_le_M0 q m 1 (q + 1) (by omega) (by omega)).trans (by omega))
    (by simp only [StarDAGNode.toFields_pathOr, p5]; omega) rfl
  have hb7 : BoundAll p7.1 (M3 + m * q + (m + 1) + 2) := boundAll_pushNode hb6
    (by simp only [StarDAGNode.toFields_pathOr]; omega)
    (by simp only [StarDAGNode.toFields_pathOr, p6, p5, pushNode_snd]; have := hb5.1; omega) rfl
  have hb8 : BoundAll (pushNode p7.1 (.pathAlways p7.2)).1 (M3 + m * q + (m + 1) + 3) :=
    boundAll_pushNode hb7
      (by simp only [StarDAGNode.toFields_pathAlways, p7, pushNode_snd]; have := hb6.1; omega)
      (by simp) rfl
  exact boundAll_mono hb8 (by omega)

private theorem hardStage3_poly (q : ℕ)
    {n3 : HWord.Instance q → List StarDAGNode} {nh M3 : HWord.Instance q → ℕ}
    (hn3 : ComputableInPolyTime n3 (HWord.encInstance q) (encList encStarDAGNode))
    (hnh : ComputableInPolyTime nh (HWord.encInstance q) encUnary)
    (hM3_pb : PolyBounded (fun x : HWord.Instance q => (HWord.encInstance q x).length) M3)
    (hM0 : ∀ x, hardM0 q x.source.length ≤ M3 x)
    (hb3 : ∀ x, BoundAll (n3 x) (M3 x)) :
    ComputableInPolyTime (fun x : HWord.Instance q => hardStage3 q x.source.length (n3 x) (nh x))
      (HWord.encInstance q) (encPair (encList encStarDAGNode) encUnary) := by
  let encIn := HWord.encInstance q
  have hm := hwordLen_poly q
  have hB := unary_add' hm (const 1)
  have hm_pb := hwordLen_polyBounded q
  let M4 : HWord.Instance q → ℕ := fun x => M3 x + x.source.length * q
  have hM4_pb : PolyBounded (fun x : HWord.Instance q => (encIn x).length) M4 :=
    hM3_pb.add (hm_pb.mul (PolyBounded.const q))
  have hp4 : ComputableInPolyTime
      (fun x : HWord.Instance q =>
        (List.range x.source.length).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
          let p := pushChain acc.1 StarDAGNode.pathOr 5
            ((List.range q).map fun a => hardIdxAt q (j + 1) a)
          (p.1, acc.2 ++ [p.2])) (n3 x, []))
      encIn (encPair (encList encStarDAGNode) (encList encUnary)) := by
    refine foldl_nodes_poly hm hn3 ?_ M4 (fun x => x.source.length) hM4_pb hm_pb fun x i hi => ?_
    · have hnds := hardStep_nds_poly q
      have hidxs := hardStep_idxs_poly q
      have hj := hardStep_idx_poly q
      have hxs : ComputableInPolyTime
          (fun p : (HWord.Instance q × List StarDAGNode × List ℕ) × ℕ =>
            (List.range q).map fun a => hardIdxAt q (p.2 + 1) a)
          (encHardStep q) (encList encUnary) :=
        mapConst (List.range q) fun a _ => hardIdxAt_poly q (unary_add' hj (const 1)) (const a)
      have hch := pushChain_poly .pathOr StarDAGNode.pathOr (fun _ _ => rfl) hnds (const 5) hxs
      exact ((fst _ _).comp hch).prod ((listAppend encUnary).comp
        (hidxs.prod ((cons encUnary).comp (((snd _ _).comp hch).prod (const [])))))
    · obtain ⟨hb, hlen, hidx⟩ := hardStage3_loop_grow q x.source.length (M3 x) (n3 x)
        (hM0 x) (hb3 x) i hi
      have hle : M3 x + i * q ≤ M4 x := by dsimp [M4]; nlinarith
      have hb' := boundAll_mono hb hle
      exact ⟨hb'.1, by rw [hlen]; omega, hb'.2, fun u hu => (hidx u hu).trans hle⟩
  have hBidx_q := hardIdxAt_poly q hB (const q)
  have hp5 := pushChain_poly .pathAnd StarDAGNode.pathAnd (fun _ _ => rfl)
    ((fst _ _).comp hp4) (const 4) ((cons encUnary).comp (hBidx_q.prod ((snd _ _).comp hp4)))
  have hp6 := pushNode_poly ((fst _ _).comp hp5)
    (mkNode_poly' .pathOr (const (hardIdxAt q 1 (q + 1))) ((snd _ _).comp hp5) (const .ge)
      (const 0))
  have hp7 := pushNode_poly ((fst _ _).comp hp6)
    (mkNode_poly' .pathOr hnh ((snd _ _).comp hp6) (const .ge) (const 0))
  have hp8 := pushNode_poly ((fst _ _).comp hp7)
    (mkNode_poly' .pathAlways ((snd _ _).comp hp7) (const 0) (const .ge) (const 0))
  exact hp8.of_enc_eq fun x => congrArg _ (by
    rw [hardStage3_eq]; simp only [Function.comp_apply, StarDAGNode.ofFields_pathOr,
      StarDAGNode.ofFields_pathAlways])

private theorem foldl_pushPair_bound {q m : ℕ} {α : Type}
    (f1 f2 : α → ℕ) (g1 g2 : α → ℕ)
    (l : List α) (nds : List StarDAGNode) (ps : List ℕ) (M : ℕ)
    (hlt : ∀ u ∈ l, f1 u ≤ 2 * (m + 1) ∧ g1 u < q + 2 ∧ f2 u ≤ 2 * (m + 1) ∧ g2 u < q + 2)
    (hM0 : hardM0 q m ≤ M) (hb : BoundAll nds M) (hps : ∀ u ∈ ps, u ≤ M) :
    let res := l.foldl (fun (acc : List StarDAGNode × List ℕ) u =>
      let r := pushNode acc.1 (.pathAnd (hardIdxAt q (f1 u) (g1 u)) (hardIdxAt q (f2 u) (g2 u)))
      (r.1, acc.2 ++ [r.2])) (nds, ps)
    BoundAll res.1 (M + l.length) ∧ res.2.length = ps.length + l.length ∧
      ∀ u ∈ res.2, u ≤ M + l.length := by
  induction l generalizing nds ps M with
  | nil => exact ⟨by simpa using hb, by simp, by simpa using hps⟩
  | cons a l_rem ih =>
    obtain ⟨hf1, hg1, hf2, hg2⟩ := hlt a (by simp)
    let nd := StarDAGNode.pathAnd (hardIdxAt q (f1 a) (g1 a)) (hardIdxAt q (f2 a) (g2 a))
    have hb' := boundAll_pushNode (nd := nd) hb
      (by simp only [nd, StarDAGNode.toFields_pathAnd]
          exact (hardIdxAt_le_M0 q m (f1 a) (g1 a) hf1 hg1).trans (by omega))
      (by simp only [nd, StarDAGNode.toFields_pathAnd]
          exact (hardIdxAt_le_M0 q m (f2 a) (g2 a) hf2 hg2).trans (by omega)) rfl
    have hps' : ∀ u ∈ ps ++ [(pushNode nds nd).2], u ≤ M + 1 := by
      intro u hu
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact (hps u hu).trans (by omega)
      · simp only [pushNode_snd]; exact hb.1.trans (by omega)
    have hrec := ih (pushNode nds nd).1 (ps ++ [(pushNode nds nd).2]) (M + 1)
      (fun r hr => hlt r (by simp [hr])) (by omega) hb' hps'
    dsimp only
    simp only [List.foldl_cons, List.length_cons] at hrec ⊢
    refine ⟨boundAll_mono hrec.1 (by omega), ?_, fun u hu => (hrec.2.2 u hu).trans (by omega)⟩
    rw [hrec.2.1]; simp; omega

private abbrev hardEdgePairs (q : ℕ) (adj : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  ((List.range q).flatMap fun a => (List.range q).map fun b => (a, b)).filter fun p => adj p.1 p.2

private theorem hardStage4_loop_grow (q m M8 : ℕ) (adj : ℕ → ℕ → Bool) (n8 : List StarDAGNode)
    (hM0 : hardM0 q m ≤ M8) (hb8 : BoundAll n8 M8) :
    let edgePairs := hardEdgePairs q adj
    let E := edgePairs.length
    let step9 : List StarDAGNode × List ℕ → ℕ → List StarDAGNode × List ℕ := fun acc j =>
      let q1 := edgePairs.foldl (fun (acc2 : List StarDAGNode × List ℕ) p =>
        let r := pushNode acc2.1
          (.pathAnd (hardIdxAt q (j + 1) p.1) (hardIdxAt q (j + 2) p.2))
        (r.1, acc2.2 ++ [r.2])) (acc.1, [])
      let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
      (q2.1, acc.2 ++ [q2.2])
    ∀ i ≤ m - 1,
      let st := (List.range i).foldl step9 (n8, [])
      BoundAll st.1 (M8 + i * (2 * E)) ∧ st.2.length = i ∧
        ∀ idx ∈ st.2, idx ≤ M8 + i * (2 * E) := by
  intro edgePairs E step9 i hi
  have hedge_lt : ∀ p ∈ edgePairs, p.1 < q ∧ p.2 < q := by
    intro ⟨a, b⟩ hp
    simp only [edgePairs, hardEdgePairs, List.mem_filter, List.mem_flatMap, List.mem_map,
      List.mem_range] at hp
    rcases hp.1 with ⟨a', ha', b', hb', hEq⟩
    cases hEq; exact ⟨ha', hb'⟩
  induction i with
  | zero => exact ⟨by simpa using hb8, rfl, by simp⟩
  | succ i ih =>
    obtain ⟨hb_i, hlen_i, hidx_i⟩ := ih (by omega)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range i).foldl step9 (n8, [])
    set q1 := edgePairs.foldl (fun (acc2 : List StarDAGNode × List ℕ) p =>
      let r := pushNode acc2.1
        (.pathAnd (hardIdxAt q (i + 1) p.1) (hardIdxAt q (i + 2) p.2))
      (r.1, acc2.2 ++ [r.2])) (st.1, [])
    obtain ⟨hb1, hlen1, hps1⟩ := foldl_pushPair_bound (q := q) (m := m)
      (fun (_ : ℕ × ℕ) => i + 1) (fun _ => i + 2) Prod.fst Prod.snd
      edgePairs st.1 [] (M8 + i * (2 * E))
      (fun p hp => by obtain ⟨h1, h2⟩ := hedge_lt p hp; omega)
      (by omega) hb_i (by simp)
    obtain ⟨hb2, hr2⟩ := boundAll_pushChain StarDAGNode.pathOr (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (init := 5) hb1 (by have := hardM0_ge_five q m; omega) hps1
    have hrew : M8 + i * (2 * E) + edgePairs.length + q1.2.length = M8 + (i + 1) * (2 * E) := by
      rw [hlen1]; dsimp [E]; simp; ring
    refine ⟨by dsimp [step9]; exact hrew ▸ hb2, by dsimp [step9]; simp [hlen_i], fun u hu => ?_⟩
    dsimp only [step9] at hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact (hidx_i u hu).trans (by nlinarith)
    · exact hrew ▸ hr2

private theorem hardStage4_bound (q m M8 : ℕ) (adj : ℕ → ℕ → Bool) (n8 : List StarDAGNode)
    (nh : ℕ) (hM0 : hardM0 q m ≤ M8) (hb8 : BoundAll n8 M8) (hnh : nh ≤ M8) :
    BoundAll (hardStage4 q m adj n8 nh).1
      (M8 + m * (2 * (hardEdgePairs q adj).length) + m + 3) := by
  rw [hardStage4_eq]
  dsimp only
  let E := (hardEdgePairs q adj).length
  obtain ⟨hb9, hlen9, hidx9⟩ := hardStage4_loop_grow q m M8 adj n8 hM0 hb8 (m - 1) le_rfl
  let p9 := (List.range (m - 1)).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
    let q1 := (hardEdgePairs q adj).foldl (fun (acc2 : List StarDAGNode × List ℕ) p =>
      let r := pushNode acc2.1
        (.pathAnd (hardIdxAt q (j + 1) p.1) (hardIdxAt q (j + 2) p.2))
      (r.1, acc2.2 ++ [r.2])) (acc.1, [])
    let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
    (q2.1, acc.2 ++ [q2.2])) (n8, [])
  change BoundAll p9.1 (M8 + (m - 1) * (2 * E)) at hb9
  change p9.2.length = m - 1 at hlen9
  have hsub_le : m - 1 ≤ m := Nat.sub_le m 1
  have hle9 : M8 + (m - 1) * (2 * E) ≤ M8 + m * (2 * E) := by nlinarith
  have hb9' := boundAll_mono hb9 hle9
  obtain ⟨hb10, hr10⟩ := boundAll_pushChain StarDAGNode.pathAnd (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (init := 4) hb9' (by have := hardM0_ge_five q m; omega)
    (fun u hu => (hidx9 u hu).trans hle9)
  let p10 := pushChain p9.1 StarDAGNode.pathAnd 4 p9.2
  have hb10' : BoundAll p10.1 (M8 + m * (2 * E) + m) := boundAll_mono hb10 (by rw [hlen9]; omega)
  have hr10' : p10.2 ≤ M8 + m * (2 * E) + m := hr10.trans (by rw [hlen9]; omega)
  let p11 := pushNode p10.1 (.pathOr (hardIdxAt q 1 (q + 1)) p10.2)
  let p12 := pushNode p11.1 (.pathOr nh p11.2)
  have hb11 : BoundAll p11.1 (M8 + m * (2 * E) + m + 1) := boundAll_pushNode hb10'
    (by simp only [StarDAGNode.toFields_pathOr]
        exact (hardIdxAt_le_M0 q m 1 (q + 1) (by omega) (by omega)).trans (by omega))
    (by simp only [StarDAGNode.toFields_pathOr]; omega) rfl
  have hb12 : BoundAll p12.1 (M8 + m * (2 * E) + m + 2) := boundAll_pushNode hb11
    (by simp only [StarDAGNode.toFields_pathOr]; omega)
    (by simp only [StarDAGNode.toFields_pathOr, p11, pushNode_snd]; have := hb10'.1; omega) rfl
  have hb13 : BoundAll (pushNode p12.1 (.pathAlways p12.2)).1 (M8 + m * (2 * E) + m + 3) :=
    boundAll_pushNode hb12
      (by simp only [StarDAGNode.toFields_pathAlways, p12, pushNode_snd]; have := hb11.1; omega)
      (by simp) rfl
  exact hb13

private theorem hardStage4_poly (q : ℕ) (adj : ℕ → ℕ → Bool)
    {n8 : HWord.Instance q → List StarDAGNode} {nh M8 : HWord.Instance q → ℕ}
    (hn8 : ComputableInPolyTime n8 (HWord.encInstance q) (encList encStarDAGNode))
    (hnh : ComputableInPolyTime nh (HWord.encInstance q) encUnary)
    (hM8_pb : PolyBounded (fun x : HWord.Instance q => (HWord.encInstance q x).length) M8)
    (hM0 : ∀ x, hardM0 q x.source.length ≤ M8 x)
    (hb8 : ∀ x, BoundAll (n8 x) (M8 x)) :
    ComputableInPolyTime
      (fun x : HWord.Instance q => hardStage4 q x.source.length adj (n8 x) (nh x))
      (HWord.encInstance q) (encPair (encList encStarDAGNode) encUnary) := by
  let encIn := HWord.encInstance q
  have hm := hwordLen_poly q
  have hm_pb := hwordLen_polyBounded q
  let edgePairs := hardEdgePairs q adj
  let E := edgePairs.length
  let M9 : HWord.Instance q → ℕ := fun x => M8 x + x.source.length * (2 * E)
  have hM9_pb : PolyBounded (fun x : HWord.Instance q => (encIn x).length) M9 :=
    hM8_pb.add (hm_pb.mul (PolyBounded.const (2 * E)))
  have hp9 : ComputableInPolyTime
      (fun x : HWord.Instance q =>
        (List.range (x.source.length - 1)).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
          let q1 := edgePairs.foldl (fun (acc2 : List StarDAGNode × List ℕ) p =>
            let r := pushNode acc2.1
              (.pathAnd (hardIdxAt q (j + 1) p.1) (hardIdxAt q (j + 2) p.2))
            (r.1, acc2.2 ++ [r.2])) (acc.1, [])
          let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
          (q2.1, acc.2 ++ [q2.2])) (n8 x, []))
      encIn (encPair (encList encStarDAGNode) (encList encUnary)) := by
    refine foldl_nodes_poly (unary_sub' hm (const 1)) hn8 ?_ M9 (fun x => x.source.length)
      hM9_pb hm_pb fun x i hi => ?_
    · let encS := encHardStep q
      have hnds := hardStep_nds_poly q
      have hidxs := hardStep_idxs_poly q
      have hj := hardStep_idx_poly q
      have hinner : ComputableInPolyTime
          (fun z : (HWord.Instance q × List StarDAGNode × List ℕ) × ℕ =>
            edgePairs.foldl (fun (acc2 : List StarDAGNode × List ℕ) e =>
              let r := pushNode acc2.1
                (.pathAnd (hardIdxAt q (z.2 + 1) e.1) (hardIdxAt q (z.2 + 2) e.2))
              (r.1, acc2.2 ++ [r.2])) (z.1.2.1, []))
          encS (encPair (encList encStarDAGNode) (encList encUnary)) := by
        refine foldl_const_list_poly edgePairs (hnds.prod (const [])) fun e _ => ?_
        let encZ := encPair encS (encPair (encList encStarDAGNode) (encList encUnary))
        have hnd2 : ComputableInPolyTime
            (fun w : ((HWord.Instance q × List StarDAGNode × List ℕ) × ℕ) ×
              (List StarDAGNode × List ℕ) => w.2.1) encZ (encList encStarDAGNode) :=
          (fst _ _).comp (snd _ _)
        have hps2 : ComputableInPolyTime
            (fun w : ((HWord.Instance q × List StarDAGNode × List ℕ) × ℕ) ×
              (List StarDAGNode × List ℕ) => w.2.2) encZ (encList encUnary) :=
          (snd _ _).comp (snd _ _)
        have hj' := hj.comp (fst encS (encPair (encList encStarDAGNode) (encList encUnary)))
        have ha1 := hardIdxAt_poly q (unary_add' hj' (const 1)) (const e.1)
        have ha2 := hardIdxAt_poly q (unary_add' hj' (const 2)) (const e.2)
        have hpn := pushNode_poly hnd2 (mkNode_poly' .pathAnd ha1 ha2 (const .ge) (const 0))
        exact ((fst _ _).comp hpn).prod ((listAppend encUnary).comp
          (hps2.prod ((cons encUnary).comp (((snd _ _).comp hpn).prod (const [])))))
      have hch := pushChain_poly .pathOr StarDAGNode.pathOr (fun _ _ => rfl)
        ((fst _ _).comp hinner) (const 5) ((snd _ _).comp hinner)
      exact ((fst _ _).comp hch).prod ((listAppend encUnary).comp
        (hidxs.prod ((cons encUnary).comp (((snd _ _).comp hch).prod (const [])))))
    · obtain ⟨hb, hlen, hidx⟩ := hardStage4_loop_grow q x.source.length (M8 x) adj (n8 x)
        (hM0 x) (hb8 x) i hi
      have hil : i ≤ x.source.length := by omega
      have hle : M8 x + i * (2 * E) ≤ M9 x := by dsimp [M9]; nlinarith
      have hb' := boundAll_mono hb hle
      exact ⟨hb'.1, by rw [hlen]; omega, hb'.2, fun u hu => (hidx u hu).trans hle⟩
  have hp10 := pushChain_poly .pathAnd StarDAGNode.pathAnd (fun _ _ => rfl)
    ((fst _ _).comp hp9) (const 4) ((snd _ _).comp hp9)
  have hp11 := pushNode_poly ((fst _ _).comp hp10)
    (mkNode_poly' .pathOr (const (hardIdxAt q 1 (q + 1))) ((snd _ _).comp hp10) (const .ge)
      (const 0))
  have hp12 := pushNode_poly ((fst _ _).comp hp11)
    (mkNode_poly' .pathOr hnh ((snd _ _).comp hp11) (const .ge) (const 0))
  have hp13 := pushNode_poly ((fst _ _).comp hp12)
    (mkNode_poly' .pathAlways ((snd _ _).comp hp12) (const 0) (const .ge) (const 0))
  exact hp13.of_enc_eq fun x => congrArg _ (by
    rw [hardStage4_eq]
    simp only [Function.comp_apply, StarDAGNode.ofFields_pathOr, StarDAGNode.ofFields_pathAlways,
      edgePairs, hardEdgePairs])

private theorem hardStage5_loop1_grow (q m M13 : ℕ) (n13 : List StarDAGNode)
    (hM0 : hardM0 q m ≤ M13) (hb13 : BoundAll n13 M13) :
    let step14 : List StarDAGNode × List ℕ → ℕ → List StarDAGNode × List ℕ := fun acc j =>
      let q1 := (List.range q).foldl (fun (acc2 : List StarDAGNode × List ℕ) a =>
        let r := pushNode acc2.1
          (.pathAnd (hardIdxAt q (j + 1) a) (hardIdxAt q (m + 1 + j + 1) a))
        (r.1, acc2.2 ++ [r.2])) (acc.1, [])
      let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
      (q2.1, acc.2 ++ [q2.2])
    ∀ i ≤ m,
      let st := (List.range i).foldl step14 (n13, [])
      BoundAll st.1 (M13 + i * (2 * q)) ∧ st.2.length = i ∧
        ∀ idx ∈ st.2, idx ≤ M13 + i * (2 * q) := by
  intro step14 i hi
  induction i with
  | zero => exact ⟨by simpa using hb13, rfl, by simp⟩
  | succ i ih =>
    obtain ⟨hb_i, hlen_i, hidx_i⟩ := ih (by omega)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range i).foldl step14 (n13, [])
    set q1 := (List.range q).foldl (fun (acc2 : List StarDAGNode × List ℕ) a =>
      let r := pushNode acc2.1
        (.pathAnd (hardIdxAt q (i + 1) a) (hardIdxAt q (m + 1 + i + 1) a))
      (r.1, acc2.2 ++ [r.2])) (st.1, [])
    obtain ⟨hb1, hlen1, hps1⟩ := foldl_pushPair_bound (q := q) (m := m)
      (fun (_ : ℕ) => i + 1) (fun _ => m + 1 + i + 1) (fun a => a) (fun a => a)
      (List.range q) st.1 [] (M13 + i * (2 * q))
      (fun a ha => by have := List.mem_range.mp ha; omega)
      (by omega) hb_i (by simp)
    obtain ⟨hb2, hr2⟩ := boundAll_pushChain StarDAGNode.pathOr (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (init := 5) hb1 (by have := hardM0_ge_five q m; omega) hps1
    have hrew : M13 + i * (2 * q) + (List.range q).length + q1.2.length =
        M13 + (i + 1) * (2 * q) := by
      rw [hlen1]; simp; ring
    refine ⟨by dsimp [step14]; exact hrew ▸ hb2, by dsimp [step14]; simp [hlen_i], fun u hu => ?_⟩
    dsimp only [step14] at hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact (hidx_i u hu).trans (by nlinarith)
    · exact hrew ▸ hr2

private theorem hardStage5_loop2_grow (q m M14 : ℕ) (n14 : List StarDAGNode) (sameIdxs : List ℕ)
    (hM0 : hardM0 q m ≤ M14) (hb14 : BoundAll n14 M14) (hsame : ∀ u ∈ sameIdxs, u ≤ M14) :
    let step15 : List StarDAGNode × List ℕ → ℕ → List StarDAGNode × List ℕ := fun acc i =>
      let others := ((List.range m).filter fun j => decide (j ≠ i)).map fun j => sameIdxs.getD j 4
      let r := pushChain acc.1 StarDAGNode.pathAnd 4 others
      (r.1, acc.2 ++ [r.2])
    ∀ k ≤ m,
      let st := (List.range k).foldl step15 (n14, [])
      BoundAll st.1 (M14 + k * m) ∧ st.2.length = k ∧ ∀ idx ∈ st.2, idx ≤ M14 + k * m := by
  intro step15 k hk
  induction k with
  | zero => exact ⟨by simpa using hb14, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨hb_k, hlen_k, hidx_k⟩ := ih (by omega)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl step15 (n14, [])
    let others := ((List.range m).filter fun j => decide (j ≠ k)).map fun j => sameIdxs.getD j 4
    have hoth_len : others.length ≤ m := by
      simp only [others, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hoth_le : ∀ v ∈ others, v ≤ M14 + k * m := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
      by_cases hj : j < sameIdxs.length
      · rw [List.getD_eq_getElem _ _ hj]
        exact (hsame _ (List.getElem_mem hj)).trans (by nlinarith)
      · rw [List.getD_eq_default _ _ (by omega)]
        have := hardM0_ge_five q m; omega
    obtain ⟨hb', hr'⟩ := boundAll_pushChain StarDAGNode.pathAnd (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (init := 4) hb_k (by have := hardM0_ge_five q m; omega) hoth_le
    have hle' : M14 + k * m + others.length ≤ M14 + (k + 1) * m := by
      rw [Nat.add_mul, one_mul]; omega
    refine ⟨by dsimp [step15]; exact boundAll_mono hb' hle', by dsimp [step15]; simp [hlen_k],
      fun u hu => ?_⟩
    dsimp only [step15] at hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact (hidx_k u hu).trans (by nlinarith)
    · exact hr'.trans hle'

private theorem hardStage5_poly (q : ℕ)
    {n13 : HWord.Instance q → List StarDAGNode} {nh M13 : HWord.Instance q → ℕ}
    (hn13 : ComputableInPolyTime n13 (HWord.encInstance q) (encList encStarDAGNode))
    (hnh : ComputableInPolyTime nh (HWord.encInstance q) encUnary)
    (hM13_pb : PolyBounded (fun x : HWord.Instance q => (HWord.encInstance q x).length) M13)
    (hM0 : ∀ x, hardM0 q x.source.length ≤ M13 x)
    (hb13 : ∀ x, BoundAll (n13 x) (M13 x)) :
    ComputableInPolyTime
      (fun x : HWord.Instance q => hardStage5 q x.source.length (n13 x) (nh x))
      (HWord.encInstance q) (encPair (encList encStarDAGNode) encUnary) := by
  let encIn := HWord.encInstance q
  have hm := hwordLen_poly q
  have hB := unary_add' hm (const 1)
  have hm_pb := hwordLen_polyBounded q
  let M14 : HWord.Instance q → ℕ := fun x => M13 x + x.source.length * (2 * q)
  have hM14_pb : PolyBounded (fun x : HWord.Instance q => (encIn x).length) M14 :=
    hM13_pb.add (hm_pb.mul (PolyBounded.const (2 * q)))
  let p14 : HWord.Instance q → List StarDAGNode × List ℕ := fun x =>
    (List.range x.source.length).foldl (fun (acc : List StarDAGNode × List ℕ) j =>
      let q1 := (List.range q).foldl (fun (acc2 : List StarDAGNode × List ℕ) a =>
        let r := pushNode acc2.1
          (.pathAnd (hardIdxAt q (j + 1) a) (hardIdxAt q (x.source.length + 1 + j + 1) a))
        (r.1, acc2.2 ++ [r.2])) (acc.1, [])
      let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
      (q2.1, acc.2 ++ [q2.2])) (n13 x, [])
  have hp14 :
      ComputableInPolyTime p14 encIn (encPair (encList encStarDAGNode) (encList encUnary)) := by
    refine foldl_nodes_poly hm hn13 ?_ M14 (fun x => x.source.length) hM14_pb hm_pb fun x i hi => ?_
    · let encS := encHardStep q
      have hx := hardStep_inst_poly q
      have hnds := hardStep_nds_poly q
      have hidxs := hardStep_idxs_poly q
      have hj := hardStep_idx_poly q
      have hinner : ComputableInPolyTime
          (fun z : (HWord.Instance q × List StarDAGNode × List ℕ) × ℕ =>
            (List.range q).foldl (fun (acc2 : List StarDAGNode × List ℕ) a =>
              let r := pushNode acc2.1
                (.pathAnd (hardIdxAt q (z.2 + 1) a)
                  (hardIdxAt q (z.1.1.source.length + 1 + z.2 + 1) a))
              (r.1, acc2.2 ++ [r.2])) (z.1.2.1, []))
          encS (encPair (encList encStarDAGNode) (encList encUnary)) := by
        refine foldl_const_list_poly (List.range q) (hnds.prod (const [])) fun a _ => ?_
        let encZ := encPair encS (encPair (encList encStarDAGNode) (encList encUnary))
        have hnd2 : ComputableInPolyTime
            (fun w : ((HWord.Instance q × List StarDAGNode × List ℕ) × ℕ) ×
              (List StarDAGNode × List ℕ) => w.2.1) encZ (encList encStarDAGNode) :=
          (fst _ _).comp (snd _ _)
        have hps2 : ComputableInPolyTime
            (fun w : ((HWord.Instance q × List StarDAGNode × List ℕ) × ℕ) ×
              (List StarDAGNode × List ℕ) => w.2.2) encZ (encList encUnary) :=
          (snd _ _).comp (snd _ _)
        have hj' := hj.comp (fst encS (encPair (encList encStarDAGNode) (encList encUnary)))
        have hB' := hB.comp
          (hx.comp (fst encS (encPair (encList encStarDAGNode) (encList encUnary))))
        have ha1 := hardIdxAt_poly q (unary_add' hj' (const 1)) (const a)
        have ha2 := hardIdxAt_poly q (unary_add' (unary_add' hB' hj') (const 1)) (const a)
        have hpn := pushNode_poly hnd2 (mkNode_poly' .pathAnd ha1 ha2 (const .ge) (const 0))
        exact ((fst _ _).comp hpn).prod ((listAppend encUnary).comp
          (hps2.prod ((cons encUnary).comp (((snd _ _).comp hpn).prod (const [])))))
      have hch := pushChain_poly .pathOr StarDAGNode.pathOr (fun _ _ => rfl)
        ((fst _ _).comp hinner) (const 5) ((snd _ _).comp hinner)
      exact ((fst _ _).comp hch).prod ((listAppend encUnary).comp
        (hidxs.prod ((cons encUnary).comp (((snd _ _).comp hch).prod (const [])))))
    · obtain ⟨hb, hlen, hidx⟩ := hardStage5_loop1_grow q x.source.length (M13 x) (n13 x)
        (hM0 x) (hb13 x) i hi
      have hle : M13 x + i * (2 * q) ≤ M14 x := by dsimp [M14]; nlinarith
      have hb' := boundAll_mono hb hle
      exact ⟨hb'.1, by rw [hlen]; omega, hb'.2, fun u hu => (hidx u hu).trans hle⟩
  let M15 : HWord.Instance q → ℕ := fun x => M14 x + x.source.length * x.source.length
  have hM15_pb : PolyBounded (fun x : HWord.Instance q => (encIn x).length) M15 :=
    hM14_pb.add (hm_pb.mul hm_pb)
  have hp15 : ComputableInPolyTime
      (fun x : HWord.Instance q =>
        (List.range x.source.length).foldl (fun (acc : List StarDAGNode × List ℕ) i =>
          let others := ((List.range x.source.length).filter fun j => decide (j ≠ i)).map
            fun j => (p14 x).2.getD j 4
          let r := pushChain acc.1 StarDAGNode.pathAnd 4 others
          (r.1, acc.2 ++ [r.2])) ((p14 x).1, []))
      encIn (encPair (encList encStarDAGNode) (encList encUnary)) := by
    refine foldl_nodes_poly hm ((fst _ _).comp hp14) ?_ M15 (fun x => x.source.length)
      hM15_pb hm_pb fun x k hk => ?_
    · let encS := encHardStep q
      have hx := hardStep_inst_poly q
      have hnds := hardStep_nds_poly q
      have hidxs := hardStep_idxs_poly q
      have hi := hardStep_idx_poly q
      have htest : ComputableInPolyTime
          (fun p : ((HWord.Instance q × List StarDAGNode × List ℕ) × ℕ) × ℕ => decide (p.2 ≠ p.1.2))
          (encPair encS encUnary) encBool :=
        (bool_not.comp (unary_eq' (snd _ _) (hi.comp (fst _ _)))).of_enc_eq fun p =>
          congrArg encBool (by simp)
      have hfilt : ComputableInPolyTime
          (fun p : (HWord.Instance q × List StarDAGNode × List ℕ) × ℕ =>
            (List.range p.1.1.source.length).filter fun j => decide (j ≠ p.2))
          encS (encList encUnary) :=
        filterWithInput (unary_range' (hm.comp hx)) htest
      have hoth : ComputableInPolyTime
          (fun p : (HWord.Instance q × List StarDAGNode × List ℕ) × ℕ =>
            ((List.range p.1.1.source.length).filter fun j => decide (j ≠ p.2)).map
              fun j => (p14 p.1.1).2.getD j 4)
          encS (encList encUnary) :=
        mapWithInput hfilt
          (listGetDWithInput (((snd _ _).comp hp14).comp (hx.comp (fst _ _))) (snd _ _) 4)
      have hch := pushChain_poly .pathAnd StarDAGNode.pathAnd (fun _ _ => rfl) hnds (const 4) hoth
      exact ((fst _ _).comp hch).prod ((listAppend encUnary).comp
        (hidxs.prod ((cons encUnary).comp (((snd _ _).comp hch).prod (const [])))))
    · obtain ⟨hb14, _, hidx14⟩ := hardStage5_loop1_grow q x.source.length (M13 x) (n13 x)
        (hM0 x) (hb13 x) x.source.length le_rfl
      obtain ⟨hb, hlen, hidx⟩ := hardStage5_loop2_grow q x.source.length (M14 x) (p14 x).1
        (p14 x).2 (by have := hM0 x; dsimp [M14]; omega) hb14 hidx14 k hk
      have hle : M14 x + k * x.source.length ≤ M15 x := by dsimp [M15]; nlinarith
      have hb' := boundAll_mono hb hle
      exact ⟨hb'.1, by rw [hlen]; omega, hb'.2, fun u hu => (hidx u hu).trans hle⟩
  have hp16 := pushChain_poly .pathOr StarDAGNode.pathOr (fun _ _ => rfl)
    ((fst _ _).comp hp15) (const 5) ((snd _ _).comp hp15)
  have hB1_done := hardIdxAt_poly q (unary_add' hB (const 1)) (const (q + 1))
  have hp17 := pushNode_poly ((fst _ _).comp hp16)
    (mkNode_poly' .pathOr hB1_done ((snd _ _).comp hp16) (const .ge) (const 0))
  have hp18 := pushNode_poly ((fst _ _).comp hp17)
    (mkNode_poly' .pathOr (const (hardIdxAt q 1 (q + 1))) ((snd _ _).comp hp17) (const .ge)
      (const 0))
  have hp19 := pushNode_poly ((fst _ _).comp hp18)
    (mkNode_poly' .pathOr hnh ((snd _ _).comp hp18) (const .ge) (const 0))
  have hp20 := pushNode_poly ((fst _ _).comp hp19)
    (mkNode_poly' .pathAlways ((snd _ _).comp hp19) (const 0) (const .ge) (const 0))
  exact hp20.of_enc_eq fun x => congrArg _ (by
    rw [hardStage5_eq]; simp only [Function.comp_apply, StarDAGNode.ofFields_pathOr,
      StarDAGNode.ofFields_pathAlways, p14])

private theorem hardStage6_poly (q : ℕ) {n20 : HWord.Instance q → List StarDAGNode}
    (hn20 : ComputableInPolyTime n20 (HWord.encInstance q) (encList encStarDAGNode)) :
    ComputableInPolyTime
      (fun x : HWord.Instance q => hardStage6 q x.source.length (x.target.map Fin.val) (n20 x))
      (HWord.encInstance q) (encPair (encList encStarDAGNode) encUnary) := by
  let encIn := HWord.encInstance q
  have htgt : ComputableInPolyTime (fun x : HWord.Instance q => x.target) encIn (HWord.encWord q) :=
    HWord.encInstance_target_polyTime q id'
  have hval : ComputableInPolyTime (Fin.val : Fin q → ℕ) (encFinEnum (Fin q)) encUnary :=
    .of_finite _
  have ht := hval.map.comp htgt
  have hm := hwordLen_poly q
  have hB := unary_add' hm (const 1)
  have hBidx_q := hardIdxAt_poly q hB (const q)
  have hB1_done := hardIdxAt_poly q (unary_add' hB (const 1)) (const (q + 1))
  have htarg : ComputableInPolyTime
      (fun x : HWord.Instance q =>
        [hardIdxAt q 0 q, hardIdxAt q (x.source.length + 1) q,
         hardIdxAt q (x.source.length + 1 + 1) (q + 1)] ++
          (List.range x.source.length).map fun j =>
            hardIdxAt q (j + 1) ((x.target.map Fin.val).getD j 0))
      encIn (encList encUnary) := by
    have hhead := (cons encUnary).comp ((const (hardIdxAt q 0 q)).prod
      ((cons encUnary).comp (hBidx_q.prod ((cons encUnary).comp (hB1_done.prod (const []))))))
    have htail : ComputableInPolyTime
        (fun x : HWord.Instance q =>
          (List.range x.source.length).map fun j =>
            hardIdxAt q (j + 1) ((x.target.map Fin.val).getD j 0))
        encIn (encList encUnary) := by
      refine mapWithInput (unary_range' hm) ?_
      have hx : ComputableInPolyTime (fun z : HWord.Instance q × ℕ => z.1)
          (encPair encIn encUnary) encIn := fst _ _
      have hj : ComputableInPolyTime (fun z : HWord.Instance q × ℕ => z.2)
          (encPair encIn encUnary) encUnary := snd _ _
      exact hardIdxAt_poly q (unary_add' hj (const 1)) (listGetDWithInput (ht.comp hx) hj 0)
    exact (listAppend encUnary).comp (hhead.prod htail)
  have hp21 := pushChain_poly .pathAnd StarDAGNode.pathAnd (fun _ _ => rfl) hn20 (const 4) htarg
  have hp22 := pushNode_poly ((fst _ _).comp hp21)
    (mkNode_poly' .pathEventually ((snd _ _).comp hp21) (const 0) (const .ge) (const 0))
  exact hp22.of_enc_eq fun x => congrArg _ (by
    rw [hardStage6_eq]; simp only [Function.comp_apply, StarDAGNode.ofFields_pathEventually])

/-- Polynomial-time computability of `hardDAGNonempty` on `HWord.Instance q` inputs. -/
private theorem hardDAGNonempty_inst_poly (q : ℕ) (adj : ℕ → ℕ → Bool) :
    ComputableInPolyTime
      (fun x : HWord.Instance q =>
        hardDAGNonempty q adj (x.source.map Fin.val) (x.target.map Fin.val))
      (HWord.encInstance q) encPCTLStarDAG := by
  let encIn := HWord.encInstance q
  have hm_pb := hwordLen_polyBounded q
  have hM0_pb : PolyBounded (fun x : HWord.Instance q => (encIn x).length)
      (fun x => hardM0 q x.source.length) :=
    ((((PolyBounded.const 2).mul hm_pb).add (PolyBounded.const 4)).mul
      (PolyBounded.const (q + 2))).add (PolyBounded.const 6)
  have hr12 := hardStage12_poly q
  have hn3 := (fst _ _).comp hr12
  have hnh := (fst _ _).comp ((snd _ _).comp hr12)
  have hc1 := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hr12))
  have hc2 := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hr12))
  have hs_lt : ∀ (x : HWord.Instance q) (j : ℕ), j < (x.source.map Fin.val).length →
      (x.source.map Fin.val).getD j 0 < q + 2 := fun x j hj => by
    rw [List.getD_eq_getElem _ _ hj]; simp only [List.getElem_map]
    exact lt_trans (x.source[j]'(by simpa using hj)).2 (by omega)
  let M3 : HWord.Instance q → ℕ := fun x => hardM0 q x.source.length + x.source.length + 4
  have hM3_pb : PolyBounded (fun x : HWord.Instance q => (encIn x).length) M3 :=
    (hM0_pb.add hm_pb).add (PolyBounded.const 4)
  have hB3 : ∀ x, BoundAll (hardStage12 q (x.source.map Fin.val)).1 (M3 x) ∧
      (hardStage12 q (x.source.map Fin.val)).2.1 ≤ hardM0 q x.source.length := fun x => by
    have h := hardStage12_bound q (x.source.map Fin.val) (hs_lt x)
    simpa only [List.length_map] using h
  have hr3 := hardStage3_poly q hn3 hnh hM3_pb
    (fun x => by dsimp [M3]; omega) (fun x => (hB3 x).1)
  let M8 : HWord.Instance q → ℕ := fun x => M3 x + x.source.length * q + x.source.length + 4
  have hM8_pb : PolyBounded (fun x : HWord.Instance q => (encIn x).length) M8 :=
    ((hM3_pb.add (hm_pb.mul (PolyBounded.const q))).add hm_pb).add (PolyBounded.const 4)
  have hB8 : ∀ x, BoundAll
      (hardStage3 q x.source.length (hardStage12 q (x.source.map Fin.val)).1
        (hardStage12 q (x.source.map Fin.val)).2.1).1 (M8 x) := fun x =>
    hardStage3_bound q x.source.length (M3 x) _ _ (by dsimp [M3]; omega) (hB3 x).1
      ((hB3 x).2.trans (by dsimp [M3]; omega))
  have hr4 := hardStage4_poly q adj ((fst _ _).comp hr3) hnh hM8_pb
    (fun x => by dsimp [M8, M3]; omega) hB8
  let E := (hardEdgePairs q adj).length
  let M13 : HWord.Instance q → ℕ := fun x => M8 x + x.source.length * (2 * E) + x.source.length + 3
  have hM13_pb : PolyBounded (fun x : HWord.Instance q => (encIn x).length) M13 :=
    ((hM8_pb.add (hm_pb.mul (PolyBounded.const (2 * E)))).add hm_pb).add (PolyBounded.const 3)
  have hB13 : ∀ x, BoundAll
      (hardStage4 q x.source.length adj
        (hardStage3 q x.source.length (hardStage12 q (x.source.map Fin.val)).1
          (hardStage12 q (x.source.map Fin.val)).2.1).1
        (hardStage12 q (x.source.map Fin.val)).2.1).1 (M13 x) := fun x =>
    hardStage4_bound q x.source.length (M8 x) adj _ _ (by dsimp [M8, M3]; omega) (hB8 x)
      ((hB3 x).2.trans (by dsimp [M8, M3]; omega))
  have hr5 := hardStage5_poly q ((fst _ _).comp hr4) hnh hM13_pb
    (fun x => by dsimp [M13, M8, M3]; omega) hB13
  have hr6 := hardStage6_poly q ((fst _ _).comp hr5)
  have hclist := (cons encUnary).comp (hc1.prod
    ((cons encUnary).comp (hc2.prod
      ((cons encUnary).comp (((snd _ _).comp hr3).prod
        ((cons encUnary).comp (((snd _ _).comp hr4).prod
          ((cons encUnary).comp (((snd _ _).comp hr5).prod
            ((cons encUnary).comp (((snd _ _).comp hr6).prod (const []))))))))))))
  have hp23 := pushChain_poly .pathAnd StarDAGNode.pathAnd (fun _ _ => rfl)
    ((fst _ _).comp hr6) (const 4) hclist
  have hp24 := pushNode_poly ((fst _ _).comp hp23)
    (mkNode_poly' .stateProb ((snd _ _).comp hp23) (const 0) (const .gt) (const 0))
  have hdag := encPCTLStarDAG_mk_polyTime ((fst _ _).comp hp24) ((snd _ _).comp hp24)
  exact hdag.of_enc_eq fun x => congrArg encPCTLStarDAG (by
    rw [hardDAGNonempty_eq]
    simp only [Function.comp_apply, List.length_map, StarDAGNode.ofFields_stateProb])

/-- Polynomial-time computability of `hardDAG`. -/
theorem hardDAG_poly (q : ℕ) (adj : ℕ → ℕ → Bool) :
    ComputableInPolyTime (hardDAG q adj) (HWord.encInstance q) encPCTLStarDAG := by
  let encIn := HWord.encInstance q
  have htgt : ComputableInPolyTime (fun x : HWord.Instance q => x.target) encIn (HWord.encWord q) :=
    HWord.encInstance_target_polyTime q id'
  have hls := hwordLen_poly q
  have hlt : ComputableInPolyTime (fun x : HWord.Instance q => x.target.length) encIn encUnary :=
    (ComputableInPolyTime.length (encFinEnum (Fin q))).comp htgt
  have hne := bool_not.comp (unary_eq' hls hlt)
  have h0 := unary_eq' hls (const 0)
  have hinner := h0.ite (const ⟨[.stateAtom 0, .stateNeg 0, .stateOr 0 1], 2⟩)
    (hardDAGNonempty_inst_poly q adj)
  have hfull := hne.ite (const ⟨[.stateAtom 0, .stateNeg 0, .stateAnd 0 1], 2⟩) hinner
  exact hfull.of_enc_eq fun x => congrArg encPCTLStarDAG (by
    by_cases h1 : x.source.length = x.target.length
    · by_cases h2 : x.source.length = 0
      · rw [hardDAG_of_length_zero q adj x h1 h2]; simp [h2, ← h1]
      · rw [hardDAG_of_length_pos q adj x h1 h2]; simp [h2, ← h1]
    · rw [hardDAG_of_length_ne q adj x h1]; simp [h1])

/-- Polynomial-time computability of the `PCTL*(◇,□)` reduction `hwordToPCTLStar`. -/
theorem hwordToPCTLStar_poly (q : ℕ) (adj : ℕ → ℕ → Bool) :
    ComputableInPolyTime (hwordToPCTLStar q adj) (HWord.encInstance q) encPCTLStarMCInstance :=
  encPCTLStarMCInstance_mk_polyTime (const (hardDTMC q)) (hardDAG_poly q adj)

/-- Polynomial-time computability of the `rPCTL*` reduction `hwordToRPCTLStar`. -/
theorem hwordToRPCTLStar_poly (q : ℕ) (adj : ℕ → ℕ → Bool) :
    ComputableInPolyTime (hwordToRPCTLStar q adj) (HWord.encInstance q) encRPCTLStarMCInstance :=
  encRPCTLStarMCInstance_mk_polyTime (const (hardDTMC q)) (hardDAG_poly q adj)
    (const TruthVal.v1111)

end PolyTimeHardness

end Papers.arxiv_2306_05806
