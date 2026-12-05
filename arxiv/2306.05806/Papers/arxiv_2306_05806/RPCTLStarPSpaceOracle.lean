module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.VardiWolperSystem
public import Papers.arxiv_2306_05806.PSpaceMatPow
public import Papers.arxiv_2306_05806.PSpaceCRTSign
public import Papers.arxiv_2306_05806.RPCTLModelChecking
public import Papers.arxiv_2306_05806.PolyTimeTranslation
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Space Vardi–Wolper SCC Oracles for `PCTL*(◇,□)` and `rPCTL*`

This module defines the `PCTL*(◇,□)` and `rPCTL*` model-checking problems (`pctlStarModelChecking`,
`rPCTLStarModelChecking`), polynomial-time DAG validity and DTMC integer scaling (`dtmcDenom`,
`dtmcScaledTrans`), and polynomial-space Savitch reachability and Perron-root-`1` SCC oracles
(`vwReachBool`, `vwIsSingularBool`, `vwAccSCCBool`, `vwVRecBool`, `vwReachesVRecBool`,
`vwVZeroBool`, `vwIsSCCMinBool`) with exact semantic specifications.

The full `PSPACE` membership proof (`pctlStarModelChecking_mem_PSPACE` and
`rpctlStarModelChecking_mem_PSPACE`) is completed in `Papers.arxiv_2306_05806.RPCTLStarPSpace`.
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM ComputableInPolyTime Cslib Cslib.PrimeWindowSign
open scoped Papers.arxiv_2306_05806

/-! ### Decision Problems and Encodings for `PCTL*(◇,□)` and `rPCTL*` -/

/-- An instance of the `PCTL*(◇,□)` model-checking problem (formula represented as a DAG). -/
@[ext]
structure PCTLStarMCInstance where
  /-- Rational Markov chain. -/
  dtmc : RatDTMC
  /-- Subformula-shared `PCTL*(◇,□)` formula DAG. -/
  dag : PCTLStarDAG
  deriving DecidableEq, Repr

/-- Structured binary encoding of `PCTLStarMCInstance`. -/
enc_structure encPCTLStarMCInstance : PCTLStarMCInstance where
  dtmc : encRatDTMC,
  dag : encPCTLStarDAG

/-- An instance of the `rPCTL*` model-checking problem. -/
@[ext]
structure RPCTLStarMCInstance where
  /-- Rational Markov chain. -/
  dtmc : RatDTMC
  /-- Subformula-shared `rPCTL*` formula DAG. -/
  dag : RPCTLStarDAG
  /-- Target robustness threshold `t ∈ 𝔹₄`. -/
  threshold : TruthVal
  deriving DecidableEq, Repr

/-- Structured binary encoding of `RPCTLStarMCInstance`. -/
enc_structure encRPCTLStarMCInstance : RPCTLStarMCInstance where
  dtmc : encRatDTMC,
  dag : encPCTLStarDAG,
  threshold : encTruthVal

/-- The `PCTL*(◇,□)` model-checking decision problem. -/
@[expose] def pctlStarModelChecking : Set PCTLStarMCInstance :=
  {inst | ∃ hM : inst.dtmc.Valid, inst.dag.Valid inst.dtmc.numAP ∧
    inst.dag.toFormula.Sat (inst.dtmc.toNatDTMC hM) ⟨inst.dtmc.init, hM.2.1⟩}

theorem mem_pctlStarModelChecking_iff (inst : PCTLStarMCInstance) :
    inst ∈ pctlStarModelChecking ↔
      ∃ hM : inst.dtmc.Valid, inst.dag.Valid inst.dtmc.numAP ∧
        inst.dag.toFormula.Sat (inst.dtmc.toNatDTMC hM) ⟨inst.dtmc.init, hM.2.1⟩ := Iff.rfl

/-- The `rPCTL*` model-checking decision problem (`t ≤ V(M, s_init, φ)`). -/
@[expose] def rPCTLStarModelChecking : Set RPCTLStarMCInstance :=
  {inst | ∃ hM : inst.dtmc.Valid, inst.dag.Valid inst.dtmc.numAP ∧
    inst.threshold ≤ inst.dag.toFormula.rEval (inst.dtmc.toNatDTMC hM) ⟨inst.dtmc.init, hM.2.1⟩}

theorem mem_rPCTLStarModelChecking_iff (inst : RPCTLStarMCInstance) :
    inst ∈ rPCTLStarModelChecking ↔
      ∃ hM : inst.dtmc.Valid, inst.dag.Valid inst.dtmc.numAP ∧
        inst.threshold ≤
          inst.dag.toFormula.rEval (inst.dtmc.toNatDTMC hM) ⟨inst.dtmc.init, hM.2.1⟩ := Iff.rfl

/-! ### Executable DAG Validity Checker -/

/-- Executable check matching `StarDAGNode.ValidAt nodes numAP idx nd`. -/
@[expose] def checkValidStarDAGNode (nodes : List StarDAGNode) (numAP idx : ℕ)
    (nd : StarDAGNode) : Bool :=
  match nd with
  | .stateAtom p => decide (p < numAP)
  | .stateNeg i => decide (i < idx) && (nodes.getD i (.stateAtom 0)).isState
  | .stateAnd i j | .stateOr i j | .stateImp i j =>
      decide (i < idx) && decide (j < idx) &&
      (nodes.getD i (.stateAtom 0)).isState && (nodes.getD j (.stateAtom 0)).isState
  | .stateProb _ lam i =>
      decide ((0 : ℚ) ≤ lam) && decide (lam ≤ 1) &&
      decide (i < idx) && !(nodes.getD i (.stateAtom 0)).isState
  | .pathOfState i => decide (i < idx) && (nodes.getD i (.stateAtom 0)).isState
  | .pathNeg i | .pathNext i | .pathEventually i | .pathAlways i =>
      decide (i < idx) && !(nodes.getD i (.stateAtom 0)).isState
  | .pathAnd i j | .pathOr i j | .pathImp i j =>
      decide (i < idx) && decide (j < idx) &&
      !(nodes.getD i (.stateAtom 0)).isState && !(nodes.getD j (.stateAtom 0)).isState

theorem checkValidStarDAGNode_eq_true_iff (nodes : List StarDAGNode) (numAP idx : ℕ)
    (nd : StarDAGNode) :
    checkValidStarDAGNode nodes numAP idx nd = true ↔ nd.ValidAt nodes numAP idx := by
  cases nd
  · simp [checkValidStarDAGNode]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_stateNeg]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_stateAnd, and_assoc]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_stateOr, and_assoc]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_stateImp, and_assoc]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_stateProb, and_assoc]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_pathOfState]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_pathNeg]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_pathAnd, and_assoc]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_pathOr, and_assoc]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_pathImp, and_assoc]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_pathNext]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_pathEventually]
  · simp [checkValidStarDAGNode, StarDAGNode.validAt_pathAlways]

/-- Executable check matching `PCTLStarDAG.Valid D numAP`. -/
@[expose] def checkValidStarDAG (numAP : ℕ) (D : PCTLStarDAG) : Bool :=
  decide (D.root < D.nodes.length) &&
  (D.nodes.getD D.root (.stateAtom 0)).isState &&
  (List.range D.nodes.length).all fun k =>
    checkValidStarDAGNode D.nodes numAP k (D.nodes.getD k (.stateAtom 0))

theorem checkValidStarDAG_eq_true_iff (numAP : ℕ) (D : PCTLStarDAG) :
    checkValidStarDAG numAP D = true ↔ D.Valid numAP := by
  simp only [checkValidStarDAG, PCTLStarDAG.valid_iff, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, checkValidStarDAGNode_eq_true_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h k hk
    have hk' := h k hk
    rwa [List.getD_eq_getElem _ _ hk] at hk'
  · intro h k hk
    rw [List.getD_eq_getElem _ _ hk]
    exact h k hk

/-! ### Common Denominator and Integer Transition Scaling -/

/-- Common positive denominator `D = ∏_{i,j} (M.transEntry i j).den` of a rational DTMC. -/
@[expose] def dtmcDenom (M : RatDTMC) : ℕ :=
  (M.trans.flatten.map Rat.den).foldl (fun acc d => acc * d) 1

private theorem foldl_mul_eq_prod (l : List ℕ) (init : ℕ) :
    l.foldl (fun acc d => acc * d) init = init * l.prod := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.prod_cons, ih, mul_assoc]

theorem dtmcDenom_eq_prod (M : RatDTMC) :
    dtmcDenom M = (M.trans.flatten.map Rat.den).prod := by
  simpa [dtmcDenom] using foldl_mul_eq_prod (M.trans.flatten.map Rat.den) 1

theorem dtmcDenom_pos (M : RatDTMC) : 0 < dtmcDenom M := by
  rw [dtmcDenom_eq_prod]
  refine List.prod_pos fun d hd => ?_
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hd
  exact q.pos

theorem dtmcDenom_dvd (M : RatDTMC) (hM : M.Valid) {i j : ℕ}
    (hi : i < M.numStates) (hj : j < M.numStates) :
    (M.transEntry i j).den ∣ dtmcDenom M := by
  rw [dtmcDenom_eq_prod]
  have hrow_len : M.trans.length = M.numStates := hM.2.2.1
  have hcol_len : (M.trans[i]'(by omega)).length = M.numStates :=
    hM.2.2.2.1 _ (List.getElem_mem _)
  have hmem_row : M.trans[i]'(by omega) ∈ M.trans := List.getElem_mem _
  have hmem_entry : M.transEntry i j ∈ M.trans[i]'(by omega) := by
    rw [RatDTMC.transEntry_eq_getD]
    have h1 : M.trans.getD i [] = M.trans[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    rw [h1, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hmem_flat : M.transEntry i j ∈ M.trans.flatten :=
    List.mem_flatten.mpr ⟨_, hmem_row, hmem_entry⟩
  exact List.dvd_prod (List.mem_map.mpr ⟨_, hmem_flat, rfl⟩)

/-- Scaled integer transition entry `D * M.transEntry i j` (as a natural number). -/
@[expose] def dtmcScaledTrans (M : RatDTMC) (D i j : ℕ) : ℕ :=
  (M.transEntry i j).num.natAbs * (D / (M.transEntry i j).den)

theorem dtmcScaledTrans_cast (M : RatDTMC) (hM : M.Valid) {i j : ℕ}
    (hi : i < M.numStates) (hj : j < M.numStates) :
    ((dtmcScaledTrans M (dtmcDenom M) i j : ℕ) : ℝ) =
      (dtmcDenom M : ℝ) * (M.transEntry i j : ℝ) := by
  set q := M.transEntry i j
  have hqnn : (0 : ℚ) ≤ q := hM.2.2.2.2.1 i hi j hj
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hqnn
  have hnum_eq : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nn
  have hdvd : q.den ∣ dtmcDenom M := dtmcDenom_dvd M hM hi hj
  have hmul_div : (dtmcDenom M / q.den) * q.den = dtmcDenom M := Nat.div_mul_cancel hdvd
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hq_real : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def]
  rw [dtmcScaledTrans, Nat.cast_mul, hq_real]
  have hnat_num : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast, hnum_eq]
  have hdiv_real : ((dtmcDenom M / q.den : ℕ) : ℝ) * (q.den : ℝ) = (dtmcDenom M : ℝ) := by
    exact_mod_cast hmul_div
  change (q.num.natAbs : ℝ) * ((dtmcDenom M / q.den : ℕ) : ℝ) =
    (dtmcDenom M : ℝ) * ((q.num : ℝ) / (q.den : ℝ))
  rw [hnat_num, ← mul_div_assoc, eq_div_iff hden_pos.ne']
  calc (q.num : ℝ) * ((dtmcDenom M / q.den : ℕ) : ℝ) * (q.den : ℝ)
      = (q.num : ℝ) * (((dtmcDenom M / q.den : ℕ) : ℝ) * (q.den : ℝ)) := by ring
    _ = (q.num : ℝ) * (dtmcDenom M : ℝ) := by rw [hdiv_real]
    _ = (dtmcDenom M : ℝ) * (q.num : ℝ) := by ring

theorem dtmcScaledTrans_le (M : RatDTMC) (hM : M.Valid) {i j : ℕ}
    (hi : i < M.numStates) (hj : j < M.numStates) :
    dtmcScaledTrans M (dtmcDenom M) i j ≤ dtmcDenom M := by
  have hreal : ((dtmcScaledTrans M (dtmcDenom M) i j : ℕ) : ℝ) ≤ (dtmcDenom M : ℝ) := by
    rw [dtmcScaledTrans_cast M hM hi hj]
    have hle1 : (M.transEntry i j : ℝ) ≤ 1 := by
      have hMdtmc := (M.toNatDTMC hM).trans_sum_one ⟨i, hi⟩
      have hsingle : (M.toNatDTMC hM).trans ⟨i, hi⟩ ⟨j, hj⟩ ≤
          ∑ s' : Fin M.numStates, (M.toNatDTMC hM).trans ⟨i, hi⟩ s' :=
        Finset.single_le_sum (fun s' _ => (M.toNatDTMC hM).trans_nonneg _ s') (Finset.mem_univ _)
      rw [hMdtmc] at hsingle
      exact hsingle
    nlinarith [Nat.cast_nonneg (α := ℝ) (dtmcDenom M)]
  exact_mod_cast hreal

theorem dtmcScaledTrans_pos_iff (M : RatDTMC) (hM : M.Valid) {i j : ℕ}
    (hi : i < M.numStates) (hj : j < M.numStates) :
    0 < dtmcScaledTrans M (dtmcDenom M) i j ↔ 0 < (M.transEntry i j : ℝ) := by
  have hcast := dtmcScaledTrans_cast M hM hi hj
  have hDpos : (0 : ℝ) < (dtmcDenom M : ℝ) := Nat.cast_pos.mpr (dtmcDenom_pos M)
  constructor
  · intro h
    have hpos : (0 : ℝ) < ((dtmcScaledTrans M (dtmcDenom M) i j : ℕ) : ℝ) :=
      Nat.cast_pos.mpr h
    rw [hcast] at hpos
    exact pos_of_mul_pos_right hpos hDpos.le
  · intro h
    have hpos : (0 : ℝ) < ((dtmcScaledTrans M (dtmcDenom M) i j : ℕ) : ℝ) := by
      rw [hcast]; exact mul_pos hDpos h
    exact_mod_cast hpos

/-! ### Packed Vardi–Wolper Product Parameter & Executable Primitives -/

/-- Fixed parameter tuple for evaluating a `stateProb` node at index `k`. -/
@[ext]
structure VWParam where
  /-- Valid rational DTMC. -/
  dtmc : RatDTMC
  /-- DAG node list. -/
  nodes : List StarDAGNode
  /-- Previously computed truth table for state nodes `< k`. -/
  table : List (List Bool)
  /-- Prefix length `k` (number of path/state subnodes `< k`). -/
  k : ℕ
  /-- Common denominator `D = dtmcDenom dtmc`. -/
  denom : ℕ
  deriving DecidableEq, Repr

instance : Inhabited VWParam :=
  ⟨⟨⟨1, 0, [[1]], 0, [[]]⟩, [], [], 0, 1⟩⟩

/-- Structured encoding of `VWParam` (with `k` in unary and `denom` in binary). -/
enc_structure encVWParam : VWParam where
  dtmc : encRatDTMC,
  nodes : (encList encStarDAGNode),
  table : (encList (encList encBool)),
  k : encUnary,
  denom : encNat

/-- Product state-space size `N = n * 2 ^ k` (in binary). -/
@[expose] def vwProdSize (P : VWParam) : ℕ :=
  P.dtmc.numStates * 2 ^ P.k

theorem vwProdSize_eq (P : VWParam) : vwProdSize P = P.dtmc.numStates * 2 ^ P.k := rfl

/-- Fixed bit-width `w = n.size + k` (in unary) satisfying `vwProdSize P < 2 ^ w`. -/
@[expose] def vwBitWidth (P : VWParam) : ℕ :=
  P.dtmc.numStates.size + P.k

theorem vwProdSize_lt_two_pow_bitWidth (P : VWParam) :
    vwProdSize P < 2 ^ vwBitWidth P := by
  unfold vwProdSize vwBitWidth
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _)

/-- Extract the unary state index `min n (u / 2 ^ k)` from packed index `u`. -/
@[expose] def vwStateIdx (P : VWParam) (u : ℕ) : ℕ :=
  min P.dtmc.numStates (u / 2 ^ P.k)

/-- Lookup the precomputed state-node truth value `(table.getD i []).getD s false`. -/
@[expose] def vwTableVal (table : List (List Bool)) (i s : ℕ) : Bool :=
  (table.getD i []).getD s false

theorem vwTableVal_eq (table : List (List Bool)) (i s : ℕ) :
    vwTableVal table i s = (table.getD i []).getD s false := rfl

/-- Local atom consistency check at node `j < k` dispatched on a node value `nd`. -/
@[expose] def vwIsAtomAtNatOfNode (P : VWParam) (u j : ℕ) (nd : StarDAGNode) : Bool :=
  let s := vwStateIdx P u
  let bit := fun r => Nat.testBit u r
  match nd with
  | .stateAtom _ | .stateNeg _ | .stateAnd _ _ | .stateOr _ _ | .stateImp _ _
  | .stateProb _ _ _ => !(bit j)
  | .pathOfState i => bit j == vwTableVal P.table i s
  | .pathNeg i => if i < P.k then bit j == !(bit i) else !(bit j)
  | .pathAnd i₁ i₂ =>
      if i₁ < P.k && i₂ < P.k then bit j == (bit i₁ && bit i₂) else !(bit j)
  | .pathOr i₁ i₂ =>
      if i₁ < P.k && i₂ < P.k then bit j == (bit i₁ || bit i₂) else !(bit j)
  | .pathImp i₁ i₂ =>
      if i₁ < P.k && i₂ < P.k then bit j == (!(bit i₁) || bit i₂) else !(bit j)
  | .pathNext _ | .pathEventually _ | .pathAlways _ => true

/-- Local atom consistency check at node `j < k` on packed index `u`. -/
@[expose] def vwIsAtomAtNat (P : VWParam) (u j : ℕ) : Bool :=
  vwIsAtomAtNatOfNode P u j (P.nodes.getD j (.stateAtom 0))

/-- Executable atom consistency check on packed index `u`. -/
@[expose] def vwIsAtomNat (P : VWParam) (u : ℕ) : Bool :=
  (List.range P.k).all (vwIsAtomAtNat P u)

/-- Local temporal transition check at node `j < k` dispatched on a node value `nd`. -/
@[expose] def vwIsStepAtNatOfNode (P : VWParam) (u v j : ℕ) (nd : StarDAGNode) : Bool :=
  let bu := fun r => Nat.testBit u r
  let bv := fun r => Nat.testBit v r
  match nd with
  | .pathNext i => if i < P.k then bu j == bv i else !(bu j)
  | .pathEventually i => if i < P.k then bu j == (bu i || bv j) else !(bu j)
  | .pathAlways i => if i < P.k then bu j == (bu i && bv j) else !(bu j)
  | _ => true

/-- Local temporal transition consistency check at node `j < k` from `u` to `v`. -/
@[expose] def vwIsStepAtNat (P : VWParam) (u v j : ℕ) : Bool :=
  vwIsStepAtNatOfNode P u v j (P.nodes.getD j (.stateAtom 0))

/-- Executable transition consistency check from packed index `u` to `v`. -/
@[expose] def vwIsStepNat (P : VWParam) (u v : ℕ) : Bool :=
  (List.range P.k).all (vwIsStepAtNat P u v)

/-- Executable generalized Büchi acceptance flag at node `j < k` dispatched on `nd`. -/
@[expose] def vwAccAtNatOfNode (P : VWParam) (j u : ℕ) (nd : StarDAGNode) : Bool :=
  let bu := fun r => Nat.testBit u r
  match nd with
  | .pathEventually i => if i < P.k then !(bu j) || bu i else false
  | .pathAlways i => if i < P.k then !(bu i) || bu j else false
  | _ => true

/-- Executable generalized Büchi acceptance flag at node `j < k` on packed index `u`. -/
@[expose] def vwAccAtNat (P : VWParam) (j u : ℕ) : Bool :=
  vwAccAtNatOfNode P j u (P.nodes.getD j (.stateAtom 0))

/-- Executable scaled integer entry `A_int u v` (`0 ≤ entry ≤ D`) of `D · vwProdMat`. -/
@[expose] def vwScaledEntryNat (P : VWParam) (u v : ℕ) : ℕ :=
  if u < vwProdSize P && v < vwProdSize P &&
      vwIsAtomNat P u && vwIsAtomNat P v && vwIsStepNat P u v then
    dtmcScaledTrans P.dtmc P.denom (vwStateIdx P u) (vwStateIdx P v)
  else 0

theorem vwScaledEntryNat_eq (P : VWParam) (u v : ℕ) :
    vwScaledEntryNat P u v =
      if (decide (u < vwProdSize P) && decide (v < vwProdSize P) &&
          vwIsAtomNat P u && vwIsAtomNat P v && vwIsStepNat P u v) = true then
        dtmcScaledTrans P.dtmc P.denom (vwStateIdx P u) (vwStateIdx P v)
      else 0 := by
  simp [vwScaledEntryNat]

/-- Executable positive-weight edge test in the Vardi–Wolper product graph. -/
@[expose] def vwEdgeNat (P : VWParam) (u v : ℕ) : Bool :=
  decide (0 < vwScaledEntryNat P u v)

/-- Bit-string edge predicate for `Cslib.Reachability.savitch`. -/
@[expose] def vwEdgeBits (P : VWParam) (bu bv : List Bool) : Bool :=
  vwEdgeNat P (ofBits bu) (ofBits bv)

/-! ### Exact Correspondence Between Packed `ℕ` Helpers and `VardiWolperAutomaton` -/

private theorem testBit_mod_two_pow_eq (k u j : ℕ) (hj : j < k) :
    Nat.testBit (u % 2 ^ k) j = Nat.testBit u j := by
  simp [Nat.testBit_mod_two_pow, hj]

theorem vwStateIdx_eq (P : VWParam) {u : Fin (vwProdSize P)} :
    vwStateIdx P u.1 = (vwEquiv P.dtmc.numStates P.k u).1.1 := by
  have hlt : u.1 / 2 ^ P.k < P.dtmc.numStates :=
    Nat.div_lt_of_lt_mul (mul_comm P.dtmc.numStates (2 ^ P.k) ▸ u.2)
  rw [vwEquiv_fst_val P.dtmc.numStates P.k u]
  simp [vwStateIdx, Nat.min_eq_right hlt.le]

theorem vwIsAtomNat_eq (P : VWParam) (u : Fin (vwProdSize P)) :
    vwIsAtomNat P u.1 =
      vwIsAtom P.nodes (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k
        (vwEquiv P.dtmc.numStates P.k u).1 (vwEquiv P.dtmc.numStates P.k u).2 := by
  have hbit : ∀ j (hj : j < P.k),
      Nat.testBit u.1 j = (vwEquiv P.dtmc.numStates P.k u).2 ⟨j, hj⟩ := fun j hj => by
    rw [vwEquiv_snd P.dtmc.numStates P.k u, natBitVec_apply, testBit_mod_two_pow_eq P.k u.1 j hj]
  have hat_at : ∀ j (hj : j < P.k),
      vwIsAtomAtNat P u.1 j =
        vwIsAtomAt P.nodes (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k
          (vwEquiv P.dtmc.numStates P.k u).1 (vwEquiv P.dtmc.numStates P.k u).2 ⟨j, hj⟩ := by
    intro j hj
    unfold vwIsAtomAtNat vwIsAtomAtNatOfNode
    rw [vwStateIdx_eq P]
    cases hnd : P.nodes.getD j (.stateAtom 0) with
    | stateAtom _ | stateNeg _ | stateAnd _ _ | stateOr _ _ | stateImp _ _
    | stateProb _ _ _ =>
      rw [vwIsAtomAt_of_isState (j := ⟨j, hj⟩) (h := by rw [hnd]; rfl)]
      simp [hbit j hj]
    | pathOfState i =>
      rw [vwIsAtomAt_of_pathOfState (j := ⟨j, hj⟩) (h := hnd)]
      simp [hbit j hj]
    | pathNeg i =>
      rw [vwIsAtomAt_of_pathNeg (j := ⟨j, hj⟩) (h := hnd)]
      by_cases hi : i < P.k <;> simp [hi, hbit j hj, hbit]
    | pathAnd i₁ i₂ =>
      rw [vwIsAtomAt_of_pathAnd (j := ⟨j, hj⟩) (h := hnd)]
      by_cases h1 : i₁ < P.k <;> by_cases h2 : i₂ < P.k <;> simp [h1, h2, hbit j hj, hbit]
    | pathOr i₁ i₂ =>
      rw [vwIsAtomAt_of_pathOr (j := ⟨j, hj⟩) (h := hnd)]
      by_cases h1 : i₁ < P.k <;> by_cases h2 : i₂ < P.k <;> simp [h1, h2, hbit j hj, hbit]
    | pathImp i₁ i₂ =>
      rw [vwIsAtomAt_of_pathImp (j := ⟨j, hj⟩) (h := hnd)]
      by_cases h1 : i₁ < P.k <;> by_cases h2 : i₂ < P.k <;> simp [h1, h2, hbit j hj, hbit]
    | pathNext i =>
      exact (vwIsAtomAt_of_pathNext P.nodes _ P.k _ _ ⟨j, hj⟩ hnd).symm
    | pathEventually i =>
      exact (vwIsAtomAt_of_pathEventually P.nodes _ P.k _ _ ⟨j, hj⟩ hnd).symm
    | pathAlways i =>
      exact (vwIsAtomAt_of_pathAlways P.nodes _ P.k _ _ ⟨j, hj⟩ hnd).symm
  apply Bool.eq_iff_iff.mpr
  simp only [vwIsAtomNat, List.all_eq_true, List.mem_range, vwIsAtom_eq_true_iff]
  constructor
  · intro h ⟨j, hj⟩; rw [← hat_at j hj]; exact h j hj
  · intro h j hj; rw [hat_at j hj]; exact h ⟨j, hj⟩

theorem vwIsStepNat_eq (P : VWParam) (u v : Fin (vwProdSize P)) :
    vwIsStepNat P u.1 v.1 =
      vwIsStep P.nodes P.k (vwEquiv P.dtmc.numStates P.k u).2
        (vwEquiv P.dtmc.numStates P.k v).2 := by
  have hbitu : ∀ j (hj : j < P.k),
      Nat.testBit u.1 j = (vwEquiv P.dtmc.numStates P.k u).2 ⟨j, hj⟩ := fun j hj => by
    rw [vwEquiv_snd P.dtmc.numStates P.k u, natBitVec_apply, testBit_mod_two_pow_eq P.k u.1 j hj]
  have hbitv : ∀ j (hj : j < P.k),
      Nat.testBit v.1 j = (vwEquiv P.dtmc.numStates P.k v).2 ⟨j, hj⟩ := fun j hj => by
    rw [vwEquiv_snd P.dtmc.numStates P.k v, natBitVec_apply, testBit_mod_two_pow_eq P.k v.1 j hj]
  have hst_at : ∀ j (hj : j < P.k),
      vwIsStepAtNat P u.1 v.1 j =
        vwIsStepAt P.nodes P.k (vwEquiv P.dtmc.numStates P.k u).2
          (vwEquiv P.dtmc.numStates P.k v).2 ⟨j, hj⟩ := by
    intro j hj
    unfold vwIsStepAtNat vwIsStepAtNatOfNode
    cases hnd : P.nodes.getD j (.stateAtom 0) with
    | pathNext i =>
      rw [vwIsStepAt_of_pathNext (j := ⟨j, hj⟩) (h := hnd)]
      by_cases hi : i < P.k <;> simp [hi, hbitu j hj, hbitv]
    | pathEventually i =>
      rw [vwIsStepAt_of_pathEventually (j := ⟨j, hj⟩) (h := hnd)]
      by_cases hi : i < P.k <;> simp [hi, hbitu j hj, hbitv j hj, hbitu]
    | pathAlways i =>
      rw [vwIsStepAt_of_pathAlways (j := ⟨j, hj⟩) (h := hnd)]
      by_cases hi : i < P.k <;> simp [hi, hbitu j hj, hbitv j hj, hbitu]
    | _ =>
      exact (vwIsStepAt_of_nonTemporal _ _ _ _ ⟨j, hj⟩ (fun _ => by rw [hnd]; simp)
        (fun _ => by rw [hnd]; simp) (fun _ => by rw [hnd]; simp)).symm
  apply Bool.eq_iff_iff.mpr
  simp only [vwIsStepNat, List.all_eq_true, List.mem_range, vwIsStep_eq_true_iff]
  constructor
  · intro h ⟨j, hj⟩; rw [← hst_at j hj]; exact h j hj
  · intro h j hj; rw [hst_at j hj]; exact h ⟨j, hj⟩

theorem vwAccAtNat_eq (P : VWParam) (j : Fin P.k) (u : Fin (vwProdSize P)) :
    vwAccAtNat P j.1 u.1 = vwAccAt P.nodes P.k j (vwEquiv P.dtmc.numStates P.k u).2 := by
  have hbitu : ∀ r (hr : r < P.k),
      Nat.testBit u.1 r = (vwEquiv P.dtmc.numStates P.k u).2 ⟨r, hr⟩ := fun r hr => by
    rw [vwEquiv_snd P.dtmc.numStates P.k u, natBitVec_apply, testBit_mod_two_pow_eq P.k u.1 r hr]
  unfold vwAccAtNat vwAccAtNatOfNode
  cases hnd : P.nodes.getD j.1 (.stateAtom 0) with
  | pathEventually i =>
    rw [vwAccAt_of_pathEventually (h := hnd)]
    by_cases hi : i < P.k <;> simp [hi, hbitu j.1 j.2, hbitu]
  | pathAlways i =>
    rw [vwAccAt_of_pathAlways (h := hnd)]
    by_cases hi : i < P.k <;> simp [hi, hbitu j.1 j.2, hbitu]
  | _ =>
    exact (vwAccAt_of_other _ _ _ _ (fun _ => by rw [hnd]; simp) (fun _ => by rw [hnd]; simp)).symm

theorem vwScaledEntryNat_cast (P : VWParam) (hM : P.dtmc.Valid) (hD : P.denom = dtmcDenom P.dtmc)
    (u v : Fin (vwProdSize P)) :
    ((vwScaledEntryNat P u.1 v.1 : ℕ) : ℝ) =
      (P.denom : ℝ) *
        vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
          (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k
          (vwEquiv P.dtmc.numStates P.k u) (vwEquiv P.dtmc.numStates P.k v) := by
  unfold vwScaledEntryNat
  rw [vwProdMat_apply]
  simp only [u.2, v.2, decide_true, Bool.true_and, vwIsAtomNat_eq P u, vwIsAtomNat_eq P v,
    vwIsStepNat_eq P u v, Bool.and_eq_true, and_assoc]
  split_ifs with h
  · rw [vwStateIdx_eq P, vwStateIdx_eq P, hD]
    exact dtmcScaledTrans_cast P.dtmc hM (vwEquiv P.dtmc.numStates P.k u).1.2
      (vwEquiv P.dtmc.numStates P.k v).1.2
  · simp

theorem vwScaledEntryNat_le (P : VWParam) (hM : P.dtmc.Valid) (hD : P.denom = dtmcDenom P.dtmc)
    (u v : Fin (vwProdSize P)) :
    vwScaledEntryNat P u.1 v.1 ≤ P.denom := by
  unfold vwScaledEntryNat
  split_ifs
  · rw [vwStateIdx_eq P, vwStateIdx_eq P, hD]
    exact dtmcScaledTrans_le P.dtmc hM (vwEquiv P.dtmc.numStates P.k u).1.2
      (vwEquiv P.dtmc.numStates P.k v).1.2
  · exact Nat.zero_le _

theorem vwEdgeNat_eq_true_iff (P : VWParam) (hM : P.dtmc.Valid) (hD : P.denom = dtmcDenom P.dtmc)
    (u v : Fin (vwProdSize P)) :
    vwEdgeNat P u.1 v.1 = true ↔
      vwStep (vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
        (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k)
        (vwEquiv P.dtmc.numStates P.k u) (vwEquiv P.dtmc.numStates P.k v) := by
  have hcast := vwScaledEntryNat_cast P hM hD u v
  have hDpos : (0 : ℝ) < (P.denom : ℝ) := by rw [hD]; exact Nat.cast_pos.mpr (dtmcDenom_pos P.dtmc)
  simp only [vwEdgeNat, decide_eq_true_eq, vwStep_iff]
  constructor
  · intro h
    have hpos : (0 : ℝ) < ((vwScaledEntryNat P u.1 v.1 : ℕ) : ℝ) := Nat.cast_pos.mpr h
    rw [hcast] at hpos
    exact pos_of_mul_pos_right hpos hDpos.le
  · intro h
    have hpos : (0 : ℝ) < ((vwScaledEntryNat P u.1 v.1 : ℕ) : ℝ) := by
      rw [hcast]; exact mul_pos hDpos h
    exact_mod_cast hpos

/-! ### Savitch Reachability and SCC Classification Oracles -/

/-- Savitch reachability between packed product indices `u, v < vwProdSize P`. -/
@[expose] def vwReachBool (P : VWParam) (u v : ℕ) : Bool :=
  Cslib.Reachability.savitch (vwEdgeBits P) (vwBitWidth P) (vwBitWidth P)
    (Cslib.BitString.lowBits (vwBitWidth P) u) (Cslib.BitString.lowBits (vwBitWidth P) v)

/-- Whether packed indices `u, v` belong to the same SCC of the Vardi–Wolper product. -/
@[expose] def vwSameSCCBool (P : VWParam) (u v : ℕ) : Bool :=
  vwReachBool P u v && vwReachBool P v u

/-- Modular entry `(padSubmatrix (· ∈ SCC u) (D • 1 - A_int)) i j mod p`. -/
@[expose] def vwPadEntryMod (P : VWParam) (u p i j : ℕ) : ℕ :=
  if p = 0 then 0
  else if i == j then
    if vwSameSCCBool P u i then
      (P.denom % p + p - vwScaledEntryNat P i j % p) % p
    else 1 % p
  else
    if vwSameSCCBool P u i && vwSameSCCBool P u j then
      (p - vwScaledEntryNat P i j % p) % p
    else 0

theorem vwPadEntryMod_eq (P : VWParam) (u p i j : ℕ) :
    vwPadEntryMod P u p i j =
      if decide (p = 0) = true then 0
      else if decide (i = j) = true then
        if vwSameSCCBool P u i = true then
          (P.denom % p + p - vwScaledEntryNat P i j % p) % p
        else 1 % p
      else
        if (vwSameSCCBool P u i && vwSameSCCBool P u j) = true then
          (p - vwScaledEntryNat P i j % p) % p
        else 0 := by
  simp [vwPadEntryMod]

/-- Bit bound `m` for `|det(padSubmatrix (D • 1 - A_int))| ≤ 2^m`. -/
@[expose] def vwSccBoundBits (P : VWParam) : ℕ :=
  vwProdSize P * ((vwProdSize P).size + P.denom.size + 1) + 2

/-- Polynomial-space test for `vwIsSingular` via modular Csanky determinant + CRT sign. -/
@[expose] def vwIsSingularBool (P : VWParam) (u : ℕ) : Bool :=
  decide (polySpaceSign (vwSccBoundBits P) (vwProdSize P + 1)
    (fun p => detModPrime (vwProdSize P) p (vwPadEntryMod P u p)) == 0)

theorem vwIsSingularBool_eq_decide (P : VWParam) (u : ℕ) :
    vwIsSingularBool P u =
      decide (polySpaceSign (vwSccBoundBits P) (vwProdSize P + 1)
        (fun p => detModPrime (vwProdSize P) p (vwPadEntryMod P u p)) = 0) := by
  simp [vwIsSingularBool]

/-- Polynomial-space test for `vwAccSet` on `u`'s SCC (every Büchi obligation `j < k` met). -/
@[expose] def vwAccSCCBool (P : VWParam) (u : ℕ) : Bool :=
  (List.range P.k).all fun j =>
    (vwProdSize P).fold (fun v _ acc => acc || (vwSameSCCBool P u v && vwAccAtNat P j v)) false

theorem vwAccSCCBool_eq_true_iff_forall (P : VWParam) (u : ℕ) :
    vwAccSCCBool P u = true ↔
      ∀ j < P.k, (vwProdSize P).fold
        (fun v _ acc => acc || (vwSameSCCBool P u v && vwAccAtNat P j v)) false = true := by
  simp [vwAccSCCBool]

/-- Polynomial-space membership test for `V_rec` (accepting singular SCCs). -/
@[expose] def vwVRecBool (P : VWParam) (u : ℕ) : Bool :=
  vwIsSingularBool P u && vwAccSCCBool P u

/-- Polynomial-space test whether `u` can reach some state in `V_rec`. -/
@[expose] def vwReachesVRecBool (P : VWParam) (u : ℕ) : Bool :=
  (vwProdSize P).fold (fun v _ acc => acc || (vwReachBool P u v && vwVRecBool P v)) false

/-- Polynomial-space membership test for `V_0`. -/
@[expose] def vwVZeroBool (P : VWParam) (u : ℕ) : Bool :=
  !(vwVRecBool P u) && (vwIsSingularBool P u || !(vwReachesVRecBool P u))

/-- Polynomial-space test whether `u` is the minimum packed index in its SCC. -/
@[expose] def vwIsSCCMinBool (P : VWParam) (u : ℕ) : Bool :=
  u.fold (fun v _ acc => acc && !(vwSameSCCBool P u v)) true

/-! ### Semantic Correctness of the SCC Oracles -/

private theorem ofBits_lowBits_eq (w x : ℕ) (hx : x < 2 ^ w) :
    ofBits (Cslib.BitString.lowBits w x) = x := by
  have hbits : Cslib.BitString.lowBits w x = (List.range w).map x.testBit := rfl
  rw [ofBits, hbits, Nat.foldr_bit_testBit]
  exact Nat.size_le.mpr hx

private theorem exists_relatesWithinSteps_of_reflTransGen {α : Type*} [Fintype α]
    {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.RelatesWithinSteps r a b (Fintype.card α) := by
  classical
  have hex : ∃ m : ℕ, Relation.RelatesWithinSteps r a b m := by
    induction h with
    | refl => exact ⟨0, Relation.RelatesWithinSteps.zero_iff.mpr rfl⟩
    | @tail c d _ hcd ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, Relation.RelatesWithinSteps.succ_iff.mpr ⟨c, hm, Relation.ReflGen.single hcd⟩⟩
  let m₀ := Nat.find hex
  have hm₀ : Relation.RelatesWithinSteps r a b m₀ := Nat.find_spec hex
  suffices hle : m₀ ≤ Fintype.card α by
    exact Relation.RelatesWithinSteps.mono hle hm₀
  have hwalk : ∀ {k : ℕ} {x y : α}, Relation.RelatesWithinSteps r x y k →
      ∃ len ≤ k, ∃ f : Fin (len + 1) → α,
        f 0 = x ∧ f (Fin.last len) = y ∧ ∀ i : Fin len, r (f i.castSucc) (f i.succ) := by
    intro k
    induction k with
    | zero =>
      intro x y h0
      rw [Relation.RelatesWithinSteps.zero_iff] at h0
      subst h0
      exact ⟨0, le_rfl, fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro x y hs
      obtain ⟨z, hxz, hzy⟩ := Relation.RelatesWithinSteps.succ_iff.mp hs
      cases hzy with
      | refl =>
        obtain ⟨len, hlen, f, hf0, hfl, hstep⟩ := ih hxz
        exact ⟨len, Nat.le_succ_of_le hlen, f, hf0, hfl, hstep⟩
      | single hzy =>
        obtain ⟨len, hlen, f, hf0, hfl, hstep⟩ := ih hxz
        refine ⟨len + 1, Nat.succ_le_succ hlen, Fin.snoc f y, ?_, ?_, ?_⟩
        · simp [hf0]
        · simp
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc_castSucc, Fin.snoc_last, hfl, hzy]
          · simpa [Fin.snoc_castSucc, ← Fin.castSucc_succ] using hstep j
  have hwalk_to_rel : ∀ {len : ℕ} (f : Fin (len + 1) → α),
      (∀ i : Fin len, r (f i.castSucc) (f i.succ)) →
      Relation.RelatesWithinSteps r (f 0) (f (Fin.last len)) len := by
    intro len
    induction len with
    | zero => intro f _; exact Relation.RelatesWithinSteps.zero_iff.mpr rfl
    | succ len ih =>
      intro f hf
      have hprev := ih (fun i => f i.castSucc) fun i => by
        simpa [Fin.castSucc_succ] using hf i.castSucc
      have hlast : r (f (Fin.last len).castSucc) (f (Fin.last (len + 1))) := by
        simpa [Fin.succ_last] using hf (Fin.last len)
      exact Relation.RelatesWithinSteps.succ_iff.mpr ⟨_, hprev, Relation.ReflGen.single hlast⟩
  obtain ⟨len, hlen_le, f, hf0, hfl, hstep⟩ := hwalk hm₀
  have hm₀_le_len : m₀ ≤ len := by
    by_contra hlt
    have hrel_len := hwalk_to_rel f hstep
    rw [hf0, hfl] at hrel_len
    exact Nat.find_min hex (by omega) hrel_len
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    set d := j.1 - i.1 with hd_def
    let g : Fin (len - d + 1) → α := fun t =>
      if h : t.1 ≤ i.1 then f ⟨t.1, by omega⟩ else f ⟨t.1 + d, by omega⟩
    have hg0 : g 0 = a := by simp [g, hf0]
    have hgl : g (Fin.last (len - d)) = b := by
      simp only [g, Fin.val_last]
      split_ifs with h
      · have hi_eq : (⟨len - d, by omega⟩ : Fin (len + 1)) = i := Fin.ext (by dsimp; omega)
        have hj_eq : j = Fin.last len := Fin.ext (by dsimp; omega)
        rw [hi_eq, hij, hj_eq, hfl]
      · have heq_last : (⟨len - d + d, by omega⟩ : Fin (len + 1)) = Fin.last len :=
          Fin.ext (by dsimp; omega)
        rw [heq_last, hfl]
    have hgstep : ∀ t : Fin (len - d), r (g t.castSucc) (g t.succ) := by
      intro t
      simp only [g, Fin.val_castSucc, Fin.val_succ]
      by_cases ht1 : t.1 < i.1
      · have h1 : t.1 ≤ i.1 := by omega
        have h2 : t.1 + 1 ≤ i.1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact hstep ⟨t.1, by omega⟩
      · by_cases ht2 : t.1 = i.1
        · have h1 : t.1 ≤ i.1 := by omega
          have h2 : ¬ t.1 + 1 ≤ i.1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hi_eq : (⟨t.1, by omega⟩ : Fin (len + 1)) = i := Fin.ext (by dsimp; omega)
          rw [hi_eq, hij]
          have hj_lt : j.1 < len := by omega
          have hsucc_eq : (⟨t.1 + 1 + d, by omega⟩ : Fin (len + 1)) =
              (⟨j.1, hj_lt⟩ : Fin len).succ := Fin.ext (by dsimp; omega)
          rw [hsucc_eq]
          exact hstep ⟨j.1, hj_lt⟩
        · have h1 : ¬ t.1 ≤ i.1 := by omega
          have h2 : ¬ t.1 + 1 ≤ i.1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hstep_t := hstep ⟨t.1 + d, by omega⟩
          have hsucc_eq : (⟨t.1 + d, by omega⟩ : Fin len).succ =
              (⟨t.1 + 1 + d, by omega⟩ : Fin (len + 1)) := Fin.ext (by dsimp; omega)
          rw [hsucc_eq] at hstep_t
          exact hstep_t
    have hrel_short := hwalk_to_rel g hgstep
    rw [hg0, hgl] at hrel_short
    exact Nat.find_min hex (by omega) hrel_short
  have hcard : len + 1 ≤ Fintype.card α := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  omega

theorem vwReachBool_eq_true_iff (P : VWParam) (hM : P.dtmc.Valid) (hD : P.denom = dtmcDenom P.dtmc)
    (u v : Fin (vwProdSize P)) :
    vwReachBool P u.1 v.1 = true ↔
      vwReach (vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
        (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k)
        (vwEquiv P.dtmc.numStates P.k u) (vwEquiv P.dtmc.numStates P.k v) := by
  let w := vwBitWidth P
  let N := vwProdSize P
  have hN_lt : N < 2 ^ w := vwProdSize_lt_two_pow_bitWidth P
  let M_sem := P.dtmc.toNatDTMC hM
  let stateVal : ℕ → Fin P.dtmc.numStates → Bool := fun i s => vwTableVal P.table i s.1
  let Q := vwProdMat M_sem P.nodes stateVal P.k
  let e := vwEquiv P.dtmc.numStates P.k
  rw [vwReachBool, Cslib.Reachability.savitch_iff (Cslib.BitString.length_lowBits w u.1)
    (Cslib.BitString.length_lowBits w v.1)]
  constructor
  · intro hrel
    have hgen : ∀ {m : ℕ} {bu bv : List Bool},
        Relation.RelatesWithinSteps
          (fun a b => a.length = w ∧ b.length = w ∧ vwEdgeBits P a b = true) bu bv m →
        ∀ (hu : ofBits bu < N) (hv : ofBits bv < N),
          vwReach Q (e ⟨ofBits bu, hu⟩) (e ⟨ofBits bv, hv⟩) := by
      intro m
      induction m with
      | zero =>
        intro bu bv h0 hu hv
        rw [Relation.RelatesWithinSteps.zero_iff] at h0
        subst h0
        exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro bu bv hs hu hv
        obtain ⟨bz, hbz, hstep⟩ := Relation.RelatesWithinSteps.succ_iff.mp hs
        cases hstep with
        | refl => exact ih hbz hu hv
        | single hstep =>
          have hz_lt : ofBits bz < N := by
            have he := hstep.2.2
            simp only [vwEdgeBits, vwEdgeNat, decide_eq_true_eq] at he
            unfold vwScaledEntryNat at he
            split_ifs at he with hc
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact hc.1.1.1.1
            · exact False.elim (lt_irrefl 0 he)
          have hstep_Q : vwStep Q (e ⟨ofBits bz, hz_lt⟩) (e ⟨ofBits bv, hv⟩) :=
            (vwEdgeNat_eq_true_iff P hM hD ⟨ofBits bz, hz_lt⟩ ⟨ofBits bv, hv⟩).mp hstep.2.2
          exact Relation.ReflTransGen.tail (ih hbz hu hz_lt) hstep_Q
    have hu_bits : ofBits (Cslib.BitString.lowBits w u.1) = u.1 :=
      ofBits_lowBits_eq w u.1 (lt_trans u.2 hN_lt)
    have hv_bits : ofBits (Cslib.BitString.lowBits w v.1) = v.1 :=
      ofBits_lowBits_eq w v.1 (lt_trans v.2 hN_lt)
    have hres := hgen hrel (hu_bits.symm ▸ u.2) (hv_bits.symm ▸ v.2)
    have hu_fin : e ⟨ofBits (Cslib.BitString.lowBits w u.1), hu_bits.symm ▸ u.2⟩ = e u :=
      congrArg e (Fin.ext hu_bits)
    have hv_fin : e ⟨ofBits (Cslib.BitString.lowBits w v.1), hv_bits.symm ▸ v.2⟩ = e v :=
      congrArg e (Fin.ext hv_bits)
    rwa [hu_fin, hv_fin] at hres
  · intro hreach
    have hrel_Q : Relation.RelatesWithinSteps (vwStep Q) (e u) (e v) N := by
      have hcard : Fintype.card (Fin P.dtmc.numStates × (Fin P.k → Bool)) = N := by
        simp [N, vwProdSize]
      simpa [hcard] using exists_relatesWithinSteps_of_reflTransGen hreach
    have hlift : ∀ {m : ℕ} {a b : Fin N},
        Relation.RelatesWithinSteps (vwStep Q) (e a) (e b) m →
        Relation.RelatesWithinSteps
          (fun x y => x.length = w ∧ y.length = w ∧ vwEdgeBits P x y = true)
          (Cslib.BitString.lowBits w a.1) (Cslib.BitString.lowBits w b.1) m := by
      intro m
      induction m with
      | zero =>
        intro a b h0
        rw [Relation.RelatesWithinSteps.zero_iff] at h0
        have hab : a = b := e.injective h0
        subst hab
        exact Relation.RelatesWithinSteps.zero_iff.mpr rfl
      | succ m ih =>
        intro a b hs
        obtain ⟨z, haz, hzb⟩ := Relation.RelatesWithinSteps.succ_iff.mp hs
        cases hzb with
        | refl =>
          exact Relation.RelatesWithinSteps.mono (Nat.le_succ m) (ih haz)
        | single hzb =>
          let c : Fin N := e.symm z
          have hec : e c = z := e.apply_symm_apply z
          rw [← hec] at haz hzb
          have hedge : vwEdgeBits P (Cslib.BitString.lowBits w c.1)
              (Cslib.BitString.lowBits w b.1) = true := by
            rw [vwEdgeBits, ofBits_lowBits_eq w c.1 (lt_trans c.2 hN_lt),
              ofBits_lowBits_eq w b.1 (lt_trans b.2 hN_lt)]
            exact (vwEdgeNat_eq_true_iff P hM hD c b).mpr hzb
          exact Relation.RelatesWithinSteps.succ_iff.mpr ⟨Cslib.BitString.lowBits w c.1,
            ih haz, Relation.ReflGen.single
              ⟨Cslib.BitString.length_lowBits w c.1, Cslib.BitString.length_lowBits w b.1, hedge⟩⟩
    exact Relation.RelatesWithinSteps.mono hN_lt.le (hlift hrel_Q)

theorem vwSameSCCBool_eq_true_iff (P : VWParam) (hM : P.dtmc.Valid)
    (hD : P.denom = dtmcDenom P.dtmc) (u v : Fin (vwProdSize P)) :
    vwSameSCCBool P u.1 v.1 = true ↔
      vwEquiv P.dtmc.numStates P.k v ∈
        vwSCC (vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
          (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k)
          (vwEquiv P.dtmc.numStates P.k u) := by
  simp only [vwSameSCCBool, Bool.and_eq_true, vwReachBool_eq_true_iff P hM hD, mem_vwSCC_iff]

private theorem zmod_sub_natCast_eq (p a b : ℕ) [Fact p.Prime] :
    (((a % p + p - b % p) % p : ℕ) : ZMod p) = ((a : ℤ) - (b : ℤ) : ZMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hle : b % p ≤ a % p + p := by have := Nat.mod_lt b hp_pos; omega
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self,
    add_zero]
  simp [ZMod.natCast_mod]

private theorem zmod_neg_natCast_eq (p b : ℕ) [Fact p.Prime] :
    (((p - b % p) % p : ℕ) : ZMod p) = (-(b : ℤ) : ZMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hle : b % p ≤ p := (Nat.mod_lt b hp_pos).le
  rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
  simp [ZMod.natCast_mod]

theorem vwIsSingularBool_eq_true_iff (P : VWParam) (hM : P.dtmc.Valid)
    (hD : P.denom = dtmcDenom P.dtmc) (u : Fin (vwProdSize P)) :
    vwIsSingularBool P u.1 = true ↔
      vwIsSingular (vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
        (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k)
        (vwEquiv P.dtmc.numStates P.k u) := by
  classical
  let N := vwProdSize P
  let M_sem := P.dtmc.toNatDTMC hM
  let stateVal : ℕ → Fin P.dtmc.numStates → Bool := fun i s => vwTableVal P.table i s.1
  let Q := vwProdMat M_sem P.nodes stateVal P.k
  let e := vwEquiv P.dtmc.numStates P.k
  let A_int : Matrix (Fin N) (Fin N) ℤ := fun i j => (vwScaledEntryNat P i.1 j.1 : ℤ)
  have hDpos : 0 < P.denom := by rw [hD]; exact dtmcDenom_pos P.dtmc
  have hA : ∀ i j : Fin N, (A_int i j : ℝ) = (P.denom : ℝ) * Q (e i) (e j) := fun i j => by
    simpa [A_int, Q, e, M_sem, stateVal] using vwScaledEntryNat_cast P hM hD i j
  rw [vwIsSingular_iff_int_padSubmatrix_det_zero hDpos Q A_int hA u]
  let Bmat : Matrix (Fin N) (Fin N) ℤ :=
    padSubmatrix (fun v : Fin N => e v ∈ vwSCC Q (e u)) ((P.denom : ℤ) • 1 - A_int)
  have hbound_entry : ∀ i j : Fin N, |Bmat i j| ≤ (2 : ℤ) ^ (P.denom.size + 1) := by
    intro i j
    have hD_lt : P.denom < 2 ^ P.denom.size := Nat.lt_size_self P.denom
    have hpow : (P.denom : ℤ) ≤ (2 : ℤ) ^ (P.denom.size + 1) := by
      have h1 : P.denom ≤ 2 ^ (P.denom.size + 1) :=
        hD_lt.le.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
      exact_mod_cast h1
    have hA_le : 0 ≤ A_int i j ∧ A_int i j ≤ (P.denom : ℤ) :=
      ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr (vwScaledEntryNat_le P hM hD i j)⟩
    simp only [Bmat, padSubmatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> (rw [abs_le]; omega)
  have hdet_bound : |Bmat.det| ≤ (2 : ℤ) ^ vwSccBoundBits P := by
    refine (abs_det_le_two_pow Bmat hbound_entry).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (by
      unfold vwSccBoundBits
      dsimp only [N]
      rw [Nat.add_assoc]
      omega)
  have hres : ∀ p ∈ primes (vwSccBoundBits P) (N + 1),
      (detModPrime N p (vwPadEntryMod P u.1 p) : ℤ) ≡ Bmat.det [ZMOD (p : ℤ)] := by
    intro p hp
    have hp_prime : p.Prime := PrimeWindowSign.prime (vwSccBoundBits P) (N + 1) ⟨p, hp⟩
    have hp_gt : N + 1 < p := (Nat.mem_primesLE_sdiff_primesLE_iff.mp hp).2.1
    have : Fact p.Prime := ⟨hp_prime⟩
    have hNp : N < p := by omega
    have hentry : ∀ i j : Fin N,
        ((vwPadEntryMod P u.1 p i.1 j.1 % p : ℕ) : ZMod p) = (Bmat i j : ZMod p) := by
      intro i j
      have hp0 : p ≠ 0 := hp_prime.ne_zero
      unfold vwPadEntryMod
      simp only [hp0, ↓reduceIte, beq_iff_eq, Bmat, padSubmatrix_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i.1 = j.1
      · have hij' : i = j := Fin.ext hij
        subst hij'
        simp only [↓reduceIte, mul_one]
        by_cases hi : e i ∈ vwSCC Q (e u)
        · have hbi : vwSameSCCBool P u.1 i.1 = true :=
            (vwSameSCCBool_eq_true_iff P hM hD u i).mpr hi
          simp only [hbi, hi, ↓reduceIte, Int.cast_sub, Int.cast_natCast, A_int]
          rw [Nat.mod_mod]
          simpa using zmod_sub_natCast_eq p P.denom (vwScaledEntryNat P i.1 i.1)
        · have hbi : vwSameSCCBool P u.1 i.1 = false :=
            Bool.eq_false_iff.mpr fun h => hi ((vwSameSCCBool_eq_true_iff P hM hD u i).mp h)
          simp [hbi, hi, ZMod.natCast_mod]
      · have hij' : i ≠ j := fun h => hij (congrArg Fin.val h)
        simp only [hij, hij', ↓reduceIte, mul_zero, zero_sub]
        by_cases hboth : e i ∈ vwSCC Q (e u) ∧ e j ∈ vwSCC Q (e u)
        · have hbi : vwSameSCCBool P u.1 i.1 = true :=
            (vwSameSCCBool_eq_true_iff P hM hD u i).mpr hboth.1
          have hbj : vwSameSCCBool P u.1 j.1 = true :=
            (vwSameSCCBool_eq_true_iff P hM hD u j).mpr hboth.2
          simp only [hbi, hbj, hboth.1, hboth.2, Bool.and_self, ↓reduceIte, A_int]
          rw [Nat.mod_mod]
          simpa using zmod_neg_natCast_eq p (vwScaledEntryNat P i.1 j.1)
        · have hbf : (vwSameSCCBool P u.1 i.1 && vwSameSCCBool P u.1 j.1) = false := by
            rw [Bool.and_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
            by_contra h
            push Not at h
            exact hboth ⟨(vwSameSCCBool_eq_true_iff P hM hD u i).mp h.1,
              (vwSameSCCBool_eq_true_iff P hM hD u j).mp h.2⟩
          by_cases hi : e i ∈ vwSCC Q (e u)
          · have hj : e j ∉ vwSCC Q (e u) := fun hj => hboth ⟨hi, hj⟩
            simp [hbf, hi, hj]
          · simp [hbf, hi]
    rw [detModPrime_spec hNp (vwPadEntryMod P u.1 p) Bmat hentry]
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  have hspec := (polySpaceSign_spec (vwSccBoundBits P) (N + 1)
    (fun p => detModPrime N p (vwPadEntryMod P u.1 p)) Bmat.det hdet_bound hres).2.2
  simp only [vwIsSingularBool, beq_iff_eq, decide_eq_true_eq]
  exact hspec

private theorem fold_or_eq_true_iff (n : ℕ) (f : ℕ → Bool) :
    n.fold (fun v _ acc => acc || f v) false = true ↔ ∃ v < n, f v = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨v, hv, hfv⟩ | hfn)
      · exact ⟨v, by omega, hfv⟩
      · exact ⟨n, Nat.lt_succ_self n, hfn⟩
    · rintro ⟨v, hv, hfv⟩
      by_cases hvn : v < n
      · exact Or.inl ⟨v, hvn, hfv⟩
      · have : v = n := by omega
        subst this; exact Or.inr hfv

private theorem fold_and_eq_true_iff (n : ℕ) (f : ℕ → Bool) :
    n.fold (fun v _ acc => acc && f v) true = true ↔ ∀ v < n, f v = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      by_cases hvn : v < n
      · exact h1 v hvn
      · have : v = n := by omega
        subst this; exact h2
    · intro h
      exact ⟨fun v hv => h v (by omega), h n (Nat.lt_succ_self n)⟩

theorem vwAccSCCBool_eq_true_iff (P : VWParam) (hM : P.dtmc.Valid)
    (hD : P.denom = dtmcDenom P.dtmc) (u : Fin (vwProdSize P)) :
    vwAccSCCBool P u.1 = true ↔
      vwAccSet P.nodes P.k
        (vwSCC (vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
          (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k)
          (vwEquiv P.dtmc.numStates P.k u)) := by
  let e := vwEquiv P.dtmc.numStates P.k
  simp only [vwAccSCCBool, List.all_eq_true, List.mem_range, fold_or_eq_true_iff, Bool.and_eq_true,
    vwAccSet_iff]
  constructor
  · intro h ⟨j, hj⟩
    obtain ⟨v, hv, hscc, hacc⟩ := h j hj
    exact ⟨e ⟨v, hv⟩, (vwSameSCCBool_eq_true_iff P hM hD u ⟨v, hv⟩).mp hscc,
      (vwAccAtNat_eq P ⟨j, hj⟩ ⟨v, hv⟩).symm.trans hacc⟩
  · intro h j hj
    obtain ⟨w, hwC, hwacc⟩ := h ⟨j, hj⟩
    let v : Fin (vwProdSize P) := e.symm w
    have hev : e v = w := e.apply_symm_apply w
    refine ⟨v.1, v.2, (vwSameSCCBool_eq_true_iff P hM hD u v).mpr (hev.symm ▸ hwC), ?_⟩
    rw [vwAccAtNat_eq P ⟨j, hj⟩ v, hev]
    exact hwacc

theorem vwVRecBool_eq_true_iff (P : VWParam) (hM : P.dtmc.Valid)
    (hD : P.denom = dtmcDenom P.dtmc) (u : Fin (vwProdSize P)) :
    vwVRecBool P u.1 = true ↔
      vwEquiv P.dtmc.numStates P.k u ∈
        vwVRec (vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
          (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k) P.nodes := by
  simp only [vwVRecBool, Bool.and_eq_true, mem_vwVRec_iff,
    vwIsSingularBool_eq_true_iff P hM hD u, vwAccSCCBool_eq_true_iff P hM hD u]

theorem vwReachesVRecBool_eq_true_iff (P : VWParam) (hM : P.dtmc.Valid)
    (hD : P.denom = dtmcDenom P.dtmc) (u : Fin (vwProdSize P)) :
    vwReachesVRecBool P u.1 = true ↔
      ∃ w ∈ vwVRec (vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
          (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k) P.nodes,
        vwReach (vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
          (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k)
          (vwEquiv P.dtmc.numStates P.k u) w := by
  let e := vwEquiv P.dtmc.numStates P.k
  simp only [vwReachesVRecBool, fold_or_eq_true_iff, Bool.and_eq_true]
  constructor
  · rintro ⟨v, hv, hr, hrec⟩
    exact ⟨e ⟨v, hv⟩, (vwVRecBool_eq_true_iff P hM hD ⟨v, hv⟩).mp hrec,
      (vwReachBool_eq_true_iff P hM hD u ⟨v, hv⟩).mp hr⟩
  · rintro ⟨w, hwrec, hr⟩
    let v : Fin (vwProdSize P) := e.symm w
    have hev : e v = w := e.apply_symm_apply w
    exact ⟨v.1, v.2, (vwReachBool_eq_true_iff P hM hD u v).mpr (hev.symm ▸ hr),
      (vwVRecBool_eq_true_iff P hM hD v).mpr (hev.symm ▸ hwrec)⟩

theorem vwVZeroBool_eq_true_iff (P : VWParam) (hM : P.dtmc.Valid)
    (hD : P.denom = dtmcDenom P.dtmc) (u : Fin (vwProdSize P)) :
    vwVZeroBool P u.1 = true ↔
      vwEquiv P.dtmc.numStates P.k u ∈
        vwVZero (vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
          (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k) P.nodes := by
  simp only [vwVZeroBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq,
    vwVRecBool_eq_true_iff P hM hD u, vwIsSingularBool_eq_true_iff P hM hD u,
    vwReachesVRecBool_eq_true_iff P hM hD u, mem_vwVZero_iff]

theorem vwIsSCCMinBool_eq_true_iff (P : VWParam) (hM : P.dtmc.Valid)
    (hD : P.denom = dtmcDenom P.dtmc) (u : Fin (vwProdSize P)) :
    vwIsSCCMinBool P u.1 = true ↔
      vwIsSCCMin (vwProdMat (P.dtmc.toNatDTMC hM) P.nodes
        (fun i (s : Fin P.dtmc.numStates) => vwTableVal P.table i s.1) P.k) u := by
  simp only [vwIsSCCMinBool, fold_and_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  constructor
  · intro h v hv
    by_contra hlt
    have hvu : v.1 < u.1 := by omega
    exact h v.1 hvu ((vwSameSCCBool_eq_true_iff P hM hD u v).mpr hv)
  · intro h v hvu hscc
    have hv_lt : v < vwProdSize P := lt_trans hvu u.2
    have hle := h ⟨v, hv_lt⟩ ((vwSameSCCBool_eq_true_iff P hM hD u ⟨v, hv_lt⟩).mp hscc)
    dsimp only at hle
    omega

end Papers.arxiv_2306_05806
