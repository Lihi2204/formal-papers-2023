module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiaan Brand, Tim Coopmans, Alfons
   Laarman, "Quantum Graph-State Synthesis with SAT", arXiv:2309.03593,
   https://arxiv.org/abs/2309.03593. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03593.GraphOps
public import Papers.arxiv_2309_03593.BouchetBound
public import Papers.arxiv_2309_03593.BinaryEncoding
public import Papers.arxiv_2309_03593.SatEncoding
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Computability.Complexity.Problems.SAT
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.FinRange

/-!
# Bounded Model Checking and SAT Decision Reduction for Graph-State Synthesis

This module formalizes the bounded model checking (BMC) unrolling (Equation (8),
`main.tex:734-740`) and the completeness-threshold decision reduction of
LC+VD graph-state synthesis to `Cslib.Complexity.SAT` from Sebastiaan Brand, Tim Coopmans, and
Alfons Laarman, *Quantum Graph-State Synthesis with SAT* (`arXiv:2309.03593`). It also provides
compiling counterexample theorems under standard Lean axioms for the formalization notes
documented in `Papers/arxiv_2309_03593/README.md`.

## Main definitions

* `Papers.arxiv_2309_03593.BMCVar`, `bmcCNF`: `d`-step BMC CNF encoding (`d + 1` states).
* `Papers.arxiv_2309_03593.bmcVarEnc`, `bmcSAT`, `bmcLCVDSAT`: relabeled `CNF ℕ` instances
  for `Cslib.Complexity.SAT`.

## Main results

* `Papers.arxiv_2309_03593.bmcCNF_satisfiable_iff`, `bmcSAT_mem_SAT_iff`: exact soundness
  and completeness of `d`-step BMC for graph-state synthesis.
* `Papers.arxiv_2309_03593.bmcLCVDSAT_mem_SAT_iff`: end-to-end decision reduction of LC+VD
  graph-state reachability to `Cslib.Complexity.SAT` at the Bouchet + isolated-vertex threshold.
* `Papers.arxiv_2309_03593.secretSharing_bmcLCVDSAT_mem_SAT`: non-vacuity witness on
  Example 2.1.
* `Papers.arxiv_2309_03593.bmc_eq8_depth_counterexample`,
  `one_indexed_D_range_counterexample`, `appendix_C_plus_one_counterexample`,
  `appendix_C_cnf_z_bits_counterexample`, `clause_bound_counterexample`: compiling counterexamples
  for the formalization notes in `README.md`.
-/

public section

namespace Papers.arxiv_2309_03593

open Cslib.Logic.PL

/-! ### Bounded Model Checking CNF formula (`\label{eq:gs-bmc}`, `main.tex:734-740`) -/

/-- Variable type for `d`-step bounded model checking (`d + 1` graph states `x_0, …, x_d` and
`d` transition selector tuples `(y_t, z_t)`). -/
inductive BMCVar (n m d : ℕ) : Type
  | /-- Edge variable `x_{t, e}` at step `t ∈ {0, …, d}`. -/
    stateEdge (t : Fin (d + 1)) (e : EdgePair n)
  | /-- Operation argument bit `y_{t, i}` at transition `t ∈ {0, …, d - 1}`. -/
    stepArg (t : Fin d) (i : Fin m)
  | /-- Operation kind bit `z_{t, j}` at transition `t ∈ {0, …, d - 1}`. -/
    stepKind (t : Fin d) (j : Fin 2)
  deriving DecidableEq

/-- **Repaired Equation (8) (`\label{eq:gs-bmc}`, `main.tex:736`)**: bounded model checking CNF
formula for at most `d` synthesis steps (`d + 1` states `x_0, …, x_d` and `d` transitions). -/
def bmcCNF {n : ℕ} (D : List (EdgePair n)) (d : ℕ)
    (Gs Gt : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] [DecidableRel Gt.Adj] :
    CNF (BMCVar n (bitWidth n D.length) d) :=
  let m := bitWidth n D.length
  let startCNF := encodeGraphCNF (BMCVar.stateEdge (m := m) (d := d) 0) Gs
  let transCNF := (List.finRange d).flatMap fun t ↦
    rGlobalCNF
      (BMCVar.stateEdge (m := m) (d := d) t.castSucc)
      (BMCVar.stateEdge (m := m) (d := d) t.succ)
      (BMCVar.stepArg (n := n) (m := m) (d := d) t)
      (BMCVar.stepKind (n := n) (m := m) (d := d) t)
      D
  let targetCNF := encodeGraphCNF (BMCVar.stateEdge (m := m) (d := d) (Fin.last d)) Gt
  startCNF ++ transCNF ++ targetCNF

/-- **Exact Soundness and Completeness of the BMC CNF Encoding (`main.tex:740`, repaired to
`d` transitions)**: for `0 < n`, `bmcCNF D d Gs Gt` is satisfiable if and only if `Gt` is
synthesizable from `Gs` in at most `d` allowed operations. -/
theorem bmcCNF_satisfiable_iff {n : ℕ} (hn : 0 < n) (D : List (EdgePair n)) (d : ℕ)
    (Gs Gt : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] [DecidableRel Gt.Adj] :
    (bmcCNF D d Gs Gt).Satisfiable ↔ SynthReachableIn (allowedEdgeSet D) d Gs Gt := by
  have hm : max n D.length ≤ 2 ^ bitWidth n D.length :=
    le_of_lt (max_lt_two_pow_bitWidth n D.length)
  rw [synthReachableIn_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [bmcCNF, CNF.eval_append, Bool.and_eq_true, eval_encodeGraphCNF_iff,
      CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies] at hσ
    rcases hσ with ⟨⟨hstart, htrans⟩, htarget⟩
    let stateG : Fin (d + 1) → SimpleGraph (Fin n) :=
      fun t ↦ decodeGraph (σ ∘ BMCVar.stateEdge t)
    have hstep : ∀ t : Fin d,
        ∃ op : GraphOp (Fin n),
          (IsAllowedOp (allowedEdgeSet D) op ∨ op = .id) ∧
          applyOp (stateG t.castSucc) op = stateG t.succ := by
      intro t
      have ht := (eval_rGlobalCNF_iff hm _ _ _ _ σ).mp (htrans t)
      rcases ht with ⟨_, hyn, heq⟩ | ⟨_, hyn, heq⟩ | ⟨_, hyd, heq⟩ | ⟨_, _, heq⟩
      · exact ⟨.lc ⟨_, hyn⟩, Or.inl (isAllowedOp_lc _ _), by rw [applyOp_lc]; exact heq.symm⟩
      · exact ⟨.vd ⟨_, hyn⟩, Or.inl (isAllowedOp_vd _ _), by rw [applyOp_vd]; exact heq.symm⟩
      · let e := D.get ⟨_, hyd⟩
        exact ⟨.ef e.fst e.snd,
          Or.inl ((isAllowedOp_ef _ _ _).mpr ((mem_allowedEdgeSet D _).mpr
            ⟨e, List.get_mem D _, rfl⟩)), by rw [applyOp_ef]; exact heq.symm⟩
      · exact ⟨.id, Or.inr rfl, by rw [applyOp_id]; exact heq.symm⟩
    have hprefix : ∀ (k : ℕ) (hk : k ≤ d),
        ∃ ops : List (GraphOp (Fin n)), ops.length ≤ k ∧
          (∀ op ∈ ops, IsAllowedOp (allowedEdgeSet D) op) ∧
          applyOps (stateG 0) ops = stateG ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨[], le_rfl, fun _ h ↦ (List.not_mem_nil h).elim, applyOps_nil _⟩
      | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨ops, hlen, hall, heq⟩
        let t : Fin d := ⟨k, hk⟩
        rcases hstep t with ⟨op, hop, hteq⟩
        have hcast : stateG t.castSucc =
            stateG ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
        have hsucc : stateG t.succ = stateG ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
        rcases hop with hallow | rfl
        · refine ⟨ops ++ [op], ?_, ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton]; omega
          · intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hall x h1
            · rw [List.mem_singleton.mp h2]; exact hallow
          · rw [applyOps_append, applyOps_cons, applyOps_nil, heq, ← hcast, hteq, hsucc]
        · refine ⟨ops, by omega, hall, ?_⟩
          rw [heq, ← hcast, ← hsucc, ← hteq, applyOp_id]
    rcases hprefix d le_rfl with ⟨ops, hlen, hall, heq⟩
    have h0 : stateG 0 = Gs := hstart
    have hd : stateG ⟨d, Nat.lt_succ_self d⟩ = Gt := htarget
    exact ⟨ops, hlen, hall, by rw [← h0, heq, hd]⟩
  · rintro ⟨ops, hlen, hall, heq⟩
    classical
    let padOps : List (GraphOp (Fin n)) := ops ++ List.replicate (d - ops.length) GraphOp.id
    have hpad_len : padOps.length = d := by
      simp only [padOps, List.length_append, List.length_replicate]
      omega
    let stateG : Fin (d + 1) → SimpleGraph (Fin n) :=
      fun t ↦ applyOps Gs (padOps.take t.val)
    have hstate0 : stateG 0 = Gs := by simp [stateG]
    have hstated : stateG (Fin.last d) = Gt := by
      change applyOps Gs (padOps.take d) = Gt
      rw [← hpad_len, List.take_length]
      simp only [padOps, applyOps_append]
      rw [heq]
      have hid_rep : ∀ (k : ℕ) (G : SimpleGraph (Fin n)),
          applyOps G (List.replicate k GraphOp.id) = G := by
        intro k
        induction k with
        | zero => intro _; exact applyOps_nil _
        | succ k ih => intro G; simp [List.replicate_succ, applyOps_cons, applyOp_id, ih]
      exact hid_rep _ _
    have hstate_step : ∀ t : Fin d,
        stateG t.succ = applyOp (stateG t.castSucc) (padOps.get (t.cast hpad_len.symm)) := by
      intro t
      simp only [stateG, Fin.val_succ, Fin.val_castSucc]
      have ht : t.val < padOps.length := hpad_len.symm ▸ t.isLt
      rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, applyOps_append,
        applyOps_cons, applyOps_nil]
      rfl
    have hop_spec : ∀ t : Fin d,
        ∃ (z : ℕ) (y : ℕ),
          (z = 0 ∧ ∃ h : y < n, stateG t.succ = localComp (stateG t.castSucc) ⟨y, h⟩) ∨
          (z = 1 ∧ ∃ h : y < n, stateG t.succ = vertexDelete (stateG t.castSucc) ⟨y, h⟩) ∨
          (z = 2 ∧ ∃ h : y < D.length,
            stateG t.succ =
              edgeFlip (stateG t.castSucc) (D.get ⟨y, h⟩).fst (D.get ⟨y, h⟩).snd) ∨
          (z = 3 ∧ y < n ∧ stateG t.succ = stateG t.castSucc) := by
      intro t
      let op := padOps.get (t.cast hpad_len.symm)
      have hmem : op ∈ padOps := List.get_mem padOps _
      have hst := hstate_step t
      have hkind : IsAllowedOp (allowedEdgeSet D) op ∨ op = .id := by
        rcases List.mem_append.mp hmem with h1 | h2
        · exact Or.inl (hall op h1)
        · exact Or.inr (List.eq_of_mem_replicate h2)
      cases hop : op with
      | lc k =>
        refine ⟨0, k.val, Or.inl ⟨rfl, k.isLt, ?_⟩⟩
        rw [hst]; change applyOp _ op = _; rw [hop, applyOp_lc]
      | vd k =>
        refine ⟨1, k.val, Or.inr (Or.inl ⟨rfl, k.isLt, ?_⟩)⟩
        rw [hst]; change applyOp _ op = _; rw [hop, applyOp_vd]
      | ef u v =>
        rw [hop] at hkind
        rcases hkind with hallow | hfalse
        · rw [isAllowedOp_ef, mem_allowedEdgeSet] at hallow
          rcases hallow with ⟨e, heD, hp⟩
          injection hp with hu hv
          obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp heD
          refine ⟨2, i.val, Or.inr (Or.inr (Or.inl ⟨rfl, i.isLt, ?_⟩))⟩
          have heq' : D.get ⟨i.val, i.isLt⟩ = e := hi_eq
          rw [heq', ← hu, ← hv, hst]
          change applyOp _ op = _; rw [hop, applyOp_ef]
        · cases hfalse
      | id =>
        refine ⟨3, 0, Or.inr (Or.inr (Or.inr ⟨rfl, hn, ?_⟩))⟩
        rw [hst]; change applyOp _ op = _; rw [hop, applyOp_id]
    let zVal : Fin d → ℕ := fun t ↦ (hop_spec t).choose
    let yVal : Fin d → ℕ := fun t ↦ (hop_spec t).choose_spec.choose
    have hzy : ∀ t : Fin d,
        (zVal t = 0 ∧ ∃ h : yVal t < n,
          stateG t.succ = localComp (stateG t.castSucc) ⟨yVal t, h⟩) ∨
        (zVal t = 1 ∧ ∃ h : yVal t < n,
          stateG t.succ = vertexDelete (stateG t.castSucc) ⟨yVal t, h⟩) ∨
        (zVal t = 2 ∧ ∃ h : yVal t < D.length,
          stateG t.succ =
            edgeFlip (stateG t.castSucc) (D.get ⟨yVal t, h⟩).fst (D.get ⟨yVal t, h⟩).snd) ∨
        (zVal t = 3 ∧ yVal t < n ∧ stateG t.succ = stateG t.castSucc) :=
      fun t ↦ (hop_spec t).choose_spec.choose_spec
    let m := bitWidth n D.length
    let σ : BMCVar n m d → Bool
      | .stateEdge t e => decide ((stateG t).Adj e.fst e.snd)
      | .stepArg t i => natToBits m (yVal t) i
      | .stepKind t j => natToBits 2 (zVal t) j
    have hdec : ∀ t : Fin (d + 1), decodeGraph (σ ∘ BMCVar.stateEdge t) = stateG t := by
      intro t
      rw [simpleGraph_eq_iff_edgePair]
      intro e
      rw [decodeGraph_adj_edgePair]
      simp [σ]
    refine ⟨σ, ?_⟩
    simp only [bmcCNF, CNF.eval_append, Bool.and_eq_true, eval_encodeGraphCNF_iff,
      CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies]
    refine ⟨⟨by rw [hdec 0, hstate0], fun t ↦ ?_⟩, by rw [hdec (Fin.last d), hstated]⟩
    rw [eval_rGlobalCNF_iff hm, hdec t.castSucc, hdec t.succ]
    have hz_lt : zVal t < 2 ^ 2 := by
      rcases hzy t with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hy_lt : yVal t < 2 ^ m := by
      have hmax : max n D.length < 2 ^ m := max_lt_two_pow_bitWidth n D.length
      rcases hzy t with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
    have hbits_z : bitsToNat (σ ∘ BMCVar.stepKind t) = zVal t := by
      change bitsToNat (natToBits 2 (zVal t)) = zVal t
      exact bitsToNat_natToBits hz_lt
    have hbits_y : bitsToNat (σ ∘ BMCVar.stepArg t) = yVal t := by
      change bitsToNat (natToBits m (yVal t)) = yVal t
      exact bitsToNat_natToBits hy_lt
    simpa only [hbits_z, hbits_y] using hzy t

/-! ### Reduction to `Cslib.Complexity.SAT` (`CNF ℕ`) -/

/-- Explicit injective variable encoding `BMCVar n m d ↪ ℕ`. -/
def bmcVarEnc (n m d : ℕ) : BMCVar n m d ↪ ℕ where
  toFun
    | .stateEdge t e => Nat.pair 0 (Nat.pair t.val (Nat.pair e.fst.val e.snd.val))
    | .stepArg t i => Nat.pair 1 (Nat.pair t.val i.val)
    | .stepKind t j => Nat.pair 2 (Nat.pair t.val j.val)
  inj' x y h := by
    cases x <;> cases y <;> simp only at h
    · have h1 := (Nat.pair_eq_pair.mp h).2
      have h2 := Nat.pair_eq_pair.mp h1
      have h3 := Nat.pair_eq_pair.mp h2.2
      congr 1
      · exact Fin.ext h2.1
      · exact EdgePair.ext (Fin.ext h3.1) (Fin.ext h3.2)
    · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    · have h1 := (Nat.pair_eq_pair.mp h).2
      have h2 := Nat.pair_eq_pair.mp h1
      congr 1 <;> exact Fin.ext (by first | exact h2.1 | exact h2.2)
    · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    · exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
    · have h1 := (Nat.pair_eq_pair.mp h).2
      have h2 := Nat.pair_eq_pair.mp h1
      congr 1 <;> exact Fin.ext (by first | exact h2.1 | exact h2.2)

/-- Relabeled bounded-model-checking CNF formula over `ℕ` for `Cslib.Complexity.SAT`. -/
def bmcSAT {n : ℕ} (D : List (EdgePair n)) (d : ℕ)
    (Gs Gt : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] [DecidableRel Gt.Adj] : CNF ℕ :=
  (bmcCNF D d Gs Gt).relabel (bmcVarEnc n (bitWidth n D.length) d)

/-- **Bounded synthesis reduces to `Cslib.Complexity.SAT`**: for `0 < n`, `bmcSAT D d Gs Gt`
lies in `Cslib.Complexity.SAT` iff `Gt` is synthesizable from `Gs` in at most `d` steps. -/
theorem bmcSAT_mem_SAT_iff {n : ℕ} (hn : 0 < n) (D : List (EdgePair n)) (d : ℕ)
    (Gs Gt : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] [DecidableRel Gt.Adj] :
    bmcSAT D d Gs Gt ∈ Cslib.Complexity.SAT ↔ SynthReachableIn (allowedEdgeSet D) d Gs Gt := by
  rw [Cslib.Complexity.mem_SAT, bmcSAT, CNF.satisfiable_relabel (bmcVarEnc _ _ _).injective,
    bmcCNF_satisfiable_iff hn]

/-- Completeness-threshold SAT instance for LC+VD graph-state synthesis: `D = []` and depth
`d = bouchetBound n + (isolatedFinset Gt).card`. -/
def bmcLCVDSAT {n : ℕ} (Gs Gt : SimpleGraph (Fin n))
    [DecidableRel Gs.Adj] [DecidableRel Gt.Adj] : CNF ℕ :=
  bmcSAT [] (bouchetBound n + (isolatedFinset Gt).card) Gs Gt

/-- **Main End-to-End Theorem (LC+VD Graph-State Synthesis = SAT)**: for any `0 < n` and any
graphs `Gs, Gt : SimpleGraph (Fin n)`, the completeness-threshold CNF formula
`bmcLCVDSAT Gs Gt` belongs to `Cslib.Complexity.SAT` if and only if `Gt` is reachable from `Gs`
under local complementations and vertex deletions. -/
theorem bmcLCVDSAT_mem_SAT_iff {n : ℕ} (hn : 0 < n) (Gs Gt : SimpleGraph (Fin n))
    [DecidableRel Gs.Adj] [DecidableRel Gt.Adj] :
    bmcLCVDSAT Gs Gt ∈ Cslib.Complexity.SAT ↔ LCVDReachable Gs Gt := by
  have hcard : bouchetBound n = bouchetBound (Fintype.card (Fin n)) := by
    rw [Fintype.card_fin]
  rw [bmcLCVDSAT, bmcSAT_mem_SAT_iff hn, allowedEdgeSet_nil, hcard,
    ← lcvdReachable_iff_synthReachableIn_threshold]

/-- Non-vacuity witness on Example 2.1: the 6-node quantum secret
sharing instance is in `Cslib.Complexity.SAT` both at depth `4` and at the completeness
threshold. -/
theorem secretSharing_bmcLCVDSAT_mem_SAT :
    bmcSAT [] 4 secretSharingSource secretSharingTarget ∈ Cslib.Complexity.SAT ∧
    bmcLCVDSAT secretSharingSource secretSharingTarget ∈ Cslib.Complexity.SAT := by
  refine ⟨?_, ?_⟩
  · rw [bmcSAT_mem_SAT_iff (by decide : 0 < 6), allowedEdgeSet_nil]
    exact secretSharing_synthesizable
  · rw [bmcLCVDSAT_mem_SAT_iff (by decide : 0 < 6)]
    exact (synthReachable_empty_iff _ _).mp
      ((synthReachable_iff_exists_in _ _ _).mpr ⟨4, secretSharing_synthesizable⟩)

/-! ### Formalization Note Counterexamples (compiling witnesses for `README.md`) -/

/-- Literal Equation (8) (`main.tex:736`) with `d` state vectors `x_1, …, x_d` and `d - 1`
transitions (for `d ≥ 1`). -/
def bmcCNFStates {n : ℕ} (D : List (EdgePair n)) (d : ℕ)
    (Gs Gt : SimpleGraph (Fin n)) [DecidableRel Gs.Adj] [DecidableRel Gt.Adj] :
    CNF (BMCVar n (bitWidth n D.length) (d - 1)) :=
  bmcCNF D (d - 1) Gs Gt

/-- **Formalization Note counterexample (`main.tex:736,740`)**: with `d = 1` state vector
(`d - 1 = 0` transitions), `S(x_1) ∧ T(x_1)` is unsatisfiable for `G_s = K_2` and `G_t = ⊥`,
even though `G_t` is reachable from `G_s` in `1 ≤ d` step (`VD₀`). -/
theorem bmc_eq8_depth_counterexample :
    SynthReachableIn (∅ : Set (Fin 2 × Fin 2)) 1
      (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) ∧
    ¬(bmcCNFStates [] 1 (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))).Satisfiable := by
  refine ⟨(synthReachableIn_iff _ _ _ _).mpr ⟨[.vd 0], le_rfl, fun op hop ↦ by
      simp only [List.mem_singleton] at hop; subst hop; simp, ?_⟩, ?_⟩
  · simpa only [applyOps_cons, applyOps_nil, applyOp_vd, applyVDs_cons, applyVDs_nil] using
      obs2_literal_counterexample.2.2.1
  · rw [bmcCNFStates, bmcCNF_satisfiable_iff (by decide : 0 < 2), synthReachableIn_iff]
    rintro ⟨ops, hlen, _, heq⟩
    have hnil : ops = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    have htop := congrArg (fun G : SimpleGraph (Fin 2) ↦ G.Adj 0 1) heq
    simp at htop

/-- Literal 1-indexed `R_EF` (`main.tex:708`) paired with the 0-indexed range constraint `C`
(`main.tex:715`). -/
def rGlobalLiteralOneIndexedEF {V : Type*} {n m : ℕ} (xVar x'Var : EdgePair n → V)
    (yVar : Fin m → V) (zVar : Fin 2 → V) (D : List (EdgePair n)) : CNF V :=
  let rEF1 := (List.finRange D.length).flatMap fun i ↦
    cnfOrClause (cnfNeq yVar (i.val + 1) ++ cnfNeq zVar 2) (efCNF xVar x'Var (D.get i))
  rLCCNF xVar x'Var yVar zVar ++
  rVDCNF xVar x'Var yVar zVar ++
  rEF1 ++
  rIdCNF xVar x'Var zVar ++
  rangeConstraintCNF n D.length yVar zVar

/-- **Formalization Note counterexample (`main.tex:677,708,715`)**: combining 1-indexed `R_EF`
(`i ∈ {1, …, |D|}`) with 0-indexed `C = (y < |V| ∨ z = 2) ∧ (y < |D| ∨ z ≠ 2)` leaves
`(z = 2, y = 0)` unconstrained when `|D| ≥ 1`, allowing an illegal transition from `⊥` to the
forbidden edge `(1, 2)` on `n = 3` when `D = [(0, 1)]`. -/
theorem one_indexed_D_range_counterexample :
    let e01 : EdgePair 3 := ⟨0, 1, by decide⟩
    let e12 : EdgePair 3 := ⟨1, 2, by decide⟩
    let σ : StepVar 3 2 → Bool := fun
      | .curEdge _ => false
      | .nextEdge e => decide (e = e12)
      | .opArg _ => false
      | .opKind j => j == 1
    (rGlobalLiteralOneIndexedEF StepVar.curEdge StepVar.nextEdge StepVar.opArg StepVar.opKind
      [e01]).eval σ = true ∧
    decodeGraph (σ ∘ StepVar.curEdge) = (⊥ : SimpleGraph (Fin 3)) ∧
    (decodeGraph (σ ∘ StepVar.nextEdge)).Adj 1 2 ∧
    ¬SynthReachableIn (allowedEdgeSet [e01]) 1
      (decodeGraph (σ ∘ StepVar.curEdge)) (decodeGraph (σ ∘ StepVar.nextEdge)) := by
  intro e01 e12 σ
  have hy0 : bitsToNat (σ ∘ StepVar.opArg) = 0 := by
    rw [bitsToNat_succ, bitsToNat_succ, bitsToNat_zero]; rfl
  have hz2 : bitsToNat (σ ∘ StepVar.opKind) = 2 := by
    rw [bitsToNat_succ, bitsToNat_succ, bitsToNat_zero]; rfl
  have heval : (rGlobalLiteralOneIndexedEF StepVar.curEdge StepVar.nextEdge StepVar.opArg
      StepVar.opKind [e01]).eval σ = true := by
    simp only [rGlobalLiteralOneIndexedEF, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [eval_rLCCNF_iff (by decide : 3 ≤ 2 ^ 2)]
      intro _ _ hz; omega
    · rw [eval_rVDCNF_iff (by decide : 3 ≤ 2 ^ 2)]
      intro _ _ hz; omega
    · rw [CNF.eval_flatMap_eq_true_iff]
      intro i _
      rw [eval_cnfOrClause_iff]
      left
      simp only [Clause.eval_eq_true_iff, List.mem_append]
      have hneq : (cnfNeq (StepVar.opArg (n := 3) (m := 2)) (i.val + 1)).eval σ = true := by
        have hi : i.val < 1 := i.isLt
        rw [eval_cnfNeq_iff _ (by omega : i.val + 1 < 2 ^ 2), hy0]
        omega
      rcases (Clause.eval_eq_true_iff _ _).mp hneq with ⟨l, hl, hσl⟩
      exact ⟨l, Or.inl hl, hσl⟩
    · rw [eval_rIdCNF_iff]
      intro hz; omega
    · rw [eval_rangeConstraintCNF_iff
        (by decide : max 3 ([e01] : List (EdgePair 3)).length ≤ 2 ^ 2)]
      exact ⟨Or.inr hz2, Or.inl (by simp [hy0])⟩
  have hcur : decodeGraph (σ ∘ StepVar.curEdge) = (⊥ : SimpleGraph (Fin 3)) := by
    rw [simpleGraph_eq_iff_edgePair]
    intro e
    simp [decodeGraph_adj_edgePair, σ]
  have hnext : (decodeGraph (σ ∘ StepVar.nextEdge)).Adj 1 2 :=
    (decodeGraph_adj_edgePair _ e12).mpr (by simp [σ])
  refine ⟨heval, hcur, hnext, ?_⟩
  rw [hcur, synthReachableIn_iff]
  rintro ⟨ops, hlen, hall, heq⟩
  cases ops with
  | nil =>
    have := congrArg (fun G : SimpleGraph (Fin 3) ↦ G.Adj 1 2) heq
    simp [hnext] at this
  | cons op rest =>
    have hrest : rest = [] := by
      simp only [List.length_cons] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    have hop := hall op List.mem_cons_self
    simp only [applyOps_cons, applyOps_nil] at heq
    cases op with
    | lc k =>
      have : localComp (⊥ : SimpleGraph (Fin 3)) k = ⊥ :=
        localComp_of_isIsolated ((isIsolated_iff _ _).mpr fun _ h ↦ h)
      rw [applyOp_lc, this] at heq
      have := congrArg (fun G : SimpleGraph (Fin 3) ↦ G.Adj 1 2) heq
      simp [hnext] at this
    | vd k =>
      have : vertexDelete (⊥ : SimpleGraph (Fin 3)) k = ⊥ :=
        vertexDelete_of_isIsolated ((isIsolated_iff _ _).mpr fun _ h ↦ h)
      rw [applyOp_vd, this] at heq
      have := congrArg (fun G : SimpleGraph (Fin 3) ↦ G.Adj 1 2) heq
      simp [hnext] at this
    | ef u v =>
      rw [isAllowedOp_ef, mem_allowedEdgeSet] at hop
      rcases hop with ⟨e, hemem, hp⟩
      simp only [List.mem_singleton] at hemem
      subst hemem
      injection hp with hu hv
      subst hu; subst hv
      have := congrArg (fun G : SimpleGraph (Fin 3) ↦ G.Adj 1 2) heq
      simp only [applyOp_ef, edgeFlip_adj, SimpleGraph.bot_adj, e01] at this
      exact absurd (this.mpr hnext) (by decide)
    | id => exact isAllowedOp_id _ hop

/-- **Formalization Note counterexample (`main.tex:1020`)**: replacing `< |V|` by `≤ |V| + 1` in
Appendix A's `C` allows the out-of-range assignment `(z = 0, y = 2)` on `n = 2, D = []`, which
vacuously satisfies `R_LC ∧ R_VD ∧ R_EF ∧ R_Id` and permits the illegal transition `⊥ → K_2`. -/
theorem appendix_C_plus_one_counterexample :
    let σ : StepVar 2 2 → Bool := fun
      | .curEdge _ => false
      | .nextEdge _ => true
      | .opArg i => i == 1
      | .opKind _ => false
    bitsToNat (σ ∘ StepVar.opArg) ≤ 2 + 1 ∧
    bitsToNat (σ ∘ StepVar.opKind) ≠ 2 ∧
    (rLCCNF StepVar.curEdge StepVar.nextEdge StepVar.opArg StepVar.opKind ++
     rVDCNF StepVar.curEdge StepVar.nextEdge StepVar.opArg StepVar.opKind ++
     rEFCNF StepVar.curEdge StepVar.nextEdge StepVar.opArg StepVar.opKind [] ++
     rIdCNF StepVar.curEdge StepVar.nextEdge StepVar.opKind).eval σ = true ∧
    decodeGraph (σ ∘ StepVar.curEdge) = (⊥ : SimpleGraph (Fin 2)) ∧
    decodeGraph (σ ∘ StepVar.nextEdge) = (⊤ : SimpleGraph (Fin 2)) ∧
    ¬LCVDReachable (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) := by
  intro σ
  have hy2 : bitsToNat (σ ∘ StepVar.opArg) = 2 := by
    rw [bitsToNat_succ, bitsToNat_succ, bitsToNat_zero]; rfl
  have hz0 : bitsToNat (σ ∘ StepVar.opKind) = 0 := by
    rw [bitsToNat_succ, bitsToNat_succ, bitsToNat_zero]; rfl
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · simp only [CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [eval_rLCCNF_iff (by decide : 2 ≤ 2 ^ 2)]
      intro k hk _
      have := k.isLt
      omega
    · rw [eval_rVDCNF_iff (by decide : 2 ≤ 2 ^ 2)]
      intro _ _ hz; omega
    · rw [eval_rEFCNF_iff (by decide : ([] : List (EdgePair 2)).length ≤ 2 ^ 2)]
      intro i; exact Fin.elim0 i
    · rw [eval_rIdCNF_iff]
      intro hz; omega
  · rw [simpleGraph_eq_iff_edgePair]; intro e; simp [decodeGraph_adj_edgePair, σ]
  · rw [simpleGraph_eq_iff_edgePair]; intro e; simp [decodeGraph_adj_edgePair, σ, ne_of_lt e.lt]
  · exact not_lcvdReachable_of_isolated_to_nonisolated (v := 0)
      ((isIsolated_iff _ _).mpr fun _ h ↦ h)
      (fun h ↦ (isIsolated_iff _ _).mp h 1 (by simp))

/-- **Formalization Note counterexample (`main.tex:1023,1027`)**: the literal Appendix A clauses
`(c ∨ z₀) ∧ (c ∨ z₁)` and `c ∨ ¬z₀ ∨ ¬z₁` encode `c ∨ (z = 3)` and `c ∨ (z ≠ 3)` rather than
`c ∨ (z = 2)` and `c ∨ (z ≠ 2)` under either bit ordering of `(z₀, z₁)`. -/
theorem appendix_C_cnf_z_bits_counterexample :
    (∀ (z₀ z₁ : Bool),
      ((z₀ = true ∧ z₁ = true) ↔ (if z₀ then 1 else 0) + 2 * (if z₁ then 1 else 0) = 3) ∧
      ((z₀ = true ∧ z₁ = true) ↔ 2 * (if z₀ then 1 else 0) + (if z₁ then 1 else 0) = 3)) ∧
    ¬(∀ (c z₀ z₁ : Bool),
      ((c || z₀) && (c || z₁)) =
        (c || decide ((if z₀ then 1 else 0) + 2 * (if z₁ then 1 else 0) = 2))) ∧
    ¬(∀ (c z₀ z₁ : Bool),
      ((c || z₀) && (c || z₁)) =
        (c || decide (2 * (if z₀ then 1 else 0) + (if z₁ then 1 else 0) = 2))) := by
  refine ⟨fun z₀ z₁ ↦ by cases z₀ <;> cases z₁ <;> decide, ?_, ?_⟩
  · intro h; have := h false true true; simp at this
  · intro h; have := h false true true; simp at this

/-- **Formalization Note counterexample (`main.tex:716`)**: for `n = 42` and `D = []`
(`m = bitWidth 42 0 = 6`), the exact CNF clause count of `rGlobalCNF` is at least `282408`,
exceeding the paper's claimed upper bound `3.5 n³ + 2 m n² + 0.5 n² + 0.5 |D| n² = 281358`,
and `Fintype.card (StepVar n m) = n * (n - 1) + m + 2 > m + n * (n - 1)`. -/
theorem clause_bound_counterexample :
    bitWidth 42 0 = 6 ∧
    2 * (rGlobalCNF (n := 42) (m := bitWidth 42 0)
      StepVar.curEdge StepVar.nextEdge StepVar.opArg StepVar.opKind []).length >
      7 * 42 ^ 3 + 4 * bitWidth 42 0 * 42 ^ 2 + 42 ^ 2 ∧
    Fintype.card (StepVar 42 (bitWidth 42 0)) > bitWidth 42 0 + 42 * (42 - 1) := by
  have hbw : bitWidth 42 0 = 6 := by
    rw [bitWidth_eq]
    have hmax : max 42 0 = 42 := by decide
    rw [hmax]
    have h1 : 2 ^ 5 < 43 := by decide
    have h2 : 43 ≤ 2 ^ 6 := by decide
    have hle : Nat.clog 2 (42 + 1) ≤ 6 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h2
    have hlt : 5 < Nat.clog 2 (42 + 1) := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr h1
    omega
  refine ⟨hbw, ?_, ?_⟩
  · rw [rGlobalCNF_length_eq (by decide : 1 ≤ 42), hbw]
    simp only [List.length_nil, zero_mul, add_zero]
    omega
  · rw [card_stepVar, hbw]
    omega

end Papers.arxiv_2309_03593
