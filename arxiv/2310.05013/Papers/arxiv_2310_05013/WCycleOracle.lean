module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v1), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05013.WCycleConstruction

/-!
# W-Cycle Recursive Oracle Unitary Semantics and Gate Counts

Formalization of the gate counts, qubit-support invariants, self-involutivity, unitary phase-oracle
correctness on `QubitSpace (n + m)`, Grover iteration ancilla invariance, and level-1
vanilla-stack equivalence for the W-cycle recursive quantum oracle from Section 3.2 of
`arXiv:2310.05013v1` under standard Lean axioms.

## Main declarations

- **Combinatorial gate-count bridges**: `uCircuitBlocks_count`, `wCycleOracleBlocks_count`,
  `uCircuit_countP_emptyCtrlMCX`, `wCycleOracle_countP_emptyCtrlMCX`.
- **Support and self-involutivity**: `uCircuit_qubits_lt`, `evalCircuit_uCircuit_self`,
  `evalCircuit_wCycleOracle_self`.
- **Exact unitary semantics and Grover integration**: `uCircuit_jointKet`,
  `wCycleOracle_jointKet`, `wCycleOracle_correct`, `wCycleOracle_grover_pow`,
  `evalCircuit_wCycleOracle_one_reverse_eq_vanillaStackOracle`, `wCycleOracle_one_jointKet_zero`.

## Source correspondence

From `main.tex` (`main.tex:729-919`) and `myCircuits.tex:54-72`:
- Section 3.2, Algorithms 1–2 (`\label{alg:Ucircuit}`, `\label{alg:oraclecircuit}`):
  `uCircuitBlocks_count`, `wCycleOracleBlocks_count`, `uCircuit_countP_emptyCtrlMCX`,
  `wCycleOracle_countP_emptyCtrlMCX`, `uCircuit_qubits_lt`, `evalCircuit_uCircuit_self`,
  `evalCircuit_wCycleOracle_self`, `uCircuit_jointKet`, `wCycleOracle_jointKet`,
  `wCycleOracle_correct`, `wCycleOracle_grover_pow`.
- Footnote 2 (`main.tex:805-807`): `evalCircuit_wCycleOracle_one_reverse_eq_vanillaStackOracle`,
  `wCycleOracle_one_jointKet_zero`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation

/-! ### Function-Controlled Gate Counts and Empty-Control `MCX` Bridges -/

private theorem uCircuitBlocksBuild_count (n m ℓ k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    (uCircuitBlocksBuild n m ℓ k hkm eqs).1.countP WCycleBlock.isFuncCtrlNot =
      uFuncGateCount ℓ k := by
  induction k using Nat.strong_induction_on generalizing ℓ eqs with
  | ind k ihk =>
    induction ℓ using Nat.strong_induction_on generalizing eqs with
    | ind ℓ ihℓ =>
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0; rw [uCircuitBlocksBuild_zero_left n m k hk hkm eqs]; simp
      · by_cases hk1 : k = 1
        · subst hk1
          obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
          rw [uCircuitBlocksBuild_succ_one]; simp
        · by_cases hgt : ℓ > k
          · rw [uCircuitBlocksBuild_of_gt n m ℓ k (by omega) hkm hgt eqs,
              ihℓ k hgt eqs, uFuncGateCount_of_gt (by omega) hgt]
          · rw [uCircuitBlocksBuild_rec n m ℓ k (by omega) (by omega) (by omega) hkm eqs]
            dsimp only
            have htp := threadBlocks_countP WCycleBlock.isFuncCtrlNot (uFuncGateCount (ℓ - 1))
              (k - 1) (fun j _ hj e ↦ uCircuitBlocksBuild n m (ℓ - 1) j (by omega) e)
              (fun j hj1 hj e ↦ ihk j (by omega) (ℓ - 1) hj1 (by omega) e) eqs
            simp only [List.countP_append, List.countP_cons, List.countP_nil,
              WCycleBlock.isFuncCtrlNot_prefixMCX, Bool.false_eq_true, ↓reduceIte,
              Nat.add_zero, htp.1, htp.2]
            rcases eq_or_lt_of_le (show 1 ≤ ℓ by omega) with rfl | hℓ2
            · have hsum : ∑ j ∈ Finset.Icc 1 (k - 1), uFuncGateCount 0 j = k - 1 := by simp
              rw [uFuncGateCount_one_of_two_le (by omega), hsum]; omega
            · rw [uFuncGateCount_rec hℓ2 (by omega)]; omega

/-- Exact number of `funcCtrlNot` blocks in `uCircuitBlocks n m ℓ k` equals `uFuncGateCount ℓ k`
whenever `1 ≤ k ≤ m`. -/
theorem uCircuitBlocks_count (n m ℓ k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    (uCircuitBlocks n m ℓ k hkm eqs).countP WCycleBlock.isFuncCtrlNot = uFuncGateCount ℓ k := by
  rw [uCircuitBlocks_def]; exact uCircuitBlocksBuild_count n m ℓ k hk hkm eqs

/-- Exact number of `funcCtrlNot` blocks in `wCycleOracleBlocks n m ℓ` equals
`oracleFuncGateCount ℓ m`. -/
theorem wCycleOracleBlocks_count (n m ℓ : ℕ)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    (wCycleOracleBlocks n m ℓ eqs).countP WCycleBlock.isFuncCtrlNot =
      oracleFuncGateCount ℓ m := by
  rw [wCycleOracleBlocks_def]
  cases ℓ with
  | zero => simp
  | succ ℓ =>
    rw [wCycleOracleBlocksBuild_succ]; dsimp only
    have htp := threadBlocks_countP WCycleBlock.isFuncCtrlNot (uFuncGateCount ℓ) m
      (fun j _ hj e ↦ uCircuitBlocksBuild n m ℓ j hj e)
      (fun j hj1 hj e ↦ uCircuitBlocksBuild_count n m ℓ j hj1 hj e) eqs
    simp only [List.countP_append, List.countP_cons, List.countP_nil,
      WCycleBlock.isFuncCtrlNot_allAncillaMCZ, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, htp.1, htp.2, oracleFuncGateCount_succ]
    omega

private def isEmptyCtrlMCX {q : ℕ} : OracleGate q → Bool
  | .mcx c _ _ => decide (c = ∅)
  | .mcz _ => false

private lemma isEmptyCtrlMCX_ancillaNotGate (n m : ℕ) (targ : Fin m) :
    isEmptyCtrlMCX (ancillaNotGate n m targ) = true := by
  rw [ancillaNotGate_def]; rfl

private lemma isEmptyCtrlMCX_monomialMCXGate (n m : ℕ) (mon : Fin n →₀ ℕ) (targ : Fin m)
    (hne : mon ≠ 0) :
    isEmptyCtrlMCX (monomialMCXGate n m mon targ) = false := by
  rw [monomialMCXGate_def]
  simp only [isEmptyCtrlMCX, decide_eq_false_iff_not, Finset.map_eq_empty]
  exact Finsupp.support_nonempty_iff.mpr hne |>.ne_empty

private lemma countP_isEmptyCtrlMCX_funcCtrlNotGates (n m : ℕ)
    (f : MvPolynomial (Fin n) (ZMod 2)) (targ : Fin m) (hf0 : f.coeff 0 = 0) :
    (funcCtrlNotGates n m f targ).countP isEmptyCtrlMCX = 1 := by
  rw [funcCtrlNotGates_def, List.countP_append, List.countP_cons, List.countP_nil,
    isEmptyCtrlMCX_ancillaNotGate]
  have hzero : (((((f.support.map ⟨toLex, toLex.injective⟩).sort (· ≤ ·)).map ofLex).map
      fun mon ↦ monomialMCXGate n m mon targ)).countP isEmptyCtrlMCX = 0 := by
    rw [List.countP_eq_zero]
    intro g hg
    rw [List.mem_map] at hg; rcases hg with ⟨mon, hmon, rfl⟩
    rw [List.mem_map] at hmon; rcases hmon with ⟨x, hx, rfl⟩
    rw [Finset.mem_sort, Finset.mem_map] at hx; rcases hx with ⟨mon', hmon', hmx⟩
    have hmon_supp : ofLex x ∈ f.support := by
      have hx' : x = toLex mon' := hmx.symm
      rw [hx', ofLex_toLex]; exact hmon'
    have hne : ofLex x ≠ 0 := fun h ↦ by
      rw [h] at hmon_supp; exact MvPolynomial.mem_support_iff.mp hmon_supp hf0
    simp [isEmptyCtrlMCX_monomialMCXGate n m (ofLex x) targ hne]
  rw [hzero]; simp

private lemma countP_isEmptyCtrlMCX_flatMap_blocks (n m : ℕ)
    (bs : List (WCycleBlock n m))
    (hbs : ∀ f targ, WCycleBlock.funcCtrlNot f targ ∈ bs → f.coeff 0 = 0) :
    (bs.flatMap WCycleBlock.toGates).countP isEmptyCtrlMCX =
      bs.countP WCycleBlock.isFuncCtrlNot := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_cons,
      ih (fun f targ h ↦ hbs f targ (List.mem_cons_of_mem b h))]
    cases b with
    | funcCtrlNot f targ =>
      rw [WCycleBlock.toGates_funcCtrlNot,
        countP_isEmptyCtrlMCX_funcCtrlNotGates n m f targ (hbs f targ List.mem_cons_self),
        WCycleBlock.isFuncCtrlNot_funcCtrlNot]
      simp; omega
    | prefixMCX k hk2 hkm =>
      rw [WCycleBlock.toGates_prefixMCX, List.countP_cons, List.countP_nil,
        ancillaPrefixMCX_def, WCycleBlock.isFuncCtrlNot_prefixMCX]
      have hne := ancillaPrefixMCX_ctrls_ne_empty n m k hk2 hkm
      simp [isEmptyCtrlMCX, hne]
    | allAncillaMCZ =>
      rw [WCycleBlock.toGates_allAncillaMCZ, List.countP_cons, List.countP_nil,
        allAncillaMCZ_def, WCycleBlock.isFuncCtrlNot_allAncillaMCZ]
      simp [isEmptyCtrlMCX]

private lemma threadBlocks_mem_funcCtrlNot {n m : ℕ}
    (f : MvPolynomial (Fin n) (ZMod 2)) (targ : Fin m) :
    ∀ (N : ℕ)
      (step : (j : ℕ) → 1 ≤ j → j ≤ N →
        List (MvPolynomial (Fin n) (ZMod 2)) →
          List (WCycleBlock n m) × List (MvPolynomial (Fin n) (ZMod 2)))
      (_hs : ∀ j hj1 hjN e,
        (∀ f' t', WCycleBlock.funcCtrlNot f' t' ∈ (step j hj1 hjN e).1 → f' = 0 ∨ f' ∈ e) ∧
        (∀ x ∈ (step j hj1 hjN e).2, x ∈ e))
      (e : List (MvPolynomial (Fin n) (ZMod 2))),
      (WCycleBlock.funcCtrlNot f targ ∈ (threadBlocks N step e).1 ∨
        WCycleBlock.funcCtrlNot f targ ∈ (threadBlocks N step e).2.1) →
      f = 0 ∨ f ∈ e
  | 0, _, _, _, h => by rcases h with h | h <;> simp at h
  | N + 1, step, hs, e, h => by
    rw [threadBlocks_succ] at h; dsimp only at h
    have hs1 := hs (N + 1) (Nat.succ_pos N) le_rfl e
    have ih' := threadBlocks_mem_funcCtrlNot f targ N
      (fun j hj1 hjN e' ↦ step j hj1 (Nat.le_succ_of_le hjN) e')
      (fun j hj1 hjN e' ↦ hs j hj1 (Nat.le_succ_of_le hjN) e')
      (step (N + 1) (Nat.succ_pos N) le_rfl e).2
    rcases h with h | h <;> rw [List.mem_append] at h
    · rcases h with h | h
      · exact hs1.1 f targ h
      · exact (ih' (Or.inl h)).imp id (fun hm ↦ hs1.2 f hm)
    · rcases h with h | h
      · exact (ih' (Or.inr h)).imp id (fun hm ↦ hs1.2 f hm)
      · exact hs1.1 f targ h

private lemma uCircuitBlocksBuild_mem_funcCtrlNot {n m : ℕ}
    (k ℓ : ℕ) (hkm : k ≤ m) (eqs : List (MvPolynomial (Fin n) (ZMod 2)))
    (f : MvPolynomial (Fin n) (ZMod 2)) (targ : Fin m)
    (hmem : WCycleBlock.funcCtrlNot f targ ∈ (uCircuitBlocksBuild n m ℓ k hkm eqs).1) :
    f = 0 ∨ f ∈ eqs := by
  induction k using Nat.strong_induction_on generalizing ℓ eqs f targ with
  | ind k ihk =>
    induction ℓ using Nat.strong_induction_on generalizing eqs f targ with
    | ind ℓ ihℓ =>
      by_cases hk0 : k = 0
      · subst hk0; rw [uCircuitBlocksBuild_zero_right] at hmem
        split_ifs at hmem <;> simp at hmem
      · by_cases hℓ0 : ℓ = 0
        · subst hℓ0; rw [uCircuitBlocksBuild_zero_left n m k (by omega) hkm eqs] at hmem
          simp only [List.mem_singleton, WCycleBlock.funcCtrlNot.injEq] at hmem
          rcases hmem with ⟨rfl, _⟩; cases eqs <;> simp
        · by_cases hk1 : k = 1
          · subst hk1
            obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
            rw [uCircuitBlocksBuild_succ_one] at hmem
            simp only [List.mem_singleton, WCycleBlock.funcCtrlNot.injEq] at hmem
            rcases hmem with ⟨rfl, _⟩; cases eqs <;> simp
          · by_cases hgt : ℓ > k
            · rw [uCircuitBlocksBuild_of_gt n m ℓ k (by omega) hkm hgt eqs] at hmem
              exact ihℓ k hgt eqs f targ hmem
            · rw [uCircuitBlocksBuild_rec n m ℓ k (by omega) (by omega) (by omega) hkm eqs] at hmem
              dsimp only at hmem
              have hstep : ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjN : j ≤ k - 1)
                  (e : List (MvPolynomial (Fin n) (ZMod 2))),
                  (∀ f' t', WCycleBlock.funcCtrlNot f' t' ∈
                      (uCircuitBlocksBuild n m (ℓ - 1) j (by omega) e).1 →
                      f' = 0 ∨ f' ∈ e) ∧
                    (∀ x ∈ (uCircuitBlocksBuild n m (ℓ - 1) j (by omega) e).2, x ∈ e) :=
                fun j _ hjN e ↦
                  ⟨fun f' t' hm ↦ ihk j (by omega) (ℓ - 1) (by omega) e f' t' hm,
                   fun x hx ↦ by rw [uCircuitBlocksBuild_snd] at hx; exact List.mem_of_mem_drop hx⟩
              rcases List.mem_append.mp hmem with h1 | h2
              · rcases List.mem_append.mp h1 with h1 | h1
                · exact threadBlocks_mem_funcCtrlNot f targ (k - 1) _ hstep eqs (Or.inl h1)
                · simp at h1
              · exact threadBlocks_mem_funcCtrlNot f targ (k - 1) _ hstep eqs (Or.inr h2)

/-- Gate-level count of empty-control `MCX` gates (`ancillaNotGate`) in `uCircuit n m ℓ k` equals
`uFuncGateCount ℓ k` whenever `1 ≤ k ≤ m` and every equation has zero constant term. -/
theorem uCircuit_countP_emptyCtrlMCX (n m ℓ k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) (heqs : ∀ f ∈ eqs, f.coeff 0 = 0) :
    (uCircuit n m ℓ k hkm eqs).countP
        (fun g ↦ match g with | .mcx c _ _ => decide (c = ∅) | .mcz _ => false) =
      uFuncGateCount ℓ k := by
  have hpred : (fun g : OracleGate (n + m) ↦
      match g with | .mcx c _ _ => decide (c = ∅) | .mcz _ => false) = isEmptyCtrlMCX := by
    ext g; cases g <;> rfl
  rw [hpred, uCircuit_eq_flatMap_uCircuitBlocks, countP_isEmptyCtrlMCX_flatMap_blocks,
    uCircuitBlocks_count n m ℓ k hk hkm eqs]
  intro f targ hmem
  rcases uCircuitBlocksBuild_mem_funcCtrlNot k ℓ hkm eqs f targ (by rwa [← uCircuitBlocks_def])
    with rfl | hf
  · simp
  · exact heqs f hf

/-- Gate-level count of empty-control `MCX` gates (`ancillaNotGate`) in `wCycleOracle n m ℓ`
equals `oracleFuncGateCount ℓ m` whenever every equation has zero constant term. -/
theorem wCycleOracle_countP_emptyCtrlMCX (n m ℓ : ℕ)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) (heqs : ∀ f ∈ eqs, f.coeff 0 = 0) :
    (wCycleOracle n m ℓ eqs).countP
        (fun g ↦ match g with | .mcx c _ _ => decide (c = ∅) | .mcz _ => false) =
      oracleFuncGateCount ℓ m := by
  have hpred : (fun g : OracleGate (n + m) ↦
      match g with | .mcx c _ _ => decide (c = ∅) | .mcz _ => false) = isEmptyCtrlMCX := by
    ext g; cases g <;> rfl
  rw [hpred, wCycleOracle_eq_flatMap_wCycleOracleBlocks, countP_isEmptyCtrlMCX_flatMap_blocks,
    wCycleOracleBlocks_count]
  intro f targ hmem
  rw [wCycleOracleBlocks_def] at hmem
  cases ℓ with
  | zero => simp at hmem
  | succ ℓ =>
    rw [wCycleOracleBlocksBuild_succ] at hmem; dsimp only at hmem
    have hstep : ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjN : j ≤ m)
        (e : List (MvPolynomial (Fin n) (ZMod 2))),
        (∀ f' t', WCycleBlock.funcCtrlNot f' t' ∈ (uCircuitBlocksBuild n m ℓ j hjN e).1 →
          f' = 0 ∨ f' ∈ e) ∧
        (∀ x ∈ (uCircuitBlocksBuild n m ℓ j hjN e).2, x ∈ e) :=
      fun j _ hjN e ↦
        ⟨fun _ _ hm ↦ uCircuitBlocksBuild_mem_funcCtrlNot j ℓ hjN e _ _ hm,
         fun x hx ↦ by rw [uCircuitBlocksBuild_snd] at hx; exact List.mem_of_mem_drop hx⟩
    have hf_mem : f = 0 ∨ f ∈ eqs := by
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact threadBlocks_mem_funcCtrlNot f targ m _ hstep eqs (Or.inl h1)
        · simp at h1
      · exact threadBlocks_mem_funcCtrlNot f targ m _ hstep eqs (Or.inr h2)
    rcases hf_mem with rfl | hf
    · simp
    · exact heqs f hf

private lemma qubits_funcCtrlNotGates_lt (n m : ℕ) (f : MvPolynomial (Fin n) (ZMod 2))
    (targ : Fin m) :
    ∀ g ∈ funcCtrlNotGates n m f targ, ∀ q ∈ g.qubits, (q : ℕ) < n + (targ : ℕ) + 1 := by
  intro g hg q hq
  rw [funcCtrlNotGates_def, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with ⟨mon, _, rfl⟩ | rfl
  · rw [monomialMCXGate_def, OracleGate.qubits_mcx, Finset.mem_insert, Finset.mem_map] at hq
    rcases hq with rfl | ⟨i, _, rfl⟩
    · simp only [Fin.val_natAdd]; omega
    · simp only [Function.Embedding.coeFn_mk, Fin.val_castAdd]; omega
  · rw [ancillaNotGate_def, OracleGate.qubits_mcx, Finset.mem_insert] at hq
    rcases hq with rfl | hmem
    · simp only [Fin.val_natAdd]; omega
    · simp at hmem

/-- Every gate in `uCircuit n m ℓ k` acts solely on the `n` variable qubits and the first `k`
ancilla qubits (`0, …, k - 1`). -/
theorem uCircuit_qubits_lt (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    ∀ g ∈ uCircuit n m ℓ k hkm eqs, ∀ q ∈ g.qubits, (q : ℕ) < n + k := by
  rw [uCircuit_def]
  induction k using Nat.strong_induction_on generalizing ℓ eqs with
  | ind k ihk =>
    induction ℓ using Nat.strong_induction_on generalizing eqs with
    | ind ℓ ihℓ =>
      by_cases hk0 : k = 0
      · subst hk0; rw [uCircuitBuild_zero_right]; split_ifs <;> simp
      · by_cases hℓ0 : ℓ = 0
        · subst hℓ0; rw [uCircuitBuild_zero_left n m k (by omega) hkm eqs]
          intro g hg q hq
          have hlt := qubits_funcCtrlNotGates_lt n m (popBoolEq eqs).1 ⟨k - 1, by omega⟩ g hg q hq
          dsimp at hlt; omega
        · by_cases hk1 : k = 1
          · subst hk1
            obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
            rw [uCircuitBuild_succ_one]
            intro g hg q hq
            have hlt := qubits_funcCtrlNotGates_lt n m (popBoolEq eqs).1 ⟨0, by omega⟩ g hg q hq
            dsimp at hlt; omega
          · by_cases hgt : ℓ > k
            · rw [uCircuitBuild_of_gt n m ℓ k (by omega) hkm hgt eqs]
              exact ihℓ k hgt eqs
            · rw [uCircuitBuild_rec n m ℓ k (by omega) (by omega) (by omega) hkm eqs]
              dsimp only
              have htb := threadBlocks_qubits_lt (n := n) (m := m) (k - 1)
                (fun j _ hj e ↦ uCircuitBuild n m (ℓ - 1) j (by omega) e)
                (fun j _ hj e g hg q hq ↦ ihk j (by omega) (ℓ - 1) (by omega) e g hg q hq) eqs
              intro g hg q hq
              rcases List.mem_append.mp hg with h1 | h2
              · rcases List.mem_append.mp h1 with h1 | h1
                · exact Nat.lt_trans (htb.1 g h1 q hq) (by omega)
                · rw [List.mem_singleton] at h1; subst h1
                  exact ancillaPrefixMCX_qubits_lt n m k (by omega) hkm q hq
              · exact Nat.lt_trans (htb.2 g h2 q hq) (by omega)

/-- Every recursive subcircuit `uCircuit n m ℓ k` is universally self-inverse on
`QubitSpace (n + m)`. -/
@[simp] theorem evalCircuit_uCircuit_self (n m ℓ k : ℕ) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) (v : QubitSpace (n + m)) :
    evalCircuit (uCircuit n m ℓ k hkm eqs) (evalCircuit (uCircuit n m ℓ k hkm eqs) v) = v := by
  rw [uCircuit_def]
  induction k using Nat.strong_induction_on generalizing ℓ eqs v with
  | ind k ihk =>
    induction ℓ using Nat.strong_induction_on generalizing eqs v with
    | ind ℓ ihℓ =>
      by_cases hk0 : k = 0
      · subst hk0; rw [uCircuitBuild_zero_right]; split_ifs <;> simp
      · by_cases hℓ0 : ℓ = 0
        · subst hℓ0; rw [uCircuitBuild_zero_left n m k (by omega) hkm eqs]
          exact evalCircuit_funcCtrlNotGates_self n m (popBoolEq eqs).1 ⟨k - 1, by omega⟩ v
        · by_cases hk1 : k = 1
          · subst hk1
            obtain ⟨a, rfl⟩ : ∃ a, ℓ = a + 1 := ⟨ℓ - 1, by omega⟩
            rw [uCircuitBuild_succ_one]
            exact evalCircuit_funcCtrlNotGates_self n m (popBoolEq eqs).1 ⟨0, by omega⟩ v
          · by_cases hgt : ℓ > k
            · rw [uCircuitBuild_of_gt n m ℓ k (by omega) hkm hgt eqs]
              exact ihℓ k hgt eqs v
            · rw [uCircuitBuild_rec n m ℓ k (by omega) (by omega) (by omega) hkm eqs]
              dsimp only
              have hcancel := threadBlocks_eval_cancel (k - 1)
                (fun j _ hj e ↦ uCircuitBuild n m (ℓ - 1) j (by omega) e)
                (fun j _ hj e w ↦ ihk j (by omega) (ℓ - 1) (by omega) e w) eqs
              simp only [evalCircuit_append_apply, evalCircuit_singleton]
              rw [(hcancel _).2, OracleGate.eval_self, (hcancel _).1]

/-- Every W-cycle recursive oracle circuit `wCycleOracle n m ℓ` is universally self-inverse on
`QubitSpace (n + m)`. -/
@[simp] theorem evalCircuit_wCycleOracle_self (n m ℓ : ℕ)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) (v : QubitSpace (n + m)) :
    evalCircuit (wCycleOracle n m ℓ eqs) (evalCircuit (wCycleOracle n m ℓ eqs) v) = v := by
  rw [wCycleOracle_def]
  cases ℓ with
  | zero => rw [wCycleOracleBuild_zero]; simp
  | succ ℓ =>
    rw [wCycleOracleBuild_succ]
    dsimp only
    have hcancel := threadBlocks_eval_cancel m
      (fun j _ hj e ↦ uCircuitBuild n m ℓ j hj e)
      (fun j _ hj e w ↦ by
        simpa only [← uCircuit_def] using evalCircuit_uCircuit_self n m ℓ j hj e w) eqs
    simp only [evalCircuit_append_apply, evalCircuit_singleton]
    rw [(hcancel _).2, OracleGate.eval_self, (hcancel _).1]

/-! ### Exact Unitary Semantics on `QubitSpace (n + m)` and Grover Integration -/

private lemma threadBlocks_eval_jointKet {n m : ℕ} (cap : ℕ → ℕ)
    (N₀ : ℕ) (_hN₀m : N₀ ≤ m)
    (step : (j : ℕ) → 1 ≤ j → j ≤ N₀ →
      List (MvPolynomial (Fin n) (ZMod 2)) →
        List (OracleGate (n + m)) × List (MvPolynomial (Fin n) (ZMod 2)))
    (hsnd : ∀ j hj1 hjN e, (step j hj1 hjN e).2 = e.drop (cap j))
    (hact : ∀ j hj1 hjN e x a, (∀ i : Fin m, (i : ℕ) < j - 1 → a i = false) →
      evalCircuit (step j hj1 hjN e).1 (jointKet x a) =
        jointKet x (if ∀ f ∈ e.take (cap j), evalBoolPoly f x = 0
          then bitFlip ⟨j - 1, by omega⟩ a else a))
    (x : Fin n → Bool) :
    ∀ (N : ℕ) (hNN₀ : N ≤ N₀) (e : List (MvPolynomial (Fin n) (ZMod 2))) (a : Fin m → Bool),
      (∀ i : Fin m, (i : ℕ) < N → a i = false) →
      evalCircuit (threadBlocks N (fun j hj1 hjN e' ↦ step j hj1 (hjN.trans hNN₀) e') e).1
          (jointKet x a) =
        jointKet x (fun i ↦
          if (i : ℕ) < N then
            @decide (∀ f ∈ (e.drop (∑ j ∈ Finset.Icc ((i : ℕ) + 2) N, cap j)).take
              (cap ((i : ℕ) + 1)), evalBoolPoly f x = 0) (Classical.propDecidable _)
          else a i) := by
  classical
  intro N
  induction N with
  | zero =>
    intro _ e a _
    simp only [threadBlocks_zero, evalCircuit_nil, LinearIsometryEquiv.coe_refl, id_eq]
    congr 1
  | succ N ih =>
    intro hNN₀ e a ha
    rw [threadBlocks_succ]; dsimp only
    rw [evalCircuit_append_apply,
      hact (N + 1) (Nat.succ_pos N) hNN₀ e x a fun i hi ↦ ha i (by omega)]
    let e₁ := (step (N + 1) (Nat.succ_pos N) hNN₀ e).2
    have he₁ : e₁ = e.drop (cap (N + 1)) := hsnd (N + 1) (Nat.succ_pos N) hNN₀ e
    let a₁ : Fin m → Bool :=
      if ∀ f ∈ e.take (cap (N + 1)), evalBoolPoly f x = 0
      then bitFlip ⟨N, by omega⟩ a else a
    have ha₁ : ∀ i : Fin m, (i : ℕ) < N → a₁ i = false := fun i hi ↦ by
      dsimp only [a₁]; split_ifs
      · rw [bitFlip_ne a (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)]
        exact ha i (by omega)
      · exact ha i (by omega)
    have hih := ih (Nat.le_of_succ_le hNN₀) e₁ a₁ ha₁
    have hstep_eq :
        (if ∀ f ∈ e.take (cap (N + 1)), evalBoolPoly f x = 0
          then bitFlip ⟨N + 1 - 1, by omega⟩ a else a) = a₁ := by
      dsimp only [a₁]; split_ifs <;> rfl
    have heq_rec :
        threadBlocks N (fun j hj1 hjN e' ↦ step j hj1 ((Nat.le_succ_of_le hjN).trans hNN₀) e')
            e₁ =
          threadBlocks N (fun j hj1 hjN e' ↦
            step j hj1 (hjN.trans (Nat.le_of_succ_le hNN₀)) e') e₁ := rfl
    rw [hstep_eq]
    change evalCircuit (threadBlocks N (fun j hj1 hjN e' ↦
        step j hj1 ((Nat.le_succ_of_le hjN).trans hNN₀) e') e₁).1 (jointKet x a₁) = _
    rw [heq_rec, hih]; congr 1; ext i
    by_cases hiN : (i : ℕ) < N
    · simp only [hiN, show (i : ℕ) < N + 1 by omega, ↓reduceIte]
      have hdrop : e₁.drop (∑ j ∈ Finset.Icc ((i : ℕ) + 2) N, cap j) =
          e.drop (∑ j ∈ Finset.Icc ((i : ℕ) + 2) (N + 1), cap j) := by
        rw [he₁, List.drop_drop, Finset.sum_Icc_succ_top (by omega : (i : ℕ) + 2 ≤ N + 1),
          Nat.add_comm]
      rw [hdrop]
    · by_cases hiEq : (i : ℕ) = N
      · have hiN1 : (i : ℕ) < N + 1 := by omega
        simp only [hiN, hiN1, ↓reduceIte]
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, List.drop_zero, hiEq]
        have hiFin : i = ⟨N, by omega⟩ := Fin.ext hiEq
        have haN_false : a ⟨N, by omega⟩ = false := by rw [← hiFin]; exact ha i hiN1
        dsimp only [a₁]
        by_cases hc : ∀ f ∈ e.take (cap (N + 1)), evalBoolPoly f x = 0
        · simp [eq_true hc, hiFin, bitFlip_same, haN_false]
        · simp [hc, hiFin, haN_false]
      · simp only [hiN, show ¬ (i : ℕ) < N + 1 by omega, ↓reduceIte]
        have hne : i ≠ ⟨N, by omega⟩ := fun h ↦ hiEq (congrArg Fin.val h)
        dsimp only [a₁]; split_ifs <;> simp [bitFlip_ne a hne]

private lemma forall_drop_take_Icc_iff {α : Type*} (P : α → Prop) (cap : ℕ → ℕ) :
    ∀ (N : ℕ) (l : List α),
      (∀ (i : ℕ) (_hi : i < N),
        ∀ x ∈ (l.drop (∑ j ∈ Finset.Icc (i + 2) N, cap j)).take (cap (i + 1)), P x) ↔
        ∀ x ∈ l.take (∑ j ∈ Finset.Icc 1 N, cap j), P x
  | 0, _ => by simp
  | N + 1, l => by
    have ih := forall_drop_take_Icc_iff P cap N (l.drop (cap (N + 1)))
    have hsplit : l.take (∑ j ∈ Finset.Icc 1 (N + 1), cap j) =
        l.take (cap (N + 1)) ++ (l.drop (cap (N + 1))).take (∑ j ∈ Finset.Icc 1 N, cap j) := by
      rw [Finset.sum_Icc_succ_top (by omega), Nat.add_comm, List.take_add]
    rw [hsplit]
    constructor
    · intro h x hx
      rcases List.mem_append.mp hx with hx | hx
      · have hN := h N (Nat.lt_succ_self N)
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, List.drop_zero] at hN
        exact hN x hx
      · refine ih.mp (fun i hi x' hx' ↦ ?_) x hx
        have hdrop : (l.drop (cap (N + 1))).drop (∑ j ∈ Finset.Icc (i + 2) N, cap j) =
            l.drop (∑ j ∈ Finset.Icc (i + 2) (N + 1), cap j) := by
          rw [List.drop_drop, Finset.sum_Icc_succ_top (by omega : i + 2 ≤ N + 1), Nat.add_comm]
        rw [hdrop] at hx'; exact h i (Nat.lt_succ_of_lt hi) x' hx'
    · intro h i hi x hx
      by_cases hiN : i = N
      · subst hiN
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, List.drop_zero] at hx
        exact h x (List.mem_append_left _ hx)
      · have hdrop : l.drop (∑ j ∈ Finset.Icc (i + 2) (N + 1), cap j) =
            (l.drop (cap (N + 1))).drop (∑ j ∈ Finset.Icc (i + 2) N, cap j) := by
          rw [List.drop_drop, Finset.sum_Icc_succ_top (by omega : i + 2 ≤ N + 1), Nat.add_comm]
        rw [hdrop] at hx
        exact ih.mpr (fun x' hx' ↦ h x' (List.mem_append_right _ hx')) i (by omega) x hx

/-- Exact basis-state semantics of `uCircuit n m ℓ k` for `1 ≤ k ≤ m`: assuming the prefix
ancillae `0, …, k - 2` are `false`, `uCircuit` flips ancilla `k - 1` iff `x` satisfies all
`uCapacity ℓ k` equations consumed from `eqs`, leaving all other wires unchanged. -/
theorem uCircuit_jointKet (n m ℓ k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) (x : Fin n → Bool) (a : Fin m → Bool)
    (ha : ∀ i : Fin m, (i : ℕ) < k - 1 → a i = false) :
    evalCircuit (uCircuit n m ℓ k hkm eqs) (jointKet x a) =
      jointKet x (if ∀ f ∈ eqs.take (uCapacity ℓ k), evalBoolPoly f x = 0
        then bitFlip ⟨k - 1, by omega⟩ a else a) := by
  classical
  rw [uCircuit_def]
  induction k using Nat.strong_induction_on generalizing ℓ eqs x a with
  | ind k ihk =>
    induction ℓ using Nat.strong_induction_on generalizing eqs x a with
    | ind ℓ ihℓ =>
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        rw [uCircuitBuild_zero_left n m k hk hkm eqs, funcCtrlNotGates_jointKet,
          uCapacity_zero_left]
        simp [evalBoolPoly_popBoolEq_fst_eq_zero_iff]
      · by_cases hk1 : k = 1
        · subst hk1
          obtain ⟨p, rfl⟩ : ∃ p, ℓ = p + 1 := ⟨ℓ - 1, by omega⟩
          rw [uCircuitBuild_succ_one, funcCtrlNotGates_jointKet, uCapacity_succ_one]
          simp [evalBoolPoly_popBoolEq_fst_eq_zero_iff]
        · by_cases hgt : ℓ > k
          · rw [uCircuitBuild_of_gt n m ℓ k (by omega) hkm hgt eqs,
              ihℓ k hgt eqs x a ha, uCapacity_of_gt hk hgt]
          · rw [uCircuitBuild_rec n m ℓ k (by omega) (by omega) (by omega) hkm eqs]
            dsimp only
            set res := threadBlocks (k - 1)
              (fun j _ hj e ↦ uCircuitBuild n m (ℓ - 1) j (by omega) e) eqs
            have hfwd (a' : Fin m → Bool) (ha' : ∀ i : Fin m, (i : ℕ) < k - 1 → a' i = false) :=
              threadBlocks_eval_jointKet (uCapacity (ℓ - 1)) (k - 1) (by omega)
                (fun j _ hj e ↦ uCircuitBuild n m (ℓ - 1) j (by omega) e)
                (fun j _ hj e ↦ uCircuitBuild_snd n m (ℓ - 1) j (by omega) e)
                (fun j hj1 hj e x' a'' ha'' ↦
                  ihk j (by omega) (ℓ - 1) hj1 (by omega) e x' a'' ha'')
                x (k - 1) le_rfl eqs a' ha'
            have hcap_eq : uCapacity ℓ k = ∑ j ∈ Finset.Icc 1 (k - 1), uCapacity (ℓ - 1) j := by
              rcases eq_or_lt_of_le (show 1 ≤ ℓ by omega) with rfl | hℓ2
              · rw [uCapacity_one_of_two_le (by omega)]; simp
              · exact uCapacity_rec hℓ2 (by omega)
            have hmcx_cond :
                (∀ i : Fin m, (i : ℕ) < k - 1 →
                  (if (i : ℕ) < k - 1 then
                    @decide (∀ f ∈ (eqs.drop (∑ j ∈ Finset.Icc ((i : ℕ) + 2) (k - 1),
                      uCapacity (ℓ - 1) j)).take (uCapacity (ℓ - 1) ((i : ℕ) + 1)),
                      evalBoolPoly f x = 0) (Classical.propDecidable _)
                  else a i) = true) ↔
                  ∀ f ∈ eqs.take (uCapacity ℓ k), evalBoolPoly f x = 0 := by
              rw [hcap_eq, ← forall_drop_take_Icc_iff (fun f ↦ evalBoolPoly f x = 0)
                (uCapacity (ℓ - 1)) (k - 1) eqs]
              exact ⟨fun h i hi ↦ by simpa [hi] using h ⟨i, by omega⟩ hi,
                fun h i hi ↦ by simp only [hi, ↓reduceIte, decide_eq_true_eq]; exact h i.1 hi⟩
            have hcancel := threadBlocks_eval_cancel (k - 1)
              (fun j _ hj e ↦ uCircuitBuild n m (ℓ - 1) j (by omega) e)
              (fun j _ hj e w ↦ by
                simpa only [← uCircuit_def] using
                  evalCircuit_uCircuit_self n m (ℓ - 1) j (by omega) e w) eqs
            rw [evalCircuit_append_apply, evalCircuit_append_apply, evalCircuit_singleton]
            change evalCircuit res.2.1 ((ancillaPrefixMCX n m k (by omega) hkm).eval
              (evalCircuit res.1 (jointKet x a))) = _
            have hfwd_a : evalCircuit res.1 (jointKet x a) =
                jointKet x (fun i ↦
                  if (i : ℕ) < k - 1 then
                    @decide (∀ f ∈ (eqs.drop (∑ j ∈ Finset.Icc ((i : ℕ) + 2) (k - 1),
                      uCapacity (ℓ - 1) j)).take (uCapacity (ℓ - 1) ((i : ℕ) + 1)),
                      evalBoolPoly f x = 0) (Classical.propDecidable _)
                  else a i) := hfwd a ha
            rw [hfwd_a, ancillaPrefixMCX_eval_jointKet]
            simp only [hmcx_cond]
            by_cases hsat : ∀ f ∈ eqs.take (uCapacity ℓ k), evalBoolPoly f x = 0
            · simp only [eq_true hsat, ↓reduceIte]
              have hfwd_bf : evalCircuit res.1 (jointKet x (bitFlip ⟨k - 1, by omega⟩ a)) =
                  jointKet x (fun i ↦
                    if (i : ℕ) < k - 1 then
                      @decide (∀ f ∈ (eqs.drop (∑ j ∈ Finset.Icc ((i : ℕ) + 2) (k - 1),
                        uCapacity (ℓ - 1) j)).take (uCapacity (ℓ - 1) ((i : ℕ) + 1)),
                        evalBoolPoly f x = 0) (Classical.propDecidable _)
                    else bitFlip ⟨k - 1, by omega⟩ a i) :=
                hfwd (bitFlip ⟨k - 1, by omega⟩ a) fun i hi ↦ by
                  rw [bitFlip_ne a (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)]
                  exact ha i hi
              have heq_vec :
                  jointKet x (bitFlip ⟨k - 1, by omega⟩ (fun i ↦
                    if (i : ℕ) < k - 1 then
                      @decide (∀ f ∈ (eqs.drop (∑ j ∈ Finset.Icc ((i : ℕ) + 2) (k - 1),
                        uCapacity (ℓ - 1) j)).take (uCapacity (ℓ - 1) ((i : ℕ) + 1)),
                        evalBoolPoly f x = 0) (Classical.propDecidable _)
                    else a i)) =
                    evalCircuit res.1 (jointKet x (bitFlip ⟨k - 1, by omega⟩ a)) := by
                rw [hfwd_bf]; congr 1; ext i
                by_cases hi : (i : ℕ) < k - 1
                · have hne : i ≠ ⟨k - 1, by omega⟩ := fun h ↦ by
                    have hv := congrArg Fin.val h; dsimp at hv; omega
                  simp [hi, bitFlip_ne _ hne]
                · simp only [hi, ↓reduceIte]
                  by_cases heq : i = ⟨k - 1, by omega⟩
                  · rw [heq, bitFlip_same]; simp
                  · simp [bitFlip_ne _ heq, hi]
              rw [heq_vec, (hcancel _).1]
            · simp only [hsat, ↓reduceIte]
              rw [← hfwd_a, (hcancel _).1]

/-- Basis-state action of `wCycleOracle n m ℓ eqs` on `|x⟩|0^m⟩` for `1 ≤ ℓ` and `1 ≤ m`:
flips phase by `-1` iff `x` satisfies all `oracleCapacity ℓ m` equations consumed from `eqs`,
restoring all ancilla qubits to `|0^m⟩`. -/
theorem wCycleOracle_jointKet (n m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (_hm : 1 ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) (x : Fin n → Bool) :
    evalCircuit (wCycleOracle n m ℓ eqs) (jointKet x (fun _ ↦ false)) =
      (if ∀ f ∈ eqs.take (oracleCapacity ℓ m), evalBoolPoly f x = 0
        then (-1 : ℂ) else 1) • jointKet x (fun _ ↦ false) := by
  classical
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  rw [wCycleOracle_def, wCycleOracleBuild_succ]
  dsimp only
  set res := threadBlocks m (fun j _ hj e ↦ uCircuitBuild n m ℓ' j hj e) eqs
  have hfwd := threadBlocks_eval_jointKet (uCapacity ℓ') m le_rfl
    (fun j _ hj e ↦ uCircuitBuild n m ℓ' j hj e)
    (fun j _ hj e ↦ uCircuitBuild_snd n m ℓ' j hj e)
    (fun j hj1 hj e x' a' ha' ↦ by
      simpa only [← uCircuit_def] using uCircuit_jointKet n m ℓ' j hj1 hj e x' a' ha')
    x m le_rfl eqs (fun _ ↦ false) (fun _ _ ↦ rfl)
  have hfwd' : evalCircuit res.1 (jointKet x (fun _ ↦ false)) =
      jointKet x (fun i ↦
        if (i : ℕ) < m then
          @decide (∀ f ∈ (eqs.drop (∑ j ∈ Finset.Icc ((i : ℕ) + 2) m, uCapacity ℓ' j)).take
            (uCapacity ℓ' ((i : ℕ) + 1)), evalBoolPoly f x = 0) (Classical.propDecidable _)
        else false) := hfwd
  have hcond :
      (∀ i : Fin m,
        (if (i : ℕ) < m then
          @decide (∀ f ∈ (eqs.drop (∑ j ∈ Finset.Icc ((i : ℕ) + 2) m, uCapacity ℓ' j)).take
            (uCapacity ℓ' ((i : ℕ) + 1)), evalBoolPoly f x = 0) (Classical.propDecidable _)
        else false) = true) ↔
        ∀ f ∈ eqs.take (oracleCapacity (ℓ' + 1) m), evalBoolPoly f x = 0 := by
    rw [oracleCapacity_succ, ← forall_drop_take_Icc_iff (fun f ↦ evalBoolPoly f x = 0)
      (uCapacity ℓ') m eqs]
    exact ⟨fun h i hi ↦ by simpa [hi] using h ⟨i, hi⟩,
      fun h i ↦ by simp only [i.isLt, ↓reduceIte, decide_eq_true_eq]; exact h i.1 i.isLt⟩
  have hcancel := threadBlocks_eval_cancel m
    (fun j _ hj e ↦ uCircuitBuild n m ℓ' j hj e)
    (fun j _ hj e w ↦ by
      simpa only [← uCircuit_def] using evalCircuit_uCircuit_self n m ℓ' j hj e w) eqs
  rw [evalCircuit_append_apply, evalCircuit_append_apply, evalCircuit_singleton]
  change evalCircuit res.2.1 ((allAncillaMCZ n m).eval (evalCircuit res.1 (jointKet x _))) = _
  rw [hfwd', allAncillaMCZ_eval_jointKet]
  simp only [hcond]
  rw [← hfwd', map_smul, (hcancel _).1]

/-- Main W-cycle phase-oracle correctness theorem: for `1 ≤ ℓ`, `1 ≤ m`, and any `R`-equation
system `fs` within capacity `R ≤ oracleCapacity ℓ m`, `wCycleOracle` implements the exact phase
oracle for `solutionSet fs` while cleanly resetting all `m` ancilla qubits to `|0^m⟩`. -/
theorem wCycleOracle_correct {n m ℓ R : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (hR : R ≤ oracleCapacity ℓ m)
    (x : Fin n → Bool) :
    evalCircuit (wCycleOracle n m ℓ (List.ofFn fs)) (jointKet x (fun _ ↦ false)) =
      (if x ∈ solutionSet fs then (-1 : ℂ) else 1) • jointKet x (fun _ ↦ false) := by
  classical
  rw [wCycleOracle_jointKet n m ℓ hℓ hm (List.ofFn fs) x,
    List.take_of_length_le (by simpa using hR)]
  have hiff : (∀ f ∈ List.ofFn fs, evalBoolPoly f x = 0) ↔ x ∈ solutionSet fs := by
    simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, mem_solutionSet_iff,
      isSystemSolution_iff]
  simp only [hiff]

/-- Iterating Grover's algorithm on `QubitSpace (n + m)` with `wCycleOracle` preserves the clean
ancilla state `|0^m⟩` and tracks `groverOperator (solutionSet fs)` on `QubitSpace n`. -/
theorem wCycleOracle_grover_pow {n m ℓ R : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (hR : R ≤ oracleCapacity ℓ m)
    (k : ℕ) (v : QubitSpace n) :
    (((evalCircuit (wCycleOracle n m ℓ (List.ofFn fs))).trans
        (liftVariableUnitary n m (diffusionOp n))) ^ k)
      (ancillaZeroEmbed n m v) =
      ancillaZeroEmbed n m (((groverOperator (solutionSet fs)) ^ k) v) := by
  rw [groverOperator_def]
  exact grover_joint_iteration_ancilla_invariant (solutionSet fs)
    (evalCircuit (wCycleOracle n m ℓ (List.ofFn fs)))
    (wCycleOracle_correct hℓ hm fs hR) k v

/-! ### Level-1 Vanilla-Stack Equivalence -/

private lemma popBoolEq_drop {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2))
    (k : ℕ) (hk : k < R) :
    popBoolEq ((List.ofFn fs).drop k) =
      (fs ⟨k, hk⟩, (List.ofFn fs).drop (k + 1)) := by
  have hlen : k < (List.ofFn fs).length := by simpa using hk
  have hcons : (List.ofFn fs).drop k = (List.ofFn fs)[k] :: (List.ofFn fs).drop (k + 1) :=
    List.drop_eq_getElem_cons hlen
  rw [hcons, popBoolEq_cons]
  simp

private lemma list_finRange_succ_snoc (N : ℕ) :
    List.finRange (N + 1) = (List.finRange N).map Fin.castSucc ++ [Fin.last N] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    by_cases hi : i < N
    · simp [List.getElem_append_left, hi]
    · have hieq : i = N := by simp at hi1; omega
      subst hieq; ext; simp [List.getElem_append_right]

private lemma threadBlocks_zero_drop {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    ∀ (N k : ℕ) (hNk : N + k ≤ R),
      let res := threadBlocks N (fun j _ hj e ↦ uCircuitBuild n R 0 j (by omega) e)
        ((List.ofFn fs).drop k)
      res.1 = (List.finRange N).reverse.flatMap
          (fun j ↦ funcCtrlNotGates n R (fs ⟨k + (N - 1 - j.1), by omega⟩) ⟨j.1, by omega⟩) ∧
        res.2.1 = (List.finRange N).flatMap
          (fun j ↦ funcCtrlNotGates n R (fs ⟨k + (N - 1 - j.1), by omega⟩) ⟨j.1, by omega⟩) ∧
        res.2.2 = (List.ofFn fs).drop (k + N) := by
  intro N
  induction N with
  | zero => intro k _; simp
  | succ N ih =>
    intro k hNk
    rw [threadBlocks_succ]; dsimp only
    rw [uCircuitBuild_zero_left_succ, popBoolEq_drop fs k (by omega)]
    have ih' := ih (k + 1) (by omega)
    dsimp only at ih'
    have hfin := list_finRange_succ_snoc N
    have hrev : (List.finRange (N + 1)).reverse =
        [Fin.last N] ++ ((List.finRange N).map Fin.castSucc).reverse := by
      rw [hfin, List.reverse_append]; rfl
    have hlast :
        funcCtrlNotGates n R (fs ⟨k, by omega⟩) ⟨N, by omega⟩ =
          funcCtrlNotGates n R (fs ⟨k + (N + 1 - 1 - (Fin.last N).1), by omega⟩)
            ⟨(Fin.last N).1, by omega⟩ := by
      congr 1
      exact congrArg fs (Fin.ext (by simp))
    have hcast : ∀ (L : List (Fin N)),
        L.flatMap (fun j ↦ funcCtrlNotGates n R (fs ⟨k + 1 + (N - 1 - j.1), by omega⟩)
          ⟨j.1, by omega⟩) =
        L.flatMap (fun a : Fin N ↦ funcCtrlNotGates n R
          (fs ⟨k + (N + 1 - 1 - a.castSucc.1), by omega⟩) ⟨a.castSucc.1, by omega⟩) :=
      fun L ↦ by
        congr 1; funext j
        congr 1
        exact congrArg fs (Fin.ext (by simp; omega))
    refine ⟨?_, ?_, ?_⟩
    · rw [ih'.1, hrev, List.flatMap_append, List.flatMap_singleton, ← List.map_reverse,
        List.flatMap_map]
      exact congrArg₂ (· ++ ·) hlast (hcast (List.finRange N).reverse)
    · rw [ih'.2.1, hfin, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
      exact congrArg₂ (· ++ ·) (hcast (List.finRange N)) hlast
    · rw [ih'.2.2, show k + 1 + N = k + (N + 1) by omega]

/-- Level-1 `wCycleOracle` on the reversed queue `fun i ↦ fs ⟨R - 1 - i.1, _⟩` implements the
exact same unitary operator on `QubitSpace (n + R)` as `vanillaStackOracle fs`. -/
theorem evalCircuit_wCycleOracle_one_reverse_eq_vanillaStackOracle {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    evalCircuit (wCycleOracle n R 1 (List.ofFn fun i : Fin R ↦ fs ⟨R - 1 - i.1, by omega⟩)) =
      evalCircuit (vanillaStackOracle fs) := by
  let gs : Fin R → MvPolynomial (Fin n) (ZMod 2) := fun i ↦ fs ⟨R - 1 - i.1, by omega⟩
  have htb := threadBlocks_zero_drop gs R 0 (by omega)
  simp only [List.drop_zero, Nat.zero_add] at htb
  have hgs : ∀ j : Fin R, gs ⟨R - 1 - j.1, by omega⟩ = fs j := fun j ↦ by
    dsimp [gs]; congr 1; ext; dsimp; omega
  have hfwd :
      (List.finRange R).reverse.flatMap
          (fun j ↦ funcCtrlNotGates n R (gs ⟨R - 1 - j.1, by omega⟩) ⟨j.1, by omega⟩) =
        vanillaStackCompute fs := by
    rw [vanillaStackCompute_def]; congr 1; ext j; simp [hgs j]
  have hbwd :
      (List.finRange R).flatMap
          (fun j ↦ funcCtrlNotGates n R (gs ⟨R - 1 - j.1, by omega⟩) ⟨j.1, by omega⟩) =
        (List.finRange R).flatMap fun j ↦ funcCtrlNotGates n R (fs j) j := by
    congr 1; ext j; simp [hgs j]
  rw [wCycleOracle_def, wCycleOracleBuild_succ]
  dsimp only
  change evalCircuit
      ((threadBlocks R (fun j _ hj e ↦ uCircuitBuild n R 0 j hj e) (List.ofFn gs)).1 ++
        [allAncillaMCZ n R] ++
        (threadBlocks R (fun j _ hj e ↦ uCircuitBuild n R 0 j hj e) (List.ofFn gs)).2.1) =
    evalCircuit (vanillaStackOracle fs)
  rw [htb.1, htb.2.1, hfwd, hbwd, vanillaStackOracle_def, allAncillaMCZ_def]
  simp only [evalCircuit_append, evalCircuit_vanillaStackCompute_reverse]

/-- On `|x⟩|0^R⟩`, level-1 `wCycleOracle n R 1 (List.ofFn fs)` agrees with `vanillaStackOracle fs`
for any `R ≥ 1`. -/
theorem wCycleOracle_one_jointKet_zero {n R : ℕ} (hR : 1 ≤ R)
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalCircuit (wCycleOracle n R 1 (List.ofFn fs)) (jointKet x (fun _ ↦ false)) =
      evalCircuit (vanillaStackOracle fs) (jointKet x (fun _ ↦ false)) := by
  rw [wCycleOracle_correct (by omega) hR fs (by rw [oracleCapacity_one]),
    vanillaStackOracle_correct]

end Papers.arxiv_2310_05013
