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

public import Papers.arxiv_2310_05013.BasicOracles

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases

/-!
# Greedy Oracle Compression and Parallel Layer Scheduling

Formalization of Section 3.3 (`\label{sec:oracle-compression}`, Algorithm 3 /
`\label{alg:rearrange}`, and Figure 11 / `\label{fig:rearrange-example}`) of `arXiv:2310.05013v1`
under standard Lean axioms.

## Main declarations

- **Adjoint and syntactic equality characterization**: `OracleGate.mcx_eval_eq_iff`,
  `OracleGate.mcx_eval_eq_symm_iff`.
- **Qubit-index sorting and adjacent pair cancellation (Algorithm 3 Step 1)**:
  `gateQubitList`, `gateSortKey`, `gateSortKey_injective`, `sortGates`,
  `sortGates_perm`, `cancelAdjPairs`, `evalCircuit_cancelAdjPairs`,
  `nodup_cancelAdjPairs_sortGates`, `mem_cancelAdjPairs_sortGates_iff`,
  `evalCircuit_cancelAdjPairs_sortGates`.
- **Greedy maximal layer parallelization (Algorithm 3 Step 2)**: `extractGreedyLayer`,
  `greedyLayers`, `greedyCompress`, `greedyCompress_nodup`, `greedyCompress_length_le`,
  `evalCircuit_greedyCompress`, `circuitDepth_flatten_le_length`,
  `circuitDepth_greedyCompress_le_layers`, `circuitDepth_greedyCompress_le_length`,
  `greedyLayers_length_le_of_conflict_bound`, `greedyCompress_disjoint_blocks_depth`,
  `greedyCompress_disjoint_blocks_depth_eq`.
- **Segment-wise oracle compression**: `isVarToAncillaMCXBool`,
  `compressOracleSegments`, `evalCircuit_compressOracleSegments`,
  `length_compressOracleSegments_le`.
- **Figure 11 verification**: `fig11LeftMCX`, `fig11RightMCX`, `fig11ExpandedBox`,
  `fig11AfterBox`, `evalCircuit_fig11AfterBox`, `evalCircuit_greedyCompress_fig11ExpandedBox`,
  `fig11_depths`.

## Source correspondence

From `main.tex` and `myCircuits.tex` (`arXiv:2310.05013v1`):
- Section 3.3 (`\label{sec:oracle-compression}`): adjoint characterization
  (`OracleGate.mcx_eval_eq_symm_iff`), Algorithm 3 (`\label{alg:rearrange}`): `sortGates`,
  `cancelAdjPairs`, `extractGreedyLayer`, `greedyLayers`, `greedyCompress`, conflict-degree bound
  (`greedyLayers_length_le_of_conflict_bound`), and `$1/m$` parallelization
  (`greedyCompress_disjoint_blocks_depth`, `greedyCompress_disjoint_blocks_depth_eq`).
- Figure 11 (`\label{fig:rearrange-example}`, `\qcRearrangeExpanded`, `\qcRearrangeAfter`):
  `fig11LeftMCX`, `fig11RightMCX`, `fig11ExpandedBox`, `fig11AfterBox`,
  `evalCircuit_fig11AfterBox`, `evalCircuit_greedyCompress_fig11ExpandedBox`, `fig11_depths`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation

/-! ### Syntactic Characterization of `MCX` Equality via Gate Action -/

private lemma ket_ne_of_bitFlip {q : ℕ} (t₁ t₂ : Fin q) :
    ket (bitFlip t₁ (fun _ : Fin q ↦ true)) = ket (bitFlip t₂ (fun _ : Fin q ↦ true)) →
      t₁ = t₂ := by
  intro h
  have h1 := congrArg (fun v : QubitSpace q ↦ v.ofLp (bitFlip t₁ (fun _ ↦ true))) h
  simp only [ket_apply, ite_true] at h1
  have heq : bitFlip t₁ (fun _ : Fin q ↦ true) = bitFlip t₂ (fun _ : Fin q ↦ true) := by
    by_contra hne
    simp [hne] at h1
  have h2 := congrFun heq t₁
  by_contra ht
  simp [bitFlip_same, bitFlip_ne _ ht] at h2

private lemma ket_eq_self_iff_bitFlip {q : ℕ} (c : Finset (Fin q)) (t : Fin q) (ht : t ∉ c)
    (x : Fin q → Bool) :
    (mcxGate q c t ht (ket x) = ket x) ↔ ¬ ∀ d ∈ c, x d = true := by
  rw [mcxGate_ket]
  split_ifs with h
  · constructor
    · intro heq
      have hcoord := congrArg (fun v : QubitSpace q ↦ v.ofLp x) heq
      simp only [ket_apply, ite_true] at hcoord
      have hbf : x = bitFlip t x := by
        by_contra hne; simp [hne] at hcoord
      have hsame := congrFun hbf t
      rw [bitFlip_same] at hsame
      exact absurd hsame (by cases x t <;> simp)
    · intro hn; exact absurd h hn
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Two `MCX` gates on `q` qubits implement the same unitary operator if and only if they have
identical control sets and targets. -/
theorem OracleGate.mcx_eval_eq_iff {q : ℕ} {c₁ c₂ : Finset (Fin q)} {t₁ t₂ : Fin q}
    {ht₁ : t₁ ∉ c₁} {ht₂ : t₂ ∉ c₂} :
    (OracleGate.mcx c₁ t₁ ht₁).eval = (OracleGate.mcx c₂ t₂ ht₂).eval ↔
      OracleGate.mcx c₁ t₁ ht₁ = OracleGate.mcx c₂ t₂ ht₂ := by
  constructor
  · intro heval
    have h1 := congrArg (fun U : QubitSpace q ≃ₗᵢ[ℂ] QubitSpace q ↦
      U (ket (fun _ : Fin q ↦ true))) heval
    simp only [OracleGate.eval_mcx, mcxGate_ket, eq_true_intro, implies_true, ↓reduceIte] at h1
    have ht_eq : t₁ = t₂ := ket_ne_of_bitFlip t₁ t₂ h1
    subst ht_eq
    have hc_eq : c₁ = c₂ := by
      ext i
      have hmem : ∀ (c : Finset (Fin q)) (ht : t₁ ∉ c),
          i ∈ c ↔ (OracleGate.mcx c t₁ ht).eval (ket (bitFlip i (fun _ : Fin q ↦ true))) =
            ket (bitFlip i (fun _ : Fin q ↦ true)) := by
        intro c ht
        rw [OracleGate.eval_mcx, ket_eq_self_iff_bitFlip]
        constructor
        · intro hi hall
          have := hall i hi
          simp [bitFlip_same] at this
        · intro hnot
          by_contra hi
          apply hnot
          intro d hd
          have hdi : d ≠ i := fun h ↦ hi (h ▸ hd)
          simp [bitFlip_ne _ hdi]
      rw [hmem c₁ ht₁, hmem c₂ ht₂, heval]
    subst hc_eq
    rfl
  · intro h; rw [h]

/-- Two `MCX` gates satisfy `g₁.eval = g₂.eval.symm` if and only if `g₁ = g₂`
(since every `OracleGate` is self-adjoint). -/
theorem OracleGate.mcx_eval_eq_symm_iff {q : ℕ} {c₁ c₂ : Finset (Fin q)} {t₁ t₂ : Fin q}
    {ht₁ : t₁ ∉ c₁} {ht₂ : t₂ ∉ c₂} :
    (OracleGate.mcx c₁ t₁ ht₁).eval = (OracleGate.mcx c₂ t₂ ht₂).eval.symm ↔
      OracleGate.mcx c₁ t₁ ht₁ = OracleGate.mcx c₂ t₂ ht₂ := by
  rw [OracleGate.eval_symm, OracleGate.mcx_eval_eq_iff]

/-! ### Qubit-Index Sorting and Adjacent Pair Cancellation (Algorithm 3, Step 1) -/

/-- Computable ascending list of qubit indices (`Fin.val`) acted upon by gate `g`. -/
def gateQubitList {q : ℕ} (g : OracleGate q) : List ℕ :=
  ((List.finRange q).filter (fun i ↦ decide (i ∈ g.qubits))).map Fin.val

theorem gateQubitList_def {q : ℕ} (g : OracleGate q) :
    gateQubitList g = ((List.finRange q).filter (fun i ↦ decide (i ∈ g.qubits))).map Fin.val := by
  rfl

private lemma mem_gateQubitList_iff {q : ℕ} (g : OracleGate q) (k : ℕ) :
    k ∈ gateQubitList g ↔ ∃ i : Fin q, i ∈ g.qubits ∧ (i : ℕ) = k := by
  simp [gateQubitList_def, List.mem_finRange]

private lemma gateQubitList_pairwise_lt {q : ℕ} (g : OracleGate q) :
    (gateQubitList g).Pairwise (· < ·) := by
  rw [gateQubitList_def, List.pairwise_map]
  refine List.Pairwise.filter _ ?_
  have hfin : (List.finRange q).Pairwise (fun a b : Fin q ↦ (a : ℕ) < b) := by
    rw [← List.ofFn_id, List.pairwise_ofFn]
    intro i j hij
    simpa using hij
  exact hfin

/-- Two gates have the same `gateQubitList` if and only if they act on the same `qubits` finset. -/
theorem gateQubitList_eq_iff {q : ℕ} (g₁ g₂ : OracleGate q) :
    gateQubitList g₁ = gateQubitList g₂ ↔ g₁.qubits = g₂.qubits := by
  constructor
  · intro h
    ext i
    have hi : (i : ℕ) ∈ gateQubitList g₁ ↔ (i : ℕ) ∈ gateQubitList g₂ := by rw [h]
    simp only [mem_gateQubitList_iff] at hi
    constructor
    · intro hg₁
      rcases hi.mp ⟨i, hg₁, rfl⟩ with ⟨j, hj, hji⟩
      exact (Fin.ext hji.symm) ▸ hj
    · intro hg₂
      rcases hi.mpr ⟨i, hg₂, rfl⟩ with ⟨j, hj, hji⟩
      exact (Fin.ext hji.symm) ▸ hj
  · intro h
    refine List.Pairwise.eq_of_mem_iff (gateQubitList_pairwise_lt g₁)
      (gateQubitList_pairwise_lt g₂) fun k ↦ ?_
    simp only [mem_gateQubitList_iff, h]

/-- Total-order lexicographic sort key on `OracleGate q`, ordering primarily by ascending
acted-upon qubit indices (`gateQubitList`), then by gate kind (`isMCZ`) and target index. -/
def gateSortKey {q : ℕ} (g : OracleGate q) : List ℕ ×ₗ Bool ×ₗ ℕ :=
  match g with
  | .mcx _ targ _ => toLex (gateQubitList g, toLex (false, (targ : ℕ)))
  | .mcz _ => toLex (gateQubitList g, toLex (true, 0))

theorem gateSortKey_def {q : ℕ} (g : OracleGate q) :
    gateSortKey g = match g with
      | .mcx _ targ _ => toLex (gateQubitList g, toLex (false, (targ : ℕ)))
      | .mcz _ => toLex (gateQubitList g, toLex (true, 0)) := by rfl

/-- `gateSortKey` is injective on `OracleGate q`. -/
theorem gateSortKey_injective {q : ℕ} : Function.Injective (@gateSortKey q) := by
  intro g₁ g₂ h
  cases g₁ with
  | mcx c₁ t₁ ht₁ =>
    cases g₂ with
    | mcx c₂ t₂ ht₂ =>
      simp only [gateSortKey_def] at h
      have h' := Prod.ext_iff.mp (toLex.injective h)
      have h1 : gateQubitList (OracleGate.mcx c₁ t₁ ht₁) =
          gateQubitList (OracleGate.mcx c₂ t₂ ht₂) := h'.1
      have h2 := Prod.ext_iff.mp (toLex.injective h'.2)
      have hq : (OracleGate.mcx c₁ t₁ ht₁).qubits = (OracleGate.mcx c₂ t₂ ht₂).qubits :=
        (gateQubitList_eq_iff _ _).mp h1
      have ht : t₁ = t₂ := Fin.ext h2.2
      subst ht
      have hc : c₁ = c₂ := by
        ext i
        by_cases hi : i = t₁
        · subst hi; simp [ht₁, ht₂]
        · have := Finset.ext_iff.mp hq i
          simpa [OracleGate.qubits_mcx, Finset.mem_insert, hi] using this
      subst hc; rfl
    | mcz qs₂ =>
      simp only [gateSortKey_def] at h
      have h2 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
      exact absurd h2.1 Bool.false_ne_true
  | mcz qs₁ =>
    cases g₂ with
    | mcx c₂ t₂ ht₂ =>
      simp only [gateSortKey_def] at h
      have h2 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
      exact absurd h2.1.symm Bool.false_ne_true
    | mcz qs₂ =>
      simp only [gateSortKey_def] at h
      have h1 := (Prod.ext_iff.mp (toLex.injective h)).1
      have hq := (gateQubitList_eq_iff (.mcz qs₁) (.mcz qs₂)).mp h1
      simp only [OracleGate.qubits_mcz] at hq
      rw [hq]

/-- On `IsVarToAncillaMCX n m` gates, `gateQubitList` alone already determines the gate. -/
theorem isVarToAncillaMCX_inj_of_gateQubitList_eq {n m : ℕ} {g₁ g₂ : OracleGate (n + m)}
    (hg₁ : IsVarToAncillaMCX n m g₁) (hg₂ : IsVarToAncillaMCX n m g₂)
    (hq : gateQubitList g₁ = gateQubitList g₂) : g₁ = g₂ := by
  cases g₁ with
  | mcz _ => simp at hg₁
  | mcx c₁ t₁ ht₁ =>
    cases g₂ with
    | mcz _ => simp at hg₂
    | mcx c₂ t₂ ht₂ =>
      rw [isVarToAncillaMCX_mcx] at hg₁ hg₂
      have hqs : insert t₁ c₁ = insert t₂ c₂ := by
        simpa [OracleGate.qubits_mcx] using (gateQubitList_eq_iff _ _).mp hq
      have ht₁_in : t₁ ∈ insert t₂ c₂ := hqs ▸ Finset.mem_insert_self t₁ c₁
      have ht_eq : t₁ = t₂ := by
        rcases Finset.mem_insert.mp ht₁_in with h | h
        · exact h
        · exfalso; have := hg₁.2; have := hg₂.1 t₁ h; omega
      subst ht_eq
      have hc : c₁ = c₂ := by
        ext i
        by_cases hi : i = t₁
        · subst hi; simp [ht₁, ht₂]
        · have := Finset.ext_iff.mp hqs i
          simpa [Finset.mem_insert, hi] using this
      subst hc; rfl

/-- Computable gate-sorting step on qubit-index keys. -/
def sortGates {q : ℕ} (gs : List (OracleGate q)) : List (OracleGate q) :=
  gs.mergeSort (fun g₁ g₂ ↦ decide (gateSortKey g₁ ≤ gateSortKey g₂))

theorem sortGates_def {q : ℕ} (gs : List (OracleGate q)) :
    sortGates gs = gs.mergeSort (fun g₁ g₂ ↦ decide (gateSortKey g₁ ≤ gateSortKey g₂)) := by rfl

theorem sortGates_perm {q : ℕ} (gs : List (OracleGate q)) : (sortGates gs).Perm gs :=
  List.mergeSort_perm gs _

theorem sortGates_pairwise {q : ℕ} (gs : List (OracleGate q)) :
    (sortGates gs).Pairwise (fun g₁ g₂ ↦ gateSortKey g₁ ≤ gateSortKey g₂) := by
  simpa [sortGates_def] using
    List.pairwise_mergeSort' (fun g₁ g₂ : OracleGate q ↦ gateSortKey g₁ ≤ gateSortKey g₂) gs

/-- Eliminating adjacent identical (self-inverse) gate pairs in a sorted list. -/
def cancelAdjPairs {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: xs => if x = y then cancelAdjPairs xs else x :: cancelAdjPairs (y :: xs)

theorem cancelAdjPairs_nil {α : Type*} [DecidableEq α] :
    cancelAdjPairs ([] : List α) = [] := by rfl

theorem cancelAdjPairs_singleton {α : Type*} [DecidableEq α] (x : α) :
    cancelAdjPairs [x] = [x] := by rfl

theorem cancelAdjPairs_cons_cons {α : Type*} [DecidableEq α] (x y : α) (xs : List α) :
    cancelAdjPairs (x :: y :: xs) =
      if x = y then cancelAdjPairs xs else x :: cancelAdjPairs (y :: xs) := by rfl

private lemma cancelAdjPairs_length_le {α : Type*} [DecidableEq α] (l : List α) :
    (cancelAdjPairs l).length ≤ l.length := by
  match l with
  | [] => simp [cancelAdjPairs]
  | [x] => simp [cancelAdjPairs]
  | x :: y :: xs =>
    rw [cancelAdjPairs_cons_cons]
    split_ifs
    · have := cancelAdjPairs_length_le xs
      simp only [List.length_cons] at this ⊢; omega
    · have := cancelAdjPairs_length_le (y :: xs)
      simp only [List.length_cons] at this ⊢; omega
termination_by l.length

private lemma cancelAdjPairs_subset {α : Type*} [DecidableEq α] (l : List α) :
    ∀ x ∈ cancelAdjPairs l, x ∈ l := by
  match l with
  | [] => simp [cancelAdjPairs]
  | [a] => simp [cancelAdjPairs]
  | a :: b :: xs =>
    intro x hx
    rw [cancelAdjPairs_cons_cons] at hx
    split_ifs at hx
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (cancelAdjPairs_subset xs x hx))
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (cancelAdjPairs_subset (b :: xs) x hx')
termination_by l.length

/-- Eliminating adjacent identical pairs of self-adjoint `OracleGate`s preserves `evalCircuit`. -/
theorem evalCircuit_cancelAdjPairs {q : ℕ} (gs : List (OracleGate q)) :
    evalCircuit (cancelAdjPairs gs) = evalCircuit gs := by
  match gs with
  | [] => rfl
  | [g] => rfl
  | g₁ :: g₂ :: gs' =>
    rw [cancelAdjPairs_cons_cons]
    split_ifs with h
    · subst h
      rw [evalCircuit_cancelAdjPairs gs']
      apply LinearIsometryEquiv.ext; intro v
      simp only [evalCircuit_cons_apply, g₁.eval_self]
    · rw [evalCircuit_cons, evalCircuit_cons, evalCircuit_cancelAdjPairs (g₂ :: gs')]
termination_by gs.length

private lemma cancelAdjPairs_pairwise_lt_aux {q : ℕ} :
    ∀ (l : List (OracleGate q)),
      l.Pairwise (fun a b ↦ gateSortKey a ≤ gateSortKey b) →
      (cancelAdjPairs l).Pairwise (fun a b ↦ gateSortKey a < gateSortKey b)
  | [], _ => List.Pairwise.nil
  | [g], _ => List.pairwise_singleton _ _
  | g₁ :: g₂ :: gs, hpw => by
    rw [cancelAdjPairs_cons_cons]
    have htl : (g₂ :: gs).Pairwise (fun a b ↦ gateSortKey a ≤ gateSortKey b) :=
      (List.pairwise_cons.mp hpw).2
    split_ifs with h
    · exact cancelAdjPairs_pairwise_lt_aux gs (List.pairwise_cons.mp htl).2
    · have ih := cancelAdjPairs_pairwise_lt_aux (g₂ :: gs) htl
      have hrel := List.pairwise_cons.mp hpw
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih⟩
      have hz_in : z ∈ g₂ :: gs := cancelAdjPairs_subset (g₂ :: gs) z hz
      have hle2 : gateSortKey g₂ ≤ gateSortKey z := by
        rcases List.mem_cons.mp hz_in with rfl | hz'
        · exact le_rfl
        · exact (List.pairwise_cons.mp htl).1 z hz'
      have h12_le : gateSortKey g₁ ≤ gateSortKey g₂ := hrel.1 g₂ List.mem_cons_self
      have h12_ne : gateSortKey g₁ ≠ gateSortKey g₂ := fun heq ↦ h (gateSortKey_injective heq)
      have h12_lt : gateSortKey g₁ < gateSortKey g₂ := lt_of_le_of_ne h12_le h12_ne
      exact lt_of_lt_of_le h12_lt hle2
termination_by l => l.length

/-- After sorting and adjacent cancellation, no gate appears twice. -/
theorem nodup_cancelAdjPairs_sortGates {q : ℕ} (gs : List (OracleGate q)) :
    (cancelAdjPairs (sortGates gs)).Nodup :=
  (cancelAdjPairs_pairwise_lt_aux (sortGates gs) (sortGates_pairwise gs)).nodup

private lemma count_cancelAdjPairs_mod_two {α : Type*} [DecidableEq α] (l : List α) (g : α) :
    (cancelAdjPairs l).count g % 2 = l.count g % 2 := by
  match l with
  | [] => simp [cancelAdjPairs]
  | [x] => simp [cancelAdjPairs]
  | x :: y :: xs =>
    rw [cancelAdjPairs_cons_cons]
    split_ifs with h
    · subst h
      rw [count_cancelAdjPairs_mod_two xs g, List.count_cons, List.count_cons]
      by_cases hg : x = g
      · subst hg; simp; omega
      · simp [beq_false_of_ne hg]
    · have ih := count_cancelAdjPairs_mod_two (y :: xs) g
      rw [List.count_cons, List.count_cons]
      by_cases hg : x = g
      · subst hg; simp; omega
      · simp [beq_false_of_ne hg, ih]
termination_by l.length

/-- A gate survives `cancelAdjPairs (sortGates gs)` if and only if it appears an odd number of
times in `gs`. -/
theorem mem_cancelAdjPairs_sortGates_iff {q : ℕ} (gs : List (OracleGate q)) (g : OracleGate q) :
    g ∈ cancelAdjPairs (sortGates gs) ↔ gs.count g % 2 = 1 := by
  have hnd := nodup_cancelAdjPairs_sortGates gs
  have hmod : (cancelAdjPairs (sortGates gs)).count g % 2 = gs.count g % 2 := by
    rw [count_cancelAdjPairs_mod_two, (sortGates_perm gs).count_eq]
  constructor
  · intro hg
    have hc1 : (cancelAdjPairs (sortGates gs)).count g = 1 := List.count_eq_one_of_mem hnd hg
    omega
  · intro hodd
    have hc_ne : (cancelAdjPairs (sortGates gs)).count g ≠ 0 := by omega
    exact List.count_pos_iff.mp (Nat.pos_of_ne_zero hc_ne)

/-- Pair cancellation after sorting (`cancelAdjPairs (sortGates gs)`) preserves `evalCircuit` for
all variable-to-ancilla `MCX` circuits. -/
theorem evalCircuit_cancelAdjPairs_sortGates {n m : ℕ} (gs : List (OracleGate (n + m)))
    (hvar : ∀ g ∈ gs, IsVarToAncillaMCX n m g) :
    evalCircuit (cancelAdjPairs (sortGates gs)) = evalCircuit gs := by
  rw [evalCircuit_cancelAdjPairs]
  exact evalCircuit_perm_of_isVarToAncillaMCX (sortGates_perm gs) fun g hg ↦
    hvar g ((sortGates_perm gs).subset hg)

/-! ### Greedy Maximal Layer Parallelization (Algorithm 3, Step 2) -/

/-- Single greedy pass scanning `pool` left-to-right and collecting pairwise qubit-disjoint gates
into `(layer, remaining)` starting from used qubit set `used`. -/
def extractGreedyLayer {q : ℕ} :
    List (OracleGate q) → Finset (Fin q) → List (OracleGate q) × List (OracleGate q)
  | [], _ => ([], [])
  | g :: gs, used =>
    if Disjoint g.qubits used then
      let res := extractGreedyLayer gs (g.qubits ∪ used)
      (g :: res.1, res.2)
    else
      let res := extractGreedyLayer gs used
      (res.1, g :: res.2)

theorem extractGreedyLayer_nil {q : ℕ} (used : Finset (Fin q)) :
    extractGreedyLayer ([] : List (OracleGate q)) used = ([], []) := by rfl

theorem extractGreedyLayer_cons {q : ℕ} (g : OracleGate q) (gs : List (OracleGate q))
    (used : Finset (Fin q)) :
    extractGreedyLayer (g :: gs) used =
      if Disjoint g.qubits used then
        let res := extractGreedyLayer gs (g.qubits ∪ used)
        (g :: res.1, res.2)
      else
        let res := extractGreedyLayer gs used
        (res.1, g :: res.2) := by rfl

private lemma extractGreedyLayer_perm {q : ℕ} (pool : List (OracleGate q)) (used : Finset (Fin q)) :
    ((extractGreedyLayer pool used).1 ++ (extractGreedyLayer pool used).2).Perm pool := by
  induction pool generalizing used with
  | nil => simp [extractGreedyLayer]
  | cons g gs ih =>
    rw [extractGreedyLayer_cons]
    split_ifs
    · exact List.Perm.cons g (ih (g.qubits ∪ used))
    · exact List.perm_middle.trans (List.Perm.cons g (ih used))

private lemma extractGreedyLayer_disjoint_used {q : ℕ} (pool : List (OracleGate q))
    (used : Finset (Fin q)) :
    ∀ g ∈ (extractGreedyLayer pool used).1, Disjoint g.qubits used := by
  induction pool generalizing used with
  | nil => simp [extractGreedyLayer]
  | cons g' gs ih =>
    intro g hg
    rw [extractGreedyLayer_cons] at hg
    split_ifs at hg with hdisj
    · rcases List.mem_cons.mp hg with rfl | hg'
      · exact hdisj
      · exact Finset.disjoint_of_subset_right Finset.subset_union_right (ih _ g hg')
    · exact ih _ g hg

private lemma extractGreedyLayer_pairwise {q : ℕ} (pool : List (OracleGate q))
    (used : Finset (Fin q)) :
    (extractGreedyLayer pool used).1.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.qubits g₂.qubits) := by
  induction pool generalizing used with
  | nil => simp [extractGreedyLayer]
  | cons g gs ih =>
    rw [extractGreedyLayer_cons]
    split_ifs with hdisj
    · refine List.pairwise_cons.mpr ⟨fun g' hg' ↦ ?_, ih _⟩
      exact (Finset.disjoint_of_subset_right Finset.subset_union_left
        (extractGreedyLayer_disjoint_used gs _ g' hg')).symm
    · exact ih _

private lemma extractGreedyLayer_rem_conflict {q : ℕ} (pool : List (OracleGate q))
    (used : Finset (Fin q)) :
    ∀ h ∈ (extractGreedyLayer pool used).2,
      ¬ Disjoint h.qubits used ∨
        ∃ g ∈ (extractGreedyLayer pool used).1, ¬ Disjoint h.qubits g.qubits := by
  induction pool generalizing used with
  | nil => simp [extractGreedyLayer]
  | cons g gs ih =>
    intro h hh
    rw [extractGreedyLayer_cons] at hh
    split_ifs at hh with hdisj
    · dsimp only at hh
      rcases ih (g.qubits ∪ used) h hh with hc | ⟨g', hg', hc⟩
      · rw [Finset.disjoint_union_right, not_and_or] at hc
        rcases hc with hc1 | hc2
        · refine Or.inr ⟨g, ?_, hc1⟩
          rw [extractGreedyLayer_cons, ite_eq_left_iff.mpr fun hn ↦ absurd hdisj hn]
          exact List.mem_cons_self
        · exact Or.inl hc2
      · refine Or.inr ⟨g', ?_, hc⟩
        rw [extractGreedyLayer_cons, ite_eq_left_iff.mpr fun hn ↦ absurd hdisj hn]
        exact List.mem_cons_of_mem g hg'
    · dsimp only at hh
      rcases List.mem_cons.mp hh with rfl | hh'
      · exact Or.inl hdisj
      · rcases ih used h hh' with hc | ⟨g', hg', hc⟩
        · exact Or.inl hc
        · refine Or.inr ⟨g', ?_, hc⟩
          rw [extractGreedyLayer_cons, ite_eq_right_iff.mpr fun hn ↦ absurd hn hdisj]
          exact hg'

private lemma extractGreedyLayer_cons_empty_length {q : ℕ} (g : OracleGate q)
    (gs : List (OracleGate q)) :
    (extractGreedyLayer (g :: gs) ∅).2.length ≤ gs.length := by
  rw [extractGreedyLayer_cons, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.disjoint_empty_right _) h]
  have hperm := extractGreedyLayer_perm gs (g.qubits ∪ ∅)
  have hlen := hperm.length_eq
  rw [List.length_append] at hlen
  dsimp only; omega

/-- Greedy maximal layer decomposition partitioning a gate list into disjoint layers. -/
def greedyLayers {q : ℕ} : List (OracleGate q) → List (List (OracleGate q))
  | [] => []
  | g :: gs =>
    let res := extractGreedyLayer (g :: gs) ∅
    res.1 :: greedyLayers res.2
termination_by pool => pool.length
decreasing_by
  exact Nat.lt_succ_of_le (extractGreedyLayer_cons_empty_length g gs)

@[simp] theorem greedyLayers_nil {q : ℕ} :
    greedyLayers ([] : List (OracleGate q)) = [] := by
  rw [greedyLayers]

theorem greedyLayers_cons {q : ℕ} (g : OracleGate q) (gs : List (OracleGate q)) :
    greedyLayers (g :: gs) =
      let res := extractGreedyLayer (g :: gs) ∅
      res.1 :: greedyLayers res.2 := by
  rw [greedyLayers]

/-- Full greedy oracle compression: qubit-index sort, adjacent pair cancellation, and greedy
maximal layer parallelization flattened into a gate list. -/
def greedyCompress {q : ℕ} (gs : List (OracleGate q)) : List (OracleGate q) :=
  (greedyLayers (cancelAdjPairs (sortGates gs))).flatten

theorem greedyCompress_def {q : ℕ} (gs : List (OracleGate q)) :
    greedyCompress gs = (greedyLayers (cancelAdjPairs (sortGates gs))).flatten := by rfl

/-- Every layer produced by `greedyLayers` is nonempty and pairwise qubit-disjoint. -/
theorem greedyLayers_layers_spec {q : ℕ} (pool : List (OracleGate q)) :
    ∀ layer ∈ greedyLayers pool,
      layer ≠ [] ∧ layer.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.qubits g₂.qubits) := by
  match pool with
  | [] => simp [greedyLayers_nil]
  | g :: gs =>
    intro layer hlayer
    rw [greedyLayers_cons] at hlayer
    dsimp only at hlayer
    rcases List.mem_cons.mp hlayer with rfl | htl
    · refine ⟨?_, extractGreedyLayer_pairwise (g :: gs) ∅⟩
      rw [extractGreedyLayer_cons,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.disjoint_empty_right _) h]
      exact List.cons_ne_nil _ _
    · exact greedyLayers_layers_spec _ layer htl
termination_by pool.length
decreasing_by
  exact Nat.lt_succ_of_le (extractGreedyLayer_cons_empty_length g gs)

/-- Every remaining gate after extracting the first greedy layer from `∅` conflicts with at
least one gate placed into that layer. -/
theorem extractGreedyLayer_empty_rem_conflicts {q : ℕ} (pool : List (OracleGate q)) :
    ∀ h ∈ (extractGreedyLayer pool ∅).2,
      ∃ g ∈ (extractGreedyLayer pool ∅).1, ¬ Disjoint h.qubits g.qubits := by
  intro h hh
  rcases extractGreedyLayer_rem_conflict pool ∅ h hh with hc | hex
  · exact absurd (Finset.disjoint_empty_right _) hc
  · exact hex

/-- Flattening `greedyLayers pool` produces a permutation of `pool`. -/
theorem greedyLayers_flatten_perm {q : ℕ} (pool : List (OracleGate q)) :
    (greedyLayers pool).flatten.Perm pool := by
  match pool with
  | [] => simp [greedyLayers_nil]
  | g :: gs =>
    rw [greedyLayers_cons]
    dsimp only
    rw [List.flatten_cons]
    exact (List.Perm.append_left _ (greedyLayers_flatten_perm _)).trans
      (extractGreedyLayer_perm (g :: gs) ∅)
termination_by pool.length
decreasing_by
  exact Nat.lt_succ_of_le (extractGreedyLayer_cons_empty_length g gs)

/-- `greedyCompress gs` has no duplicate gates. -/
theorem greedyCompress_nodup {q : ℕ} (gs : List (OracleGate q)) :
    (greedyCompress gs).Nodup :=
  (greedyLayers_flatten_perm _).nodup_iff.mpr (nodup_cancelAdjPairs_sortGates gs)

/-- `greedyCompress gs` never increases gate count. -/
theorem greedyCompress_length_le {q : ℕ} (gs : List (OracleGate q)) :
    (greedyCompress gs).length ≤ gs.length := by
  rw [greedyCompress_def, (greedyLayers_flatten_perm _).length_eq]
  exact (cancelAdjPairs_length_le _).trans (sortGates_perm gs).length_eq.le

/-- Every gate in `greedyCompress gs` appeared in `gs`. -/
theorem mem_greedyCompress {q : ℕ} {gs : List (OracleGate q)} {g : OracleGate q}
    (hg : g ∈ greedyCompress gs) : g ∈ gs := by
  rw [greedyCompress_def] at hg
  have hg' := (greedyLayers_flatten_perm _).mem_iff.mp hg
  exact (sortGates_perm gs).mem_iff.mp (cancelAdjPairs_subset _ g hg')

/-- Full greedy compression (`greedyCompress`) preserves `evalCircuit` for every
variable-to-ancilla `MCX` circuit. -/
theorem evalCircuit_greedyCompress {n m : ℕ} (gs : List (OracleGate (n + m)))
    (hvar : ∀ g ∈ gs, IsVarToAncillaMCX n m g) :
    evalCircuit (greedyCompress gs) = evalCircuit gs := by
  have hvar' : ∀ g ∈ cancelAdjPairs (sortGates gs), IsVarToAncillaMCX n m g := fun g hg ↦
    hvar g ((sortGates_perm gs).mem_iff.mp (cancelAdjPairs_subset _ g hg))
  have hvar_flat : ∀ g ∈ (greedyLayers (cancelAdjPairs (sortGates gs))).flatten,
      IsVarToAncillaMCX n m g := fun g hg ↦
    hvar' g ((greedyLayers_flatten_perm _).mem_iff.mp hg)
  rw [greedyCompress_def,
    evalCircuit_perm_of_isVarToAncillaMCX (greedyLayers_flatten_perm _) hvar_flat,
    evalCircuit_cancelAdjPairs_sortGates gs hvar]

/-- ASAP circuit depth of any flattened list of pairwise qubit-disjoint layers is at most the
number of layers. -/
theorem circuitDepth_flatten_le_length {q : ℕ} (L : List (List (OracleGate q)))
    (hdisj : ∀ layer ∈ L, layer.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.qubits g₂.qubits)) :
    circuitDepth L.flatten ≤ L.length := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L layer ih =>
    rw [List.flatten_append, List.flatten_singleton, List.length_append, List.length_singleton]
    have hlayer : layer.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.qubits g₂.qubits) :=
      hdisj layer (by simp)
    have hprev : ∀ l ∈ L, l.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.qubits g₂.qubits) := fun l hl ↦
      hdisj l (by simp [hl])
    exact (circuitDepth_append_disjoint_layer_le L.flatten layer hlayer).trans
      (Nat.add_le_add_right (ih hprev) 1)

/-- ASAP circuit depth of `greedyCompress gs` is at most the number of greedy layers. -/
theorem circuitDepth_greedyCompress_le_layers {q : ℕ} (gs : List (OracleGate q)) :
    circuitDepth (greedyCompress gs) ≤ (greedyLayers (cancelAdjPairs (sortGates gs))).length := by
  rw [greedyCompress_def]
  exact circuitDepth_flatten_le_length _ fun layer hl ↦
    (greedyLayers_layers_spec _ layer hl).2

/-- ASAP circuit depth of `greedyCompress gs` never exceeds `(greedyCompress gs).length`. -/
theorem circuitDepth_greedyCompress_le_length {q : ℕ} (gs : List (OracleGate q)) :
    circuitDepth (greedyCompress gs) ≤ (greedyCompress gs).length :=
  circuitDepth_le_length _

/-! ### Conflict-Degree Depth Bound and Exact `1 / m` Parallelization Factor -/

private lemma extractGreedyLayer_sublist {q : ℕ} (pool : List (OracleGate q))
    (used : Finset (Fin q)) :
    (extractGreedyLayer pool used).1.Sublist pool ∧
      (extractGreedyLayer pool used).2.Sublist pool := by
  induction pool generalizing used with
  | nil => simp [extractGreedyLayer]
  | cons g gs ih =>
    rw [extractGreedyLayer_cons]
    split_ifs
    · refine ⟨List.Sublist.cons_cons g (ih _).1, List.Sublist.cons g (ih _).2⟩
    · refine ⟨List.Sublist.cons g (ih _).1, List.Sublist.cons_cons g (ih _).2⟩

private lemma extractGreedyLayer_nodup {q : ℕ} (pool : List (OracleGate q))
    (used : Finset (Fin q)) (hnd : pool.Nodup) :
    (extractGreedyLayer pool used).1.Nodup ∧ (extractGreedyLayer pool used).2.Nodup :=
  ⟨hnd.sublist (extractGreedyLayer_sublist pool used).1,
   hnd.sublist (extractGreedyLayer_sublist pool used).2⟩

private lemma extractGreedyLayer_disjoint_lists {q : ℕ} (pool : List (OracleGate q))
    (used : Finset (Fin q)) (hnd : pool.Nodup) :
    List.Disjoint (extractGreedyLayer pool used).1 (extractGreedyLayer pool used).2 := by
  have hperm := (extractGreedyLayer_perm pool used).nodup_iff.mpr hnd
  exact List.disjoint_of_nodup_append hperm

private lemma exists_conflicts_in_earlier_layers {q : ℕ} :
    ∀ (pool : List (OracleGate q)), pool.Nodup →
      ∀ (i : ℕ) (hi : i < (greedyLayers pool).length) (g : OracleGate q),
      g ∈ (greedyLayers pool)[i] →
      ∃ S : List (OracleGate q), S.length = i ∧ S.Nodup ∧
        (∀ h ∈ S, h ∈ pool ∧ h ≠ g ∧ ¬ Disjoint g.qubits h.qubits)
  | [], _, i, hi, _, _ => by simp at hi
  | a :: as, _, 0, _, _, _ =>
    ⟨[], rfl, List.nodup_nil, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | a :: as, hnd, i + 1, hi, g, hg => by
    have hlen : (greedyLayers (a :: as)).length =
        1 + (greedyLayers (extractGreedyLayer (a :: as) ∅).2).length := by
      rw [greedyLayers_cons]; simp [Nat.add_comm]
    have hi_rem : i < (greedyLayers (extractGreedyLayer (a :: as) ∅).2).length := by omega
    have hg_rem : g ∈ (greedyLayers (extractGreedyLayer (a :: as) ∅).2)[i] := by
      have hget : (greedyLayers (a :: as))[i + 1] =
          (greedyLayers (extractGreedyLayer (a :: as) ∅).2)[i] := by
        simp [greedyLayers_cons]
      rwa [hget] at hg
    have hnd2 := (extractGreedyLayer_nodup (a :: as) ∅ hnd).2
    rcases exists_conflicts_in_earlier_layers (extractGreedyLayer (a :: as) ∅).2 hnd2 i hi_rem g
      hg_rem with ⟨S, hSlen, hSnd, hSmem⟩
    have hg_in_rem : g ∈ (extractGreedyLayer (a :: as) ∅).2 :=
      (greedyLayers_flatten_perm _).mem_iff.mp
        (List.mem_flatten.mpr ⟨_, List.getElem_mem hi_rem, hg_rem⟩)
    rcases extractGreedyLayer_empty_rem_conflicts (a :: as) g hg_in_rem with ⟨w, hw1, hdisj_gw⟩
    have hdisj_12 := extractGreedyLayer_disjoint_lists (a :: as) ∅ hnd
    have hw_not_rem : w ∉ (extractGreedyLayer (a :: as) ∅).2 :=
      fun hw2 ↦ hdisj_12 hw1 hw2
    have hw_not_S : w ∉ S := fun hwS ↦ hw_not_rem (hSmem w hwS).1
    have hw_ne_g : w ≠ g := fun heq ↦ hw_not_rem (heq ▸ hg_in_rem)
    refine ⟨w :: S, by simp [hSlen], List.nodup_cons.mpr ⟨hw_not_S, hSnd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨(extractGreedyLayer_perm (a :: as) ∅).mem_iff.mp (List.mem_append_left _ hw1),
        hw_ne_g, hdisj_gw⟩
    · rcases hSmem x hx' with ⟨hx_rem, hx_ne, hx_disj⟩
      exact ⟨(extractGreedyLayer_perm (a :: as) ∅).mem_iff.mp (List.mem_append_right _ hx_rem),
        hx_ne, hx_disj⟩
termination_by pool => pool.length
decreasing_by
  exact Nat.lt_succ_of_le (extractGreedyLayer_cons_empty_length a as)

/-- Conflict-degree bound: if `pool` is duplicate-free and every gate `g ∈ pool` conflicts
(`¬ Disjoint g.qubits h.qubits`) with at most `Δ` other gates `h ∈ pool`, then
`(greedyLayers pool).length ≤ Δ + 1`. -/
theorem greedyLayers_length_le_of_conflict_bound {q : ℕ} (pool : List (OracleGate q))
    (hnd : pool.Nodup) (Δ : ℕ)
    (hbound : ∀ g ∈ pool,
      (pool.filter fun h ↦ decide (h ≠ g ∧ ¬ Disjoint g.qubits h.qubits)).length ≤ Δ) :
    (greedyLayers pool).length ≤ Δ + 1 := by
  by_cases hemp : (greedyLayers pool).length = 0
  · omega
  · have hpos : 0 < (greedyLayers pool).length := Nat.pos_of_ne_zero hemp
    set i := (greedyLayers pool).length - 1
    have hi : i < (greedyLayers pool).length := Nat.sub_lt hpos (by norm_num)
    have hne : (greedyLayers pool)[i] ≠ [] :=
      (greedyLayers_layers_spec pool _ (List.getElem_mem hi)).1
    rcases List.exists_mem_of_ne_nil _ hne with ⟨g, hg⟩
    have hg_pool : g ∈ pool :=
      (greedyLayers_flatten_perm pool).mem_iff.mp
        (List.mem_flatten.mpr ⟨_, List.getElem_mem hi, hg⟩)
    rcases exists_conflicts_in_earlier_layers pool hnd i hi g hg with ⟨S, hSlen, hSnd, hSmem⟩
    have hsub : S ⊆ pool.filter (fun h ↦ decide (h ≠ g ∧ ¬ Disjoint g.qubits h.qubits)) := by
      intro h hh
      rcases hSmem h hh with ⟨hmem, hne_g, hdisj⟩
      simp [List.mem_filter, hmem, hne_g, hdisj]
    have hle := (hSnd.length_le_of_subset hsub).trans (hbound g hg_pool)
    omega

private lemma finRange_pairwise_disjoint_blocks {n m : ℕ}
    (blocks : Fin m → List (OracleGate (n + m)))
    (hvar : ∀ j : Fin m, ∀ g ∈ blocks j, IsVarToAncillaMCX n m g)
    (hdisj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      ∀ g₁ ∈ blocks j₁, ∀ g₂ ∈ blocks j₂, Disjoint g₁.qubits g₂.qubits) :
    List.Pairwise (Function.onFun List.Disjoint blocks) (List.finRange m) := by
  have hpw : (List.finRange m).Pairwise (· ≠ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij hEq
    simp only [List.getElem_finRange] at hEq
    have hval := congrArg Fin.val hEq
    simp only [Fin.val_cast] at hval
    omega
  refine List.Pairwise.imp_of_mem ?_ hpw
  intro j₁ j₂ _ _ hne g hg₁ hg₂
  have hdj := hdisj j₁ j₂ hne g hg₁ g hg₂
  rw [Finset.disjoint_self_iff_empty] at hdj
  cases g with
  | mcz _ => exact False.elim (by simpa using hvar j₁ _ hg₁)
  | mcx c t ht =>
    simp only [OracleGate.qubits_mcx] at hdj
    exact Finset.insert_ne_empty t c hdj

/-- Exact `1 / m` parallelization factor (depth upper bound) for multi-ancilla Boolean equation
oracles: given `m ≥ 1` variable-to-ancilla `MCX` blocks `blocks : Fin m → List (OracleGate (n + m))`
acting on pairwise disjoint qubit sets across distinct `j : Fin m`, each duplicate-free of length
`P`, the concatenated circuit `allGates = (List.finRange m).flatMap blocks` has `m * P` gates,
while `greedyCompress allGates` achieves ASAP circuit depth at most `P = allGates.length / m`. -/
theorem greedyCompress_disjoint_blocks_depth {n m P : ℕ} (hm : 0 < m)
    (blocks : Fin m → List (OracleGate (n + m)))
    (hnd : ∀ j : Fin m, (blocks j).Nodup)
    (hlen : ∀ j : Fin m, (blocks j).length = P)
    (hvar : ∀ j : Fin m, ∀ g ∈ blocks j, IsVarToAncillaMCX n m g)
    (hdisj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      ∀ g₁ ∈ blocks j₁, ∀ g₂ ∈ blocks j₂, Disjoint g₁.qubits g₂.qubits) :
    let allGates := (List.finRange m).flatMap blocks
    allGates.length = m * P ∧
      circuitDepth (greedyCompress allGates) ≤ P ∧
      circuitDepth (greedyCompress allGates) ≤ allGates.length / m := by
  intro allGates
  have hall_len : allGates.length = m * P := by
    simp only [allGates, List.length_flatMap]
    have hsum : (List.map (fun a ↦ (blocks a).length) (List.finRange m)).sum =
        (List.map (fun _ : Fin m ↦ P) (List.finRange m)).sum := by
      congr 1; apply List.map_congr_left; intro j _; exact hlen j
    rw [hsum, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  have hdiv : allGates.length / m = P := by
    rw [hall_len, Nat.mul_div_right P hm]
  have hall_nd : allGates.Nodup :=
    List.nodup_flatMap.mpr ⟨fun j _ ↦ hnd j, finRange_pairwise_disjoint_blocks blocks hvar hdisj⟩
  have hpool_eq : (cancelAdjPairs (sortGates allGates)).Perm allGates := by
    refine (List.perm_ext_iff_of_nodup (nodup_cancelAdjPairs_sortGates allGates) hall_nd).mpr ?_
    intro g
    rw [mem_cancelAdjPairs_sortGates_iff]
    by_cases hg : g ∈ allGates
    · have hc1 : allGates.count g = 1 := List.count_eq_one_of_mem hall_nd hg
      simp [hg, hc1]
    · have hc0 : allGates.count g = 0 := List.count_eq_zero.mpr hg
      simp [hg, hc0]
  have hbound : ∀ g ∈ cancelAdjPairs (sortGates allGates),
      ((cancelAdjPairs (sortGates allGates)).filter
        fun h ↦ decide (h ≠ g ∧ ¬ Disjoint g.qubits h.qubits)).length + 1 ≤ P := by
    intro g hg
    have hg_all : g ∈ allGates := hpool_eq.subset hg
    rcases List.mem_flatMap.mp hg_all with ⟨j, _, hgj⟩
    have hsub : (cancelAdjPairs (sortGates allGates)).filter
        (fun h ↦ decide (h ≠ g ∧ ¬ Disjoint g.qubits h.qubits)) ⊆ (blocks j).erase g := by
      intro h hh
      simp only [List.mem_filter, decide_eq_true_eq] at hh
      have hh_all : h ∈ allGates := hpool_eq.subset hh.1
      rcases List.mem_flatMap.mp hh_all with ⟨k, _, hhk⟩
      have hkj : k = j := by
        by_contra hne
        exact hh.2.2 (hdisj j k (Ne.symm hne) g hgj h hhk)
      subst hkj
      exact (List.mem_erase_of_ne hh.2.1).mpr hhk
    have hnd_filt : ((cancelAdjPairs (sortGates allGates)).filter
        fun h ↦ decide (h ≠ g ∧ ¬ Disjoint g.qubits h.qubits)).Nodup :=
      (nodup_cancelAdjPairs_sortGates allGates).filter _
    have hle_erase := hnd_filt.length_le_of_subset hsub
    have h_erase_len : ((blocks j).erase g).length + 1 = P := by
      rw [List.length_erase_of_mem hgj, hlen j]
      have hpos : 0 < (blocks j).length := List.length_pos_of_mem hgj
      rw [hlen j] at hpos; omega
    omega
  have hlayers_le : (greedyLayers (cancelAdjPairs (sortGates allGates))).length ≤ P := by
    cases P with
    | zero =>
      have hlen0 : (cancelAdjPairs (sortGates allGates)).length = 0 := by
        rw [hpool_eq.length_eq, hall_len, mul_zero]
      have hnil := List.eq_nil_of_length_eq_zero hlen0
      rw [hnil, greedyLayers_nil]; exact le_rfl
    | succ P' =>
      refine greedyLayers_length_le_of_conflict_bound _ (nodup_cancelAdjPairs_sortGates allGates)
        P' fun g hg ↦ ?_
      have := hbound g hg
      omega
  have hdepth_le : circuitDepth (greedyCompress allGates) ≤ P :=
    (circuitDepth_greedyCompress_le_layers allGates).trans hlayers_le
  exact ⟨hall_len, hdepth_le, hdiv.symm ▸ hdepth_le⟩

/-- Sharpness of the `1 / m` parallelization bound: when every gate in `blocks ⟨0, hm⟩` touches
a fixed qubit `q₀`, `greedyCompress allGates` achieves exact ASAP depth
`P = allGates.length / m`. -/
theorem greedyCompress_disjoint_blocks_depth_eq {n m P : ℕ} (hm : 0 < m)
    (blocks : Fin m → List (OracleGate (n + m)))
    (hnd : ∀ j : Fin m, (blocks j).Nodup)
    (hlen : ∀ j : Fin m, (blocks j).length = P)
    (hvar : ∀ j : Fin m, ∀ g ∈ blocks j, IsVarToAncillaMCX n m g)
    (hdisj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      ∀ g₁ ∈ blocks j₁, ∀ g₂ ∈ blocks j₂, Disjoint g₁.qubits g₂.qubits)
    (q₀ : Fin (n + m)) (hq₀ : ∀ g ∈ blocks ⟨0, hm⟩, q₀ ∈ g.qubits) :
    let allGates := (List.finRange m).flatMap blocks
    circuitDepth (greedyCompress allGates) = P ∧
      circuitDepth (greedyCompress allGates) = allGates.length / m := by
  intro allGates
  have hmain := greedyCompress_disjoint_blocks_depth hm blocks hnd hlen hvar hdisj
  have hall_len : allGates.length = m * P := hmain.1
  have hdiv : allGates.length / m = P := by rw [hall_len, Nat.mul_div_right P hm]
  have hle : circuitDepth (greedyCompress allGates) ≤ P := hmain.2.1
  have h0_mem : blocks ⟨0, hm⟩ ⊆ greedyCompress allGates := by
    intro g hg
    rw [greedyCompress_def, (greedyLayers_flatten_perm _).mem_iff,
      mem_cancelAdjPairs_sortGates_iff]
    have hall_nd : allGates.Nodup :=
      List.nodup_flatMap.mpr ⟨fun j _ ↦ hnd j, finRange_pairwise_disjoint_blocks blocks hvar hdisj⟩
    have hg_all : g ∈ allGates := List.mem_flatMap.mpr ⟨⟨0, hm⟩, List.mem_finRange _, hg⟩
    rw [List.count_eq_one_of_mem hall_nd hg_all]
  have hge : P ≤ circuitDepth (greedyCompress allGates) := by
    have hsub : blocks ⟨0, hm⟩ ⊆
        (greedyCompress allGates).filter (fun g ↦ decide (q₀ ∈ g.qubits)) := by
      intro g hg
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨h0_mem hg, hq₀ g hg⟩
    have hcard := (hnd ⟨0, hm⟩).length_le_of_subset hsub
    rw [hlen ⟨0, hm⟩, ← List.countP_eq_length_filter] at hcard
    exact hcard.trans (countP_mem_qubits_le_circuitDepth (greedyCompress allGates) q₀)
  have heq : circuitDepth (greedyCompress allGates) = P := le_antisymm hle hge
  exact ⟨heq, heq.trans hdiv.symm⟩

/-! ### Segment-Wise Compression for Full Multi-Ancilla Oracles -/

/-- Computable Boolean decision predicate for `IsVarToAncillaMCX n m`. -/
def isVarToAncillaMCXBool (n m : ℕ) : OracleGate (n + m) → Bool
  | .mcx ctrls targ _ => decide ((∀ c ∈ ctrls, (c : ℕ) < n) ∧ n ≤ (targ : ℕ))
  | .mcz _ => false

theorem isVarToAncillaMCXBool_def (n m : ℕ) (g : OracleGate (n + m)) :
    isVarToAncillaMCXBool n m g = match g with
      | .mcx ctrls targ _ => decide ((∀ c ∈ ctrls, (c : ℕ) < n) ∧ n ≤ (targ : ℕ))
      | .mcz _ => false := by rfl

@[simp] theorem isVarToAncillaMCXBool_eq_true_iff (n m : ℕ) (g : OracleGate (n + m)) :
    isVarToAncillaMCXBool n m g = true ↔ IsVarToAncillaMCX n m g := by
  cases g <;> simp [isVarToAncillaMCXBool_def]

private lemma mem_takeWhile_of_mem {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ List.takeWhile p l → p x = true
  | [], _, h => by simp at h
  | a :: as, x, h => by
    rw [List.takeWhile_cons] at h
    split_ifs at h with hpa
    · rcases List.mem_cons.mp h with rfl | h'
      · exact hpa
      · exact mem_takeWhile_of_mem p as x h'
    · simp at h

private lemma dropWhile_cons_length_le {α : Type*} (p : α → Bool) (a : α) (as : List α)
    (hpa : p a = true) : (List.dropWhile p (a :: as)).length ≤ as.length := by
  rw [List.dropWhile_cons, ite_eq_left_iff.mpr fun hn ↦ absurd hpa hn]
  have hlen : (List.takeWhile p as).length + (List.dropWhile p as).length = as.length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  omega

/-- Segment-wise greedy compression for arbitrary circuits on `n + m` qubits: compresses each
maximal contiguous run of `IsVarToAncillaMCX n m` gates via `greedyCompress`, leaving separator
gates (such as ancilla-to-ancilla `MCX` and `MCZ` gates) in place. -/
def compressOracleSegments (n m : ℕ) :
    List (OracleGate (n + m)) → List (OracleGate (n + m))
  | [] => []
  | g :: gs =>
    if _hg : isVarToAncillaMCXBool n m g = true then
      let seg := List.takeWhile (isVarToAncillaMCXBool n m) (g :: gs)
      let rest := List.dropWhile (isVarToAncillaMCXBool n m) (g :: gs)
      greedyCompress seg ++ compressOracleSegments n m rest
    else
      g :: compressOracleSegments n m gs
termination_by c => c.length
decreasing_by
  · exact Nat.lt_succ_of_le (dropWhile_cons_length_le (isVarToAncillaMCXBool n m) g gs _hg)
  · simp

/-- `compressOracleSegments` preserves the exact unitary semantics `evalCircuit c` for every
circuit `c : List (OracleGate (n + m))`. -/
theorem evalCircuit_compressOracleSegments (n m : ℕ) (c : List (OracleGate (n + m))) :
    evalCircuit (compressOracleSegments n m c) = evalCircuit c := by
  match c with
  | [] => simp [compressOracleSegments]
  | g :: gs =>
    rw [compressOracleSegments]
    split_ifs with hg
    · dsimp only
      set seg := List.takeWhile (isVarToAncillaMCXBool n m) (g :: gs)
      set rest := List.dropWhile (isVarToAncillaMCXBool n m) (g :: gs)
      have hsplit : seg ++ rest = g :: gs := List.takeWhile_append_dropWhile
      have hvar : ∀ x ∈ seg, IsVarToAncillaMCX n m x := fun x hx ↦
        (isVarToAncillaMCXBool_eq_true_iff n m x).mp (mem_takeWhile_of_mem _ _ _ hx)
      rw [evalCircuit_append, evalCircuit_greedyCompress seg hvar,
        evalCircuit_compressOracleSegments n m rest, ← evalCircuit_append, hsplit]
    · simp only [evalCircuit_cons, evalCircuit_compressOracleSegments n m gs]
termination_by c.length
decreasing_by
  · exact Nat.lt_succ_of_le (dropWhile_cons_length_le (isVarToAncillaMCXBool n m) g gs hg)
  · simp

/-- `compressOracleSegments` never increases the total gate count. -/
theorem length_compressOracleSegments_le (n m : ℕ) (c : List (OracleGate (n + m))) :
    (compressOracleSegments n m c).length ≤ c.length := by
  match c with
  | [] => simp [compressOracleSegments]
  | g :: gs =>
    rw [compressOracleSegments]
    split_ifs with hg
    · dsimp only
      set seg := List.takeWhile (isVarToAncillaMCXBool n m) (g :: gs)
      set rest := List.dropWhile (isVarToAncillaMCXBool n m) (g :: gs)
      have hsplit : seg ++ rest = g :: gs := List.takeWhile_append_dropWhile
      have hlen : seg.length + rest.length = (g :: gs).length := by
        rw [← List.length_append, hsplit]
      rw [List.length_append]
      have h1 := greedyCompress_length_le seg
      have h2 := length_compressOracleSegments_le n m rest
      omega
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (length_compressOracleSegments_le n m gs)
termination_by c.length
decreasing_by
  · exact Nat.lt_succ_of_le (dropWhile_cons_length_le (isVarToAncillaMCXBool n m) g gs hg)
  · simp

/-! ### Figure 11 Verification (`\label{fig:rearrange-example}`) -/

/-- Left-hand `MCX` gate on ancillae `{a₁, a₂, a₃} → a₄` flanking the 4-variable, 4-ancilla
oracle fragment. -/
def fig11LeftMCX : OracleGate (4 + 4) :=
  OracleGate.mcx ({4, 5, 6} : Finset (Fin 8)) 7 (by decide)

/-- Right-hand `MCX` gate on ancillae `{a₁, a₂} → a₃` flanking the 4-variable, 4-ancilla oracle
fragment. -/
def fig11RightMCX : OracleGate (4 + 4) :=
  OracleGate.mcx ({4, 5} : Finset (Fin 8)) 6 (by decide)

/-- The 15 elementary `CNOT`/`MCX` gates inside the expanded 4-variable, 4-ancilla oracle
subcircuit fragment. -/
def fig11ExpandedBox : List (OracleGate (4 + 4)) :=
  [OracleGate.mcx ({0, 1} : Finset (Fin 8)) 4 (by decide),
   OracleGate.mcx ({1, 2} : Finset (Fin 8)) 4 (by decide),
   OracleGate.mcx ({1} : Finset (Fin 8)) 4 (by decide),
   OracleGate.mcx ({3} : Finset (Fin 8)) 4 (by decide),
   OracleGate.mcx ({0, 2} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({2, 3} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({0, 1} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({0} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({1, 3} : Finset (Fin 8)) 6 (by decide),
   OracleGate.mcx ({0, 3} : Finset (Fin 8)) 6 (by decide),
   OracleGate.mcx ({1, 2} : Finset (Fin 8)) 6 (by decide),
   OracleGate.mcx ({0} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({0, 3} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({1, 2} : Finset (Fin 8)) 4 (by decide),
   OracleGate.mcx ({2, 3} : Finset (Fin 8)) 4 (by decide)]

/-- The 13 rearranged elementary `CNOT`/`MCX` gates obtained after canceling one `{1, 2} → 4`
pair and parallelizing the 4-variable, 4-ancilla fragment. -/
def fig11AfterBox : List (OracleGate (4 + 4)) :=
  [OracleGate.mcx ({0, 1} : Finset (Fin 8)) 4 (by decide),
   OracleGate.mcx ({2, 3} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({0} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({1} : Finset (Fin 8)) 4 (by decide),
   OracleGate.mcx ({0, 2} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({3} : Finset (Fin 8)) 4 (by decide),
   OracleGate.mcx ({0, 1} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({1, 3} : Finset (Fin 8)) 6 (by decide),
   OracleGate.mcx ({0} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({0, 3} : Finset (Fin 8)) 6 (by decide),
   OracleGate.mcx ({1, 2} : Finset (Fin 8)) 6 (by decide),
   OracleGate.mcx ({0, 3} : Finset (Fin 8)) 5 (by decide),
   OracleGate.mcx ({2, 3} : Finset (Fin 8)) 4 (by decide)]

theorem fig11ExpandedBox_isVarToAncillaMCX :
    ∀ g ∈ fig11ExpandedBox, IsVarToAncillaMCX 4 4 g := by
  intro g hg
  exact (isVarToAncillaMCXBool_eq_true_iff 4 4 g).mp
    (List.all_eq_true.mp (by decide : fig11ExpandedBox.all (isVarToAncillaMCXBool 4 4) = true)
      g hg)

private lemma stepWireTimes_eq_finList8 (t : Fin 8 → ℕ) (g : OracleGate 8) :
    stepWireTimes t g = fun i ↦
      if i ∈ g.qubits then
        (List.finRange 8).foldl (fun acc j ↦ if j ∈ g.qubits then max acc (t j) else acc) 0 + 1
      else t i := by
  have hmem : ∀ (xs : List (Fin 8)) (init : ℕ) (j : Fin 8),
      j ∈ xs → j ∈ g.qubits →
      t j ≤ xs.foldl (fun acc k ↦ if k ∈ g.qubits then max acc (t k) else acc) init := by
    intro xs
    induction xs with
    | nil => intro init j hj _; simp at hj
    | cons x xs ih =>
      intro init j hj hjq
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hj with rfl | hj'
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hjq hn]
        have hmon : ∀ (ys : List (Fin 8)) (a b : ℕ), a ≤ b →
            a ≤ ys.foldl (fun acc k ↦ if k ∈ g.qubits then max acc (t k) else acc) b := by
          intro ys
          induction ys with
          | nil => intro a b hab; exact hab
          | cons y ys ihy =>
            intro a b hab
            rw [List.foldl_cons]
            split_ifs
            · exact ihy _ _ (hab.trans (le_max_left _ _))
            · exact ihy _ _ hab
        exact hmon xs (t j) (max init (t j)) (le_max_right _ _)
      · exact ih _ j hj' hjq
  have hle : ∀ (xs : List (Fin 8)) (init : ℕ),
      xs.foldl (fun acc k ↦ if k ∈ g.qubits then max acc (t k) else acc) init ≤
        max init (g.qubits.sup t) := by
    intro xs
    induction xs with
    | nil => intro init; exact le_max_left _ _
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      split_ifs with hx
      · exact max_le (max_le (le_max_left _ _) ((Finset.le_sup hx).trans (le_max_right _ _)))
          (le_max_right _ _)
      · exact le_rfl
  have hsup : g.qubits.sup t =
      (List.finRange 8).foldl (fun acc j ↦ if j ∈ g.qubits then max acc (t j) else acc) 0 := by
    refine le_antisymm (Finset.sup_le fun j hj ↦ hmem (List.finRange 8) 0 j
      (List.mem_finRange j) hj) (by simpa using hle (List.finRange 8) 0)
  ext i
  rw [stepWireTimes_apply, hsup]

private lemma circuitDepth_eq_foldl8 (gs : List (OracleGate 8)) :
    circuitDepth gs =
      (List.finRange 8).foldl (fun acc i ↦ max acc (wireTimes gs i)) 0 := by
  have hmem : ∀ (xs : List (Fin 8)) (init : ℕ) (j : Fin 8),
      j ∈ xs → wireTimes gs j ≤ xs.foldl (fun acc k ↦ max acc (wireTimes gs k)) init := by
    intro xs
    induction xs with
    | nil => intro init j hj; simp at hj
    | cons x xs ih =>
      intro init j hj
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hj with rfl | hj'
      · have hmon : ∀ (ys : List (Fin 8)) (a b : ℕ), a ≤ b →
            a ≤ ys.foldl (fun acc k ↦ max acc (wireTimes gs k)) b := by
          intro ys
          induction ys with
          | nil => intro a b hab; exact hab
          | cons y ys ihy =>
            intro a b hab; rw [List.foldl_cons]; exact ihy _ _ (hab.trans (le_max_left _ _))
        exact hmon xs (wireTimes gs j) (max init (wireTimes gs j)) (le_max_right _ _)
      · exact ih _ j hj'
  have hle : ∀ (xs : List (Fin 8)) (init : ℕ),
      xs.foldl (fun acc k ↦ max acc (wireTimes gs k)) init ≤ max init (circuitDepth gs) := by
    intro xs
    induction xs with
    | nil => intro init; exact le_max_left _ _
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      exact max_le (max_le (le_max_left _ _) ((wireTimes_le_circuitDepth gs x).trans
        (le_max_right _ _))) (le_max_right _ _)
  rw [circuitDepth_def]
  exact le_antisymm (Finset.sup_le fun i _ ↦ hmem (List.finRange 8) 0 i (List.mem_finRange i))
    (by simpa [circuitDepth_def] using hle (List.finRange 8) 0)

private lemma stepWireTimes_eq_match (t : Fin 8 → ℕ) (g : OracleGate 8) :
    stepWireTimes t g =
      let s := (List.finRange 8).filter (fun i ↦ decide (i ∈ g.qubits))
      let m := s.foldl (fun acc j ↦ max acc (t j)) 0
      fun i ↦ if i ∈ s then m + 1 else t i := by
  have hfold : ∀ (xs : List (Fin 8)) (init : ℕ),
      (xs.filter fun i ↦ decide (i ∈ g.qubits)).foldl (fun acc j ↦ max acc (t j)) init =
        xs.foldl (fun acc j ↦ if j ∈ g.qubits then max acc (t j) else acc) init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x xs ih =>
      intro init
      rw [List.filter_cons, List.foldl_cons]
      by_cases hx : x ∈ g.qubits
      · simp [hx, ih]
      · simp [hx, ih]
  rw [stepWireTimes_eq_finList8]
  ext i
  have himem : (i ∈ (List.finRange 8).filter (fun j ↦ decide (j ∈ g.qubits))) ↔ i ∈ g.qubits := by
    simp [List.mem_finRange]
  simp only [himem, hfold]

private def localQubits {q : ℕ} : OracleGate q → Finset (Fin q)
  | .mcx ctrls targ _ => insert targ ctrls
  | .mcz qs => qs

private lemma localQubits_eq {q : ℕ} (g : OracleGate q) : localQubits g = g.qubits := by
  cases g <;> simp [localQubits]

private def localStepWireTimes (t : Fin 8 → ℕ) (g : OracleGate 8) : Fin 8 → ℕ :=
  let s := (List.finRange 8).filter (fun i ↦ decide (i ∈ localQubits g))
  let m := s.foldl (fun acc j ↦ max acc (t j)) 0
  fun i ↦ if i ∈ s then m + 1 else t i

private lemma localStepWireTimes_eq (t : Fin 8 → ℕ) (g : OracleGate 8) :
    localStepWireTimes t g = stepWireTimes t g := by
  rw [stepWireTimes_eq_match]; simp [localStepWireTimes, localQubits_eq]

private def localCircuitDepth (gs : List (OracleGate 8)) : ℕ :=
  let wt := gs.foldl localStepWireTimes (fun _ ↦ 0)
  (List.finRange 8).foldl (fun acc i ↦ max acc (wt i)) 0

private lemma localCircuitDepth_eq (gs : List (OracleGate 8)) :
    localCircuitDepth gs = circuitDepth gs := by
  rw [circuitDepth_eq_foldl8, wireTimes_def]
  have hwt : gs.foldl localStepWireTimes (fun _ ↦ 0) = gs.foldl stepWireTimes (fun _ ↦ 0) := by
    congr 1; funext t g; exact localStepWireTimes_eq t g
  dsimp [localCircuitDepth]; rw [hwt]

private def localGateQubitList {q : ℕ} (g : OracleGate q) : List ℕ :=
  ((List.finRange q).filter (fun i ↦ decide (i ∈ localQubits g))).map Fin.val

private lemma localGateQubitList_eq {q : ℕ} (g : OracleGate q) :
    localGateQubitList g = gateQubitList g := by
  simp [localGateQubitList, gateQubitList_def, localQubits_eq]

private def localGateSortKey {q : ℕ} (g : OracleGate q) : List ℕ ×ₗ Bool ×ₗ ℕ :=
  match g with
  | .mcx _ targ _ => toLex (localGateQubitList g, toLex (false, (targ : ℕ)))
  | .mcz _ => toLex (localGateQubitList g, toLex (true, 0))

private lemma localGateSortKey_eq {q : ℕ} (g : OracleGate q) :
    localGateSortKey g = gateSortKey g := by
  cases g <;> simp [localGateSortKey, gateSortKey_def, localGateQubitList_eq]

private def localInsertGate {q : ℕ} (g : OracleGate q) :
    List (OracleGate q) → List (OracleGate q)
  | [] => [g]
  | h :: hs =>
    if decide (localGateSortKey g ≤ localGateSortKey h) then g :: h :: hs
    else h :: localInsertGate g hs

private lemma localInsertGate_perm {q : ℕ} (g : OracleGate q) (gs : List (OracleGate q)) :
    (localInsertGate g gs).Perm (g :: gs) := by
  induction gs with
  | nil => rfl
  | cons h hs ih =>
    rw [localInsertGate]
    split_ifs
    · rfl
    · exact (List.Perm.cons h ih).trans (List.Perm.swap g h hs)

private lemma localInsertGate_pairwise {q : ℕ} (g : OracleGate q) :
    ∀ (gs : List (OracleGate q)),
      gs.Pairwise (fun a b ↦ gateSortKey a ≤ gateSortKey b) →
      (localInsertGate g gs).Pairwise (fun a b ↦ gateSortKey a ≤ gateSortKey b)
  | [], _ => List.pairwise_singleton _ _
  | h :: hs, hpw => by
    rw [localInsertGate]
    split_ifs with hle
    · rw [decide_eq_true_eq, localGateSortKey_eq, localGateSortKey_eq] at hle
      have hrel := List.pairwise_cons.mp hpw
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hpw⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hle
      · exact hle.trans (hrel.1 z hzs)
    · rw [decide_eq_true_eq, localGateSortKey_eq, localGateSortKey_eq] at hle
      have hgt : gateSortKey h ≤ gateSortKey g := le_of_not_ge hle
      have hrel := List.pairwise_cons.mp hpw
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, localInsertGate_pairwise g hs hrel.2⟩
      have hz' := (localInsertGate_perm g hs).mem_iff.mp hz
      rcases List.mem_cons.mp hz' with rfl | hzs
      · exact hgt
      · exact hrel.1 z hzs

private def localSortGates {q : ℕ} : List (OracleGate q) → List (OracleGate q)
  | [] => []
  | g :: gs => localInsertGate g (localSortGates gs)

private lemma localSortGates_perm {q : ℕ} (gs : List (OracleGate q)) :
    (localSortGates gs).Perm gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [localSortGates]
    exact (localInsertGate_perm g _).trans (List.Perm.cons g ih)

private lemma localSortGates_pairwise {q : ℕ} (gs : List (OracleGate q)) :
    (localSortGates gs).Pairwise (fun a b ↦ gateSortKey a ≤ gateSortKey b) := by
  induction gs with
  | nil => exact List.Pairwise.nil
  | cons g gs ih =>
    rw [localSortGates]
    exact localInsertGate_pairwise g _ ih

private lemma localSortGates_eq {q : ℕ} (gs : List (OracleGate q)) :
    localSortGates gs = sortGates gs := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ gateSortKey_injective (le_antisymm h1 h2))
    (localSortGates_pairwise gs) (sortGates_pairwise gs)
    ((localSortGates_perm gs).trans (sortGates_perm gs).symm)

private def localCancelAdjPairs {q : ℕ} : ℕ → List (OracleGate q) → List (OracleGate q)
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, x :: y :: xs =>
    if decide (localGateSortKey x = localGateSortKey y) then localCancelAdjPairs fuel xs
    else x :: localCancelAdjPairs fuel (y :: xs)

private lemma localCancelAdjPairs_eq {q : ℕ} :
    ∀ (fuel : ℕ) (l : List (OracleGate q)), l.length ≤ fuel →
      localCancelAdjPairs fuel l = cancelAdjPairs l
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | _ + 1, [x], _ => rfl
  | fuel + 1, x :: y :: xs, h => by
    rw [localCancelAdjPairs, cancelAdjPairs_cons_cons]
    have hiff : decide (localGateSortKey x = localGateSortKey y) = true ↔ x = y := by
      rw [decide_eq_true_eq, localGateSortKey_eq, localGateSortKey_eq]
      exact ⟨fun heq ↦ gateSortKey_injective heq, fun heq ↦ congrArg gateSortKey heq⟩
    by_cases hxy : x = y
    · have ht : decide (localGateSortKey x = localGateSortKey y) = true := hiff.mpr hxy
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd ht hn, ite_eq_left_iff.mpr fun hn ↦ absurd hxy hn]
      exact localCancelAdjPairs_eq fuel xs (by simp only [List.length_cons] at h; omega)
    · have hf : decide (localGateSortKey x = localGateSortKey y) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hxy (hiff.mp ht)
      rw [ite_eq_right_iff.mpr fun hn ↦ by simp [hf] at hn,
        ite_eq_right_iff.mpr fun hn ↦ absurd hn hxy]
      congr 1
      exact localCancelAdjPairs_eq fuel (y :: xs) (by simp only [List.length_cons] at h ⊢; omega)

private def localExtractGreedyLayer {q : ℕ} :
    List (OracleGate q) → Finset (Fin q) → List (OracleGate q) × List (OracleGate q)
  | [], _ => ([], [])
  | g :: gs, used =>
    if Disjoint (localQubits g) used then
      let res := localExtractGreedyLayer gs (localQubits g ∪ used)
      (g :: res.1, res.2)
    else
      let res := localExtractGreedyLayer gs used
      (res.1, g :: res.2)

private lemma localExtractGreedyLayer_eq {q : ℕ} (pool : List (OracleGate q))
    (used : Finset (Fin q)) :
    localExtractGreedyLayer pool used = extractGreedyLayer pool used := by
  induction pool generalizing used with
  | nil => rfl
  | cons g gs ih =>
    rw [localExtractGreedyLayer, extractGreedyLayer_cons, localQubits_eq]
    split_ifs <;> simp [ih]

private def localGreedyLayers {q : ℕ} :
    ℕ → List (OracleGate q) → List (List (OracleGate q))
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, g :: gs =>
    let res := localExtractGreedyLayer (g :: gs) ∅
    res.1 :: localGreedyLayers fuel res.2

private lemma localGreedyLayers_eq {q : ℕ} :
    ∀ (fuel : ℕ) (pool : List (OracleGate q)), pool.length ≤ fuel →
      localGreedyLayers fuel pool = greedyLayers pool
  | 0, [], _ => by rw [localGreedyLayers, greedyLayers_nil]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by rw [localGreedyLayers, greedyLayers_nil]
  | fuel + 1, g :: gs, h => by
    rw [localGreedyLayers, greedyLayers_cons]
    dsimp only
    rw [localExtractGreedyLayer_eq]
    have hrem : (extractGreedyLayer (g :: gs) ∅).2.length ≤ fuel := by
      have h1 := extractGreedyLayer_cons_empty_length g gs
      simp only [List.length_cons] at h
      omega
    rw [localGreedyLayers_eq fuel _ hrem]

private def localGreedyCompress {q : ℕ} (gs : List (OracleGate q)) : List (OracleGate q) :=
  (localGreedyLayers gs.length (localCancelAdjPairs gs.length (localSortGates gs))).flatten

private lemma localGreedyCompress_eq {q : ℕ} (gs : List (OracleGate q)) :
    localGreedyCompress gs = greedyCompress gs := by
  have h1 : (localSortGates gs).length ≤ gs.length := by
    rw [localSortGates_eq]; exact (sortGates_perm gs).length_eq.le
  have hc : localCancelAdjPairs gs.length (localSortGates gs) =
      cancelAdjPairs (sortGates gs) := by
    rw [localCancelAdjPairs_eq gs.length _ h1, localSortGates_eq]
  have h2 : (cancelAdjPairs (sortGates gs)).length ≤ gs.length :=
    (cancelAdjPairs_length_le _).trans (sortGates_perm gs).length_eq.le
  rw [localGreedyCompress, greedyCompress_def, hc, localGreedyLayers_eq gs.length _ h2]

/-- The rearranged circuit `fig11AfterBox` is unitarily equivalent to `fig11ExpandedBox` (via
`mcx {1, 2} 4` self-cancellation and permutation of the remaining 13 `IsVarToAncillaMCX` gates). -/
theorem evalCircuit_fig11AfterBox :
    evalCircuit fig11AfterBox = evalCircuit fig11ExpandedBox := by
  let gDup := OracleGate.mcx ({1, 2} : Finset (Fin 8)) 4 (by decide)
  let cPair : List (OracleGate (4 + 4)) := [gDup, gDup]
  have hvar_after : ∀ g ∈ cPair ++ fig11AfterBox, IsVarToAncillaMCX 4 4 g := by
    intro g hg
    exact (isVarToAncillaMCXBool_eq_true_iff 4 4 g).mp
      (List.all_eq_true.mp
        (by decide : (cPair ++ fig11AfterBox).all (isVarToAncillaMCXBool 4 4) = true) g hg)
  have hperm : (cPair ++ fig11AfterBox).Perm fig11ExpandedBox := by
    let g0 := OracleGate.mcx ({0, 1} : Finset (Fin 8)) 4 (by decide)
    let g1 := OracleGate.mcx ({1, 2} : Finset (Fin 8)) 4 (by decide)
    let g2 := OracleGate.mcx ({1} : Finset (Fin 8)) 4 (by decide)
    let g3 := OracleGate.mcx ({3} : Finset (Fin 8)) 4 (by decide)
    let g4 := OracleGate.mcx ({0, 2} : Finset (Fin 8)) 5 (by decide)
    let g5 := OracleGate.mcx ({2, 3} : Finset (Fin 8)) 5 (by decide)
    let g6 := OracleGate.mcx ({0, 1} : Finset (Fin 8)) 5 (by decide)
    let g7 := OracleGate.mcx ({0} : Finset (Fin 8)) 5 (by decide)
    let g8 := OracleGate.mcx ({1, 3} : Finset (Fin 8)) 6 (by decide)
    let g9 := OracleGate.mcx ({0, 3} : Finset (Fin 8)) 6 (by decide)
    let g10 := OracleGate.mcx ({1, 2} : Finset (Fin 8)) 6 (by decide)
    let g12 := OracleGate.mcx ({0, 3} : Finset (Fin 8)) 5 (by decide)
    let g14 := OracleGate.mcx ({2, 3} : Finset (Fin 8)) 4 (by decide)
    let arr : Fin 13 → OracleGate (4 + 4) :=
      ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g12, g14]
    have hL1 : cPair ++ fig11AfterBox =
        ([1, 1, 0, 5, 7, 2, 4, 3, 6, 8, 7, 9, 10, 11, 12] : List (Fin 13)).map arr := rfl
    have hL2 : fig11ExpandedBox =
        ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 7, 11, 1, 12] : List (Fin 13)).map arr := rfl
    have hidx : ([1, 1, 0, 5, 7, 2, 4, 3, 6, 8, 7, 9, 10, 11, 12] : List (Fin 13)).Perm
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 7, 11, 1, 12] := by
      rw [List.perm_iff_count]
      intro a
      fin_cases a <;> decide
    rw [hL1, hL2]
    exact hidx.map arr
  have heval_perm : evalCircuit (cPair ++ fig11AfterBox) = evalCircuit fig11ExpandedBox :=
    evalCircuit_perm_of_isVarToAncillaMCX hperm hvar_after
  rw [← heval_perm, evalCircuit_append]
  have hcancel : evalCircuit cPair = LinearIsometryEquiv.refl ℂ (QubitSpace (4 + 4)) := by
    apply LinearIsometryEquiv.ext; intro v
    simp [cPair, evalCircuit_nil, gDup.eval_self]
  rw [hcancel, LinearIsometryEquiv.refl_trans]

/-- Greedy compression (`greedyCompress fig11ExpandedBox`) preserves the unitary semantics of
`fig11ExpandedBox`. -/
theorem evalCircuit_greedyCompress_fig11ExpandedBox :
    evalCircuit (greedyCompress fig11ExpandedBox) = evalCircuit fig11ExpandedBox :=
  evalCircuit_greedyCompress fig11ExpandedBox fig11ExpandedBox_isVarToAncillaMCX

/-- Exact gate counts and ASAP circuit depths for the 4-variable, 4-ancilla oracle fragment: the
expanded box has depth `11` (`12` with `fig11LeftMCX`), `fig11AfterBox` achieves depth `8`, and
`greedyCompress fig11ExpandedBox` additionally cancels `{0} → 5` to leave `11` gates of ASAP depth
`6`. -/
theorem fig11_depths :
    circuitDepth fig11ExpandedBox = 11 ∧
      circuitDepth (fig11LeftMCX :: fig11ExpandedBox) = 12 ∧
      circuitDepth fig11AfterBox = 8 ∧
      (greedyCompress fig11ExpandedBox).length = 11 ∧
      circuitDepth (greedyCompress fig11ExpandedBox) = 6 := by
  simp only [← localCircuitDepth_eq, ← localGreedyCompress_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Papers.arxiv_2310_05013
