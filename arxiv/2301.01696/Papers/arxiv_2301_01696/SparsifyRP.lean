module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Complexity.FineGrained.Sparsification
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification

/-!
# One-Sided `RP` Algorithmic Sparsification

This module proves `not_rETH_of_rp_threeSAT_length`: any subexponential-in-clauses one-sided `RP`
solver for `ThreeSAT` with fixed seed-reading degree lifts to a subexponential-in-variables `RP`
solver via depth-first traversal of the Impagliazzo–Paturi–Zane sparsification tree with a single
shared random seed, contradicting `rETH` via `rSatExponent_le_rpSatExponent`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification
  Turing.MultiTapeTM PromiseProblem

/-! ### 3. One-Sided `RP` Algorithmic Sparsification -/

section SparsifyRP

open ClauseSet.Sparsification (threshold base one_le_threshold BranchingRule)

/-- State for depth-first sparsification with a single shared random seed `w`. -/
private abbrev RPState : Type := (List (CNF ℕ) × Bool) × List Bool

private abbrev encRPState : RPState ↪ List Bool :=
  encPair (encPair (encList encCNF) encBool) encBits

/-- One step of depth-first sparsification carrying a fixed shared seed `w`. -/
private def rpStep (K α : ℕ) (V : CNF ℕ × List Bool → Bool) (s : RPState) : RPState :=
  if s.1.1.isEmpty then s
  else if isSparse (threshold K α) K (s.1.1.headD []) then
    ((s.1.1.tail, s.1.2 || V (s.1.1.headD [], s.2)), s.2)
  else
    ((next (threshold K α) K (s.1.1.headD []) false ::
      next (threshold K α) K (s.1.1.headD []) true :: s.1.1.tail, s.1.2), s.2)

private theorem rpStep_eq_step (K α : ℕ) (V : CNF ℕ × List Bool → Bool)
    (st : List (CNF ℕ) × Bool) (w : List Bool) :
    rpStep K α V (st, w) = (Sparsify.step K α (fun ψ => V (ψ, w)) st, w) := by
  unfold rpStep Sparsify.step
  split_ifs <;> rfl

private theorem iterate_rpStep_eq_step (K α : ℕ) (V : CNF ℕ × List Bool → Bool) (n : ℕ)
    (st : List (CNF ℕ) × Bool) (w : List Bool) :
    (rpStep K α V)^[n] (st, w) = ((Sparsify.step K α (fun ψ => V (ψ, w)))^[n] st, w) := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rpStep_eq_step, ih]

/-- Shared-seed sparsification search for width `k = 3`. -/
private def rpSearch (K α k M : ℕ) (V : CNF ℕ × List Bool → Bool) (p : CNF ℕ × List Bool) : Bool :=
  p.1.all (fun c => decide (c.length ≤ k)) &&
    ((rpStep K α V)^[Sparsify.rounds M p.1] (([Sparsify.root k p.1], false), p.2)).1.2

private abbrev rpRule {K α : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) :
    BranchingRule (threshold K α) ℕ {ψ : CNF ℕ // Normalized K ψ} :=
  CNF.Sparsification.rule (one_le_threshold hK hα) K

private theorem rp_normalized_root {K k : ℕ} (hkK : k ≤ K) (φ : CNF ℕ) :
    Normalized K (Sparsify.root k φ) := by
  unfold Sparsify.root
  split_ifs with h
  · simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact normalized_normalize fun C hC => (h C hC).trans hkK
  · exact ⟨by simp, by simp, by simp, by simp [CNF.toClauseSet, ClauseSet.Sparsification.Reduced]⟩

private def rpRootState {K k : ℕ} (hkK : k ≤ K) (φ : CNF ℕ) : {ψ : CNF ℕ // Normalized K ψ} :=
  ⟨Sparsify.root k φ, rp_normalized_root hkK φ⟩

private theorem rp_exists_of_mem_root {k : ℕ} {φ : CNF ℕ} {C : Clause ℕ}
    (hC : C ∈ Sparsify.root k φ) : ∃ D ∈ φ, C.toFinset = D.toFinset := by
  unfold Sparsify.root at hC
  split_ifs at hC
  · have hsub : List.Sublist (normalize φ) (φ.map dedup) :=
      (reduce_sublist _).trans (dedupClauses_sublist _)
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp (hsub.subset hC)
    exact ⟨D, hD, toFinset_dedup D⟩
  · simp at hC

private theorem rp_length_root_le (k : ℕ) (φ : CNF ℕ) : (Sparsify.root k φ).length ≤ φ.length := by
  unfold Sparsify.root
  split_ifs
  · exact ((reduce_sublist _).trans (dedupClauses_sublist _)).length_le.trans
      (List.length_map _).le
  · exact Nat.zero_le _

private theorem rp_mem_vars_of_mem_root {k : ℕ} {φ : CNF ℕ} :
    ∀ C ∈ (Sparsify.root k φ).toClauseSet, ∀ l ∈ C, l.1 ∈ φ.vars.toFinset := by
  intro C hC l hl
  obtain ⟨C', hC', rfl⟩ := mem_toClauseSet.mp hC
  obtain ⟨D, hD, hDeq⟩ := rp_exists_of_mem_root hC'
  rw [hDeq, List.mem_toFinset] at hl
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨D, hD, hl⟩, rfl⟩)

private theorem rp_exists_of_mem_walk {K α k : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (hkK : k ≤ K)
    {φ : CNF ℕ} {w : List Bool}
    (hw : (rpRule hK hα).tree.IsNodeWord (rpRootState hkK φ) w)
    {C : Clause ℕ} (hC : C ∈ ((rpRule hK hα).tree.walk (rpRootState hkK φ) w).1) :
    ∃ D ∈ φ, C.toFinset ⊆ D.toFinset := by
  obtain ⟨D', hD', hCD'⟩ := BranchingRule.refines_walk (one_le_threshold hK hα) hw
    C.toFinset (mem_toClauseSet.mpr ⟨C, hC, rfl⟩)
  obtain ⟨D'', hD'', rfl⟩ := mem_toClauseSet.mp hD'
  obtain ⟨D, hD, hDeq⟩ := rp_exists_of_mem_root hD''
  exact ⟨D, hD, hDeq ▸ hCD'⟩

private theorem rp_length_walk_le {K α k : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (hkK : k ≤ K)
    {φ : CNF ℕ} {w : List Bool}
    (hw : (rpRule hK hα).tree.IsNodeWord (rpRootState hkK φ) w) :
    ((rpRule hK hα).tree.walk (rpRootState hkK φ) w).1.length ≤
      φ.length + φ.numVars * (K * base K α ^ (2 * K)) := by
  have h : (((rpRule hK hα).tree.walk (rpRootState hkK φ) w).1.toClauseSet).card ≤
      (rpRootState hkK φ).1.toClauseSet.card + φ.vars.toFinset.card * (K * base K α ^ (2 * K)) :=
    BranchingRule.card_walk_le hK hα (rpRootState hkK φ).2.reduced
      (rpRootState hkK φ).2.card_le φ.vars.toFinset rp_mem_vars_of_mem_root hw
  rw [Normalized.card_toClauseSet ((rpRule hK hα).tree.walk (rpRootState hkK φ) w).2] at h
  refine h.trans (Nat.add_le_add_right ?_ _)
  rw [Normalized.card_toClauseSet (rpRootState hkK φ).2]
  exact rp_length_root_le k φ

private theorem rp_length_walk_le_of_isSparse {K α k : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (hkK : k ≤ K)
    {φ : CNF ℕ} {w : List Bool}
    (hw : (rpRule hK hα).tree.IsNodeWord (rpRootState hkK φ) w)
    (hs : isSparse (threshold K α) K ((rpRule hK hα).tree.walk (rpRootState hkK φ) w).1 = true) :
    ((rpRule hK hα).tree.walk (rpRootState hkK φ) w).1.length ≤
      Sparsify.occBound K α * φ.numVars + 1 := by
  let ψ := (rpRule hK hα).tree.walk (rpRootState hkK φ) w
  have hsparse := (isSparse_eq_true_iff (one_le_threshold hK hα) ψ.2).mp hs
  rw [← Normalized.card_toClauseSet ψ.2]
  refine ClauseSet.Sparsification.card_le_of_sparse (one_le_threshold hK hα) hsparse ψ.2.card_le
    φ.vars.toFinset fun C' hC' l hl => ?_
  obtain ⟨C, hC, rfl⟩ := mem_toClauseSet.mp hC'
  obtain ⟨D, hD, hCD⟩ := rp_exists_of_mem_walk hK hα hkK hw hC
  have hl' := List.mem_toFinset.mp (hCD hl)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨D, hD, hl'⟩, rfl⟩)

private theorem rp_width_le_of_mem_walk {K α k : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (hkK : k ≤ K)
    {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k) {w : List Bool}
    (hw : (rpRule hK hα).tree.IsNodeWord (rpRootState hkK φ) w)
    {C : Clause ℕ} (hC : C ∈ ((rpRule hK hα).tree.walk (rpRootState hkK φ) w).1) :
    C.length ≤ k := by
  obtain ⟨D, hD, hCD⟩ := rp_exists_of_mem_walk hK hα hkK hw hC
  rw [← List.toFinset_card_of_nodup (((rpRule hK hα).tree.walk (rpRootState hkK φ) w).2.nodup C hC)]
  exact (Finset.card_le_card hCD).trans ((List.toFinset_card_le D).trans (hφ D hD))

private theorem rp_step_map {K α : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (g : CNF ℕ → Bool)
    (stk : List {ψ : CNF ℕ // Normalized K ψ}) (acc : Bool) :
    Sparsify.step K α g (stk.map Subtype.val, acc) =
      Prod.map (List.map Subtype.val) id
        ((rpRule hK hα).tree.searchStep (fun acc t => acc || g t.1) (stk, acc)) := by
  cases stk with
  | nil => rfl
  | cons s rest =>
    have hiff := isSparse_eq_true_iff (one_le_threshold hK hα) s.2
    by_cases hs : ClauseSet.Sparsification.Sparse (threshold K α) s.1.toClauseSet
    · have hs' : isSparse (threshold K α) K s.1 = true := hiff.mpr hs
      simp [Sparsify.step, BinaryBranching.searchStep, hs, hs', rpRule, CNF.Sparsification.rule]
    · have hs' : isSparse (threshold K α) K s.1 = false := by
        simpa using fun h => hs (hiff.mp h)
      simp [Sparsify.step, BinaryBranching.searchStep, hs, hs', rpRule, CNF.Sparsification.rule]

private theorem rp_iterate_step_map {K α : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (g : CNF ℕ → Bool)
    (n : ℕ) (stk : List {ψ : CNF ℕ // Normalized K ψ}) (acc : Bool) :
    (Sparsify.step K α g)^[n] (stk.map Subtype.val, acc) =
      Prod.map (List.map Subtype.val) id
        (((rpRule hK hα).tree.searchStep (fun acc t => acc || g t.1))^[n] (stk, acc)) := by
  induction n generalizing stk acc with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rp_step_map hK hα]
    obtain ⟨stk', acc'⟩ := (rpRule hK hα).tree.searchStep (fun acc t => acc || g t.1) (stk, acc)
    exact ih stk' acc'

private theorem rp_iterate_step {K α k M : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (hkK : k ≤ K)
    (hM : Sparsify.LeafBound K α M) (g : CNF ℕ → Bool) (φ : CNF ℕ) :
    (Sparsify.step K α g)^[Sparsify.rounds M φ] ([Sparsify.root k φ], false) =
      ([], @decide (∃ w, (rpRule hK hα).tree.IsLeafWord (rpRootState hkK φ) w ∧
        g ((rpRule hK hα).tree.walk (rpRootState hkK φ) w).1 = true)
        (Classical.propDecidable _)) ∧
    ∀ i, ∃ (stk : List {ψ : CNF ℕ // Normalized K ψ}) (acc : Bool),
      (Sparsify.step K α g)^[i] ([Sparsify.root k φ], false) = (stk.map Subtype.val, acc) ∧
      stk.length ≤ φ.numVars * (K * base K α ^ (2 * K)) + 1 ∧
      ∀ t ∈ stk, ∃ w, (rpRule hK hα).tree.IsNodeWord (rpRootState hkK φ) w ∧
        (rpRule hK hα).tree.walk (rpRootState hkK φ) w = t := by
  classical
  let R := rpRule hK hα
  let s₀ := rpRootState hkK φ
  have hlen : ∀ w, R.tree.IsLeafWord s₀ w → w.length ≤ φ.numVars * (K * base K α ^ (2 * K)) :=
    fun w hw => BranchingRule.length_le_of_isLeafWord hK hα s₀.2.reduced s₀.2.card_le
      φ.vars.toFinset rp_mem_vars_of_mem_root hw
  obtain ⟨L, hnd, hL, N, hN, h⟩ := R.tree.exists_iterate_searchStep
    (BranchingRule.tree_terminating (one_le_threshold hK hα)) (fun acc t => acc || g t.1) s₀ hlen
  have hLcard : L.length ≤ 2 ^ (φ.numVars / M + 1) := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (BranchingRule.card_le_of_isLeafWord hK hα s₀.2.reduced s₀.2.card_le
      φ.vars.toFinset rp_mem_vars_of_mem_root L.toFinset
      fun w hw => (hL w).mp (List.mem_toFinset.mp hw)).trans (hM φ.numVars)
  have hNr : N ≤ Sparsify.rounds M φ := by
    have h1 : Sparsify.rounds M φ = 2 ^ (φ.distinctVars.length / M + 2) := rfl
    rw [h1, CNF.length_distinctVars, pow_succ]
    omega
  have hinit : ([Sparsify.root k φ], false) = ([s₀].map Subtype.val, false) := rfl
  obtain ⟨hfin, hmid⟩ := h [] false
  have hacc : (L.map (R.tree.walk s₀)).foldl (fun acc t => acc || g t.1) false =
      decide (∃ w, R.tree.IsLeafWord s₀ w ∧ g (R.tree.walk s₀ w).1 = true) := by
    rw [List.foldl_or_eq, Bool.false_or, List.any_map, Bool.eq_iff_iff, List.any_eq_true,
      decide_eq_true_iff]
    simp only [hL, Function.comp_apply]
  have hN' : (Sparsify.step K α g)^[N] ([Sparsify.root k φ], false) = ([], decide (∃ w,
      R.tree.IsLeafWord s₀ w ∧ g (R.tree.walk s₀ w).1 = true)) := by
    rw [hinit, rp_iterate_step_map hK hα, hfin, hacc]
    simp
  have hnil : ∀ n acc, (Sparsify.step K α g)^[n] ([], acc) = ([], acc) := fun n acc =>
    Function.iterate_fixed rfl n
  refine ⟨?_, fun i => ?_⟩
  · rw [show Sparsify.rounds M φ = (Sparsify.rounds M φ - N) + N by omega,
      Function.iterate_add_apply, hN', hnil]
  · by_cases hi : i ≤ N
    · obtain ⟨stk, L', -, heq, hstk, hmem⟩ := hmid i hi
      refine ⟨stk, (L'.map (R.tree.walk s₀)).foldl (fun acc t => acc || g t.1) false, ?_, hstk,
        fun t ht => ?_⟩
      · rw [hinit, rp_iterate_step_map hK hα, heq]
        simp
      · obtain ⟨w, hw, -, rfl⟩ := hmem t ht
        exact ⟨w, hw, rfl⟩
    · refine ⟨[], decide (∃ w, R.tree.IsLeafWord s₀ w ∧ g (R.tree.walk s₀ w).1 = true), ?_,
        by simp, by simp⟩
      rw [show i = (i - N) + N by omega, Function.iterate_add_apply, hN', hnil]
      rfl

private def rpNodeBound (K α : ℕ) (φ : CNF ℕ) : ℕ :=
  (φ.length + φ.numVars * (K * base K α ^ (2 * K))) *
    (2 * (K * (2 * (encCNF φ).length + 1)) + 1)

private def rpStateBound (K α : ℕ) (φ : CNF ℕ) : ℕ :=
  2 * ((φ.numVars * (K * base K α ^ (2 * K)) + 1) * (2 * rpNodeBound K α φ + 1)) + 2

private theorem rp_length_encCNF_walk_le {K α k : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (hkK : k ≤ K)
    {φ : CNF ℕ} {w : List Bool}
    (hw : (rpRule hK hα).tree.IsNodeWord (rpRootState hkK φ) w) :
    (encCNF ((rpRule hK hα).tree.walk (rpRootState hkK φ) w).1).length ≤ rpNodeBound K α φ := by
  let ψ := (rpRule hK hα).tree.walk (rpRootState hkK φ) w
  refine (length_encList_le _ ψ.1 (b := K * (2 * (encCNF φ).length + 1)) fun C hC => ?_).trans
    (Nat.mul_le_mul_right _ (rp_length_walk_le hK hα hkK hw))
  refine (length_encList_le _ C (b := (encCNF φ).length) fun l hl => ?_).trans
    (Nat.mul_le_mul_right _ (ψ.2.length_le C hC))
  obtain ⟨D, hD, hCD⟩ := rp_exists_of_mem_walk hK hα hkK hw hC
  exact (length_le_encList_of_mem _ (List.mem_toFinset.mp (hCD (List.mem_toFinset.mpr hl)))).trans
    (length_le_encList_of_mem _ hD)

private theorem rp_length_encRPState_le {K α k : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α) (hkK : k ≤ K)
    {φ : CNF ℕ} {stk : List {ψ : CNF ℕ // Normalized K ψ}} {acc : Bool} {w : List Bool}
    (hstk : stk.length ≤ φ.numVars * (K * base K α ^ (2 * K)) + 1)
    (hmem : ∀ t ∈ stk, ∃ u, (rpRule hK hα).tree.IsNodeWord (rpRootState hkK φ) u ∧
      (rpRule hK hα).tree.walk (rpRootState hkK φ) u = t) :
    (encRPState ((stk.map Subtype.val, acc), w)).length ≤
      2 * rpStateBound K α φ + 1 + w.length := by
  have h := length_encList_le encCNF (stk.map Subtype.val) (b := rpNodeBound K α φ) fun ψ hψ => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hψ
    obtain ⟨u, hu, rfl⟩ := hmem t ht
    exact rp_length_encCNF_walk_le hK hα hkK hu
  rw [List.length_map] at h
  have h' := h.trans (Nat.mul_le_mul_right _ hstk)
  simp only [encRPState, length_encPair, encBool_apply, List.length_singleton, encBits,
    Function.Embedding.refl_apply, rpStateBound]
  omega

/-- Fixed polynomial degree `D_step(K, α)` of `rpStep` independent of the leaf verifier `V`. -/
private theorem exists_rpStep_degree (K α : ℕ) :
    ∃ D C : ℕ, ∀ {V : CNF ℕ × List Bool → Bool} {Tv Sv : CNF ℕ × List Bool → ℕ},
      ComputableInO V (encPair encCNF encBits) encBool Tv Sv →
      ComputableInO (rpStep K α V) encRPState encRPState
        (fun s => C * ((encRPState s).length + 1) ^ D +
          if s.1.1.isEmpty = false ∧ isSparse (threshold K α) K (s.1.1.headD []) = true then
            C * Tv (s.1.1.headD [], s.2) else 0)
        (fun s => C * ((encRPState s).length + 1) ^ D +
          if s.1.1.isEmpty = false ∧ isSparse (threshold K α) K (s.1.1.headD []) = true then
            C * Sv (s.1.1.headD [], s.2) else 0) := by
  have hE_p : ComputableInPolyTime (fun s : RPState => s.1.1.isEmpty) encRPState encBool := by
    unfold encRPState; fun_prop
  have hS_p : ComputableInPolyTime
      (fun s : RPState => isSparse (threshold K α) K (s.1.1.headD [])) encRPState encBool := by
    have h := computableInPolyTime_isSparse encNat
      (ClauseSet.Sparsification.computableInPolyTime_threshold_le K α) K
    exact h.comp (show ComputableInPolyTime (fun s : RPState => s.1.1.headD [])
      encRPState encCNF by unfold encRPState; fun_prop)
  have hH_p : ComputableInPolyTime (fun s : RPState => (s.1.1.headD [], s.2))
      encRPState (encPair encCNF encBits) := by
    unfold encRPState; fun_prop
  have hB_p : ComputableInPolyTime (fun s : RPState => s.1.2) encRPState encBool := by
    unfold encRPState; fun_prop
  have hT_p : ComputableInPolyTime (fun s : RPState => s.1.1.tail) encRPState (encList encCNF) := by
    unfold encRPState; fun_prop
  have hW_p : ComputableInPolyTime (fun s : RPState => s.2) encRPState encBits := by
    unfold encRPState; fun_prop
  have hN_p : ComputableInPolyTime
      (fun s : RPState => ((next (threshold K α) K (s.1.1.headD []) false ::
        next (threshold K α) K (s.1.1.headD []) true :: s.1.1.tail, s.1.2), s.2))
      encRPState encRPState := by
    have h := computableInPolyTime_next encNat
      (ClauseSet.Sparsification.computableInPolyTime_threshold_le K α) K
    unfold encRPState encCNF
    fun_prop
  obtain ⟨dE, eE, hE⟩ := hE_p.exists_degree
  obtain ⟨dI, eI, hI⟩ := (ComputableInPolyTime.id' (encIn := encRPState)).exists_degree
  obtain ⟨dS, eS, hS⟩ := hS_p.exists_degree
  obtain ⟨dH, eH, hH⟩ := hH_p.exists_degree
  obtain ⟨dB, eB, hB⟩ := hB_p.exists_degree
  obtain ⟨dT, eT, hT⟩ := hT_p.exists_degree
  obtain ⟨dW, eW, hW⟩ := hW_p.exists_degree
  obtain ⟨dN, eN, hN⟩ := hN_p.exists_degree
  obtain ⟨dO, eO, hO⟩ := ComputableInPolyTime.bool_or.exists_degree
  let D := dE + dI + dS + dH + dB + dT + dW + dN
  let C := 5 ^ dO + 10
  refine ⟨D, C, fun {V Tv Sv} hV => ?_⟩
  have hE' := (hE.mono (d' := D) (e' := eE) (by omega) le_rfl).inO
  have hI' := (hI.mono (d' := D) (e' := eI) (by omega) le_rfl).inO
  have hS' := (hS.mono (d' := D) (e' := eS) (by omega) le_rfl).inO
  have hH' := (hH.mono (d' := D) (e' := eH) (by omega) le_rfl).inO
  have hB' := (hB.mono (d' := D) (e' := eB) (by omega) le_rfl).inO
  have hT' := (hT.mono (d' := D) (e' := eT) (by omega) le_rfl).inO
  have hW' := (hW.mono (d' := D) (e' := eW) (by omega) le_rfl).inO
  have hN' := (hN.mono (d' := D) (e' := eN) (by omega) le_rfl).inO
  have hleaf := (hT'.prod (hO.inO.comp (hB'.prod (hV.comp hH')))).prod hW'
  have h := hE'.ite hI' (hS'.ite hleaf hN')
  have h4 (p : Bool × Bool) : (encPair encBool encBool p).length = 4 := by simp
  refine h.mono 1 (fun s => ?_) (fun s => ?_)
  · simp only [Function.comp_apply, h4, one_mul]
    have hP : 1 ≤ ((encRPState s).length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
    generalize ((encRPState s).length + 1) ^ D = P at hP ⊢
    generalize Tv (s.1.1.headD [], s.2) = T
    have h5 : (4 + 1 : ℕ) = 5 := rfl
    rw [h5]
    have hF1 : 1 ≤ 5 ^ dO := Nat.one_le_pow _ _ (by decide)
    have hFP : 5 ^ dO ≤ 5 ^ dO * P := Nat.le_mul_of_pos_right _ hP
    have hCdef : C = 5 ^ dO + 10 := rfl
    cases s.1.1.isEmpty <;> cases isSparse (threshold K α) K (s.1.1.headD []) <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, and_true, and_false,
        Bool.true_eq_false] <;> rw [hCdef] <;> nlinarith
  · simp only [Function.comp_apply, h4, one_mul]
    have hP : 1 ≤ ((encRPState s).length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
    generalize ((encRPState s).length + 1) ^ D = P at hP ⊢
    generalize Sv (s.1.1.headD [], s.2) = S
    have h5 : (4 + 1 : ℕ) = 5 := rfl
    rw [h5]
    have hF1 : 1 ≤ 5 ^ dO := Nat.one_le_pow _ _ (by decide)
    have hFP : 5 ^ dO ≤ 5 ^ dO * P := Nat.le_mul_of_pos_right _ hP
    have hCdef : C = 5 ^ dO + 10 := rfl
    cases s.1.1.isEmpty <;> cases isSparse (threshold K α) K (s.1.1.headD []) <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, and_true, and_false,
        Bool.true_eq_false] <;> rw [hCdef] <;> nlinarith

/-- Helper: `(a + b) ^ d ≤ 2 ^ d * (a ^ d + b ^ d)` for `a, b ≥ 0`. -/
theorem add_pow_le_two_pow_mul_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    (a + b) ^ d ≤ (2 : ℝ) ^ d * (a ^ d + b ^ d) := by
  have hmax : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  calc (a + b) ^ d ≤ (2 * max a b) ^ d := pow_le_pow_left₀ (by linarith) hmax d
    _ = (2 : ℝ) ^ d * (max a b) ^ d := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ d * (a ^ d + b ^ d) := by
      gcongr
      rcases le_total a b with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg ha d]
      · rw [max_eq_left h]; linarith [pow_nonneg hb d]

private theorem rp_Tℓ_root_bound_aux {occ N L d_num e_ℓ C_ℓ Tℓ_val E : ℕ}
    {δ_small Y1 P : ℝ} (hNL : N ≤ L) (hP1 : (1 : ℝ) ≤ P) (hY1_1 : (1 : ℝ) ≤ Y1)
    (hY1_eq : Y1 = (2 : ℝ) ^ ((δ_small * (occ : ℝ) * (N : ℝ)) + 0) ∨
      (2 : ℝ) ^ (δ_small * (occ : ℝ) * (N : ℝ)) ≤ Y1)
    (hP_le : ∀ a : ℕ, a ≤ E → ((L : ℝ) + 1) ^ a ≤ P)
    (hd_le : d_num ≤ E) (he_le : e_ℓ ≤ E)
    (hTℓ_le : (Tℓ_val : ℝ) ≤
      (C_ℓ : ℝ) * (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) *
        ((((occ * N + 1 : ℕ) : ℝ) + 1) ^ e_ℓ) + C_ℓ) :
    (((L + 1) ^ d_num + Tℓ_val : ℕ) : ℝ) ≤
      (1 + (C_ℓ : ℝ) * (2 : ℝ) ^ δ_small * ((2 * (occ + 1) : ℕ) : ℝ) ^ e_ℓ + C_ℓ) * (Y1 * P) := by
  have hd1 : ((L : ℝ) + 1) ^ d_num ≤ 1 * (Y1 * P) := by
    rw [one_mul]
    exact (hP_le d_num hd_le).trans (le_mul_of_one_le_left (by positivity) hY1_1)
  have hoccN : (((occ * N + 1 : ℕ) : ℝ) + 1) ≤ ((2 * (occ + 1) : ℕ) : ℝ) * ((L : ℝ) + 1) := by
    have : occ * N + 1 + 1 ≤ 2 * (occ + 1) * (L + 1) := by nlinarith
    exact_mod_cast this
  have hpow_m : ((((occ * N + 1 : ℕ) : ℝ) + 1) ^ e_ℓ) ≤
      ((2 * (occ + 1) : ℕ) : ℝ) ^ e_ℓ * ((L : ℝ) + 1) ^ e_ℓ := by
    calc ((((occ * N + 1 : ℕ) : ℝ) + 1) ^ e_ℓ)
        ≤ (((2 * (occ + 1) : ℕ) : ℝ) * ((L : ℝ) + 1)) ^ e_ℓ :=
          pow_le_pow_left₀ (by positivity) hoccN e_ℓ
      _ = ((2 * (occ + 1) : ℕ) : ℝ) ^ e_ℓ * ((L : ℝ) + 1) ^ e_ℓ := mul_pow _ _ _
  have h2le : (2 : ℝ) ^ (δ_small * (occ : ℝ) * (N : ℝ)) ≤ Y1 := by
    rcases hY1_eq with rfl | h; · simp
    · exact h
  have h2exp : (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ δ_small * Y1 := by
    have heq : (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ δ_small * (2 : ℝ) ^ (δ_small * (occ : ℝ) * (N : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left h2le (by positivity)
  have hT2 : (Tℓ_val : ℝ) ≤
      ((C_ℓ : ℝ) * (2 : ℝ) ^ δ_small * ((2 * (occ + 1) : ℕ) : ℝ) ^ e_ℓ + C_ℓ) * (Y1 * P) := by
    have hPe : ((L : ℝ) + 1) ^ e_ℓ ≤ P := hP_le e_ℓ he_le
    have hYP1 : (1 : ℝ) ≤ Y1 * P := one_le_mul_of_one_le_of_one_le hY1_1 hP1
    have hmul : (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) *
        ((((occ * N + 1 : ℕ) : ℝ) + 1) ^ e_ℓ) ≤
        ((2 : ℝ) ^ δ_small * ((2 * (occ + 1) : ℕ) : ℝ) ^ e_ℓ) * (Y1 * P) := by
      calc (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) *
            ((((occ * N + 1 : ℕ) : ℝ) + 1) ^ e_ℓ)
          ≤ ((2 : ℝ) ^ δ_small * Y1) * (((2 * (occ + 1) : ℕ) : ℝ) ^ e_ℓ * P) := by
            gcongr; exact hpow_m.trans (mul_le_mul_of_nonneg_left hPe (by positivity))
        _ = ((2 : ℝ) ^ δ_small * ((2 * (occ + 1) : ℕ) : ℝ) ^ e_ℓ) * (Y1 * P) := by ring
    have hC1 : (C_ℓ : ℝ) ≤ (C_ℓ : ℝ) * (Y1 * P) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hYP1
    have hC2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg C_ℓ)
    linarith
  push_cast at hT2 ⊢
  linarith

private theorem rp_state_pow_bound_aux {L c₂ D_step E sb wl : ℕ} {B_w Y1 P : ℝ}
    (hL1 : (1 : ℝ) ≤ (L : ℝ) + 1) (hP1 : (1 : ℝ) ≤ P) (hY1_1 : (1 : ℝ) ≤ Y1) (hBw : 0 ≤ B_w)
    (hsb : sb ≤ c₂ * (L + 1) ^ 3) (hP_le : ∀ a : ℕ, a ≤ E → ((L : ℝ) + 1) ^ a ≤ P)
    (h3D : 3 * D_step ≤ E) (hwD : ((wl : ℝ) + 1) ^ D_step ≤ B_w ^ D_step * Y1) :
    ((2 * sb + 1 + wl + 1 : ℕ) : ℝ) ^ D_step ≤
      ((2 : ℝ) ^ D_step * ((2 * (c₂ : ℝ) + 2) ^ D_step + B_w ^ D_step)) * (Y1 * P) := by
  have hsm : ((2 * sb + 1 + wl + 1 : ℕ) : ℝ) ≤
      (2 * (c₂ : ℝ) + 2) * ((L : ℝ) + 1) ^ 3 + ((wl : ℝ) + 1) := by
    have h3 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := one_le_pow₀ hL1
    have hsbR : (sb : ℝ) ≤ (c₂ : ℝ) * ((L : ℝ) + 1) ^ 3 := by exact_mod_cast hsb
    push_cast; nlinarith
  have h1 := pow_le_pow_left₀ (by positivity) hsm D_step
  have h2 := add_pow_le_two_pow_mul_add_pow
    (a := (2 * (c₂ : ℝ) + 2) * ((L : ℝ) + 1) ^ 3) (b := (wl : ℝ) + 1)
    (by positivity) (by positivity) D_step
  have h3 : ((2 * (c₂ : ℝ) + 2) * ((L : ℝ) + 1) ^ 3) ^ D_step ≤
      (2 * (c₂ : ℝ) + 2) ^ D_step * (Y1 * P) := by
    rw [mul_pow, ← pow_mul]
    have hP3 : ((L : ℝ) + 1) ^ (3 * D_step) ≤ P := hP_le (3 * D_step) h3D
    have hYP : P ≤ Y1 * P := le_mul_of_one_le_left (by positivity) hY1_1
    exact mul_le_mul_of_nonneg_left (hP3.trans hYP) (by positivity)
  have h4 : ((wl : ℝ) + 1) ^ D_step ≤ B_w ^ D_step * (Y1 * P) := by
    have hYP : Y1 ≤ Y1 * P := le_mul_of_one_le_right (by positivity) hP1
    exact hwD.trans (mul_le_mul_of_nonneg_left hYP (by positivity))
  calc ((2 * sb + 1 + wl + 1 : ℕ) : ℝ) ^ D_step
      ≤ (2 : ℝ) ^ D_step * (((2 * (c₂ : ℝ) + 2) * ((L : ℝ) + 1) ^ 3) ^ D_step +
          ((wl : ℝ) + 1) ^ D_step) := h1.trans h2
    _ ≤ (2 : ℝ) ^ D_step * ((2 * (c₂ : ℝ) + 2) ^ D_step * (Y1 * P) +
        B_w ^ D_step * (Y1 * P)) := by gcongr
    _ = ((2 : ℝ) ^ D_step * ((2 * (c₂ : ℝ) + 2) ^ D_step + B_w ^ D_step)) * (Y1 * P) := by ring

private theorem rp_leaf_bound_aux {occ N L c₁ C_v d_w e_v E nb wl : ℕ}
    {δ_small B_w Y1 P : ℝ}
    (hL1 : (1 : ℝ) ≤ (L : ℝ) + 1) (hP1 : (1 : ℝ) ≤ P) (hY1_1 : (1 : ℝ) ≤ Y1) (hBw : 0 ≤ B_w)
    (hnb : nb ≤ c₁ * (L + 1) ^ 2) (hP_le : ∀ a : ℕ, a ≤ E → ((L : ℝ) + 1) ^ a ≤ P)
    (h2ev : 2 * e_v ≤ E) (hw_dw0 : ((wl : ℝ) + 1) ^ d_w ≤ B_w ^ d_w * Y1)
    (h2le : (2 : ℝ) ^ (δ_small * (occ : ℝ) * (N : ℝ)) ≤ Y1) :
    ((⌈(C_v : ℝ) * (((wl : ℝ) + 1) ^ d_w +
      (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) * ((nb : ℝ) + 1) ^ e_v) + C_v⌉₊ : ℕ) : ℝ) ≤
      ((C_v : ℝ) * (B_w ^ d_w + (2 : ℝ) ^ δ_small * ((c₁ : ℝ) + 1) ^ e_v) + C_v + 1) *
        (Y1 * P) := by
  have hceil := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (C_v : ℝ) * (((wl : ℝ) + 1) ^ d_w +
    (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) * ((nb : ℝ) + 1) ^ e_v) + C_v
    by positivity)).le
  have hw_dw : ((wl : ℝ) + 1) ^ d_w ≤ B_w ^ d_w * (Y1 * P) :=
    hw_dw0.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hP1)
      (by positivity))
  have h2exp : (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ δ_small * Y1 := by
    have heq : (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ δ_small * (2 : ℝ) ^ (δ_small * (occ : ℝ) * (N : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left h2le (by positivity)
  have hnb_pow : ((nb : ℝ) + 1) ^ e_v ≤ ((c₁ : ℝ) + 1) ^ e_v * P := by
    have hnb1 : (nb : ℝ) + 1 ≤ ((c₁ : ℝ) + 1) * ((L : ℝ) + 1) ^ 2 := by
      have hnbR : (nb : ℝ) ≤ (c₁ : ℝ) * ((L : ℝ) + 1) ^ 2 := by exact_mod_cast hnb
      have h2 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := one_le_pow₀ hL1
      nlinarith
    calc ((nb : ℝ) + 1) ^ e_v
        ≤ (((c₁ : ℝ) + 1) * ((L : ℝ) + 1) ^ 2) ^ e_v := pow_le_pow_left₀ (by positivity) hnb1 e_v
      _ = ((c₁ : ℝ) + 1) ^ e_v * ((L : ℝ) + 1) ^ (2 * e_v) := by rw [mul_pow, ← pow_mul]
      _ ≤ ((c₁ : ℝ) + 1) ^ e_v * P :=
          mul_le_mul_of_nonneg_left (hP_le (2 * e_v) h2ev) (by positivity)
  have hYP1 : (1 : ℝ) ≤ Y1 * P := one_le_mul_of_one_le_of_one_le hY1_1 hP1
  have hprod : (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) * ((nb : ℝ) + 1) ^ e_v ≤
      (2 : ℝ) ^ δ_small * ((c₁ : ℝ) + 1) ^ e_v * (Y1 * P) := by
    calc (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) * ((nb : ℝ) + 1) ^ e_v
        ≤ ((2 : ℝ) ^ δ_small * Y1) * (((c₁ : ℝ) + 1) ^ e_v * P) := by gcongr
      _ = (2 : ℝ) ^ δ_small * ((c₁ : ℝ) + 1) ^ e_v * (Y1 * P) := by ring
  have hC1 : (C_v : ℝ) + 1 ≤ ((C_v : ℝ) + 1) * (Y1 * P) :=
    le_mul_of_one_le_right (by positivity) hYP1
  have hCv_mul : (C_v : ℝ) * (((wl : ℝ) + 1) ^ d_w +
      (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) * ((nb : ℝ) + 1) ^ e_v) ≤
      (C_v : ℝ) * (B_w ^ d_w + (2 : ℝ) ^ δ_small * ((c₁ : ℝ) + 1) ^ e_v) * (Y1 * P) := by
    have hsum : ((wl : ℝ) + 1) ^ d_w +
        (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) * ((nb : ℝ) + 1) ^ e_v ≤
        (B_w ^ d_w + (2 : ℝ) ^ δ_small * ((c₁ : ℝ) + 1) ^ e_v) * (Y1 * P) := by linarith
    calc _ ≤ (C_v : ℝ) * ((B_w ^ d_w + (2 : ℝ) ^ δ_small * ((c₁ : ℝ) + 1) ^ e_v) * (Y1 * P)) :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ = _ := by ring
  linarith

private theorem rpSearch_no_error_aux {α M : ℕ} {ε_err : ℝ}
    (hα : 1 ≤ α) (hLB : Sparsify.LeafBound 3 α M) (hε0 : 0 ≤ ε_err) (hε1 : ε_err < 1)
    {ℓ : ℕ → ℕ} {V : CNF ℕ × List Bool → Bool}
    (hV_no : ∀ ψ, ψ ∉ ThreeSAT → ∀ w, V (ψ, w) = false) :
    ∀ φ ∈ (ofSet (KSAT 3)).no,
      (acceptCount (rpSearch 3 α 3 M V) φ (ℓ (Sparsify.occBound 3 α * φ.numVars + 1)) : ℝ) ≤
        (ErrorModel.oneSidedRP ε_err hε0 hε1).noErr *
          (2 : ℝ) ^ ℓ (Sparsify.occBound 3 α * φ.numVars + 1) := by
  have hK : 1 ≤ (3 : ℕ) := by decide
  intro φ hφ
  have hnot : φ ∉ ThreeSAT := by simpa [PromiseProblem.ofSet, KSAT_three] using hφ
  suffices hall : ∀ w : List Bool, rpSearch 3 α 3 M V (φ, w) = false by
    have hz : acceptCount (rpSearch 3 α 3 M V) φ (ℓ (Sparsify.occBound 3 α * φ.numVars + 1)) =
        0 :=
      acceptCount_eq_zero_iff.mpr fun w => hall (List.ofFn w)
    simp [hz, ErrorModel.oneSidedRP]
  intro w
  unfold rpSearch
  by_cases hw3 : φ.all (fun c => decide (c.length ≤ 3)) = true
  · rw [hw3, Bool.true_and, iterate_rpStep_eq_step]
    dsimp only
    rw [(rp_iterate_step hK hα le_rfl hLB (fun ψ => V (ψ, w)) φ).1]
    dsimp only
    rw [decide_eq_false_iff_not]
    rintro ⟨u, hu, hVu⟩
    have h3 : ∀ c ∈ φ, c.length ≤ 3 := by simpa [List.all_eq_true] using hw3
    have hψ_sat : ((rpRule hK hα).tree.walk (rpRootState le_rfl φ) u).1 ∈ ThreeSAT := by
      by_contra hns
      have := hV_no _ hns w
      rw [this] at hVu; exact Bool.false_ne_true hVu
    obtain ⟨_, x, hx⟩ := hψ_sat
    have hroot : Sparsify.root 3 φ = normalize φ := by simp [Sparsify.root, hw3]
    have hcs : ((rpRule hK hα).toClauseSet
        ((rpRule hK hα).tree.walk (rpRootState le_rfl φ) u)).Sat x :=
      (CNF.sat_toClauseSet_iff _ x).mpr hx
    have hsat_root := (BranchingRule.exists_isLeafWord_sat_iff (one_le_threshold hK hα)
      (rpRootState le_rfl φ) x).mp ⟨u, hu, hcs⟩
    have hφ_eval : φ.eval x = true := by
      change (Sparsify.root 3 φ).toClauseSet.Sat x at hsat_root
      rwa [hroot, sat_toClauseSet_normalize_iff] at hsat_root
    exact hnot ⟨h3, x, hφ_eval⟩
  · have hwf : φ.all (fun c => decide (c.length ≤ 3)) = false := Bool.eq_false_iff.mpr hw3
    rw [hwf, Bool.false_and]

private theorem rpSearch_yes_error_aux {α M : ℕ} {ε_err : ℝ}
    (hα : 1 ≤ α) (hLB : Sparsify.LeafBound 3 α M) (hε0 : 0 ≤ ε_err) (hε1 : ε_err < 1)
    {ℓ : ℕ → ℕ} {V : CNF ℕ × List Bool → Bool}
    (hℓ_mono : Monotone ℓ)
    (hV_pref : ∀ ψ u rest, u.length = ℓ ψ.length → V (ψ, u ++ rest) = V (ψ, u))
    (hV_yes : ∀ ψ, ψ ∈ ThreeSAT →
      (acceptCount (fun p => !V p) ψ (ℓ ψ.length) : ℝ) ≤ ε_err * (2 : ℝ) ^ ℓ ψ.length) :
    ∀ φ ∈ (ofSet (KSAT 3)).yes,
      (acceptCount (fun p => !rpSearch 3 α 3 M V p) φ
        (ℓ (Sparsify.occBound 3 α * φ.numVars + 1)) : ℝ) ≤
        (ErrorModel.oneSidedRP ε_err hε0 hε1).yesErr *
          (2 : ℝ) ^ ℓ (Sparsify.occBound 3 α * φ.numVars + 1) := by
  have hK : 1 ≤ (3 : ℕ) := by decide
  let ℓ_root : CNF ℕ → ℕ := fun φ => ℓ (Sparsify.occBound 3 α * φ.numVars + 1)
  intro φ hφ
  have hmem : φ ∈ ThreeSAT := by simpa [PromiseProblem.ofSet, KSAT_three] using hφ
  obtain ⟨h3, x, hx⟩ := hmem
  have hw3 : φ.all (fun c => decide (c.length ≤ 3)) = true :=
    List.all_eq_true.mpr fun c hc => decide_eq_true (h3 c hc)
  have hroot : Sparsify.root 3 φ = normalize φ := by simp [Sparsify.root, hw3]
  have hsat0 : ((rpRule hK hα).toClauseSet (rpRootState le_rfl φ)).Sat x := by
    change (Sparsify.root 3 φ).toClauseSet.Sat x
    rwa [hroot, sat_toClauseSet_normalize_iff]
  obtain ⟨u₀, hu₀, hsat_u₀⟩ :=
    (BranchingRule.exists_isLeafWord_sat_iff (one_le_threshold hK hα)
      (rpRootState le_rfl φ) x).mpr hsat0
  let ψ₀ := ((rpRule hK hα).tree.walk (rpRootState le_rfl φ) u₀).1
  have hψ₀_mem : ψ₀ ∈ ThreeSAT :=
    ⟨fun c hc => rp_width_le_of_mem_walk hK hα le_rfl h3 hu₀.isNodeWord hc,
      x, (CNF.sat_toClauseSet_iff _ x).mp hsat_u₀⟩
  have hψ₀_sparse : isSparse (threshold 3 α) 3 ψ₀ = true :=
    (isSparse_eq_true_iff (one_le_threshold hK hα)
      ((rpRule hK hα).tree.walk (rpRootState le_rfl φ) u₀).2).mpr hu₀.isLeaf_walk
  have hψ₀_len : ψ₀.length ≤ Sparsify.occBound 3 α * φ.numVars + 1 :=
    rp_length_walk_le_of_isSparse hK hα le_rfl hu₀.isNodeWord hψ₀_sparse
  have hℓ_le_root : ℓ ψ₀.length ≤ ℓ_root φ := hℓ_mono hψ₀_len
  have hsub : acceptCount (fun p => !rpSearch 3 α 3 M V p) φ (ℓ_root φ) ≤
      acceptCount (fun p => !V p) ψ₀ (ℓ_root φ) := by
    unfold acceptCount
    refine Finset.card_le_card fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hw ⊢
    by_contra hVt
    have hVt' : V (ψ₀, List.ofFn w) = true := Bool.eq_true_of_not_eq_false hVt
    have hrp : rpSearch 3 α 3 M V (φ, List.ofFn w) = true := by
      unfold rpSearch
      rw [hw3, Bool.true_and, iterate_rpStep_eq_step]
      dsimp only
      rw [(rp_iterate_step hK hα le_rfl hLB (fun ψ => V (ψ, List.ofFn w)) φ).1]
      exact @decide_eq_true _ (Classical.propDecidable _) ⟨u₀, hu₀, hVt'⟩
    rw [hrp] at hw; exact Bool.false_ne_true hw.symm
  have hscale : acceptCount (fun p => !V p) ψ₀ (ℓ_root φ) =
      acceptCount (fun p => !V p) ψ₀ (ℓ ψ₀.length) * 2 ^ (ℓ_root φ - ℓ ψ₀.length) :=
    acceptCount_eq_mul_two_pow_of_prefix (fun p => !V p) ψ₀ hℓ_le_root
      fun u hu rest => congrArg (!·) (hV_pref ψ₀ u rest hu)
  have hpow : (2 : ℝ) ^ ℓ_root φ =
      (2 : ℝ) ^ ℓ ψ₀.length * (2 : ℝ) ^ (ℓ_root φ - ℓ ψ₀.length) := by
    rw [← pow_add, Nat.add_sub_of_le hℓ_le_root]
  calc (acceptCount (fun p => !rpSearch 3 α 3 M V p) φ (ℓ_root φ) : ℝ)
      ≤ (acceptCount (fun p => !V p) ψ₀ (ℓ_root φ) : ℝ) := by exact_mod_cast hsub
    _ = (acceptCount (fun p => !V p) ψ₀ (ℓ ψ₀.length) : ℝ) *
          (2 : ℝ) ^ (ℓ_root φ - ℓ ψ₀.length) := by rw [hscale]; push_cast; rfl
    _ ≤ (ε_err * (2 : ℝ) ^ ℓ ψ₀.length) * (2 : ℝ) ^ (ℓ_root φ - ℓ ψ₀.length) :=
          mul_le_mul_of_nonneg_right (hV_yes ψ₀ hψ₀_mem) (by positivity)
    _ = (ErrorModel.oneSidedRP ε_err hε0 hε1).yesErr * (2 : ℝ) ^ ℓ_root φ := by
          rw [hpow]; dsimp [ErrorModel.oneSidedRP]; ring

private theorem rp_final_sum_aux {L_r tEll pw dn_v di_v da_v rnd_v body_v
    C_ellR C_pre C_rnd Y1 Y2 P : ℝ} {C_tot : ℕ}
    (hY2P0 : 0 ≤ Y2 * P) (hY12 : Y1 * P ≤ Y2 * P) (hC_ellR0 : 0 ≤ C_ellR)
    (hL : L_r ≤ Y2 * P) (hT : tEll ≤ C_ellR * (Y1 * P))
    (hpre : pw + (dn_v + di_v) + da_v ≤ C_pre * (Y2 * P))
    (hiter : rnd_v * body_v ≤ 5 * C_rnd * (Y2 * P))
    (hCtot : 1 + C_ellR + C_pre + 5 * C_rnd ≤ (C_tot : ℝ)) :
    L_r + tEll + (pw + (dn_v + di_v + rnd_v * body_v) + da_v) ≤
      (C_tot : ℝ) * (Y2 * P) + C_tot := by
  have hT' : tEll ≤ C_ellR * (Y2 * P) := hT.trans (mul_le_mul_of_nonneg_left hY12 hC_ellR0)
  have h1 : L_r + tEll + (pw + (dn_v + di_v + rnd_v * body_v) + da_v) ≤
      (1 + C_ellR + C_pre + 5 * C_rnd) * (Y2 * P) := by linarith
  have h2 : (1 + C_ellR + C_pre + 5 * C_rnd) * (Y2 * P) ≤ (C_tot : ℝ) * (Y2 * P) :=
    mul_le_mul_of_nonneg_right hCtot hY2P0
  linarith [Nat.cast_nonneg (α := ℝ) C_tot]

private theorem rp_node_state_bounds_aux (α : ℕ) (φ : CNF ℕ) :
    let L := (encCNF φ).length
    let Kx : ℕ := 3 * base 3 α ^ (2 * 3)
    let c₁ : ℕ := (1 + Kx) * (6 * 3 + 1)
    let c₂ : ℕ := 2 * (Kx + 1) * (2 * c₁ + 1) + 2
    rpNodeBound 3 α φ ≤ c₁ * (L + 1) ^ 2 ∧ rpStateBound 3 α φ ≤ c₂ * (L + 1) ^ 3 := by
  intro L Kx c₁ c₂
  let N := φ.numVars
  have hNL : N ≤ L := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  have hmL : φ.length ≤ L := length_le_length_encList _ φ
  have hnb : rpNodeBound 3 α φ ≤ c₁ * (L + 1) ^ 2 := by
    have h1 : φ.length + N * Kx ≤ (1 + Kx) * (L + 1) := by nlinarith
    have h2 : 2 * (3 * (2 * L + 1)) + 1 ≤ (6 * 3 + 1) * (L + 1) := by nlinarith
    calc rpNodeBound 3 α φ ≤ ((1 + Kx) * (L + 1)) * ((6 * 3 + 1) * (L + 1)) :=
          Nat.mul_le_mul h1 h2
      _ = c₁ * (L + 1) ^ 2 := by ring
  refine ⟨hnb, ?_⟩
  have h1 : N * Kx + 1 ≤ (Kx + 1) * (L + 1) := by nlinarith
  have h2 : 2 * rpNodeBound 3 α φ + 1 ≤ (2 * c₁ + 1) * (L + 1) ^ 2 := by
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos L); nlinarith
  have h3 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have h4 := Nat.mul_le_mul h1 h2
  have hdef : rpStateBound 3 α φ = 2 * ((N * Kx + 1) * (2 * rpNodeBound 3 α φ + 1)) + 2 := rfl
  have e1 : 2 * (((Kx + 1) * (L + 1)) * ((2 * c₁ + 1) * (L + 1) ^ 2)) + 2 * (L + 1) ^ 3 =
      c₂ * (L + 1) ^ 3 := by dsimp only [c₂]; ring
  omega

private theorem rp_sparsify_time_bound_aux
    {α M d_w d_num dn di dw da D_step C_step C_ℓ C_v e_ℓ e_v D_tot : ℕ}
    {δ δ_small : ℝ} (hδ : 0 < δ) (hδs_pos : 0 < δ_small) (hMδ : 1 / (M : ℝ) < δ / 4)
    (hD_dw : d_w ≤ D_tot) (hD_Ds : D_step ≤ D_tot) (hD_dn : dn ≤ D_tot)
    (hD_di : di ≤ D_tot) (hD_w : dw ≤ D_tot) (hD_1 : 1 ≤ D_tot)
    (hδ_le_of : ∀ k : ℕ, k ≤ D_tot → (k : ℝ) * (δ_small * (Sparsify.occBound 3 α : ℝ)) ≤ δ / 4)
    {ℓ Tℓ : ℕ → ℕ}
    (hℓ_le : ∀ m, (ℓ m : ℝ) ≤ C_ℓ * (2 : ℝ) ^ (δ_small * m))
    (hTℓ_le : ∀ m, (Tℓ m : ℝ) ≤ C_ℓ * (2 : ℝ) ^ (δ_small * m) * ((m : ℝ) + 1) ^ e_ℓ + C_ℓ)
    (φ : CNF ℕ) (w : List Bool) (hw : w.length = ℓ (Sparsify.occBound 3 α * φ.numVars + 1))
    (b_res : Bool) :
    let occ : ℕ := Sparsify.occBound 3 α
    let Kx : ℕ := 3 * base 3 α ^ (2 * 3)
    let c₁ : ℕ := (1 + Kx) * (6 * 3 + 1)
    let c₂ : ℕ := 2 * (Kx + 1) * (2 * c₁ + 1) + 2
    let E : ℕ := max (d_num + e_ℓ + 1) (dn + di + dw + 3 * D_step + 2 * e_v + 6)
    let B_w : ℝ := (C_ℓ : ℝ) * (2 : ℝ) ^ δ_small + 1
    let C_ellR : ℝ := 1 + (C_ℓ : ℝ) * (2 : ℝ) ^ δ_small * ((2 * (occ + 1) : ℕ) : ℝ) ^ e_ℓ + C_ℓ
    let C_pre : ℝ := (2 : ℝ) ^ dw * (3 ^ dw + B_w ^ dw) + (2 : ℝ) ^ dn * (3 ^ dn + B_w ^ dn) +
      (2 : ℝ) ^ di * (3 ^ di + B_w ^ di) + (5 : ℝ) ^ da + 4
    let C_st : ℝ := (2 : ℝ) ^ D_step * ((2 * (c₂ : ℝ) + 2) ^ D_step + B_w ^ D_step)
    let C_lf : ℝ := (C_v : ℝ) * (B_w ^ d_w + (2 : ℝ) ^ δ_small * ((c₁ : ℝ) + 1) ^ e_v) + C_v + 1
    let C_rnd : ℝ := (C_step : ℝ) * C_st + (C_step : ℝ) * C_lf + (2 * (c₂ : ℝ) + 1 + B_w) + 16
    let C_tot : ℕ := ⌈1 + C_ellR + C_pre + 5 * C_rnd⌉₊ + 1
    let stateMax : ℕ := 2 * rpStateBound 3 α φ + 1 + w.length
    let leafMax : ℕ := ⌈(C_v : ℝ) * (((w.length : ℝ) + 1) ^ d_w +
      (2 : ℝ) ^ (δ_small * ((occ * φ.numVars + 1 : ℕ) : ℝ)) *
        ((rpNodeBound 3 α φ : ℝ) + 1) ^ e_v) + C_v⌉₊
    ((encCNF φ).length : ℝ) +
      ((((encCNF φ).length + 1) ^ d_num + Tℓ (occ * φ.numVars + 1) : ℕ) : ℝ) +
      ((((encPair encCNF encBits (φ, w)).length + 1) ^ dw +
        (((encPair encCNF encBits (φ, w)).length + 1) ^ dn +
          ((encPair encCNF encBits (φ, w)).length + 1) ^ di +
          (Sparsify.rounds M φ + 1) *
            (C_step * (stateMax + 1) ^ D_step + C_step * leafMax + stateMax +
              ((encNat (Sparsify.rounds M φ)).length + 1) ^ 2)) +
        ((encPair encBool encBool (φ.all (fun c => decide (c.length ≤ 3)), b_res)).length +
          1) ^ da : ℕ) : ℝ) ≤
      (C_tot : ℝ) * ((2 : ℝ) ^ (δ * (φ.numVars : ℝ)) * (((encCNF φ).length : ℝ) + 1) ^ E) +
        C_tot := by
  intro occ Kx c₁ c₂ E B_w C_ellR C_pre C_st C_lf C_rnd C_tot stateMax leafMax
  let L := (encCNF φ).length
  let N := φ.numVars
  let P : ℝ := ((L : ℝ) + 1) ^ E
  let Y1 : ℝ := (2 : ℝ) ^ ((δ / 4) * (N : ℝ))
  let Y2 : ℝ := (2 : ℝ) ^ (δ * (N : ℝ))
  have hNL : N ≤ L := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ hL1
  have hY1_1 : (1 : ℝ) ≤ Y1 := Real.one_le_rpow (by norm_num) (by positivity)
  have hY2_1 : (1 : ℝ) ≤ Y2 := Real.one_le_rpow (by norm_num) (by positivity)
  have hP_le : ∀ a : ℕ, a ≤ E → ((L : ℝ) + 1) ^ a ≤ P := fun a ha => pow_le_pow_right₀ hL1 ha
  have hw_bound : (w.length : ℝ) + 1 ≤ B_w * (2 : ℝ) ^ (δ_small * (occ : ℝ) * (N : ℝ)) := by
    have h1 : (w.length : ℝ) ≤ (C_ℓ : ℝ) * (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) := by
      rw [hw]; exact hℓ_le (occ * N + 1)
    have h2 : (2 : ℝ) ^ (δ_small * ((occ * N + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ δ_small * (2 : ℝ) ^ (δ_small * (occ : ℝ) * (N : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ_small * (occ : ℝ) * (N : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    rw [h2] at h1; dsimp only [B_w]; nlinarith
  have hw_pow : ∀ k : ℕ, k ≤ D_tot → ((w.length : ℝ) + 1) ^ k ≤ B_w ^ k * Y1 := fun k hk => by
    have hpow := pow_le_pow_left₀ (by positivity) hw_bound k
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at hpow
    refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 := hδ_le_of k hk
    have h2 : δ_small * (occ : ℝ) * (N : ℝ) * (k : ℝ) =
        (k : ℝ) * (δ_small * (occ : ℝ)) * (N : ℝ) := by ring
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N)
  have hpair_le : ((encPair encCNF encBits (φ, w)).length : ℝ) + 1 ≤
      3 * ((L : ℝ) + 1) + ((w.length : ℝ) + 1) := by
    have hlen : (encPair encCNF encBits (φ, w)).length = 2 * L + 1 + w.length := by
      simp [encPair, encBits, L]
    rw [hlen]; push_cast; linarith
  have hpair_pow : ∀ k : ℕ, k ≤ D_tot → k ≤ E →
      (((encPair encCNF encBits (φ, w)).length : ℝ) + 1) ^ k ≤
        (2 : ℝ) ^ k * (3 ^ k + B_w ^ k) * (Y1 * P) := fun k hkD hkE => by
    have h1 := pow_le_pow_left₀ (by positivity) hpair_le k
    have h2 := add_pow_le_two_pow_mul_add_pow (a := 3 * ((L : ℝ) + 1)) (b := (w.length : ℝ) + 1)
      (by positivity) (by positivity) k
    have h3 : (3 * ((L : ℝ) + 1)) ^ k ≤ (3 : ℝ) ^ k * (Y1 * P) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ((hP_le k hkE).trans
        (le_mul_of_one_le_left (by positivity) hY1_1)) (by positivity)
    have h4 : ((w.length : ℝ) + 1) ^ k ≤ B_w ^ k * (Y1 * P) :=
      (hw_pow k hkD).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by positivity) hP1) (by positivity))
    calc (((encPair encCNF encBits (φ, w)).length : ℝ) + 1) ^ k
        ≤ (2 : ℝ) ^ k * ((3 * ((L : ℝ) + 1)) ^ k + ((w.length : ℝ) + 1) ^ k) := h1.trans h2
      _ ≤ (2 : ℝ) ^ k * ((3 : ℝ) ^ k * (Y1 * P) + B_w ^ k * (Y1 * P)) := by gcongr
      _ = (2 : ℝ) ^ k * (3 ^ k + B_w ^ k) * (Y1 * P) := by ring
  obtain ⟨hnb, hsb⟩ := rp_node_state_bounds_aux α φ
  have h2le_Y1 : (2 : ℝ) ^ (δ_small * (occ : ℝ) * (N : ℝ)) ≤ Y1 := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 := hδ_le_of 1 hD_1
    rw [Nat.cast_one, one_mul] at h1
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N)
  have hTℓ_root : (((L + 1) ^ d_num + Tℓ (occ * N + 1) : ℕ) : ℝ) ≤ C_ellR * (Y1 * P) :=
    rp_Tℓ_root_bound_aux hNL hP1 hY1_1 (Or.inr h2le_Y1) hP_le (by omega) (by omega)
      (hTℓ_le (occ * N + 1))
  have hstate_pow : ((stateMax + 1 : ℕ) : ℝ) ^ D_step ≤ C_st * (Y1 * P) :=
    rp_state_pow_bound_aux hL1 hP1 hY1_1 (by positivity) hsb hP_le (by omega) (hw_pow D_step hD_Ds)
  have hleaf_le : (leafMax : ℝ) ≤ C_lf * (Y1 * P) :=
    rp_leaf_bound_aux hL1 hP1 hY1_1 (by positivity) hnb hP_le (by omega)
      (hw_pow d_w hD_dw) h2le_Y1
  have hrnd_cnt : ((Sparsify.rounds M φ + 1 : ℕ) : ℝ) ≤ 5 * Y1 := by
    have hr := Sparsify.rounds_add_one_le M φ
    have hX : ((2 ^ (N / M) : ℕ) : ℝ) ≤ Y1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := Nat.cast_div_le
      calc ((N / M : ℕ) : ℝ) ≤ (1 / (M : ℝ)) * (N : ℝ) := by rw [one_div_mul_eq_div]; exact hdiv
        _ ≤ (δ / 4) * (N : ℝ) := mul_le_mul_of_nonneg_right hMδ.le (Nat.cast_nonneg N)
    have hrR : ((Sparsify.rounds M φ + 1 : ℕ) : ℝ) ≤ 5 * ((2 ^ (N / M) : ℕ) : ℝ) := by
      exact_mod_cast hr
    linarith
  have hst_lin : (stateMax : ℝ) ≤ (2 * (c₂ : ℝ) + 1 + B_w) * (Y1 * P) := by
    have hsbR : (rpStateBound 3 α φ : ℝ) ≤ (c₂ : ℝ) * ((L : ℝ) + 1) ^ 3 := by exact_mod_cast hsb
    have hP3 : ((L : ℝ) + 1) ^ 3 ≤ Y1 * P :=
      (hP_le 3 (by omega)).trans (le_mul_of_one_le_left (by positivity) hY1_1)
    have hYP1 : (1 : ℝ) ≤ Y1 * P := one_le_mul_of_one_le_of_one_le hY1_1 hP1
    have hw1 : (w.length : ℝ) ≤ B_w * (Y1 * P) := by
      have := hw_pow 1 hD_1
      simp only [pow_one] at this
      have hYP : Y1 ≤ Y1 * P := le_mul_of_one_le_right (by positivity) hP1
      linarith [mul_le_mul_of_nonneg_left hYP (by positivity : (0 : ℝ) ≤ B_w)]
    dsimp only [stateMax]; push_cast; nlinarith
  have henc_rnd : (((encNat (Sparsify.rounds M φ)).length + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (Y1 * P) := by
    have h1 : (encNat (Sparsify.rounds M φ)).length = N / M + 3 :=
      Sparsify.length_encNat_rounds M φ
    have h2 : N / M + 3 + 1 ≤ 4 * (L + 1) := by have := (Nat.div_le_self N M).trans hNL; omega
    have h3 : ((encNat (Sparsify.rounds M φ)).length + 1) ^ 2 ≤ 16 * (L + 1) ^ 2 := by
      rw [h1]
      calc (N / M + 3 + 1) ^ 2 ≤ (4 * (L + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 16 * (L + 1) ^ 2 := by ring
    have h3R : (((encNat (Sparsify.rounds M φ)).length + 1 : ℕ) : ℝ) ^ 2 ≤
        16 * ((L : ℝ) + 1) ^ 2 := by exact_mod_cast h3
    have hP2 : ((L : ℝ) + 1) ^ 2 ≤ Y1 * P :=
      (hP_le 2 (by omega)).trans (le_mul_of_one_le_left (by positivity) hY1_1)
    linarith
  have hY1_sq : Y1 * Y1 ≤ Y2 := by
    dsimp only [Y1, Y2]
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    linarith [mul_nonneg hδ.le (Nat.cast_nonneg N)]
  have hY1_le_Y2 : Y1 ≤ Y2 := by
    dsimp only [Y1, Y2]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    linarith [mul_nonneg hδ.le (Nat.cast_nonneg N)]
  have hround_sum : ((C_step * (stateMax + 1) ^ D_step + C_step * leafMax +
      stateMax + ((encNat (Sparsify.rounds M φ)).length + 1) ^ 2 : ℕ) : ℝ) ≤
      C_rnd * (Y1 * P) := by
    push_cast at henc_rnd hstate_pow ⊢
    dsimp only [C_rnd]
    have h1 := mul_le_mul_of_nonneg_left hstate_pow (Nat.cast_nonneg C_step)
    have h2 := mul_le_mul_of_nonneg_left hleaf_le (Nat.cast_nonneg C_step)
    linarith only [h1, h2, hst_lin, henc_rnd]
  have hiter_mul : ((Sparsify.rounds M φ + 1 : ℕ) : ℝ) *
      ((C_step * (stateMax + 1) ^ D_step + C_step * leafMax + stateMax +
        ((encNat (Sparsify.rounds M φ)).length + 1) ^ 2 : ℕ) : ℝ) ≤
      5 * C_rnd * (Y2 * P) := by
    have hmul := mul_le_mul hrnd_cnt hround_sum (by positivity) (by positivity)
    calc _ ≤ (5 * Y1) * (C_rnd * (Y1 * P)) := hmul
      _ = 5 * C_rnd * ((Y1 * Y1) * P) := by ring
      _ ≤ 5 * C_rnd * (Y2 * P) := by gcongr
  have hL_le : (L : ℝ) ≤ Y2 * P := by
    have h1 : (L : ℝ) ≤ P := (by linarith only : (L : ℝ) ≤ (L : ℝ) + 1).trans
      (by simpa using hP_le 1 (by omega))
    exact h1.trans (le_mul_of_one_le_left (by positivity) hY2_1)
  have h4_da : ((encPair encBool encBool
      (φ.all (fun c => decide (c.length ≤ 3)), b_res)).length + 1 : ℝ) ^ da = (5 : ℝ) ^ da := by
    have hlen4 : (encPair encBool encBool
        (φ.all (fun c => decide (c.length ≤ 3)), b_res)).length = 4 := by simp
    rw [hlen4]; norm_num
  have hYP12 : Y1 * P ≤ Y2 * P := mul_le_mul_of_nonneg_right hY1_le_Y2 (by positivity)
  have hY2P_ge1 : (1 : ℝ) ≤ Y2 * P := one_le_mul_of_one_le_of_one_le hY2_1 hP1
  have hCtot_ge : 1 + C_ellR + C_pre + 5 * C_rnd ≤ (C_tot : ℝ) := by
    dsimp only [C_tot]; push_cast; linarith only [Nat.le_ceil (1 + C_ellR + C_pre + 5 * C_rnd)]
  have hpre_sum :
      (((encPair encCNF encBits (φ, w)).length : ℝ) + 1) ^ dw +
      ((((encPair encCNF encBits (φ, w)).length : ℝ) + 1) ^ dn +
        (((encPair encCNF encBits (φ, w)).length : ℝ) + 1) ^ di) +
      (((encPair encBool encBool
        (φ.all (fun c => decide (c.length ≤ 3)), b_res)).length : ℝ) + 1) ^ da ≤
      C_pre * (Y2 * P) := by
    have h5da : (5 : ℝ) ^ da ≤ ((5 : ℝ) ^ da + 4) * (Y2 * P) := by
      have h1 : (5 : ℝ) ^ da + 4 ≤ ((5 : ℝ) ^ da + 4) * (Y2 * P) :=
        le_mul_of_one_le_right (by positivity) hY2P_ge1
      linarith only [h1]
    rw [h4_da]
    have hd1 := (hpair_pow dw hD_w (by omega)).trans
      (mul_le_mul_of_nonneg_left hYP12 (by positivity))
    have hd2 := (hpair_pow dn hD_dn (by omega)).trans
      (mul_le_mul_of_nonneg_left hYP12 (by positivity))
    have hd3 := (hpair_pow di hD_di (by omega)).trans
      (mul_le_mul_of_nonneg_left hYP12 (by positivity))
    have hdist : C_pre * (Y2 * P) =
        (2 : ℝ) ^ dw * (3 ^ dw + B_w ^ dw) * (Y2 * P) +
        (2 : ℝ) ^ dn * (3 ^ dn + B_w ^ dn) * (Y2 * P) +
        (2 : ℝ) ^ di * (3 ^ di + B_w ^ di) * (Y2 * P) +
        ((5 : ℝ) ^ da + 4) * (Y2 * P) := by dsimp only [C_pre]; ring
    linarith only [hd1, hd2, hd3, h5da, hdist]
  push_cast at hTℓ_root hiter_mul ⊢
  exact rp_final_sum_aux (by positivity) hYP12 (by positivity) hL_le hTℓ_root hpre_sum hiter_mul
    hCtot_ge

/-- **One-Sided `RP` Algorithmic Sparsification**: if there is a fixed seed-reading degree `d_w`
such that for every `δ > 0`, `ThreeSAT` admits a one-sided `RP` solver `(ℓ, V)` with monotone
seed length `ℓ(m) ≤ C_ℓ · 2^{δ m}` and verifier running in time
`O((|w| + 1)^{d_w} + 2^{δ |ψ|} · (|enc ψ| + 1)^{e_v})`, then `rETH` fails. -/
theorem not_rETH_of_rp_threeSAT_length (d_w : ℕ)
    (hsol : ∀ δ : ℝ, 0 < δ →
      ∃ (ε_err : ℝ) (_ : 0 < ε_err) (_ : ε_err < 1)
        (ℓ : ℕ → ℕ) (V : CNF ℕ × List Bool → Bool)
        (Tℓ Sℓ : ℕ → ℕ) (Tv Sv : CNF ℕ × List Bool → ℕ)
        (C_ℓ C_v e_ℓ e_v : ℕ),
        Monotone ℓ ∧
        (∀ m, (ℓ m : ℝ) ≤ C_ℓ * (2 : ℝ) ^ (δ * m)) ∧
        ComputableInO ℓ encUnary encUnary Tℓ Sℓ ∧
        (∀ m, (Tℓ m : ℝ) ≤ C_ℓ * (2 : ℝ) ^ (δ * m) * ((m : ℝ) + 1) ^ e_ℓ + C_ℓ) ∧
        ComputableInO V (encPair encCNF encBits) encBool Tv Sv ∧
        (∀ ψ w, (Tv (ψ, w) : ℝ) ≤ C_v * (((w.length : ℝ) + 1) ^ d_w +
          (2 : ℝ) ^ (δ * ψ.length) * (((encCNF ψ).length : ℝ) + 1) ^ e_v) + C_v) ∧
        (∀ ψ w, Sv (ψ, w) ≤ Tv (ψ, w)) ∧
        (∀ ψ u rest, u.length = ℓ ψ.length → V (ψ, u ++ rest) = V (ψ, u)) ∧
        (∀ ψ, ψ ∉ ThreeSAT → ∀ w, V (ψ, w) = false) ∧
        (∀ ψ, ψ ∈ ThreeSAT →
          (acceptCount (fun p => !V p) ψ (ℓ ψ.length) : ℝ) ≤ ε_err * (2 : ℝ) ^ ℓ ψ.length)) :
    ¬rETH := by
  intro hrETH
  have hpos : 0 < rSatExponent 3 := rETH_iff_rSatExponent_pos.mp hrETH
  have hle_rp : rSatExponent 3 ≤ rpSatExponent 3 := rSatExponent_le_rpSatExponent 3
  have hrp_pos : 0 < rpSatExponent 3 := lt_of_lt_of_le hpos hle_rp
  suffices hforall : ∀ δ : ℝ, 0 < δ →
      SolvesWithErrorInExpTime (ofSet (KSAT 3)) encCNF ErrorModel.rp CNF.numVars δ by
    have hle : rpSatExponent 3 ≤ rpSatExponent 3 / 2 :=
      rpSatExponent_le (by positivity) (hforall (rpSatExponent 3 / 2) (half_pos hrp_pos))
    linarith
  intro δ hδ
  have hK : 1 ≤ (3 : ℕ) := by decide
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (4 / δ)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM_gt
  have hMδ : 1 / (M : ℝ) < δ / 4 := by
    rw [div_lt_iff₀ hMpos]
    have h1 : 4 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM_gt
    linarith
  obtain ⟨α, hα, hcount⟩ :=
    ClauseSet.Sparsification.exists_sum_choose_le hK (ε := 1 / M) (by positivity)
  have hLB : Sparsify.LeafBound 3 α M := fun N => by
    have hlt : N < M * (N / M + 1) := by
      have := Nat.mod_lt N (Nat.cast_pos.mp hMpos)
      have := Nat.div_add_mod N M
      nlinarith
    have hltR : (N : ℝ) < M * ((N / M + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    have h₂ : (1 / M : ℝ) * N ≤ ((N / M + 1 : ℕ) : ℝ) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hMpos]
      linarith
    exact_mod_cast (hcount N).trans
      (Real.rpow_natCast 2 _ ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) h₂)
  obtain ⟨D_step, C_step, hstep_all⟩ := exists_rpStep_degree 3 α
  let occ := Sparsify.occBound 3 α
  have hrounds_p : ComputableInPolyTime (fun p : CNF ℕ × List Bool => Sparsify.rounds M p.1)
      (encPair encCNF encBits) encNat :=
    (Sparsify.computableInPolyTime_rounds M).comp (ComputableInPolyTime.fst encCNF encBits)
  have hinit_p : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => (([Sparsify.root 3 p.1], false), p.2))
      (encPair encCNF encBits) encRPState := by
    have hnorm := computableInPolyTime_normalize encNat
    have hroot : ComputableInPolyTime (fun φ : CNF ℕ => Sparsify.root 3 φ) encCNF encCNF := by
      unfold Sparsify.root encCNF; fun_prop
    unfold encRPState encCNF
    fun_prop
  have hwidth_p : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => p.1.all fun c => decide (c.length ≤ 3))
      (encPair encCNF encBits) encBool :=
    (computableInPolyTime_all_length_le 3).comp (ComputableInPolyTime.fst encCNF encBits)
  obtain ⟨dn, _, hn⟩ := hrounds_p.exists_degree
  obtain ⟨di, _, hi⟩ := hinit_p.exists_degree
  obtain ⟨dw, _, hw_deg⟩ := hwidth_p.exists_degree
  obtain ⟨da, _, ha_deg⟩ := ComputableInPolyTime.bool_and.exists_degree
  let D_tot := D_step + d_w + dn + di + dw + 2
  let δ_small : ℝ := δ / (4 * (D_tot : ℝ) * ((occ + 1 : ℕ) : ℝ))
  have hδs_pos : 0 < δ_small := by positivity
  obtain ⟨ε_err, hε0, hε1, ℓ, V, Tℓ, Sℓ, Tv, Sv, C_ℓ, C_v, e_ℓ, e_v,
    hℓ_mono, hℓ_le, hℓ_O, hTℓ_le, hV_O, hTv_le, hSv_le, hV_pref, hV_no, hV_yes⟩ :=
    hsol δ_small hδs_pos
  have hstep := hstep_all hV_O
  change SolvesWithErrorInExpTime (ofSet (KSAT 3)) encCNF
    (ErrorModel.oneSidedRP (1 / 2) (by norm_num) (by norm_num)) CNF.numVars δ
  rw [solvesWithErrorInExpTime_oneSidedRP_iff (by norm_num) (by norm_num) hε0 hε1]
  let ℓ_root : CNF ℕ → ℕ := fun φ => ℓ (occ * φ.numVars + 1)
  have hnum_poly : ComputableInPolyTime (fun φ : CNF ℕ => occ * φ.numVars + 1) encCNF encUnary := by
    have hdv : ComputableInPolyTime CNF.distinctVars encCNF (encList encNat) :=
      SAT.computableInPolyTime_distinctVars
    have hnv : ComputableInPolyTime CNF.numVars encCNF encUnary :=
      ((ComputableInPolyTime.length (enc := encNat)).comp hdv).of_enc_eq fun φ =>
        congrArg encUnary (CNF.length_distinctVars φ).symm
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const occ) hnv)
      (ComputableInPolyTime.const 1)
  obtain ⟨d_num, _, hnum_deg⟩ := hnum_poly.exists_degree
  have hℓ_root_O := hℓ_O.comp hnum_deg.inO
  let stateMax (φ : CNF ℕ) (w : List Bool) : ℕ := 2 * rpStateBound 3 α φ + 1 + w.length
  let leafMax (φ : CNF ℕ) (w : List Bool) : ℕ :=
    ⌈(C_v : ℝ) * (((w.length : ℝ) + 1) ^ d_w +
      (2 : ℝ) ^ (δ_small * ((occ * φ.numVars + 1 : ℕ) : ℝ)) *
        ((rpNodeBound 3 α φ : ℝ) + 1) ^ e_v) + C_v⌉₊
  have hround_t : ∀ p : CNF ℕ × List Bool, ∀ i ≤ Sparsify.rounds M p.1,
      (fun s : RPState => C_step * ((encRPState s).length + 1) ^ D_step +
        if s.1.1.isEmpty = false ∧ isSparse (threshold 3 α) 3 (s.1.1.headD []) = true then
          C_step * Tv (s.1.1.headD [], s.2) else 0)
        ((rpStep 3 α V)^[i] (([Sparsify.root 3 p.1], false), p.2)) ≤
      C_step * (stateMax p.1 p.2 + 1) ^ D_step + C_step * leafMax p.1 p.2 := by
    intro ⟨φ, w⟩ i _
    rw [iterate_rpStep_eq_step]
    obtain ⟨stk, acc, heq, hstk, hmem⟩ :=
      (rp_iterate_step hK hα le_rfl hLB (fun ψ => V (ψ, w)) φ).2 i
    rw [heq]
    have hS : (encRPState ((stk.map Subtype.val, acc), w)).length ≤ stateMax φ w :=
      rp_length_encRPState_le hK hα le_rfl hstk hmem (acc := acc) (w := w)
    refine Nat.add_le_add
      (Nat.mul_le_mul_left C_step (Nat.pow_le_pow_left (Nat.add_le_add_right hS 1) D_step)) ?_
    split_ifs with hc
    · cases stk with
      | nil => simp at hc
      | cons s rest =>
        obtain ⟨u, hu, rfl⟩ := hmem s List.mem_cons_self
        simp only [List.map_cons, List.headD_cons] at hc ⊢
        have hlen := rp_length_walk_le_of_isSparse hK hα le_rfl hu hc.2
        have henc := rp_length_encCNF_walk_le hK hα le_rfl hu
        let ψ := ((rpRule hK hα).tree.walk (rpRootState le_rfl φ) u).1
        have h1 : (2 : ℝ) ^ (δ_small * ψ.length) ≤
            (2 : ℝ) ^ (δ_small * ((occ * φ.numVars + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) hδs_pos.le)
        have h2 : (((encCNF ψ).length : ℝ) + 1) ^ e_v ≤ ((rpNodeBound 3 α φ : ℝ) + 1) ^ e_v :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right henc 1) e_v
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h4 := (hTv_le ψ w).trans (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl h3) (Nat.cast_nonneg C_v)) le_rfl)
        exact Nat.mul_le_mul_left C_step (Nat.cast_le.mp (h4.trans (Nat.le_ceil _)))
    · exact Nat.zero_le _
  have hround_s : ∀ p : CNF ℕ × List Bool, ∀ i ≤ Sparsify.rounds M p.1,
      (fun s : RPState => C_step * ((encRPState s).length + 1) ^ D_step +
        if s.1.1.isEmpty = false ∧ isSparse (threshold 3 α) 3 (s.1.1.headD []) = true then
          C_step * Sv (s.1.1.headD [], s.2) else 0)
        ((rpStep 3 α V)^[i] (([Sparsify.root 3 p.1], false), p.2)) ≤
      C_step * (stateMax p.1 p.2 + 1) ^ D_step + C_step * leafMax p.1 p.2 := by
    intro p i hi
    refine le_trans ?_ (hround_t p i hi)
    refine Nat.add_le_add le_rfl ?_
    split_ifs
    · exact Nat.mul_le_mul_left C_step (hSv_le _ _)
    · exact le_rfl
  have hstate : ∀ p : CNF ℕ × List Bool, ∀ i ≤ Sparsify.rounds M p.1,
      (encRPState ((rpStep 3 α V)^[i] (([Sparsify.root 3 p.1], false), p.2))).length ≤
        stateMax p.1 p.2 := by
    intro ⟨φ, w⟩ i _
    rw [iterate_rpStep_eq_step]
    obtain ⟨stk, acc, heq, hstk, hmem⟩ :=
      (rp_iterate_step hK hα le_rfl hLB (fun ψ => V (ψ, w)) φ).2 i
    rw [heq]
    exact rp_length_encRPState_le hK hα le_rfl hstk hmem
  have hiter := (ComputableInO.iterate hn.inO hi.inO hstep hround_t hround_s hstate).fst'.snd'
  have hVroot_O := ha_deg.inO.comp (hw_deg.inO.prod hiter)
  -- Check `RP` error bounds for `rpSearch 3 α 3 M V` at seed length `ℓ_root φ`
  have hno_root : ∀ φ ∈ (ofSet (KSAT 3)).no,
      (acceptCount (rpSearch 3 α 3 M V) φ (ℓ_root φ) : ℝ) ≤
        (ErrorModel.oneSidedRP ε_err hε0.le hε1).noErr * (2 : ℝ) ^ ℓ_root φ :=
    rpSearch_no_error_aux hα hLB hε0.le hε1 hV_no
  have hyes_root : ∀ φ ∈ (ofSet (KSAT 3)).yes,
      (acceptCount (fun p => !rpSearch 3 α 3 M V p) φ (ℓ_root φ) : ℝ) ≤
        (ErrorModel.oneSidedRP ε_err hε0.le hε1).yesErr * (2 : ℝ) ^ ℓ_root φ :=
    rpSearch_yes_error_aux hα hLB hε0.le hε1 hℓ_mono hV_pref hV_yes
  -- Bound total runtime for `SolvesWithErrorInExpTime`
  have hδ_le_of : ∀ k : ℕ, k ≤ D_tot → (k : ℝ) * (δ_small * (occ : ℝ)) ≤ δ / 4 := fun k hk => by
    have hkR : (k : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast hk
    have hoccR : (occ : ℝ) ≤ ((occ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : occ ≤ occ + 1)
    have hDne : (D_tot : ℝ) ≠ 0 := by positivity
    have hoccne : ((occ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc (k : ℝ) * (δ_small * (occ : ℝ))
        ≤ (D_tot : ℝ) * (δ_small * ((occ + 1 : ℕ) : ℝ)) := by gcongr
      _ = δ / 4 := by dsimp only [δ_small]; field_simp [hDne, hoccne]
  let Kx := 3 * base 3 α ^ (2 * 3)
  let c₁ := (1 + Kx) * (6 * 3 + 1)
  let c₂ := 2 * (Kx + 1) * (2 * c₁ + 1) + 2
  let E := max (d_num + e_ℓ + 1) (dn + di + dw + 3 * D_step + 2 * e_v + 6)
  let B_w : ℝ := (C_ℓ : ℝ) * (2 : ℝ) ^ δ_small + 1
  let C_ellR : ℝ := 1 + (C_ℓ : ℝ) * (2 : ℝ) ^ δ_small * ((2 * (occ + 1) : ℕ) : ℝ) ^ e_ℓ + C_ℓ
  let C_pre : ℝ := (2 : ℝ) ^ dw * (3 ^ dw + B_w ^ dw) + (2 : ℝ) ^ dn * (3 ^ dn + B_w ^ dn) +
    (2 : ℝ) ^ di * (3 ^ di + B_w ^ di) + (5 : ℝ) ^ da + 4
  let C_st : ℝ := (2 : ℝ) ^ D_step * ((2 * (c₂ : ℝ) + 2) ^ D_step + B_w ^ D_step)
  let C_lf : ℝ := (C_v : ℝ) * (B_w ^ d_w + (2 : ℝ) ^ δ_small * ((c₁ : ℝ) + 1) ^ e_v) + C_v + 1
  let C_rnd : ℝ := (C_step : ℝ) * C_st + (C_step : ℝ) * C_lf + (2 * (c₂ : ℝ) + 1 + B_w) + 16
  let C_tot : ℕ := ⌈1 + C_ellR + C_pre + 5 * C_rnd⌉₊ + 1
  refine ⟨E, ℓ_root, rpSearch 3 α 3 M V, _, _, _, _, C_tot, hℓ_root_O, hVroot_O, ?_, hyes_root,
    hno_root⟩
  intro φ w hw
  dsimp only [Function.comp_apply]
  refine rp_sparsify_time_bound_aux (D_tot := D_tot) hδ hδs_pos hMδ ?_ ?_ ?_ ?_ ?_ ?_
    hδ_le_of hℓ_le hTℓ_le φ w hw _ <;> omega

end SparsifyRP

end Papers.arxiv_2301_01696
