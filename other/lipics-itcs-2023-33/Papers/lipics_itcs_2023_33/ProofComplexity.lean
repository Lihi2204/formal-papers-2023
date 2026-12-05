module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Nikhil S. Mande,
   Swagato Sanyal, and Suhail Sherif, "Lifting to Parity Decision Trees via Stifling",
   lipics-itcs-2023-33, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_33.MainTheorems
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Proof Complexity Consequences (`Section 1.1`)

This module formalizes the proof complexity lifting results from Section 1.1 of "Lifting to Parity
Decision Trees via Stifling" (`lipics-itcs-2023-33`, DOI: `10.4230/LIPIcs.ITCS.2023.33`):

* `Papers.lipics_itcs_2023_33.cnfSearchRel`: the falsified-clause search relation `S_C`.
* `Papers.lipics_itcs_2023_33.composeCNF`: the composed CNF formula `C ∘ g` on `n * m` variables
  via `Fin n × Fin m`, with size bound `φ.length * 2 ^ (m * w)` and clause width bound `m * w`.
* `Papers.lipics_itcs_2023_33.proofComplexity_pdtSize_lifting`,
  `Papers.lipics_itcs_2023_33.proofComplexity_pdtDepth_lifting`,
  `Papers.lipics_itcs_2023_33.proofComplexity_sdtDepth_lifting`: lifting decision-tree depth
  of the CNF search relation `S_C` (and hence tree-like resolution size/depth bounds via
  `Cslib.Logic.PL.CNF.Derivation.findsFalsifiedClause_toDecisionTree`) to parity decision tree size
  and depth bounds on the composed formula `C ∘ g`.
-/

public section

namespace Papers.lipics_itcs_2023_33

open Cslib Cslib.BitString Cslib.Logic.PL Finset

/-- The canonical falsified-clause search relation `S_φ(x, c) := c ∈ φ ∧ c(x) = false`
(`Section 1.1`). -/
@[expose] def cnfSearchRel {V : Type*} (φ : CNF V) (x : V → Bool) (c : Clause V) : Prop :=
  c ∈ φ ∧ c.eval x = false

/-- If `φ` is unsatisfiable, then the search relation `cnfSearchRel φ` is total. -/
theorem cnfSearchRel_total {V : Type*} {φ : CNF V} (hunsat : ¬ φ.Satisfiable) :
    ∀ x : V → Bool, ∃ c : Clause V, cnfSearchRel φ x c := by
  intro x
  have hne : φ.eval x ≠ true := fun h => hunsat ⟨x, h⟩
  have hfalse : φ.eval x = false := Bool.eq_false_iff.mpr hne
  by_contra hnone
  push Not at hnone
  have hall : φ.eval x = true := CNF.eval_eq_true_iff x φ |>.mpr fun c hc =>
    Bool.eq_true_of_not_eq_false fun he => hnone c ⟨hc, he⟩
  rw [hall] at hfalse
  cases hfalse

/-- A tree-like resolution refutation `d : φ.Derivation []` yields a decision tree computing
`cnfSearchRel φ` (`Section 1.1`,
  via `Cslib.Logic.PL.CNF.Derivation.findsFalsifiedClause_toDecisionTree`). -/
theorem dtComputesRel_cnfSearchRel_of_derivation {V : Type*} [DecidableEq V] {φ : CNF V}
    (d : φ.Derivation []) : DTComputesRel d.toDecisionTree (cnfSearchRel φ) :=
  fun x => d.findsFalsifiedClause_toDecisionTree x

/-- Consequently `dtDepth (cnfSearchRel φ) ≤ d.toDecisionTree.depth` for any tree-like resolution
refutation `d`. -/
theorem dtDepth_cnfSearchRel_le_derivation {V : Type*} [DecidableEq V] {φ : CNF V}
    (d : φ.Derivation []) : dtDepth (cnfSearchRel φ) ≤ d.toDecisionTree.depth :=
  dtDepth_le_depth (dtComputesRel_cnfSearchRel_of_derivation d)

/-- Variables appearing in a clause `c : Clause (Fin n)`. -/
private def clauseVars {n : ℕ} (c : Clause (Fin n)) : Finset (Fin n) :=
  c.toFinset.image Prod.fst

private theorem card_clauseVars_le_width {n : ℕ} (c : Clause (Fin n)) :
    (clauseVars c).card ≤ c.width :=
  Finset.card_image_le

/-- Block variables over `Fin n × Fin m` associated with a clause `c`. -/
private def clauseBlockVars {n m : ℕ} (c : Clause (Fin n)) : Finset (Fin n × Fin m) :=
  clauseVars c ×ˢ Finset.univ

private theorem card_clauseBlockVars_le {n m : ℕ} (c : Clause (Fin n)) :
    (clauseBlockVars (m := m) c).card ≤ m * c.width := by
  rw [clauseBlockVars, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left m (card_clauseVars_le_width c)

private noncomputable def evalLocalOnClause {n m : ℕ} (g : BitString m → Bool)
    (c : Clause (Fin n)) (α : ↥(clauseBlockVars (m := m) c) → Bool) : BitString n :=
  fun i => if hi : i ∈ clauseVars c then
    g fun j => α ⟨(i, j), Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩⟩
  else false

private noncomputable def clauseOfLocalAssign {n m : ℕ} (c : Clause (Fin n))
    (α : ↥(clauseBlockVars (m := m) c) → Bool) : Clause (Fin n × Fin m) :=
  (clauseBlockVars (m := m) c).toList.attach.map fun p =>
    (p.1, !(α ⟨p.1, Finset.mem_toList.mp p.2⟩))

private theorem eval_clauseOfLocalAssign_eq_false_iff {n m : ℕ} (c : Clause (Fin n))
    (α : ↥(clauseBlockVars (m := m) c) → Bool) (y : Fin n × Fin m → Bool) :
    (clauseOfLocalAssign c α).eval y = false ↔
      ∀ p : ↥(clauseBlockVars (m := m) c), y p.1 = α p := by
  rw [Clause.eval_eq_false_iff]
  simp only [clauseOfLocalAssign, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · intro h p
    have hp := h (p.1, !(α p)) ⟨p.1, Finset.mem_toList.mpr p.2, rfl⟩
    simpa [Bool.not_not] using hp
  · intro h l ⟨q, hq, hl⟩
    rw [← hl]
    simpa [Bool.not_not] using h ⟨q, Finset.mem_toList.mp hq⟩

private theorem length_clauseOfLocalAssign {n m : ℕ} (c : Clause (Fin n))
    (α : ↥(clauseBlockVars (m := m) c) → Bool) :
    (clauseOfLocalAssign c α).length = (clauseBlockVars (m := m) c).card := by
  simp [clauseOfLocalAssign, Finset.length_toList]

/-- Canonical CNF expansion `Γ_c` of a single clause `c` composed with gadget
`g : BitString m → Bool`. -/
noncomputable def expandClause {n m : ℕ} (g : BitString m → Bool) (c : Clause (Fin n)) :
    CNF (Fin n × Fin m) :=
  let bad := (Finset.univ : Finset (↥(clauseBlockVars (m := m) c) → Bool)).filter
    fun α => c.eval (evalLocalOnClause g c α) = false
  bad.toList.map (clauseOfLocalAssign c)

/-- The composed CNF formula `φ ∘ g` on variables `Fin n × Fin m` (`Section 1.1`). -/
noncomputable def composeCNF {n m : ℕ} (φ : CNF (Fin n)) (g : BitString m → Bool) :
    CNF (Fin n × Fin m) :=
  φ.flatMap (expandClause g)

theorem length_expandClause_le {n m : ℕ} (g : BitString m → Bool) (c : Clause (Fin n)) :
    (expandClause g c).length ≤ 2 ^ (m * c.width) := by
  classical
  simp only [expandClause, List.length_map, Finset.length_toList]
  have hle : ((Finset.univ : Finset (↥(clauseBlockVars (m := m) c) → Bool)).filter
      fun α => c.eval (evalLocalOnClause g c α) = false).card ≤
      Fintype.card (↥(clauseBlockVars (m := m) c) → Bool) := Finset.card_filter_le _ _
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hle
  exact hle.trans (Nat.pow_le_pow_right (by decide) (card_clauseBlockVars_le c))

theorem width_mem_expandClause_le {n m : ℕ} (g : BitString m → Bool) (c : Clause (Fin n))
    {D : Clause (Fin n × Fin m)} (hD : D ∈ expandClause g c) :
    D.width ≤ m * c.width := by
  simp only [expandClause, List.mem_map] at hD
  obtain ⟨α, _, rfl⟩ := hD
  exact (List.toFinset_card_le _).trans
    ((length_clauseOfLocalAssign c α).le.trans (card_clauseBlockVars_le c))

/-- Clause count bound for `composeCNF φ g` (`Section 1.1`): at most `φ.length * 2 ^ (m * w)`. -/
theorem length_composeCNF_le {n m w : ℕ} (φ : CNF (Fin n)) (g : BitString m → Bool)
    (hw : ∀ c ∈ φ, c.width ≤ w) :
    (composeCNF φ g).length ≤ φ.length * 2 ^ (m * w) := by
  simp only [composeCNF, List.length_flatMap]
  induction φ with
  | nil => simp
  | cons c rest ih =>
    have hc : (expandClause g c).length ≤ 2 ^ (m * w) :=
      (length_expandClause_le g c).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left m (hw c List.mem_cons_self)))
    have hrest := ih fun c' hc' => hw c' (List.mem_cons_of_mem _ hc')
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Clause width bound for `composeCNF φ g` (`Section 1.1`): every clause has width at most
`m * w`. -/
theorem width_mem_composeCNF_le {n m w : ℕ} (φ : CNF (Fin n)) (g : BitString m → Bool)
    (hw : ∀ c ∈ φ, c.width ≤ w) {D : Clause (Fin n × Fin m)} (hD : D ∈ composeCNF φ g) :
    D.width ≤ m * w := by
  simp only [composeCNF, List.mem_flatMap] at hD
  obtain ⟨c, hc, hDc⟩ := hD
  exact (width_mem_expandClause_le g c hDc).trans (Nat.mul_le_mul_left m (hw c hc))

private theorem clause_eval_of_mem_expandClause_eq_false {n m : ℕ} (g : BitString m → Bool)
    {c : Clause (Fin n)} {D : Clause (Fin n × Fin m)} (hD : D ∈ expandClause g c)
    {y : Fin n × Fin m → Bool} (hy : D.eval y = false) :
    c.eval (fun i => g (fun j => y (i, j))) = false := by
  simp only [expandClause, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and] at hD
  obtain ⟨α, hα, rfl⟩ := hD
  have hagree : ∀ p : ↥(clauseBlockVars (m := m) c), y p.1 = α p :=
    (eval_clauseOfLocalAssign_eq_false_iff c α y).mp hy
  have hcongr : c.eval (fun i => g (fun j => y (i, j))) = c.eval (evalLocalOnClause g c α) := by
    refine Clause.eval_congr fun l hl => ?_
    have hi : l.1 ∈ clauseVars c := Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩
    simp only [evalLocalOnClause, hi, ↓reduceDIte]
    congr 1
    ext j
    exact hagree ⟨(l.1, j), Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩⟩
  rw [hcongr, hα]

private theorem exists_mem_expandClause_eq_false {n m : ℕ} (g : BitString m → Bool)
    {c : Clause (Fin n)} {y : Fin n × Fin m → Bool}
    (hc : c.eval (fun i => g (fun j => y (i, j))) = false) :
    ∃ D ∈ expandClause g c, D.eval y = false := by
  let α : ↥(clauseBlockVars (m := m) c) → Bool := fun p => y p.1
  refine ⟨clauseOfLocalAssign c α, ?_,
    (eval_clauseOfLocalAssign_eq_false_iff c α y).mpr fun _ => rfl⟩
  simp only [expandClause, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨α, ?_, rfl⟩
  have hcongr : c.eval (evalLocalOnClause g c α) = c.eval (fun i => g (fun j => y (i, j))) := by
    refine Clause.eval_congr fun l hl => ?_
    have hi : l.1 ∈ clauseVars c := Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩
    simp [evalLocalOnClause, hi, α]
  rw [hcongr, hc]

private theorem leafCount_dtMap {ι R S : Type*} (f : R → S) (t : DecisionTree ι R) :
    (t.map f).leafCount = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp [DecisionTree.map, DecisionTree.leafCount, ih₀, ih₁]

private def mapSDT {ι R S : Type*} (f : R → S) :
    SubspaceDecisionTree ι R → SubspaceDecisionTree ι S
  | .leaf r => .leaf (f r)
  | .node A t₀ t₁ => .node A (mapSDT f t₀) (mapSDT f t₁)

private theorem eval_mapSDT {ι R S : Type*} (f : R → S) (t : SubspaceDecisionTree ι R)
    (y : ι → Bool) : (mapSDT f t).eval y = f (t.eval y) := by
  induction t with
  | leaf _ => rfl
  | node A t₀ t₁ ih₀ ih₁ =>
    classical
    simp only [mapSDT, SubspaceDecisionTree.eval_node]
    split_ifs <;> simp [ih₀, ih₁]

private theorem depth_mapSDT {ι R S : Type*} (f : R → S) (t : SubspaceDecisionTree ι R) :
    (mapSDT f t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ t₀ t₁ ih₀ ih₁ => simp [mapSDT, ih₀, ih₁]

private theorem pdtSize_composeRel_le_composeCNF {n m : ℕ} (φ : CNF (Fin n))
    (g : BitString m → Bool) (hunsat : ¬ φ.Satisfiable) :
    pdtSize (composeRel (cnfSearchRel φ) g) ≤ pdtSize (cnfSearchRel (composeCNF φ g)) := by
  classical
  have htot_cnf : ∀ y : Fin n × Fin m → Bool, ∃ D, cnfSearchRel (composeCNF φ g) y D := by
    intro y
    obtain ⟨c, hc, hce⟩ := cnfSearchRel_total hunsat (fun i => g (fun j => y (i, j)))
    obtain ⟨D, hDc, hDe⟩ := exists_mem_expandClause_eq_false g hce
    exact ⟨D, List.mem_flatMap.mpr ⟨c, hc, hDc⟩, hDe⟩
  obtain ⟨t, ht, hts⟩ := exists_pdt_size_eq htot_cnf
  let parentClause (D : Clause (Fin n × Fin m)) : Clause (Fin n) :=
    if hD : D ∈ composeCNF φ g then (List.mem_flatMap.mp hD).choose
    else (cnfSearchRel_total hunsat (fun _ => false)).choose
  let t' : ParityDecisionTree (Fin n × Fin m) (Clause (Fin n)) := t.map parentClause
  have ht' : PDTComputesRel t' (composeRel (cnfSearchRel φ) g) := by
    intro y
    have hev : pdtEval t' y = parentClause (pdtEval t y) := pdtEval_map t parentClause y
    rw [hev]
    obtain ⟨hmem, heval⟩ := ht y
    simp only [parentClause, hmem, ↓reduceDIte]
    have hspec := (List.mem_flatMap.mp hmem).choose_spec
    exact ⟨hspec.1, clause_eval_of_mem_expandClause_eq_false g hspec.2 heval⟩
  exact (pdtSize_le_leafCount ht').trans (by simpa [t', leafCount_dtMap] using hts.le)

private theorem sdtDepth_composeRel_le_composeCNF {n m : ℕ} (φ : CNF (Fin n))
    (g : BitString m → Bool) (hunsat : ¬ φ.Satisfiable) :
    sdtDepth (composeRel (cnfSearchRel φ) g) ≤ sdtDepth (cnfSearchRel (composeCNF φ g)) := by
  classical
  have htot_cnf : ∀ y : Fin n × Fin m → Bool, ∃ D, cnfSearchRel (composeCNF φ g) y D := by
    intro y
    obtain ⟨c, hc, hce⟩ := cnfSearchRel_total hunsat (fun i => g (fun j => y (i, j)))
    obtain ⟨D, hDc, hDe⟩ := exists_mem_expandClause_eq_false g hce
    exact ⟨D, List.mem_flatMap.mpr ⟨c, hc, hDc⟩, hDe⟩
  obtain ⟨t, ht, htd⟩ := exists_sdt_depth_eq htot_cnf
  let parentClause (D : Clause (Fin n × Fin m)) : Clause (Fin n) :=
    if hD : D ∈ composeCNF φ g then (List.mem_flatMap.mp hD).choose
    else (cnfSearchRel_total hunsat (fun _ => false)).choose
  have ht' : (mapSDT parentClause t).ComputesRel (composeRel (cnfSearchRel φ) g) := by
    intro y
    rw [eval_mapSDT]
    obtain ⟨hmem, heval_y⟩ := ht y
    simp only [parentClause, hmem, ↓reduceDIte]
    have hspec := (List.mem_flatMap.mp hmem).choose_spec
    exact ⟨hspec.1, clause_eval_of_mem_expandClause_eq_false g hspec.2 heval_y⟩
  exact (sdtDepth_le_depth ht').trans ((depth_mapSDT parentClause t).le.trans htd.le)

/-- **Proof complexity PDT-size lifting (`Section 1.1`)**: for any unsatisfiable CNF formula `φ`
on `n` variables and any `k`-stifled gadget `g : BitString m → Bool`, every parity decision tree
solving the search problem for `composeCNF φ g` has at least `2 ^ (DT(S_φ) * k)` leaves. -/
theorem proofComplexity_pdtSize_lifting {n m k : ℕ} {φ : CNF (Fin n)}
    (hunsat : ¬ φ.Satisfiable) {g : BitString m → Bool} (hg : Stifled k g) :
    2 ^ (dtDepth (cnfSearchRel φ) * k) ≤ pdtSize (cnfSearchRel (composeCNF φ g)) :=
  (theorem2 (cnfSearchRel_total hunsat) hg).trans
    (pdtSize_composeRel_le_composeCNF φ g hunsat)

/-- **Proof complexity sDT-depth lifting (`Section 1.1`)**. -/
theorem proofComplexity_sdtDepth_lifting {n m k : ℕ} {φ : CNF (Fin n)}
    (hunsat : ¬ φ.Satisfiable) {g : BitString m → Bool} (hg : Stifled k g) :
    dtDepth (cnfSearchRel φ) * k ≤ sdtDepth (cnfSearchRel (composeCNF φ g)) :=
  (theorem3 (cnfSearchRel_total hunsat) hg).trans
    (sdtDepth_composeRel_le_composeCNF φ g hunsat)

/-- **Proof complexity PDT-depth lifting (`Section 1.1`)**. -/
theorem proofComplexity_pdtDepth_lifting {n m k : ℕ} {φ : CNF (Fin n)}
    (hunsat : ¬ φ.Satisfiable) {g : BitString m → Bool} (hg : Stifled k g) :
    dtDepth (cnfSearchRel φ) * k ≤ pdtDepth (cnfSearchRel (composeCNF φ g)) := by
  have htot_cnf : ∀ y : Fin n × Fin m → Bool, ∃ D, cnfSearchRel (composeCNF φ g) y D := by
    intro y
    obtain ⟨c, hc, hce⟩ := cnfSearchRel_total hunsat (fun i => g (fun j => y (i, j)))
    obtain ⟨D, hDc, hDe⟩ := exists_mem_expandClause_eq_false g hce
    exact ⟨D, List.mem_flatMap.mpr ⟨c, hc, hDc⟩, hDe⟩
  exact (proofComplexity_sdtDepth_lifting hunsat hg).trans (sdtDepth_le_pdtDepth htot_cnf)

end Papers.lipics_itcs_2023_33
