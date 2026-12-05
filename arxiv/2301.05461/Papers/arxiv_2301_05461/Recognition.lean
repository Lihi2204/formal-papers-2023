module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Endre Boros, Kazuhisa
   Makino, "Hypergraph Horn functions", arXiv:2301.05461, https://arxiv.org/abs/2301.05461.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05461.CoreComputation

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Hypergraph Horn Functions: Polynomial-Time Recognition

Correctness and polynomial-time computability of Algorithm 2 (`\label{alg:Horn-detection}`,
`\label{t-Q1-solution}`) from Section 5.2 of *Hypergraph Horn Functions*
(`hypergraph_horn.tex`, `arXiv:2301.05461v1`), inside
`Papers.arxiv_2301_05461`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Computability Finset

/-! ### 1. Hypergraph Horn Recognition Algorithm (`alg:Horn-detection`, `t-Q1-solution`) -/

/-- One step `s` of Algorithm 2 (`alg:Horn-detection`), handling clause `s / Φ.numVars`. -/
def recognizeStep (Φ : FinHornCNF) (s : ℕ) (st : Bool × List (Finset (Fin Φ.numVars))) :
    Bool × List (Finset (Fin Φ.numVars)) :=
  if !st.1 then st else match Φ.clauses[s / Φ.numVars]? with
    | none => st
    | some c => let T := forwardChain (circularCNF st.2.toFinset) c.1
      if c.2 ∈ T then st else match (List.finRange Φ.numVars).find?
          (fun u ↦ decide (u ∉ T ∧ u ∈ algCore Φ.toFinset (insert u T))) with
        | some u => (true, st.2 ++ [algCore Φ.toFinset (insert u T)])
        | none => (false, st.2)
/-- Definitional unfolding of `recognizeStep`. -/
lemma recognizeStep_def (Φ : FinHornCNF) (s : ℕ) (st : Bool × List (Finset (Fin Φ.numVars))) :
    recognizeStep Φ s st = if !st.1 then st else match Φ.clauses[s / Φ.numVars]? with
      | none => st | some c => let T := forwardChain (circularCNF st.2.toFinset) c.1
        if c.2 ∈ T then st else match (List.finRange Φ.numVars).find?
            (fun u ↦ decide (u ∉ T ∧ u ∈ algCore Φ.toFinset (insert u T))) with
          | some u => (true, st.2 ++ [algCore Φ.toFinset (insert u T)])
          | none => (false, st.2) := rfl

/-- Iterative state of Algorithm 2 (`alg:Horn-detection`) after `k` steps from
`(Φ.isDefiniteBool, [])`. -/
def recognizeState (Φ : FinHornCNF) : ℕ → Bool × List (Finset (Fin Φ.numVars))
  | 0 => (Φ.isDefiniteBool, [])
  | k + 1 => recognizeStep Φ k (recognizeState Φ k)
/-- Definitional unfolding of `recognizeState`. -/
lemma recognizeState_def (Φ : FinHornCNF) (k : ℕ) : recognizeState Φ k = match k with
    | 0 => (Φ.isDefiniteBool, []) | m + 1 => recognizeStep Φ m (recognizeState Φ m) := by
  cases k <;> rfl
/-- Initial state of `recognizeState` at step `0`. -/
@[simp, grind =] lemma recognizeState_zero (Φ : FinHornCNF) :
    recognizeState Φ 0 = (Φ.isDefiniteBool, []) := rfl
/-- Step recurrence of `recognizeState`. -/
@[simp, grind =] lemma recognizeState_succ (Φ : FinHornCNF) (k : ℕ) :
    recognizeState Φ (k + 1) = recognizeStep Φ k (recognizeState Φ k) := rfl

/-- Algorithm 2 (`alg:Horn-detection`): decides whether `Φ` is a definite Horn CNF representing a
hypergraph Horn function and, if so, constructs a circular hypergraph `H` with
`H.edges.length ≤ Φ.numVars * Φ.clauses.length`. -/
def recognizeHypergraphHorn (Φ : FinHornCNF) : Option FinHypergraph :=
  if Φ.isDefiniteBool then
    let st := recognizeState Φ (Φ.clauses.length * Φ.numVars)
    if st.1 then some ⟨Φ.numVars, st.2⟩ else none else none
/-- Definitional unfolding of `recognizeHypergraphHorn`. -/
lemma recognizeHypergraphHorn_def (Φ : FinHornCNF) :
    recognizeHypergraphHorn Φ = if Φ.isDefiniteBool then
      let st := recognizeState Φ (Φ.clauses.length * Φ.numVars)
      if st.1 then some ⟨Φ.numVars, st.2⟩ else none else none := rfl

private lemma forwardChain_circularCNF_mono {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : Finset (Finset V)} (hsub : H₁ ⊆ H₂) (X : Finset V) :
    forwardChain (circularCNF H₁) X ⊆ forwardChain (circularCNF H₂) X := by
  rw [forwardChain_eq_hornClosure]
  exact hornClosure_minimal ((le_iff_trueFinset_subset.mp
    (evalHornCNF_anti (circularCNF_mono hsub))) (forwardChain_mem_trueFinset _ X))
    (subset_forwardChain _ X)
private lemma recognizeStep_flag_imp (Φ : FinHornCNF) (s : ℕ)
    (st : Bool × List (Finset (Fin Φ.numVars))) (h : (recognizeStep Φ s st).1 = true) :
    st.1 = true := by
  cases hst : st.1 <;> [rw [recognizeStep_def, hst] at h; rfl]; simp [hst] at h
private lemma recognizeStep_toFinset_subset (Φ : FinHornCNF) (s : ℕ)
    (st : Bool × List (Finset (Fin Φ.numVars))) :
    st.2.toFinset ⊆ (recognizeStep Φ s st).2.toFinset := by
  rw [recognizeStep_def]; by_cases h1 : st.1 = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases Φ.clauses[s / Φ.numVars]? with | none => exact Subset.rfl | some c =>
      dsimp only; split_ifs
      · exact Subset.rfl
      · cases (List.finRange Φ.numVars).find? _ with
        | none => exact Subset.rfl
        | some _ => exact fun E hE ↦ by simp [List.mem_toFinset.mp hE]
  · simp [h1]
private lemma recognizeState_flag_mono {Φ : FinHornCNF} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : (recognizeState Φ k₂).1 = true) : (recognizeState Φ k₁).1 = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk; induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Nat.add_succ, recognizeState_succ] at h; exact ih (recognizeStep_flag_imp _ _ _ h)
private lemma recognizeState_toFinset_mono {Φ : FinHornCNF} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (recognizeState Φ k₁).2.toFinset ⊆ (recognizeState Φ k₂).2.toFinset := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk; induction d with
  | zero => exact Subset.rfl
  | succ d ih =>
    rw [Nat.add_succ, recognizeState_succ]; exact ih.trans (recognizeStep_toFinset_subset _ _ _)
private lemma recognizeState_length_le (Φ : FinHornCNF) (k : ℕ) :
    (recognizeState Φ k).2.length ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [recognizeState_succ, recognizeStep_def]; by_cases h1 : (recognizeState Φ k).1 = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases Φ.clauses[k / Φ.numVars]? with
      | none => dsimp only; omega
      | some c =>
        dsimp only; split_ifs
        · omega
        · cases (List.finRange Φ.numVars).find? _ <;> simp <;> omega
    · simp only [h1, Bool.not_false, ↓reduceIte]; omega
private lemma recognizeState_subset_implicateSets (Φ : FinHornCNF) (k : ℕ) :
    (recognizeState Φ k).2.toFinset ⊆ implicateSets (evalHornCNF Φ.toFinset) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [recognizeState_succ, recognizeStep_def]; by_cases h1 : (recognizeState Φ k).1 = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases Φ.clauses[k / Φ.numVars]? with
      | none => exact ih
      | some c =>
        dsimp only; split_ifs
        · exact ih
        · cases (List.finRange Φ.numVars).find? _ with
          | none => exact ih
          | some _ =>
            intro E hE; rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hE
            rcases hE with hEk | rfl
            · exact ih (List.mem_toFinset.mpr hEk)
            · exact algCore_mem_implicateSets Φ.toFinset _
    · simp only [h1, Bool.not_false, ↓reduceIte]; exact ih
private lemma recognizeState_clause_progress {Φ : FinHornCNF} {i : ℕ} (hi : i < Φ.clauses.length)
    (j : ℕ) (hj : j ≤ Φ.numVars) :
    let st := recognizeState Φ (i * Φ.numVars + j); let c := Φ.clauses[i]
    st.1 = true → c.2 ∈ forwardChain (circularCNF st.2.toFinset) c.1 ∨
      j ≤ (forwardChain (circularCNF st.2.toFinset) c.1).card := by
  have hn : 0 < Φ.numVars := Fin.pos Φ.clauses[i].2; induction j with
  | zero => intro _ _ _; exact Or.inr (Nat.zero_le _)
  | succ j ih =>
    intro st c hst1; let st0 := recognizeState Φ (i * Φ.numVars + j)
    have hprev1 : st0.1 = true := by
      dsimp only [st] at hst1; rw [Nat.add_succ, recognizeState_succ] at hst1
      exact recognizeStep_flag_imp Φ _ _ hst1
    have hprev := ih (by omega) hprev1; let T0 := forwardChain (circularCNF st0.2.toFinset) c.1
    have hdiv : (i * Φ.numVars + j) / Φ.numVars = i := by
      rw [Nat.add_comm (i * Φ.numVars) j, Nat.mul_comm i Φ.numVars,
        Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hcl : Φ.clauses[(i * Φ.numVars + j) / Φ.numVars]? = some c := by
      rw [hdiv, List.getElem?_eq_getElem hi]
    have hst_eq : st = recognizeStep Φ (i * Φ.numVars + j) st0 := by
      simp only [st, st0, Nat.add_succ, recognizeState_succ]
    rw [hst_eq, recognizeStep_def] at hst1 ⊢
    simp only [hprev1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcl] at hst1 ⊢
    split_ifs at hst1 ⊢ with hcT
    · exact Or.inl hcT
    · cases hfind : (List.finRange Φ.numVars).find?
          (fun u ↦ decide (u ∉ T0 ∧ u ∈ algCore Φ.toFinset (insert u T0))) with
      | none => dsimp only [T0] at hfind; rw [hfind] at hst1; simp at hst1
      | some u =>
        dsimp only at hst1 ⊢
        have huP := List.find?_some hfind; rw [decide_eq_true_eq] at huP; obtain ⟨huT0, huCore⟩ :=
          huP
        let I := algCore Φ.toFinset (insert u T0)
        let H1 : Finset (Finset (Fin Φ.numVars)) := (st0.2 ++ [I]).toFinset
        let T1 := forwardChain (circularCNF H1) c.1
        have hT01 : T0 ⊆ T1 := forwardChain_circularCNF_mono (fun E hE ↦ by
          simp only [H1, List.mem_toFinset, List.mem_append, List.mem_singleton] at hE ⊢
          exact Or.inl hE) c.1
        have hIe_sub : I.erase u ⊆ T1 := fun x hx ↦ by
          obtain ⟨hxne, hxI⟩ := Finset.mem_erase.mp hx
          exact hT01 ((Finset.mem_insert.mp (algCore_subset _ _ hxI)).resolve_left hxne)
        have huT1 : u ∈ T1 := (evalHornCNF_eq_true_iff.mp (mem_trueFinset_iff.mp
          (forwardChain_mem_trueFinset (circularCNF H1) c.1))) (I.erase u, u)
          (mem_circularCNF_iff.mpr ⟨I, by simp [H1], u, huCore, rfl⟩) hIe_sub
        have hcard : T0.card < T1.card :=
          Finset.card_lt_card (hT01.ssubset_of_ne fun hEq ↦ huT0 (hEq ▸ huT1))
        have hprev' : c.2 ∈ T0 ∨ j ≤ T0.card := hprev
        change c.2 ∈ T1 ∨ j + 1 ≤ T1.card
        rcases hprev' with hc_old | hj_old
        · exact Or.inl (hT01 hc_old)
        · exact Or.inr (by omega)
private lemma recognizeState_mem_forwardChain_of_flag {Φ : FinHornCNF}
    (hflag : (recognizeState Φ (Φ.clauses.length * Φ.numVars)).1 = true)
    {i : ℕ} (hi : i < Φ.clauses.length) :
    Φ.clauses[i].2 ∈ forwardChain (circularCNF
      (recognizeState Φ (Φ.clauses.length * Φ.numVars)).2.toFinset) Φ.clauses[i].1 := by
  have hle : (i + 1) * Φ.numVars ≤ Φ.clauses.length * Φ.numVars := Nat.mul_le_mul_right _ hi
  have hstep1 : (recognizeState Φ (i * Φ.numVars + Φ.numVars)).1 = true := by
    rw [← Nat.add_one_mul]; exact recognizeState_flag_mono hle hflag
  have hmem_mid : Φ.clauses[i].2 ∈ forwardChain (circularCNF
      (recognizeState Φ (i * Φ.numVars + Φ.numVars)).2.toFinset) Φ.clauses[i].1 := by
    rcases recognizeState_clause_progress hi Φ.numVars le_rfl hstep1 with hmem | hcard
    · exact hmem
    · have hle_univ := (forwardChain (circularCNF
        (recognizeState Φ (i * Φ.numVars + Φ.numVars)).2.toFinset) Φ.clauses[i].1).card_le_univ
      rw [Fintype.card_fin] at hle_univ
      have huniv : forwardChain (circularCNF (recognizeState Φ
          (i * Φ.numVars + Φ.numVars)).2.toFinset) Φ.clauses[i].1 = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
      rw [huniv]; exact Finset.mem_univ _
  have hsub : (recognizeState Φ (i * Φ.numVars + Φ.numVars)).2.toFinset ⊆
      (recognizeState Φ (Φ.clauses.length * Φ.numVars)).2.toFinset := by
    rw [← Nat.add_one_mul]; exact recognizeState_toFinset_mono hle
  exact forwardChain_circularCNF_mono hsub Φ.clauses[i].1 hmem_mid
private lemma recognizeState_eval_eq_of_flag {Φ : FinHornCNF}
    (hflag : (recognizeState Φ (Φ.clauses.length * Φ.numVars)).1 = true) :
    evalHornCNF (circularCNF (recognizeState Φ (Φ.clauses.length * Φ.numVars)).2.toFinset) =
      evalHornCNF Φ.toFinset := by
  have hH_imp := recognizeState_subset_implicateSets Φ (Φ.clauses.length * Φ.numVars)
  refine le_antisymm ?_ ?_
  · rw [le_iff_trueFinset_subset]; intro X hX
    rw [mem_trueFinset_iff, evalHornCNF_eq_true_iff] at hX ⊢; intro c hc hcX
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (FinHornCNF.mem_toFinset_iff.mp hc)
    have hmem := recognizeState_mem_forwardChain_of_flag hflag hi
    rw [forwardChain_eq_hornClosure] at hmem
    exact hornClosure_minimal (mem_trueFinset_iff.mpr (evalHornCNF_eq_true_iff.mpr hX)) hcX hmem
  · rw [le_iff_trueFinset_subset]; intro T hT
    rw [mem_trueFinset_iff, evalHornCNF_circularCNF_eq_true_iff]; intro I hI
    have hIimp := mem_implicateSets_iff.mp (hH_imp hI); by_contra hcard
    obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨hvI, hvT⟩ := Finset.mem_sdiff.mp (hvEq ▸ Finset.mem_singleton_self v)
    have hIv_sub : I.erase v ⊆ T := fun x hx ↦ by
      obtain ⟨hxne, hxI⟩ := Finset.mem_erase.mp hx; by_contra hxT
      exact hxne (Finset.mem_singleton.mp (hvEq ▸ Finset.mem_sdiff.mpr ⟨hxI, hxT⟩))
    exact hvT ((isHornImplicate_iff.mp (hIimp v hvI)).2 T hT hIv_sub)
private lemma recognizeState_flag_of_mem_language {Φ : FinHornCNF}
    (hΦ : Φ ∈ hypergraphHornRecognitionLanguage) (k : ℕ) : (recognizeState Φ k).1 = true := by
  obtain ⟨hdef, hhg⟩ := mem_hypergraphHornRecognitionLanguage_iff.mp hΦ
  induction k with
  | zero => rw [recognizeState_zero, FinHornCNF.isDefiniteBool_eq_true_iff]; exact hdef
  | succ k ih =>
    rw [recognizeState_succ, recognizeStep_def]
    simp only [ih, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hcl : Φ.clauses[k / Φ.numVars]? with
    | none => exact ih
    | some c =>
      dsimp only; let T := forwardChain (circularCNF (recognizeState Φ k).2.toFinset) c.1
      by_cases hcT : c.2 ∈ T
      · change (if c.2 ∈ T then recognizeState Φ k else _).1 = true; simp only [hcT, ↓reduceIte]
        exact ih
      · change (if c.2 ∈ T then recognizeState Φ k else _).1 = true; simp only [hcT, ↓reduceIte]
        have hT_false : evalHornCNF Φ.toFinset T = false := evalHornCNF_eq_false_iff.mpr
          ⟨c, FinHornCNF.mem_toFinset_iff.mpr (List.mem_of_getElem? hcl),
            subset_forwardChain _ c.1, hcT⟩
        obtain ⟨I, hI, hcard⟩ := isHypergraphHorn_iff_forall_false.mp hhg T hT_false
        obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hcard
        obtain ⟨huI, huT⟩ := Finset.mem_sdiff.mp (huEq ▸ Finset.mem_singleton_self u)
        have hIsub : I ⊆ insert u T := fun x hx ↦ by
          by_cases hxT : x ∈ T
          · exact Finset.mem_insert_of_mem hxT
          · have hxu : x ∈ ({u} : Finset (Fin Φ.numVars)) :=
              huEq ▸ Finset.mem_sdiff.mpr ⟨hx, hxT⟩
            rw [Finset.mem_singleton.mp hxu]; exact Finset.mem_insert_self u T
        have huCore := subset_algCore_of_mem_implicateSets hI hIsub huI
        cases hfind : (List.finRange Φ.numVars).find?
            (fun w ↦ decide (w ∉ T ∧ w ∈ algCore Φ.toFinset (insert w T))) with
        | some _ => rfl
        | none =>
          exfalso; have hfalse := List.find?_eq_none.mp hfind u (List.mem_finRange u)
          rw [decide_eq_true_iff] at hfalse; exact hfalse ⟨huT, huCore⟩

/-- Soundness and size-bound specification of `recognizeHypergraphHorn`. -/
theorem recognizeHypergraphHorn_spec {Φ : FinHornCNF} {H : FinHypergraph}
    (h : recognizeHypergraphHorn Φ = some H) :
    Φ ∈ hypergraphHornRecognitionLanguage ∧
      H.numVars = Φ.numVars ∧ H.edges.length ≤ Φ.numVars * Φ.clauses.length ∧
      ∃ edges : List (Finset (Fin Φ.numVars)),
        H = ⟨Φ.numVars, edges⟩ ∧ edges.toFinset ⊆ implicateSets (evalHornCNF Φ.toFinset) ∧
        evalHornCNF (circularCNF edges.toFinset) = evalHornCNF Φ.toFinset := by
  rw [recognizeHypergraphHorn_def] at h; by_cases hdef : Φ.isDefiniteBool = true
  · simp only [hdef, ↓reduceIte] at h
    by_cases hflag : (recognizeState Φ (Φ.clauses.length * Φ.numVars)).1 = true
    · simp only [hflag, ↓reduceIte, Option.some.injEq] at h; subst h
      have heval := recognizeState_eval_eq_of_flag hflag
      exact ⟨mem_hypergraphHornRecognitionLanguage_iff.mpr
          ⟨FinHornCNF.isDefiniteBool_eq_true_iff.mp hdef,
            ⟨(recognizeState Φ (Φ.clauses.length * Φ.numVars)).2.toFinset, heval.symm⟩⟩,
        rfl, (recognizeState_length_le Φ _).trans_eq (Nat.mul_comm _ _),
        (recognizeState Φ (Φ.clauses.length * Φ.numVars)).2, rfl,
        recognizeState_subset_implicateSets Φ _, heval⟩
    · simp [hflag] at h
  · simp [hdef] at h

/-- Soundness and completeness of `recognizeHypergraphHorn`:
`(recognizeHypergraphHorn Φ).isSome ↔ Φ ∈ hypergraphHornRecognitionLanguage`. -/
theorem recognizeHypergraphHorn_eq_some_iff {Φ : FinHornCNF} :
    (recognizeHypergraphHorn Φ).isSome ↔ Φ ∈ hypergraphHornRecognitionLanguage := by
  refine ⟨fun hsome ↦ ?_, fun hΦ ↦ ?_⟩
  · obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hsome; exact (recognizeHypergraphHorn_spec hH).1
  · have hdef := FinHornCNF.isDefiniteBool_eq_true_iff.mpr
      (mem_hypergraphHornRecognitionLanguage_iff.mp hΦ).1
    have hflag := recognizeState_flag_of_mem_language hΦ (Φ.clauses.length * Φ.numVars)
    rw [recognizeHypergraphHorn_def]; simp [hdef, hflag]

/-- **Theorem `t-Q1-solution` (constructive hypergraph bound)**: every definite Horn CNF `Φ`
representing a hypergraph Horn function admits a circular hypergraph `H` over `Fin Φ.numVars` with
`H.card ≤ Φ.numVars * Φ.clauses.length`, `H ⊆ implicateSets (evalHornCNF Φ.toFinset)`, and
`evalHornCNF (circularCNF H) = evalHornCNF Φ.toFinset`. -/
theorem exists_hypergraphHorn_rep_of_mem_recognitionLanguage {Φ : FinHornCNF}
    (hΦ : Φ ∈ hypergraphHornRecognitionLanguage) :
    ∃ H : Finset (Finset (Fin Φ.numVars)),
      H.card ≤ Φ.numVars * Φ.clauses.length ∧
      H ⊆ implicateSets (evalHornCNF Φ.toFinset) ∧
      evalHornCNF (circularCNF H) = evalHornCNF Φ.toFinset := by
  obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp (recognizeHypergraphHorn_eq_some_iff.mpr hΦ)
  obtain ⟨-, -, hlen, edges, rfl, hsub, heval⟩ := recognizeHypergraphHorn_spec hH
  exact ⟨edges.toFinset, (List.toFinset_card_le edges).trans hlen, hsub, heval⟩

/-! ### 2. Bitvector Mirror `recStateVec`, Polynomial-Time Extraction, and `InP` -/

/-- One-step bitvector state transition mirroring `recognizeStep` for `recStateVec`. -/
def recStepVec (q : (FinHornCNF × ℕ) × List Bool) : List Bool :=
  let Φ := q.1.1; let s := q.1.2; let st := q.2; let n := Φ.numVars
  let ok := st.headD false; let esVec := st.tail
  let mEdges := if n = 0 then 0 else esVec.length / n; let i := if n = 0 then 0 else s / n
  let tVec := circForwardChainVec n mEdges esVec (clauseBodyVec Φ i); let hdVec := clauseHeadVec Φ i
  let good : ℕ → Bool := fun u ↦
    !(tVec.getD u false) && (algCoreVec Φ (bvInsert tVec u)).getD u false
  let hasGood := (List.range n).any good
  let uMin := ((List.range n).filter fun j ↦ (List.range (j + 1)).all fun k ↦ !(good k)).length
  let newEdge := algCoreVec Φ (bvInsert tVec uMin)
  if ok && decide (i < Φ.clauses.length) then
    if bvSubset hdVec tVec then st
    else if hasGood then true :: (esVec ++ newEdge) else false :: esVec
  else st
/-- Definitional unfolding of `recStepVec`. -/
lemma recStepVec_def (q : (FinHornCNF × ℕ) × List Bool) :
    recStepVec q =
      let Φ := q.1.1; let s := q.1.2; let st := q.2; let n := Φ.numVars
      let ok := st.headD false; let esVec := st.tail
      let mEdges := if n = 0 then 0 else esVec.length / n; let i := if n = 0 then 0 else s / n
      let tVec := circForwardChainVec n mEdges esVec (clauseBodyVec Φ i)
      let hdVec := clauseHeadVec Φ i
      let good : ℕ → Bool := fun u ↦
        !(tVec.getD u false) && (algCoreVec Φ (bvInsert tVec u)).getD u false
      let hasGood := (List.range n).any good
      let uMin :=
        ((List.range n).filter fun j ↦ (List.range (j + 1)).all fun k ↦ !(good k)).length
      let newEdge := algCoreVec Φ (bvInsert tVec uMin)
      if ok && decide (i < Φ.clauses.length) then
        if bvSubset hdVec tVec then st
        else if hasGood then true :: (esVec ++ newEdge) else false :: esVec
      else st := rfl

/-- Iterated bitvector state mirror of `recognizeState` via `iterUnary`. -/
def recStateVec (Φ : FinHornCNF) (k : ℕ) : List Bool :=
  iterUnary recStepVec (fun Φ ↦ [Φ.isDefiniteBool]) Φ k
/-- Definitional unfolding of `recStateVec`. -/
lemma recStateVec_def (Φ : FinHornCNF) (k : ℕ) :
    recStateVec Φ k = iterUnary recStepVec (fun Φ ↦ [Φ.isDefiniteBool]) Φ k := rfl
/-- Initial state of `recStateVec` at step `0`. -/
lemma recStateVec_zero (Φ : FinHornCNF) : recStateVec Φ 0 = [Φ.isDefiniteBool] := by
  rw [recStateVec_def, iterUnary_zero]
/-- Step recurrence of `recStateVec`. -/
@[simp, grind =] lemma recStateVec_succ (Φ : FinHornCNF) (k : ℕ) :
    recStateVec Φ (k + 1) = recStepVec ((Φ, k), recStateVec Φ k) := by
  rw [recStateVec_def, iterUnary_succ, ← recStateVec_def]

private lemma length_filter_range_lt (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter fun i ↦ decide (i < k)).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]
private lemma length_filter_all_not_eq_of_find {n : ℕ} {P : Fin n → Bool} {g : ℕ → Bool}
    (hg : ∀ (k : ℕ) (hk : k < n), g k = P ⟨k, hk⟩) {u₀ : Fin n}
    (hfind : (List.finRange n).find? P = some u₀) :
    ((List.range n).filter fun j ↦ (List.range (j + 1)).all fun k ↦ !(g k)).length = u₀.1 := by
  obtain ⟨hPu₀, idx, _, hget, hprev⟩ := List.find?_eq_some_iff_getElem.mp hfind
  have hidx_eq : idx = u₀.1 := by rw [List.getElem_finRange] at hget; exact congrArg Fin.val hget
  have hg_lt : ∀ (k : ℕ) (hk : k < u₀.1), g k = false := fun k hk ↦ by
    have hknot := hprev k (hidx_eq.symm ▸ hk); rw [List.getElem_finRange] at hknot
    rw [hg k (hk.trans u₀.2)]; simpa using hknot
  have hcongr : (List.range n).filter (fun j ↦ (List.range (j + 1)).all fun k ↦ !(g k)) =
      (List.range n).filter fun j ↦ decide (j < u₀.1) := by
    refine List.filter_congr fun j hj ↦ ?_
    rw [List.mem_range] at hj; rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun hall ↦ ?_,
      fun hju k hk ↦ by rw [List.mem_range] at hk; rw [hg_lt k (by omega)]; rfl⟩
    by_contra hge
    have hnot := hall u₀.1 (List.mem_range.mpr (by omega))
    rw [hg u₀.1 u₀.2, Fin.eta, hPu₀] at hnot; simp at hnot
  rw [hcongr]; exact length_filter_range_lt n u₀.1 u₀.2.le
private lemma any_range_eq_false_of_find_none {n : ℕ} {P : Fin n → Bool} {g : ℕ → Bool}
    (hg : ∀ (k : ℕ) (hk : k < n), g k = P ⟨k, hk⟩) (hfind : (List.finRange n).find? P = none) :
    (List.range n).any g = false := by
  rw [Bool.eq_false_iff]; intro hany; obtain ⟨k, hk, hgk⟩ := List.any_eq_true.mp hany
  rw [List.mem_range] at hk; rw [hg k hk] at hgk
  exact (List.find?_eq_none.mp hfind ⟨k, hk⟩ (List.mem_finRange _)) hgk

/-- Bitvector step correspondence between `recStepVec` and `recognizeStep`. -/
theorem recStepVec_eq (Φ : FinHornCNF) (s : ℕ) (st : Bool × List (Finset (Fin Φ.numVars))) :
    recStepVec ((Φ, s), st.1 :: hgPayload ⟨Φ.numVars, st.2⟩) =
      (recognizeStep Φ s st).1 :: hgPayload ⟨Φ.numVars, (recognizeStep Φ s st).2⟩ := by
  rw [recStepVec_def, recognizeStep_def]; dsimp only [List.headD_cons, List.tail_cons]
  by_cases hn0 : Φ.numVars = 0
  · have hm0 : Φ.clauses.length = 0 := by
      cases hcl : Φ.clauses with | nil => rfl | cons c _ => exact Fin.elim0 (hn0 ▸ c.2)
    cases hst_bool : st.1 <;> simp [hn0, hm0, hst_bool]
  · have hm_eq :
        (if Φ.numVars = 0 then 0 else (hgPayload ⟨Φ.numVars, st.2⟩).length / Φ.numVars) =
          st.2.length := by
      simp only [hn0, ↓reduceIte, length_hgPayload]
      exact Nat.mul_div_left _ (Nat.pos_of_ne_zero hn0)
    have hi_eq : (if Φ.numVars = 0 then 0 else s / Φ.numVars) = s / Φ.numVars := by simp [hn0]
    cases hst1 : st.1
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hst1]
    · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hi_eq, hm_eq]
      cases hcl : Φ.clauses[s / Φ.numVars]? with
      | none =>
        have hlt : ¬ (s / Φ.numVars < Φ.clauses.length) := fun hlt ↦ by
          rw [List.getElem?_eq_getElem hlt] at hcl; cases hcl
        simp [hlt, hst1]
      | some c =>
        have hi_lt : s / Φ.numVars < Φ.clauses.length := by
          by_contra hlt; rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hcl; cases hcl
        have hc_eq : Φ.clauses[s / Φ.numVars] = c :=
          Option.some.inj (by rw [List.getElem?_eq_getElem hi_lt] at hcl; exact hcl)
        simp only [decide_eq_true_eq, hi_lt, ↓reduceIte]
        let T := forwardChain (circularCNF st.2.toFinset) c.1
        have htVec : circForwardChainVec Φ.numVars st.2.length (hgPayload ⟨Φ.numVars, st.2⟩)
            (clauseBodyVec Φ (s / Φ.numVars)) = bitVec Φ.numVars T := by
          rw [clauseBodyVec_eq_bitVec hi_lt, hc_eq, hgPayload_def]
          exact circForwardChainVec_bitVec Φ.numVars st.2 c.1
        have hsub_eq : bvSubset (clauseHeadVec Φ (s / Φ.numVars)) (circForwardChainVec Φ.numVars
            st.2.length (hgPayload ⟨Φ.numVars, st.2⟩) (clauseBodyVec Φ (s / Φ.numVars))) =
            decide (c.2 ∈ T) := by
          rw [clauseHeadVec_eq_bitVec hi_lt, hc_eq, htVec, bvSubset_bitVec]
          simp [Finset.singleton_subset_iff]
        rw [hsub_eq]; by_cases hcT : c.2 ∈ T
        · have h1 : decide (c.2 ∈ T) = true := decide_eq_true hcT
          have h2 : c.2 ∈ forwardChain (circularCNF st.2.toFinset) c.1 := hcT
          simp only [h1, h2, ↓reduceIte, hst1]
        · have h1 : decide (c.2 ∈ T) = false := decide_eq_false hcT
          have h2 : c.2 ∉ forwardChain (circularCNF st.2.toFinset) c.1 := hcT
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          let P : Fin Φ.numVars → Bool :=
            fun u ↦ decide (u ∉ T ∧ u ∈ algCore Φ.toFinset (insert u T))
          let g : ℕ → Bool := fun u ↦ !((bitVec Φ.numVars T).getD u false) &&
            (algCoreVec Φ (bvInsert (bitVec Φ.numVars T) u)).getD u false
          have hgP : ∀ (k : ℕ) (hk : k < Φ.numVars), g k = P ⟨k, hk⟩ := fun k hk ↦ by
            let u : Fin Φ.numVars := ⟨k, hk⟩
            have hbv1 : (bitVec Φ.numVars T).getD k false = decide (u ∈ T) := getD_bitVec_fin T u
            have hbv2 : (algCoreVec Φ (bvInsert (bitVec Φ.numVars T) k)).getD k false =
                decide (u ∈ algCore Φ.toFinset (insert u T)) := by
              change (algCoreVec Φ (bvInsert (bitVec Φ.numVars T) u.1)).getD u.1 false = _
              rw [bvInsert_bitVec, algCoreVec_bitVec, getD_bitVec_fin]
            simp only [g, P, hbv1, hbv2, Bool.decide_and, decide_not]; rfl
          rw [htVec]; cases hfind : (List.finRange Φ.numVars).find? P with
          | none =>
            change (if (List.range Φ.numVars).any g = true then _ else _) = _
            rw [any_range_eq_false_of_find_none hgP hfind]; rfl
          | some u₀ =>
            have hmem_any : (List.range Φ.numVars).any g = true :=
              List.any_eq_true.mpr ⟨u₀.1, List.mem_range.mpr u₀.2,
                by rw [hgP u₀.1 u₀.2, Fin.eta]; exact List.find?_some hfind⟩
            change (if (List.range Φ.numVars).any g = true then _ else _) = _
            rw [hmem_any]; dsimp only [↓reduceIte]
            change true :: (hgPayload ⟨Φ.numVars, st.2⟩ ++ algCoreVec Φ (bvInsert
              (bitVec Φ.numVars T) ((List.range Φ.numVars).filter
                fun j ↦ (List.range (j + 1)).all fun k ↦ !(g k)).length)) =
              true :: hgPayload ⟨Φ.numVars, st.2 ++ [algCore Φ.toFinset (insert u₀ T)]⟩
            rw [length_filter_all_not_eq_of_find hgP hfind, bvInsert_bitVec, algCoreVec_bitVec,
              hgPayload_def, hgPayload_def]; simp [List.flatMap_append]

/-- Bitvector correspondence: `recStateVec Φ k` equals
`(recognizeState Φ k).1 :: hgPayload ⟨Φ.numVars, (recognizeState Φ k).2⟩`. -/
@[simp, grind =] theorem recStateVec_eq (Φ : FinHornCNF) (k : ℕ) :
    recStateVec Φ k = (recognizeState Φ k).1 :: hgPayload ⟨Φ.numVars, (recognizeState Φ k).2⟩ := by
  induction k with
  | zero => simp [recStateVec_zero, hgPayload_def]
  | succ k ih => rw [recStateVec_succ, ih, recStepVec_eq, recognizeState_succ]

private abbrev idBV : List Bool → List Bool := id
private abbrev RecQ := (FinHornCNF × ℕ) × List Bool
private abbrev CPT {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ
private lemma p_l {α β γ αΓ βΓ γΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → γ} (hf : CPT ea ec f) :
    CPT (encodeProdList ea eb) ec (fun p ↦ f p.1) := (computableInPolyTime_fst ea eb).comp hf
private lemma length_ite_le {α : Type*} (c : Prop) [Decidable c] (a b : List α) :
    (if c then a else b).length ≤ max a.length b.length := by split_ifs <;> simp
private lemma length_recStepVec_le (q : RecQ) :
    (recStepVec q).length ≤ q.2.length + q.1.1.numVars := by
  rw [recStepVec_def]; dsimp only; cases hst : q.2 with
  | nil => simp only [List.headD_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.length_nil]; omega
  | cons ok esVec =>
    dsimp only [List.headD_cons, List.tail_cons]
    have hcore : ∀ m i u : ℕ, (algCoreVec q.1.1 (bvInsert (circForwardChainVec q.1.1.numVars m
        esVec (clauseBodyVec q.1.1 i)) u)).length ≤ q.1.1.numVars := fun m i u ↦ by
      refine (length_algCoreVec_le _ _).trans (max_le le_rfl ?_); rw [length_bvInsert]
      exact (length_circForwardChainVec_le _ _ _ _).trans
        (max_le le_rfl (length_clauseBodyVec_le _ _))
    refine (length_ite_le _ _ _).trans (max_le ((length_ite_le _ _ _).trans (max_le (by simp)
      ((length_ite_le _ _ _).trans (max_le ?_ (by simp))))) (by simp))
    simp only [List.length_cons, List.length_append]
    exact (Nat.add_le_add_right (Nat.add_le_add_left (hcore _ _ _) _) 1).trans_eq (by omega)
private lemma length_recStateVec_le (Φ : FinHornCNF) (k : ℕ) :
    (recStateVec Φ k).length ≤ 1 + k * Φ.numVars := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [recStateVec_succ]; have hstep := length_recStepVec_le ((Φ, k), recStateVec Φ k)
    dsimp only at hstep; rw [Nat.add_one_mul]; omega

/-- Computing `recStepVec` is in polynomial time. -/
theorem computableInPolyTime_recStepVec :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinHornCNF unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) recStepVec := by
  let enc0 := encodeProdList (encodeProdList encodeFinHornCNF unaryUnit) idBV
  let enc1 := encodeProdList enc0 unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  let c0 := computableInPolyTime_const enc0 unaryUnit 0
  have hΦ : CPT enc0 encodeFinHornCNF (fun q : RecQ ↦ q.1.1) :=
    p_l (p_l (computableInPolyTime_id _))
  have hs : CPT enc0 unaryUnit (fun q : RecQ ↦ q.1.2) :=
    p_l ((computableInPolyTime_snd _ _).comp (computableInPolyTime_id _))
  have hst : CPT enc0 idBV (fun q : RecQ ↦ q.2) := computableInPolyTime_snd _ _
  have hn := hΦ.comp computableInPolyTime_cnfNumVars
  have hm := hΦ.comp computableInPolyTime_cnfNumClauses
  have hok := hst.comp computableInPolyTime_list_headD
  have hes := hst.comp computableInPolyTime_list_tail
  have hn0 := (hn.prodMk c0).comp computableInPolyTime_eq_unary
  have hmEdges : CPT enc0 unaryUnit
      (fun q : RecQ ↦ if q.1.1.numVars = 0 then 0 else q.2.tail.length / q.1.1.numVars) :=
    (hn0.ite c0 (((hes.comp (computableInPolyTime_length idBV)).prodMk hn).comp
      computableInPolyTime_div_unary)).of_eq fun _ ↦ by
      simp only [Function.comp_apply, decide_eq_true_eq]; rfl
  have hi : CPT enc0 unaryUnit
      (fun q : RecQ ↦ if q.1.1.numVars = 0 then 0 else q.1.2 / q.1.1.numVars) :=
    (hn0.ite c0 ((hs.prodMk hn).comp computableInPolyTime_div_unary)).of_eq fun _ ↦ by
      simp only [Function.comp_apply, decide_eq_true_eq]
  have htVec : CPT enc0 idBV (fun q : RecQ ↦ circForwardChainVec q.1.1.numVars
      (if q.1.1.numVars = 0 then 0 else q.2.tail.length / q.1.1.numVars) q.2.tail
      (clauseBodyVec q.1.1 (if q.1.1.numVars = 0 then 0 else q.1.2 / q.1.1.numVars))) :=
    (((hn.prodMk hmEdges).prodMk hes).prodMk ((hΦ.prodMk hi).comp
      computableInPolyTime_clauseBodyVec)).comp computableInPolyTime_circForwardChainVec
  have hhdVec : CPT enc0 idBV (fun q : RecQ ↦
      clauseHeadVec q.1.1 (if q.1.1.numVars = 0 then 0 else q.1.2 / q.1.1.numVars)) :=
    (hΦ.prodMk hi).comp computableInPolyTime_clauseHeadVec
  have hsub := (hhdVec.prodMk htVec).comp computableInPolyTime_bvSubset
  let goodFn : RecQ × ℕ → Bool := fun p ↦
    let t := circForwardChainVec p.1.1.1.numVars
      (if p.1.1.1.numVars = 0 then 0 else p.1.2.tail.length / p.1.1.1.numVars) p.1.2.tail
      (clauseBodyVec p.1.1.1 (if p.1.1.1.numVars = 0 then 0 else p.1.1.2 / p.1.1.1.numVars))
    !(t.getD p.2 false) && (algCoreVec p.1.1.1 (bvInsert t p.2)).getD p.2 false
  have hgood : CPT enc1 encodeBool goodFn := by
    have ht1 := p_l (eb := unaryUnit) htVec; have hΦ1 := p_l (eb := unaryUnit) hΦ
    have hu1 : CPT enc1 unaryUnit (fun p : RecQ × ℕ ↦ p.2) := computableInPolyTime_snd _ _
    have hcore1 := (hΦ1.prodMk ((ht1.prodMk hu1).comp computableInPolyTime_bvInsert)).comp
      computableInPolyTime_algCoreVec
    exact (((ht1.prodMk hu1).comp computableInPolyTime_list_getD).not.and
      ((hcore1.prodMk hu1).comp computableInPolyTime_list_getD)).of_eq fun _ ↦ rfl
  have hgood2 : CPT enc2 encodeBool (fun r : (RecQ × ℕ) × ℕ ↦ goodFn (r.1.1, r.2)) :=
    ((p_l (p_l (computableInPolyTime_id enc0))).prodMk (computableInPolyTime_snd _ _)).comp hgood
  have huMin := hn.count_lt (((computableInPolyTime_snd enc0 unaryUnit).comp
    computableInPolyTime_succ_unary).forall_lt hgood2.not)
  have hnewEdge := (hΦ.prodMk ((htVec.prodMk huMin).comp computableInPolyTime_bvInsert)).comp
    computableInPolyTime_algCoreVec
  have hbranchTrue := (hn.exists_lt hgood).ite
    (((computableInPolyTime_const _ _ true).prodMk ((hes.prodMk hnewEdge).comp
      computableInPolyTime_list_append)).comp computableInPolyTime_list_cons)
    (((computableInPolyTime_const _ _ false).prodMk hes).comp computableInPolyTime_list_cons)
  exact ((hok.and ((hi.prodMk hm).comp computableInPolyTime_lt_unary)).ite
    (hsub.ite hst hbranchTrue) hst).of_eq fun _ ↦ rfl

/-- Computing `fun Φ ↦ recStateVec Φ (Φ.clauses.length * Φ.numVars)` is in polynomial time. -/
theorem computableInPolyTime_recStateVec_final :
    ComputableInPolyTime encodeFinHornCNF (id : List Bool → List Bool)
      (fun Φ ↦ recStateVec Φ (Φ.clauses.length * Φ.numVars)) := by
  have hbound := (computableInPolyTime_cnfNumClauses.prodMk computableInPolyTime_cnfNumVars).comp
    computableInPolyTime_mul_unary
  have hinit := (computableInPolyTime_cnfIsDefiniteBool.prodMk
    (computableInPolyTime_const _ _ [])).comp computableInPolyTime_list_cons
  refine (hbound.iterate_unary hinit computableInPolyTime_recStepVec
    (Polynomial.C 1 + Polynomial.X ^ 3) fun Φ j hj ↦ ?_).of_eq fun _ ↦ rfl
  have hlen : (recStateVec Φ j).length ≤ 1 + j * Φ.numVars := length_recStateVec_le Φ j
  rw [recStateVec_def] at hlen
  have hinitEq : ((fun p : Bool × List Bool ↦ p.1 :: p.2) ∘
      fun a : FinHornCNF ↦ (a.isDefiniteBool, ([] : List Bool))) =
      fun Φ : FinHornCNF ↦ [Φ.isDefiniteBool] := rfl
  rw [hinitEq]
  have hn_le : Φ.numVars ≤ (encodeFinHornCNF Φ).length := by rw [length_encodeFinHornCNF]; omega
  have hm_le : Φ.clauses.length ≤ (encodeFinHornCNF Φ).length := by
    rw [length_encodeFinHornCNF]; omega
  have hcube : (Φ.clauses.length * Φ.numVars) * Φ.numVars ≤ (encodeFinHornCNF Φ).length ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul hm_le hn_le) hn_le).trans_eq (by simp [pow_three, mul_assoc])
  have hmul : j * Φ.numVars ≤ (Φ.clauses.length * Φ.numVars) * Φ.numVars :=
    Nat.mul_le_mul_right _ hj
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact hlen.trans (by omega)

private lemma recognizeState_flag_false_of_not_definite {Φ : FinHornCNF}
    (hdef : ¬ (Φ.isDefiniteBool = true)) :
    (recognizeState Φ (Φ.clauses.length * Φ.numVars)).1 = false := by
  by_contra hne
  have htrue : (recognizeState Φ (Φ.clauses.length * Φ.numVars)).1 = true := by
    cases hval : (recognizeState Φ (Φ.clauses.length * Φ.numVars)).1 <;> simp_all
  exact hdef (recognizeState_flag_mono (Nat.zero_le _) htrue)

/-- Computing Algorithm 2 (`recognizeHypergraphHorn`) is in polynomial time (`t-Q1-solution`). -/
theorem computableInPolyTime_recognizeHypergraphHorn :
    ComputableInPolyTime encodeFinHornCNF encodeOptionFinHypergraph recognizeHypergraphHorn := by
  have hfinal := computableInPolyTime_recStateVec_final
  have hok : CPT encodeFinHornCNF encodeBool
      (fun Φ ↦ (recStateVec Φ (Φ.clauses.length * Φ.numVars)).headD false) :=
    hfinal.comp computableInPolyTime_list_headD
  have hpay : CPT encodeFinHornCNF idBV
      (fun Φ ↦ (recStateVec Φ (Φ.clauses.length * Φ.numVars)).tail) :=
    hfinal.comp computableInPolyTime_list_tail
  have hmEdges : CPT encodeFinHornCNF unaryUnit (fun Φ ↦ if Φ.numVars = 0 then 0 else
      (recStateVec Φ (Φ.clauses.length * Φ.numVars)).tail.length / Φ.numVars) :=
    (((computableInPolyTime_cnfNumVars.prodMk (computableInPolyTime_const _ _ 0)).comp
      computableInPolyTime_eq_unary).ite (computableInPolyTime_const _ _ 0)
      (((hpay.comp (computableInPolyTime_length idBV)).prodMk
        computableInPolyTime_cnfNumVars).comp computableInPolyTime_div_unary)).of_eq fun _ ↦ by
        simp only [Function.comp_apply, decide_eq_true_eq]; rfl
  refine computableInPolyTime_encodeOptionFinHypergraph_of_bool_parts hok
    computableInPolyTime_cnfNumVars hmEdges hpay fun Φ ↦ ?_
  have hvec := recStateVec_eq Φ (Φ.clauses.length * Φ.numVars); rw [recognizeHypergraphHorn_def]
  by_cases hdef : Φ.isDefiniteBool = true
  · simp only [hdef, ↓reduceIte]
    cases hst1 : (recognizeState Φ (Φ.clauses.length * Φ.numVars)).1
    · simp only [Bool.false_eq_true, ↓reduceIte, hvec, List.headD_cons, hst1]
    · simp only [↓reduceIte, hvec, List.headD_cons, List.tail_cons, hst1]
      refine ⟨trivial, trivial, ?_, trivial⟩
      by_cases hn0 : Φ.numVars = 0
      · have hm0 : Φ.clauses.length = 0 := by
          cases hcl : Φ.clauses with | nil => rfl | cons c _ => exact Fin.elim0 (hn0 ▸ c.2)
        simp [hn0, hm0]
      · simp only [hn0, ↓reduceIte, length_hgPayload]
        exact (Nat.mul_div_left _ (Nat.pos_of_ne_zero hn0)).symm
  · simp only [hdef, Bool.false_eq_true, ↓reduceIte, hvec, List.headD_cons,
      recognizeState_flag_false_of_not_definite hdef]

/-- **Theorem `t-Q1-solution` (decision in $\mathrm{P}$)**: recognizing whether a Horn CNF
represents a definite hypergraph Horn function belongs to `InP encodeFinHornCNF`. -/
theorem inP_hypergraphHornRecognitionLanguage :
    InP encodeFinHornCNF hypergraphHornRecognitionLanguage := by
  have hok : CPT encodeFinHornCNF encodeBool
      (fun Φ ↦ (recStateVec Φ (Φ.clauses.length * Φ.numVars)).headD false) :=
    computableInPolyTime_recStateVec_final.comp computableInPolyTime_list_headD
  rw [inP_iff]; refine ⟨fun Φ ↦ (recognizeHypergraphHorn Φ).isSome,
    fun Φ ↦ recognizeHypergraphHorn_eq_some_iff.symm, hok.of_eq fun Φ ↦ ?_⟩
  have hvec := recStateVec_eq Φ (Φ.clauses.length * Φ.numVars)
  rw [hvec, List.headD_cons, recognizeHypergraphHorn_def]
  by_cases hdef : Φ.isDefiniteBool = true
  · simp only [hdef, ↓reduceIte]; cases (recognizeState Φ (Φ.clauses.length * Φ.numVars)).1 <;> rfl
  · simp [hdef, recognizeState_flag_false_of_not_definite hdef]

/-- **Theorem `t-Q1-solution` (definite Horn CNF subtype in $\mathrm{P}$)**: deciding whether a
definite Horn CNF `Φ` represents a hypergraph Horn function belongs to
`InP (encodeFinHornCNF ∘ Subtype.val)`. -/
theorem inP_hypergraphHornRecognitionLanguage_definite :
    InP (encodeFinHornCNF ∘ Subtype.val)
      {Φ : {Φ : FinHornCNF // IsDefiniteHornCNF Φ.toFinset} |
        IsHypergraphHorn (evalHornCNF Φ.1.toFinset)} := by
  refine InP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨Subtype.val,
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl, fun Φ ↦ ?_⟩)
    inP_hypergraphHornRecognitionLanguage
  exact ⟨fun h ↦ mem_hypergraphHornRecognitionLanguage_iff.mpr ⟨Φ.2, h⟩,
    fun h ↦ (mem_hypergraphHornRecognitionLanguage_iff.mp h).2⟩

/-- **Theorem `t-Q1-solution` (combined decision and construction in polynomial time)**. -/
theorem hypergraphHornRecognition_polyTime_spec :
    InP encodeFinHornCNF hypergraphHornRecognitionLanguage ∧
      ComputableInPolyTime encodeFinHornCNF encodeOptionFinHypergraph recognizeHypergraphHorn ∧
      ∀ Φ : FinHornCNF,
        ((recognizeHypergraphHorn Φ).isSome ↔ Φ ∈ hypergraphHornRecognitionLanguage) ∧
        ∀ H : FinHypergraph, recognizeHypergraphHorn Φ = some H →
          H.numVars = Φ.numVars ∧ H.edges.length ≤ Φ.numVars * Φ.clauses.length ∧
          ∃ edges : List (Finset (Fin Φ.numVars)), H = ⟨Φ.numVars, edges⟩ ∧
            edges.toFinset ⊆ implicateSets (evalHornCNF Φ.toFinset) ∧
            evalHornCNF (circularCNF edges.toFinset) = evalHornCNF Φ.toFinset :=
  ⟨inP_hypergraphHornRecognitionLanguage, computableInPolyTime_recognizeHypergraphHorn,
    fun _ ↦ ⟨recognizeHypergraphHorn_eq_some_iff, fun _ hH ↦ (recognizeHypergraphHorn_spec hH).2⟩⟩

/-! ### 3. Concrete Non-Vacuity Witnesses (`Fin 3`) -/

/-- Concrete definite Horn CNF `{0} → 1, {1} → 2, {2} → 0` on `Fin 3`, not syntactically
circular yet representing `{0, 1, 2}`. -/
def nonCircularHypergraphHornWitness : FinHornCNF := ⟨3, [({0}, 1), ({1}, 2), ({2}, 0)]⟩
/-- Definitional unfolding of `nonCircularHypergraphHornWitness`. -/
lemma nonCircularHypergraphHornWitness_def :
    nonCircularHypergraphHornWitness = ⟨3, [({0}, 1), ({1}, 2), ({2}, 0)]⟩ := rfl
/-- `nonCircularHypergraphHornWitness` belongs to `hypergraphHornRecognitionLanguage`. -/
theorem nonCircularHypergraphHornWitness_mem :
    nonCircularHypergraphHornWitness ∈ hypergraphHornRecognitionLanguage := by
  rw [mem_hypergraphHornRecognitionLanguage_iff]
  refine ⟨by rw [← FinHornCNF.isDefiniteBool_eq_true_iff]; decide,
    ⟨({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))), funext fun X ↦ ?_⟩⟩
  have hdec : ∀ Y : Finset (Fin 3),
      evalHornCNF ([({0}, 1), ({1}, 2), ({2}, 0)] : List (Finset (Fin 3) × Fin 3)).toFinset Y =
        evalHornCNF (circularCNF ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3)))) Y := by decide
  exact hdec X
/-- `recognizeHypergraphHorn` accepts `nonCircularHypergraphHornWitness`. -/
theorem recognizeHypergraphHorn_nonCircularWitness_isSome :
    (recognizeHypergraphHorn nonCircularHypergraphHornWitness).isSome = true :=
  recognizeHypergraphHorn_eq_some_iff.mpr nonCircularHypergraphHornWitness_mem
/-- Concrete definite Horn CNF `{0} → 1` on `Fin 3`, definite Horn but not hypergraph Horn. -/
def notHypergraphHornWitness : FinHornCNF := ⟨3, [({0}, 1)]⟩
/-- Definitional unfolding of `notHypergraphHornWitness`. -/
lemma notHypergraphHornWitness_def : notHypergraphHornWitness = ⟨3, [({0}, 1)]⟩ := rfl
/-- `notHypergraphHornWitness` is definite Horn yet outside `hypergraphHornRecognitionLanguage`. -/
theorem notHypergraphHornWitness_not_mem :
    notHypergraphHornWitness ∉ hypergraphHornRecognitionLanguage := by
  rw [mem_hypergraphHornRecognitionLanguage_iff]; rintro ⟨-, hhg⟩
  exact not_isHypergraphHorn_definiteNotHypergraphHornFinThree hhg
/-- `recognizeHypergraphHorn` rejects `notHypergraphHornWitness`. -/
theorem recognizeHypergraphHorn_notHypergraphHornWitness :
    recognizeHypergraphHorn notHypergraphHornWitness = none := by
  cases h : recognizeHypergraphHorn notHypergraphHornWitness with
  | none => rfl
  | some _ => exact False.elim (notHypergraphHornWitness_not_mem (recognizeHypergraphHorn_spec h).1)
/-- Intended-domain non-vacuity witness: `hypergraphHornRecognitionLanguage` contains a concrete
non-circular definite Horn CNF and excludes a concrete definite Horn CNF. -/
theorem exists_hypergraphHornRecognitionLanguage_witness :
    ∃ Φ₁ Φ₂ : FinHornCNF, Φ₁ ∈ hypergraphHornRecognitionLanguage ∧
      Φ₂ ∉ hypergraphHornRecognitionLanguage ∧ IsDefiniteHornCNF Φ₂.toFinset :=
  ⟨nonCircularHypergraphHornWitness, notHypergraphHornWitness, nonCircularHypergraphHornWitness_mem,
    notHypergraphHornWitness_not_mem, by rw [← FinHornCNF.isDefiniteBool_eq_true_iff]; decide⟩

end Papers.arxiv_2301_05461
