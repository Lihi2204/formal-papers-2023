module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06582.CombinatoryArrayNested

/-!
# Nested Combinatory Array Logic: Satisfiability Preservation (`main.tex:165-167`)

This module proves satisfiability preservation (`flattenCAL_sat_iff`:
`I ∈ CALNestedSat ↔ flattenCAL I ∈ CALSat`) for the flattening translation `flattenCAL`
of nested combinatory array terms (`CALArrayTerm`) over `(ℕ, QFLIA)`.
-/

namespace Papers.arxiv_2311_06582

public section

/-! ### 4. Satisfiability preservation (`flattenCAL_sat_iff`) -/

private lemma calArrDef_wellFormed_mono {n₁ n₂ m e : ℕ} (hn : n₁ ≤ n₂) {d : CALArrDef}
    (h : d.wellFormed n₁ m e = true) : d.wellFormed n₂ m e = true := by
  cases d with
  | constArr res val =>
    simp only [CALArrDef.wellFormed_constArr, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨lt_of_lt_of_le h.1 hn, h.2⟩
  | writeArr res src idx val =>
    simp only [CALArrDef.wellFormed_writeArr, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨lt_of_lt_of_le h.1.1.1 hn, lt_of_lt_of_le h.1.1.2 hn⟩, h.1.2⟩, h.2⟩
  | mapPointwise spec => exact CALArrDef.wellFormed_mapPointwise _ _ _ _

private lemma calToken_wellFormed_mono {n₁ n₂ m e : ℕ} (hn : n₁ ≤ n₂) {tok : CALToken}
    (h : tok.wellFormed n₁ m e = true) : tok.wellFormed n₂ m e = true := by
  cases tok with
  | atom a =>
    cases a with
    | arrEq a₁ a₂ =>
      simp only [CALToken.wellFormed_atom, CALAtom.wellFormed_arrEq, Bool.and_eq_true,
        decide_eq_true_eq] at h ⊢
      exact ⟨lt_of_lt_of_le h.1 hn, lt_of_lt_of_le h.2 hn⟩
    | idxEq _ _ => exact h
    | readEq a idx val =>
      simp only [CALToken.wellFormed_atom, CALAtom.wellFormed_readEq, Bool.and_eq_true,
        decide_eq_true_eq] at h ⊢
      exact ⟨⟨lt_of_lt_of_le h.1.1 hn, h.1.2⟩, h.2⟩
    | elemIneq ineq => rw [CALToken.wellFormed_atom, CALAtom.wellFormed_elemIneq]
  | tt => exact CALToken.wellFormed_tt _ _ _
  | ff => exact CALToken.wellFormed_ff _ _ _
  | not => exact CALToken.wellFormed_not _ _ _
  | and => exact CALToken.wellFormed_and _ _ _
  | or => exact CALToken.wellFormed_or _ _ _

private lemma flattenTermRec_props (n newTotal base : ℕ) (t : CALArrayTerm) :
    let res := flattenTermRec n newTotal base t
    res.2.length = t.newCount ∧
    (∀ m e, t.wellFormed n m e = true → res.1 < max n (base + t.newCount)) ∧
    (∀ (m e : ℕ), t.wellFormed n m e = true →
      ∀ d ∈ res.2, d.wellFormed (max n (base + t.newCount)) m e = true) := by
  induction t generalizing base with
  | var idx =>
    refine ⟨rfl, ?_, ?_⟩
    · intro m e hwf
      rw [CALArrayTerm.wellFormed_var, decide_eq_true_eq] at hwf
      rw [flattenTermRec_var, CALArrayTerm.newCount_var]
      dsimp only
      omega
    · intro _ _ _ _ hd
      rw [flattenTermRec_var] at hd
      simp at hd
  | const val =>
    refine ⟨rfl, ?_, ?_⟩
    · intro m e _
      rw [flattenTermRec_const, CALArrayTerm.newCount_const]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · intro m e hwf d hd
      simp only [flattenTermRec_const, List.mem_singleton] at hd
      subst hd
      rw [CALArrayTerm.wellFormed_const, decide_eq_true_eq] at hwf
      simp only [CALArrDef.wellFormed_constArr, CALArrayTerm.newCount_const,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _), hwf⟩
  | write arr idx val ih =>
    obtain ⟨hlen, hres, hdefs⟩ := ih base
    refine ⟨by simp only [flattenTermRec_write, List.length_cons, CALArrayTerm.newCount_write,
      hlen], ?_, ?_⟩
    · intro m e hwf
      simp only [flattenTermRec_write, CALArrayTerm.newCount_write]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · intro m e hwf d hd
      simp only [CALArrayTerm.wellFormed_write, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [flattenTermRec_write, List.mem_cons] at hd
      have hle : max n (base + arr.newCount) ≤ max n (base + (arr.newCount + 1)) :=
        max_le_max_left n (Nat.le_succ _)
      rcases hd with rfl | hd
      · have hr := hres m e hwf.1.1
        simp only [CALArrDef.wellFormed_writeArr, CALArrayTerm.newCount_write, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _),
          lt_of_lt_of_le hr hle⟩, hwf.1.2⟩, hwf.2⟩
      · exact calArrDef_wellFormed_mono
          (by simp only [CALArrayTerm.newCount_write]; exact hle) (hdefs m e hwf.1.1 d hd)
  | smul c t ih =>
    obtain ⟨hlen, hres, hdefs⟩ := ih base
    refine ⟨by simp only [flattenTermRec_smul, List.length_cons, CALArrayTerm.newCount_smul,
      hlen], ?_, ?_⟩
    · intro m e _
      simp only [flattenTermRec_smul, CALArrayTerm.newCount_smul]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · intro m e hwf d hd
      simp only [flattenTermRec_smul, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact CALArrDef.wellFormed_mapPointwise _ _ _ _
      · exact calArrDef_wellFormed_mono
          (by simp only [CALArrayTerm.newCount_smul]; omega) (hdefs m e hwf d hd)
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨hlen₂, _, hdefs₂⟩ := ih₂ base
    obtain ⟨hlen₁, _, hdefs₁⟩ := ih₁ (base + t₂.newCount)
    refine ⟨by simp only [flattenTermRec_add, List.length_cons, List.length_append,
      CALArrayTerm.newCount_add, hlen₁, hlen₂]; omega, ?_, ?_⟩
    · intro m e _; simp only [flattenTermRec_add, CALArrayTerm.newCount_add]; omega
    · intro m e hwf d hd
      simp only [CALArrayTerm.wellFormed_add, Bool.and_eq_true] at hwf
      simp only [flattenTermRec_add, List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | (hd | hd)
      · exact CALArrDef.wellFormed_mapPointwise _ _ _ _
      · exact calArrDef_wellFormed_mono
          (by simp only [CALArrayTerm.newCount_add]; omega) (hdefs₁ m e hwf.1 d hd)
      · exact calArrDef_wellFormed_mono
          (by simp only [CALArrayTerm.newCount_add]; omega) (hdefs₂ m e hwf.2 d hd)
  | sub t₁ t₂ ih₁ ih₂ =>
    obtain ⟨hlen₂, _, hdefs₂⟩ := ih₂ base
    obtain ⟨hlen₁, _, hdefs₁⟩ := ih₁ (base + t₂.newCount)
    refine ⟨by simp only [flattenTermRec_sub, List.length_cons, List.length_append,
      CALArrayTerm.newCount_sub, hlen₁, hlen₂]; omega, ?_, ?_⟩
    · intro m e _; simp only [flattenTermRec_sub, CALArrayTerm.newCount_sub]; omega
    · intro m e hwf d hd
      simp only [CALArrayTerm.wellFormed_sub, Bool.and_eq_true] at hwf
      simp only [flattenTermRec_sub, List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | (hd | hd)
      · exact CALArrDef.wellFormed_mapPointwise _ _ _ _
      · exact calArrDef_wellFormed_mono
          (by simp only [CALArrayTerm.newCount_sub]; omega) (hdefs₁ m e hwf.1 d hd)
      · exact calArrDef_wellFormed_mono
          (by simp only [CALArrayTerm.newCount_sub]; omega) (hdefs₂ m e hwf.2 d hd)
  | ite cond t₁ t₂ ih₁ ih₂ =>
    obtain ⟨hlen₂, _, hdefs₂⟩ := ih₂ base
    obtain ⟨hlen₁, _, hdefs₁⟩ := ih₁ (base + t₂.newCount)
    refine ⟨by simp only [flattenTermRec_ite, List.length_cons, List.length_append,
      CALArrayTerm.newCount_ite, hlen₁, hlen₂]; omega, ?_, ?_⟩
    · intro m e _; simp only [flattenTermRec_ite, CALArrayTerm.newCount_ite]; omega
    · intro m e hwf d hd
      simp only [CALArrayTerm.wellFormed_ite, Bool.and_eq_true] at hwf
      simp only [flattenTermRec_ite, List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | (hd | hd)
      · exact CALArrDef.wellFormed_mapPointwise _ _ _ _
      · exact calArrDef_wellFormed_mono
          (by simp only [CALArrayTerm.newCount_ite]; omega) (hdefs₁ m e hwf.1 d hd)
      · exact calArrDef_wellFormed_mono
          (by simp only [CALArrayTerm.newCount_ite]; omega) (hdefs₂ m e hwf.2 d hd)

private lemma flattenFormulaRec_props (n newTotal base : ℕ) (φ : CALNestedFormula) :
    let res := flattenFormulaRec n newTotal base φ
    res.2.length = φ.newCount ∧
    (∀ m e, φ.toRPN.all (CALNestedToken.wellFormed n m e) = true →
      res.1.toRPN.all (CALToken.wellFormed (max n (base + φ.newCount)) m e) = true ∧
      ∀ d ∈ res.2, d.wellFormed (max n (base + φ.newCount)) m e = true) := by
  induction φ generalizing base with
  | tt =>
    refine ⟨rfl, fun _ _ _ => ⟨by simp only [flattenFormulaRec_tt, CALFormula.toRPN_tt,
      List.all_cons, List.all_nil, Bool.and_true, CALToken.wellFormed_tt],
      fun _ hd => by rw [flattenFormulaRec_tt] at hd; simp at hd⟩⟩
  | ff =>
    refine ⟨rfl, fun _ _ _ => ⟨by simp only [flattenFormulaRec_ff, CALFormula.toRPN_ff,
      List.all_cons, List.all_nil, Bool.and_true, CALToken.wellFormed_ff],
      fun _ hd => by rw [flattenFormulaRec_ff] at hd; simp at hd⟩⟩
  | not ψ ih =>
    obtain ⟨hlen, hok⟩ := ih base
    refine ⟨by simp only [flattenFormulaRec_not, CALNestedFormula.newCount_not, hlen],
      fun m e hwf => ?_⟩
    simp only [CALNestedFormula.toRPN_not, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, CALNestedToken.wellFormed_not] at hwf
    obtain ⟨h1, h2⟩ := hok m e hwf
    refine ⟨?_, h2⟩
    simp only [flattenFormulaRec_not, CALFormula.toRPN_not, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, CALToken.wellFormed_not, CALNestedFormula.newCount_not]
    exact h1
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨hlen₂, hok₂⟩ := ih₂ base
    obtain ⟨hlen₁, hok₁⟩ := ih₁ (base + ψ₂.newCount)
    refine ⟨by simp only [flattenFormulaRec_and, List.length_append,
      CALNestedFormula.newCount_and, hlen₁, hlen₂]; omega, ?_⟩
    intro m e hwf
    simp only [CALNestedFormula.toRPN_and, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, CALNestedToken.wellFormed_and, Bool.and_eq_true] at hwf
    obtain ⟨h1₁, h2₁⟩ := hok₁ m e hwf.2
    obtain ⟨h1₂, h2₂⟩ := hok₂ m e hwf.1
    have hle₁ : max n (base + ψ₂.newCount + ψ₁.newCount) ≤
        max n (base + (ψ₂.newCount + ψ₁.newCount)) := by omega
    have hle₂ : max n (base + ψ₂.newCount) ≤
        max n (base + (ψ₂.newCount + ψ₁.newCount)) := by omega
    refine ⟨?_, ?_⟩
    · simp only [flattenFormulaRec_and, CALFormula.toRPN_and, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, CALToken.wellFormed_and, Bool.and_eq_true, List.all_eq_true,
        CALNestedFormula.newCount_and]
      exact ⟨fun x hx => calToken_wellFormed_mono hle₂ (List.all_eq_true.mp h1₂ x hx),
        fun x hx => calToken_wellFormed_mono hle₁ (List.all_eq_true.mp h1₁ x hx)⟩
    · intro d hd
      simp only [flattenFormulaRec_and, List.mem_append] at hd
      rcases hd with hd | hd
      · exact calArrDef_wellFormed_mono hle₁ (h2₁ d hd)
      · exact calArrDef_wellFormed_mono hle₂ (h2₂ d hd)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨hlen₂, hok₂⟩ := ih₂ base
    obtain ⟨hlen₁, hok₁⟩ := ih₁ (base + ψ₂.newCount)
    refine ⟨by simp only [flattenFormulaRec_or, List.length_append,
      CALNestedFormula.newCount_or, hlen₁, hlen₂]; omega, ?_⟩
    intro m e hwf
    simp only [CALNestedFormula.toRPN_or, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, CALNestedToken.wellFormed_or, Bool.and_eq_true] at hwf
    obtain ⟨h1₁, h2₁⟩ := hok₁ m e hwf.2
    obtain ⟨h1₂, h2₂⟩ := hok₂ m e hwf.1
    have hle₁ : max n (base + ψ₂.newCount + ψ₁.newCount) ≤
        max n (base + (ψ₂.newCount + ψ₁.newCount)) := by omega
    have hle₂ : max n (base + ψ₂.newCount) ≤
        max n (base + (ψ₂.newCount + ψ₁.newCount)) := by omega
    refine ⟨?_, ?_⟩
    · simp only [flattenFormulaRec_or, CALFormula.toRPN_or, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, CALToken.wellFormed_or, Bool.and_eq_true, List.all_eq_true,
        CALNestedFormula.newCount_or]
      exact ⟨fun x hx => calToken_wellFormed_mono hle₂ (List.all_eq_true.mp h1₂ x hx),
        fun x hx => calToken_wellFormed_mono hle₁ (List.all_eq_true.mp h1₁ x hx)⟩
    · intro d hd
      simp only [flattenFormulaRec_or, List.mem_append] at hd
      rcases hd with hd | hd
      · exact calArrDef_wellFormed_mono hle₁ (h2₁ d hd)
      · exact calArrDef_wellFormed_mono hle₂ (h2₂ d hd)
  | atom a =>
    cases a with
    | arrEq t₁ t₂ =>
      obtain ⟨hl₂, hr₂, hd₂⟩ := flattenTermRec_props n newTotal base t₂
      obtain ⟨hl₁, hr₁, hd₁⟩ := flattenTermRec_props n newTotal (base + t₂.newCount) t₁
      refine ⟨by simp only [flattenFormulaRec_arrEq, List.length_append,
        CALNestedFormula.newCount_atom, CALNestedAtom.newCount_arrEq, hl₁, hl₂]; omega, ?_⟩
      intro m e hwf
      simp only [CALNestedFormula.toRPN_atom, List.all_cons, List.all_nil, Bool.and_true,
        CALNestedToken.wellFormed_atom, CALNestedAtom.wellFormed_arrEq, Bool.and_eq_true] at hwf
      have hle₁ : max n (base + t₂.newCount + t₁.newCount) ≤
          max n (base + (t₂.newCount + t₁.newCount)) := by omega
      have hle₂ : max n (base + t₂.newCount) ≤
          max n (base + (t₂.newCount + t₁.newCount)) := by omega
      refine ⟨?_, ?_⟩
      · simp only [flattenFormulaRec_arrEq, CALFormula.toRPN_atom, List.all_cons, List.all_nil,
          Bool.and_true, CALToken.wellFormed_atom, CALAtom.wellFormed_arrEq, Bool.and_eq_true,
          decide_eq_true_eq, CALNestedFormula.newCount_atom, CALNestedAtom.newCount_arrEq]
        exact ⟨lt_of_lt_of_le (hr₁ m e hwf.1) hle₁, lt_of_lt_of_le (hr₂ m e hwf.2) hle₂⟩
      · intro d hd
        simp only [flattenFormulaRec_arrEq, List.mem_append] at hd
        rcases hd with hd | hd
        · exact calArrDef_wellFormed_mono hle₁ (hd₁ m e hwf.1 d hd)
        · exact calArrDef_wellFormed_mono hle₂ (hd₂ m e hwf.2 d hd)
    | idxEq p₁ p₂ =>
      refine ⟨rfl, fun m e hwf => ?_⟩
      simp only [CALNestedFormula.toRPN_atom, List.all_cons, List.all_nil, Bool.and_true,
        CALNestedToken.wellFormed_atom, CALNestedAtom.wellFormed_idxEq] at hwf
      refine ⟨?_, fun _ hd => by rw [flattenFormulaRec_idxEq] at hd; simp at hd⟩
      simp only [flattenFormulaRec_idxEq, CALFormula.toRPN_atom, List.all_cons, List.all_nil,
        Bool.and_true, CALToken.wellFormed_atom, CALAtom.wellFormed_idxEq]
      exact hwf
    | readEq t idx val =>
      obtain ⟨hl, hr, hdefs⟩ := flattenTermRec_props n newTotal base t
      refine ⟨by simp only [flattenFormulaRec_readEq, CALNestedFormula.newCount_atom,
        CALNestedAtom.newCount_readEq, hl], ?_⟩
      intro m e hwf
      simp only [CALNestedFormula.toRPN_atom, List.all_cons, List.all_nil, Bool.and_true,
        CALNestedToken.wellFormed_atom, CALNestedAtom.wellFormed_readEq, Bool.and_eq_true,
        decide_eq_true_eq] at hwf
      refine ⟨?_, ?_⟩
      · simp only [flattenFormulaRec_readEq, CALFormula.toRPN_atom, List.all_cons, List.all_nil,
          Bool.and_true, CALToken.wellFormed_atom, CALAtom.wellFormed_readEq, Bool.and_eq_true,
          decide_eq_true_eq, CALNestedFormula.newCount_atom, CALNestedAtom.newCount_readEq]
        exact ⟨⟨hr m e hwf.1.1, hwf.1.2⟩, hwf.2⟩
      · intro d hd
        simp only [flattenFormulaRec_readEq, CALNestedFormula.newCount_atom,
          CALNestedAtom.newCount_readEq] at hd ⊢
        exact hdefs m e hwf.1.1 d hd
    | elemIneq ineq =>
      refine ⟨rfl, fun _ _ _ => ⟨by simp only [flattenFormulaRec_elemIneq, CALFormula.toRPN_atom,
        List.all_cons, List.all_nil, Bool.and_true, CALToken.wellFormed_atom,
        CALAtom.wellFormed_elemIneq],
        fun _ hd => by rw [flattenFormulaRec_elemIneq] at hd; simp at hd⟩⟩

private lemma flattenCAL_wellFormed (I : CALNestedInstance) (hwf : I.wellFormed = true) :
    (flattenCAL I).wellFormed = true := by
  simp only [flattenCAL_eq, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    CALInstance.wellFormed_eq, Bool.and_eq_true, List.all_eq_true, List.mem_append,
    List.mem_map, List.mem_reverse]
  have hprops := (flattenFormulaRec_props I.numArrays I.formula.newCount I.numArrays I.formula).2
    I.numIndices I.numElems hwf
  have hmax : max I.numArrays (I.numArrays + I.formula.newCount) =
      I.numArrays + I.formula.newCount := by omega
  rw [hmax] at hprops
  refine ⟨?_, List.all_eq_true.mp hprops.1⟩
  rintro d (⟨spec, _, rfl⟩ | hd)
  · exact CALArrDef.wellFormed_mapPointwise _ _ _ _
  · exact hprops.2 d hd

private lemma flattenTermRec_eval_backward {n newTotal m e : ℕ}
    (a' : Fin (n + newTotal) → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ) :
    ∀ (base : ℕ) (t : CALArrayTerm),
      t.wellFormed n m e = true →
      base + t.newCount ≤ n + newTotal →
      (∀ d ∈ (flattenTermRec n newTotal base t).2, d.Holds a' p v) →
      ∃ hres : (flattenTermRec n newTotal base t).1 < n + newTotal,
        ∀ i : ℕ, a' ⟨(flattenTermRec n newTotal base t).1, hres⟩ i =
          t.eval (fun j => a' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n newTotal)⟩)
            p v i := by
  intro base t
  induction t generalizing base with
  | var idx =>
    intro hwf _ _
    rw [CALArrayTerm.wellFormed_var, decide_eq_true_eq] at hwf
    refine ⟨Nat.lt_of_lt_of_le hwf (Nat.le_add_right n newTotal), fun i => ?_⟩
    simp only [flattenTermRec_var, CALArrayTerm.eval_var, hwf, ↓reduceDIte]
  | const val =>
    intro _ _ hdefs
    have hdef : (CALArrDef.constArr base val).Holds a' p v :=
      hdefs (.constArr base val) (by simp only [flattenTermRec_const, List.mem_singleton])
    rcases hdef with ⟨hbase, hval, heq⟩
    refine ⟨hbase, fun i => ?_⟩
    simp only [flattenTermRec_const, CALArrayTerm.eval_const, hval, ↓reduceDIte]
    exact heq i
  | write arr idx val ih =>
    intro hwf hlen hdefs
    simp only [CALArrayTerm.wellFormed_write, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rw [CALArrayTerm.newCount_write] at hlen
    obtain ⟨hr, ihr⟩ := ih base hwf.1.1 (by omega) fun d hd =>
      hdefs d (by simp only [flattenTermRec_write, List.mem_cons, hd, or_true])
    have htop : (CALArrDef.writeArr (base + arr.newCount) (flattenTermRec n newTotal base arr).1
        idx val).Holds a' p v := hdefs _ (by simp only [flattenTermRec_write, List.mem_cons,
      true_or])
    rcases htop with ⟨hnext, hsrc, hidx, hval, heq⟩
    refine ⟨hnext, fun i => ?_⟩
    have hsrc_eq : a' ⟨(flattenTermRec n newTotal base arr).1, hsrc⟩ i =
        a' ⟨(flattenTermRec n newTotal base arr).1, hr⟩ i := by congr 1
    simp only [flattenTermRec_write, CALArrayTerm.eval_write, hidx, hval, ↓reduceDIte]
    rw [heq i, hsrc_eq, ihr i]
  | smul c t ih =>
    intro hwf hlen hdefs
    rw [CALArrayTerm.newCount_smul] at hlen
    obtain ⟨hr, ihr⟩ := ih base hwf (by omega) fun d hd =>
      hdefs d (by simp only [flattenTermRec_smul, List.mem_cons, hd, or_true])
    have htop : (CALArrDef.mapPointwise
        (nestedSmulQFLIA (base + t.newCount) c (flattenTermRec n newTotal base t).1)).Holds
          a' p v := hdefs _ (by simp only [flattenTermRec_smul, List.mem_cons, true_or])
    have hnext : base + t.newCount < n + newTotal := by omega
    refine ⟨hnext, fun i => ?_⟩
    have hi := (nestedSmulQFLIA_holds (base + t.newCount) c (flattenTermRec n newTotal base t).1
      (by omega) (by omega) (appendFin (fun j => a' j i) v)).mp (htop i)
    simp only [appendFin_of_lt _ _ (⟨base + t.newCount, by omega⟩ : Fin (n + newTotal + e)) hnext,
      appendFin_of_lt _ _ (⟨(flattenTermRec n newTotal base t).1, by omega⟩ :
        Fin (n + newTotal + e)) hr] at hi
    simp only [flattenTermRec_smul, CALArrayTerm.eval_smul]
    rw [hi, ihr i]
  | add t₁ t₂ ih₁ ih₂ =>
    intro hwf hlen hdefs
    simp only [CALArrayTerm.wellFormed_add, Bool.and_eq_true] at hwf
    rw [CALArrayTerm.newCount_add] at hlen
    obtain ⟨hr₂, ihr₂⟩ := ih₂ base hwf.2 (by omega) fun d hd =>
      hdefs d (by simp only [flattenTermRec_add, List.mem_cons, List.mem_append, hd, or_true])
    obtain ⟨hr₁, ihr₁⟩ := ih₁ (base + t₂.newCount) hwf.1 (by omega) fun d hd =>
      hdefs d (by simp only [flattenTermRec_add, List.mem_cons, List.mem_append, hd, true_or,
        or_true])
    have htop : (CALArrDef.mapPointwise (nestedAddQFLIA (base + t₂.newCount + t₁.newCount)
        (flattenTermRec n newTotal (base + t₂.newCount) t₁).1
        (flattenTermRec n newTotal base t₂).1)).Holds a' p v :=
      hdefs _ (by simp only [flattenTermRec_add, List.mem_cons, true_or])
    have hnext : base + t₂.newCount + t₁.newCount < n + newTotal := by omega
    refine ⟨hnext, fun i => ?_⟩
    have hi := (nestedAddVarsEqQFLIA_holds (flattenTermRec n newTotal (base + t₂.newCount) t₁).1
      (flattenTermRec n newTotal base t₂).1 (base + t₂.newCount + t₁.newCount)
      (by omega) (by omega) (by omega) (appendFin (fun j => a' j i) v)).mp (htop i)
    simp only [appendFin_of_lt _ _ (⟨base + t₂.newCount + t₁.newCount, by omega⟩ :
        Fin (n + newTotal + e)) hnext,
      appendFin_of_lt _ _ (⟨(flattenTermRec n newTotal (base + t₂.newCount) t₁).1, by omega⟩ :
        Fin (n + newTotal + e)) hr₁,
      appendFin_of_lt _ _ (⟨(flattenTermRec n newTotal base t₂).1, by omega⟩ :
        Fin (n + newTotal + e)) hr₂] at hi
    simp only [flattenTermRec_add, CALArrayTerm.eval_add]
    rw [← hi, ihr₁ i, ihr₂ i]
  | sub t₁ t₂ ih₁ ih₂ =>
    intro hwf hlen hdefs
    simp only [CALArrayTerm.wellFormed_sub, Bool.and_eq_true] at hwf
    rw [CALArrayTerm.newCount_sub] at hlen
    obtain ⟨hr₂, ihr₂⟩ := ih₂ base hwf.2 (by omega) fun d hd =>
      hdefs d (by simp only [flattenTermRec_sub, List.mem_cons, List.mem_append, hd, or_true])
    obtain ⟨hr₁, ihr₁⟩ := ih₁ (base + t₂.newCount) hwf.1 (by omega) fun d hd =>
      hdefs d (by simp only [flattenTermRec_sub, List.mem_cons, List.mem_append, hd, true_or,
        or_true])
    have htop : (CALArrDef.mapPointwise (nestedSubQFLIA (base + t₂.newCount + t₁.newCount)
        (flattenTermRec n newTotal (base + t₂.newCount) t₁).1
        (flattenTermRec n newTotal base t₂).1)).Holds a' p v :=
      hdefs _ (by simp only [flattenTermRec_sub, List.mem_cons, true_or])
    have hnext : base + t₂.newCount + t₁.newCount < n + newTotal := by omega
    refine ⟨hnext, fun i => ?_⟩
    have hi := (nestedSubQFLIA_holds (base + t₂.newCount + t₁.newCount)
      (flattenTermRec n newTotal (base + t₂.newCount) t₁).1
      (flattenTermRec n newTotal base t₂).1 (by omega) (by omega) (by omega)
      (appendFin (fun j => a' j i) v)).mp (htop i)
    simp only [appendFin_of_lt _ _ (⟨base + t₂.newCount + t₁.newCount, by omega⟩ :
        Fin (n + newTotal + e)) hnext,
      appendFin_of_lt _ _ (⟨(flattenTermRec n newTotal (base + t₂.newCount) t₁).1, by omega⟩ :
        Fin (n + newTotal + e)) hr₁,
      appendFin_of_lt _ _ (⟨(flattenTermRec n newTotal base t₂).1, by omega⟩ :
        Fin (n + newTotal + e)) hr₂] at hi
    simp only [flattenTermRec_sub, CALArrayTerm.eval_sub]
    rw [hi, ihr₁ i, ihr₂ i]
  | ite cond t₁ t₂ ih₁ ih₂ =>
    intro hwf hlen hdefs
    simp only [CALArrayTerm.wellFormed_ite, Bool.and_eq_true] at hwf
    rw [CALArrayTerm.newCount_ite] at hlen
    obtain ⟨hr₂, ihr₂⟩ := ih₂ base hwf.2 (by omega) fun d hd =>
      hdefs d (by simp only [flattenTermRec_ite, List.mem_cons, List.mem_append, hd, or_true])
    obtain ⟨hr₁, ihr₁⟩ := ih₁ (base + t₂.newCount) hwf.1 (by omega) fun d hd =>
      hdefs d (by simp only [flattenTermRec_ite, List.mem_cons, List.mem_append, hd, true_or,
        or_true])
    have htop : (CALArrDef.mapPointwise
        (nestedIteQFLIA n newTotal (base + t₂.newCount + t₁.newCount) cond
          (flattenTermRec n newTotal (base + t₂.newCount) t₁).1
          (flattenTermRec n newTotal base t₂).1)).Holds a' p v :=
      hdefs _ (by simp only [flattenTermRec_ite, List.mem_cons, true_or])
    have hnext : base + t₂.newCount + t₁.newCount < n + newTotal := by omega
    refine ⟨hnext, fun i => ?_⟩
    have hi := (nestedIteQFLIA_holds (base + t₂.newCount + t₁.newCount) cond
      (flattenTermRec n newTotal (base + t₂.newCount) t₁).1
      (flattenTermRec n newTotal base t₂).1 hnext hr₁ hr₂ (fun j => a' j i) v).mp (htop i)
    simp only [flattenTermRec_ite, CALArrayTerm.eval_ite]
    rw [hi]
    have hcond : cond.eval (List.ofFn (appendFin (fun j : Fin n => a' ⟨j.1, by omega⟩ i) v)) =
        cond.eval (List.ofFn (appendFin (fun j : Fin n =>
          a' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n newTotal)⟩ i) v)) :=
      congrArg (fun f => cond.eval (List.ofFn (appendFin f v))) rfl
    rw [hcond]
    split_ifs <;> [exact ihr₁ i; exact ihr₂ i]

private lemma flattenFormulaRec_holds_backward {n newTotal m e : ℕ}
    (a' : Fin (n + newTotal) → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ) :
    ∀ (base : ℕ) (φ : CALNestedFormula),
      φ.toRPN.all (CALNestedToken.wellFormed n m e) = true →
      base + φ.newCount ≤ n + newTotal →
      (∀ d ∈ (flattenFormulaRec n newTotal base φ).2, d.Holds a' p v) →
      ((flattenFormulaRec n newTotal base φ).1.Holds a' p v ↔
        φ.Holds (fun j => a' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n newTotal)⟩)
          p v) := by
  intro base φ
  induction φ generalizing base with
  | tt =>
    intro _ _ _
    simp only [flattenFormulaRec_tt, CALFormula.holds_tt, CALNestedFormula.holds_tt]
  | ff =>
    intro _ _ _
    simp only [flattenFormulaRec_ff, CALFormula.holds_ff, CALNestedFormula.holds_ff]
  | not ψ ih =>
    intro hwf hlen hdefs
    simp only [CALNestedFormula.toRPN_not, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, CALNestedToken.wellFormed_not] at hwf
    simp only [flattenFormulaRec_not, CALFormula.holds_not, CALNestedFormula.holds_not,
      CALNestedFormula.newCount_not] at hlen hdefs ⊢
    exact not_congr (ih base hwf hlen hdefs)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro hwf hlen hdefs
    simp only [CALNestedFormula.toRPN_and, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, CALNestedToken.wellFormed_and, Bool.and_eq_true] at hwf
    simp only [flattenFormulaRec_and, CALFormula.holds_and, CALNestedFormula.holds_and,
      CALNestedFormula.newCount_and, List.mem_append] at hlen hdefs ⊢
    have h1 := ih₁ (base + ψ₂.newCount) hwf.2 (by omega) fun d hd => hdefs d (Or.inl hd)
    have h2 := ih₂ base hwf.1 (by omega) fun d hd => hdefs d (Or.inr hd)
    exact and_congr h1 h2
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro hwf hlen hdefs
    simp only [CALNestedFormula.toRPN_or, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, CALNestedToken.wellFormed_or, Bool.and_eq_true] at hwf
    simp only [flattenFormulaRec_or, CALFormula.holds_or, CALNestedFormula.holds_or,
      CALNestedFormula.newCount_or, List.mem_append] at hlen hdefs ⊢
    have h1 := ih₁ (base + ψ₂.newCount) hwf.2 (by omega) fun d hd => hdefs d (Or.inl hd)
    have h2 := ih₂ base hwf.1 (by omega) fun d hd => hdefs d (Or.inr hd)
    exact or_congr h1 h2
  | atom a =>
    intro hwf hlen hdefs
    cases a with
    | idxEq p₁ p₂ =>
      simp only [flattenFormulaRec_idxEq, CALFormula.holds_atom, CALAtom.holds_idxEq,
        CALNestedFormula.holds_atom, CALNestedAtom.holds_idxEq]
    | elemIneq ineq =>
      simp only [flattenFormulaRec_elemIneq, CALFormula.holds_atom, CALAtom.holds_elemIneq,
        CALNestedFormula.holds_atom, CALNestedAtom.holds_elemIneq]
    | readEq t idx val =>
      simp only [CALNestedFormula.toRPN_atom, List.all_cons, List.all_nil, Bool.and_true,
        CALNestedToken.wellFormed_atom, CALNestedAtom.wellFormed_readEq, Bool.and_eq_true] at hwf
      simp only [CALNestedFormula.newCount_atom, CALNestedAtom.newCount_readEq] at hlen
      obtain ⟨hr, ihr⟩ := flattenTermRec_eval_backward a' p v base t hwf.1.1 hlen hdefs
      simp only [flattenFormulaRec_readEq, CALFormula.holds_atom, CALAtom.holds_readEq,
        CALNestedFormula.holds_atom, CALNestedAtom.holds_readEq]
      constructor
      · rintro ⟨ha, hp, hv, heq⟩
        refine ⟨hwf.1.1, hp, hv, ?_⟩
        have heq' : a' ⟨(flattenTermRec n newTotal base t).1, hr⟩ (p ⟨idx, hp⟩) =
            a' ⟨(flattenTermRec n newTotal base t).1, ha⟩ (p ⟨idx, hp⟩) := by congr 1
        rw [← ihr, heq', heq]
      · rintro ⟨_, hp, hv, heq⟩
        exact ⟨hr, hp, hv, by rw [ihr, heq]⟩
    | arrEq t₁ t₂ =>
      simp only [CALNestedFormula.toRPN_atom, List.all_cons, List.all_nil, Bool.and_true,
        CALNestedToken.wellFormed_atom, CALNestedAtom.wellFormed_arrEq, Bool.and_eq_true] at hwf
      simp only [CALNestedFormula.newCount_atom, CALNestedAtom.newCount_arrEq] at hlen
      simp only [flattenFormulaRec_arrEq, List.mem_append] at hdefs
      obtain ⟨hr₂, ihr₂⟩ := flattenTermRec_eval_backward a' p v base t₂ hwf.2 (by omega)
        fun d hd => hdefs d (Or.inr hd)
      obtain ⟨hr₁, ihr₁⟩ := flattenTermRec_eval_backward a' p v (base + t₂.newCount) t₁ hwf.1
        (by omega) fun d hd => hdefs d (Or.inl hd)
      simp only [flattenFormulaRec_arrEq, CALFormula.holds_atom, CALAtom.holds_arrEq,
        CALNestedFormula.holds_atom, CALNestedAtom.holds_arrEq]
      constructor
      · rintro ⟨h₁, h₂, heq⟩
        refine ⟨hwf.1, hwf.2, fun i => ?_⟩
        have h1' : a' ⟨(flattenTermRec n newTotal (base + t₂.newCount) t₁).1, h₁⟩ i =
            a' ⟨(flattenTermRec n newTotal (base + t₂.newCount) t₁).1, hr₁⟩ i := by congr 1
        have h2' : a' ⟨(flattenTermRec n newTotal base t₂).1, h₂⟩ i =
            a' ⟨(flattenTermRec n newTotal base t₂).1, hr₂⟩ i := by congr 1
        rw [← ihr₁ i, ← ihr₂ i, ← h1', ← h2', heq i]
      · rintro ⟨_, _, heq⟩
        exact ⟨hr₁, hr₂, fun i => by rw [ihr₁ i, ihr₂ i, heq i]⟩

/-- Lookup of the array value allocated for subterms within `[base, base + t.newCount)`. -/
private def termLookup {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ)
    (base : ℕ) : CALArrayTerm → ℕ → Option (ℕ → ℕ)
  | .var _, _ => none
  | .const val, k => if k = base then some ((CALArrayTerm.const val).eval a p v) else none
  | .write arr idx val, k =>
      if k = base + arr.newCount then some ((CALArrayTerm.write arr idx val).eval a p v)
      else termLookup a p v base arr k
  | .smul c t, k =>
      if k = base + t.newCount then some ((CALArrayTerm.smul c t).eval a p v)
      else termLookup a p v base t k
  | .add t₁ t₂, k =>
      if k = base + t₂.newCount + t₁.newCount then some ((CALArrayTerm.add t₁ t₂).eval a p v)
      else if k < base + t₂.newCount then termLookup a p v base t₂ k
      else termLookup a p v (base + t₂.newCount) t₁ k
  | .sub t₁ t₂, k =>
      if k = base + t₂.newCount + t₁.newCount then some ((CALArrayTerm.sub t₁ t₂).eval a p v)
      else if k < base + t₂.newCount then termLookup a p v base t₂ k
      else termLookup a p v (base + t₂.newCount) t₁ k
  | .ite cond t₁ t₂, k =>
      if k = base + t₂.newCount + t₁.newCount then
        some ((CALArrayTerm.ite cond t₁ t₂).eval a p v)
      else if k < base + t₂.newCount then termLookup a p v base t₂ k
      else termLookup a p v (base + t₂.newCount) t₁ k

private lemma termLookup_range {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ) :
    ∀ (base : ℕ) (t : CALArrayTerm) (k : ℕ) (f : ℕ → ℕ),
      termLookup a p v base t k = some f → base ≤ k ∧ k < base + t.newCount := by
  intro base t
  induction t generalizing base with
  | var _ => simp [termLookup]
  | const val =>
    intro k f h
    simp only [termLookup] at h
    split_ifs at h with hk
    simp only [hk, CALArrayTerm.newCount_const, le_refl, Nat.lt_add_one, and_self]
  | write arr idx val ih =>
    intro k f h
    simp only [termLookup] at h
    split_ifs at h with hk
    · rw [hk, CALArrayTerm.newCount_write]
      exact ⟨Nat.le_add_right _ _, by omega⟩
    · obtain ⟨h1, h2⟩ := ih base k f h
      exact ⟨h1, by rw [CALArrayTerm.newCount_write]; omega⟩
  | smul c t ih =>
    intro k f h
    simp only [termLookup] at h
    split_ifs at h with hk
    · rw [hk, CALArrayTerm.newCount_smul]
      exact ⟨Nat.le_add_right _ _, by omega⟩
    · obtain ⟨h1, h2⟩ := ih base k f h
      exact ⟨h1, by rw [CALArrayTerm.newCount_smul]; omega⟩
  | add t₁ t₂ ih₁ ih₂ | sub t₁ t₂ ih₁ ih₂ | ite _ t₁ t₂ ih₁ ih₂ =>
    intro k f h
    simp only [termLookup] at h
    split_ifs at h with hk1 hk2
    · simp only [hk1]
      first
      | rw [CALArrayTerm.newCount_add]
      | rw [CALArrayTerm.newCount_sub]
      | rw [CALArrayTerm.newCount_ite]
      omega
    · obtain ⟨h1, h2⟩ := ih₂ base k f h
      refine ⟨h1, ?_⟩
      first
      | rw [CALArrayTerm.newCount_add]
      | rw [CALArrayTerm.newCount_sub]
      | rw [CALArrayTerm.newCount_ite]
      omega
    · obtain ⟨h1, h2⟩ := ih₁ (base + t₂.newCount) k f h
      refine ⟨by omega, ?_⟩
      first
      | rw [CALArrayTerm.newCount_add]
      | rw [CALArrayTerm.newCount_sub]
      | rw [CALArrayTerm.newCount_ite]
      omega

private lemma termLookup_root {n newTotal m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (base : ℕ) (t : CALArrayTerm) (_hn : n ≤ base)
    (hwf : t.wellFormed n m e = true) (hbase : base + t.newCount ≤ n + newTotal) :
    match t with
    | .var idx => idx < n
    | _ =>
        let r := (flattenTermRec n newTotal base t).1
        base ≤ r ∧ r < n + newTotal ∧ termLookup a p v base t r = some (t.eval a p v) := by
  cases t with
  | var idx =>
    rw [CALArrayTerm.wellFormed_var, decide_eq_true_eq] at hwf; exact hwf
  | const val =>
    rw [CALArrayTerm.newCount_const] at hbase
    dsimp only
    rw [flattenTermRec_const]
    exact ⟨le_refl _, by omega, by simp only [termLookup, ↓reduceIte]⟩
  | write arr idx val =>
    rw [CALArrayTerm.newCount_write] at hbase
    dsimp only
    rw [flattenTermRec_write]
    dsimp only
    exact ⟨Nat.le_add_right _ _, by omega, by simp only [termLookup, ↓reduceIte]⟩
  | smul c t =>
    rw [CALArrayTerm.newCount_smul] at hbase
    dsimp only
    rw [flattenTermRec_smul]
    dsimp only
    exact ⟨Nat.le_add_right _ _, by omega, by simp only [termLookup, ↓reduceIte]⟩
  | add t₁ t₂ =>
    rw [CALArrayTerm.newCount_add] at hbase
    dsimp only
    rw [flattenTermRec_add]
    dsimp only
    exact ⟨by omega, by omega, by simp only [termLookup, ↓reduceIte]⟩
  | sub t₁ t₂ =>
    rw [CALArrayTerm.newCount_sub] at hbase
    dsimp only
    rw [flattenTermRec_sub]
    dsimp only
    exact ⟨by omega, by omega, by simp only [termLookup, ↓reduceIte]⟩
  | ite _ t₁ t₂ =>
    rw [CALArrayTerm.newCount_ite] at hbase
    dsimp only
    rw [flattenTermRec_ite]
    dsimp only
    exact ⟨by omega, by omega, by simp only [termLookup, ↓reduceIte]⟩

/-- Lookup of the array value allocated within `[base, base + φ.newCount)`. -/
private def formulaLookup {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ)
    (base : ℕ) : CALNestedFormula → ℕ → Option (ℕ → ℕ)
  | .tt, _ => none
  | .ff, _ => none
  | .not ψ, k => formulaLookup a p v base ψ k
  | .and ψ₁ ψ₂, k =>
      if k < base + ψ₂.newCount then formulaLookup a p v base ψ₂ k
      else formulaLookup a p v (base + ψ₂.newCount) ψ₁ k
  | .or ψ₁ ψ₂, k =>
      if k < base + ψ₂.newCount then formulaLookup a p v base ψ₂ k
      else formulaLookup a p v (base + ψ₂.newCount) ψ₁ k
  | .atom (.arrEq t₁ t₂), k =>
      if k < base + t₂.newCount then termLookup a p v base t₂ k
      else termLookup a p v (base + t₂.newCount) t₁ k
  | .atom (.idxEq _ _), _ => none
  | .atom (.readEq t _ _), k => termLookup a p v base t k
  | .atom (.elemIneq _), _ => none

private lemma formulaLookup_range {n m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) :
    ∀ (base : ℕ) (φ : CALNestedFormula) (k : ℕ) (f : ℕ → ℕ),
      formulaLookup a p v base φ k = some f → base ≤ k ∧ k < base + φ.newCount := by
  intro base φ
  induction φ generalizing base with
  | tt | ff => simp [formulaLookup]
  | not ψ ih =>
    intro k f h
    rw [CALNestedFormula.newCount_not]
    exact ih base k f h
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro k f h
    simp only [formulaLookup] at h
    rw [CALNestedFormula.newCount_and]
    split_ifs at h with hlt
    · obtain ⟨h1, h2⟩ := ih₂ base k f h; exact ⟨h1, by omega⟩
    · obtain ⟨h1, h2⟩ := ih₁ (base + ψ₂.newCount) k f h; exact ⟨by omega, by omega⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro k f h
    simp only [formulaLookup] at h
    rw [CALNestedFormula.newCount_or]
    split_ifs at h with hlt
    · obtain ⟨h1, h2⟩ := ih₂ base k f h; exact ⟨h1, by omega⟩
    · obtain ⟨h1, h2⟩ := ih₁ (base + ψ₂.newCount) k f h; exact ⟨by omega, by omega⟩
  | atom at0 =>
    intro k f h
    cases at0 with
    | idxEq _ _ | elemIneq _ => simp [formulaLookup] at h
    | readEq t _ _ => exact termLookup_range a p v base t k f h
    | arrEq t₁ t₂ =>
      simp only [formulaLookup] at h
      rw [CALNestedFormula.newCount_atom, CALNestedAtom.newCount_arrEq]
      split_ifs at h with hlt
      · obtain ⟨h1, h2⟩ := termLookup_range a p v base t₂ k f h; exact ⟨h1, by omega⟩
      · obtain ⟨h1, h2⟩ := termLookup_range a p v (base + t₂.newCount) t₁ k f h
        exact ⟨by omega, by omega⟩

private lemma termAgrees_root {n newTotal m e : ℕ} (a' : Fin (n + newTotal) → ℕ → ℕ)
    (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ) (base : ℕ) (t : CALArrayTerm)
    (hn : n ≤ base) (hwf : t.wellFormed n m e = true) (hbase : base + t.newCount ≤ n + newTotal)
    (hbaseA : ∀ j : Fin n, a' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n newTotal)⟩ = a j)
    (hterm : ∀ k (hk : k < n + newTotal) f, termLookup a p v base t k = some f → a' ⟨k, hk⟩ = f) :
    ∃ hres : (flattenTermRec n newTotal base t).1 < n + newTotal,
      a' ⟨(flattenTermRec n newTotal base t).1, hres⟩ = t.eval a p v := by
  have hroot := termLookup_root a p v base t hn hwf hbase
  cases t with
  | var idx =>
    rw [flattenTermRec_var]
    have hidx : idx < n := hroot
    refine ⟨Nat.lt_of_lt_of_le hidx (Nat.le_add_right n newTotal), ?_⟩
    funext i
    dsimp only
    rw [hbaseA ⟨idx, hidx⟩]
    simp only [CALArrayTerm.eval_var, hidx, ↓reduceDIte]
  | const val =>
    rcases hroot with ⟨_, hlt, hlu⟩
    exact ⟨hlt, hterm _ hlt _ hlu⟩
  | write arr idx val =>
    rcases hroot with ⟨_, hlt, hlu⟩
    exact ⟨hlt, hterm _ hlt _ hlu⟩
  | smul c t =>
    rcases hroot with ⟨_, hlt, hlu⟩
    exact ⟨hlt, hterm _ hlt _ hlu⟩
  | add t₁ t₂ =>
    rcases hroot with ⟨_, hlt, hlu⟩
    exact ⟨hlt, hterm _ hlt _ hlu⟩
  | sub t₁ t₂ =>
    rcases hroot with ⟨_, hlt, hlu⟩
    exact ⟨hlt, hterm _ hlt _ hlu⟩
  | ite cond t₁ t₂ =>
    rcases hroot with ⟨_, hlt, hlu⟩
    exact ⟨hlt, hterm _ hlt _ hlu⟩

private lemma termLookup_bin_split {n newTotal m e : ℕ} (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ)
    (v : Fin e → ℕ) (a' : Fin (n + newTotal) → ℕ → ℕ) (base : ℕ)
    (t₁ t₂ : CALArrayTerm) (topVal : ℕ → ℕ)
    (hterm : ∀ k (hk : k < n + newTotal) f,
      (if k = base + t₂.newCount + t₁.newCount then some topVal
       else if k < base + t₂.newCount then termLookup a p v base t₂ k
       else termLookup a p v (base + t₂.newCount) t₁ k) = some f → a' ⟨k, hk⟩ = f) :
    (∀ k (hk : k < n + newTotal) f,
      termLookup a p v base t₂ k = some f → a' ⟨k, hk⟩ = f) ∧
    (∀ k (hk : k < n + newTotal) f,
      termLookup a p v (base + t₂.newCount) t₁ k = some f → a' ⟨k, hk⟩ = f) := by
  refine ⟨fun k hk f hlu => ?_, fun k hk f hlu => ?_⟩
  · have hr := termLookup_range a p v base t₂ k f hlu
    exact hterm k hk f (by simp [show k ≠ base + t₂.newCount + t₁.newCount by omega, hr.2, hlu])
  · have hr := termLookup_range a p v (base + t₂.newCount) t₁ k f hlu
    exact hterm k hk f (by
      simp [show k ≠ base + t₂.newCount + t₁.newCount by omega,
        show ¬ k < base + t₂.newCount by omega, hlu])

private lemma flattenTermRec_defs_forward {n newTotal m e : ℕ} (a' : Fin (n + newTotal) → ℕ → ℕ)
    (a : Fin n → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ) :
    ∀ (base : ℕ) (t : CALArrayTerm),
      n ≤ base →
      t.wellFormed n m e = true →
      base + t.newCount ≤ n + newTotal →
      (∀ j : Fin n, a' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n newTotal)⟩ = a j) →
      (∀ k (hk : k < n + newTotal) f, termLookup a p v base t k = some f → a' ⟨k, hk⟩ = f) →
      ∀ d ∈ (flattenTermRec n newTotal base t).2, d.Holds a' p v := by
  intro base t
  induction t generalizing base with
  | var _ =>
    intro _ _ _ _ _ d hd
    rw [flattenTermRec_var] at hd
    simp at hd
  | const val =>
    intro hn hwf hbase _ hterm d hd
    simp only [flattenTermRec_const, List.mem_singleton] at hd
    subst hd
    rw [CALArrayTerm.wellFormed_const, decide_eq_true_eq] at hwf
    rw [CALArrayTerm.newCount_const] at hbase
    have hk : base < n + newTotal := by omega
    have ha : a' ⟨base, hk⟩ = (CALArrayTerm.const val).eval a p v :=
      hterm base hk _ (by simp [termLookup])
    refine ⟨hk, hwf, fun i => ?_⟩
    rw [ha]; simp only [CALArrayTerm.eval_const, hwf, ↓reduceDIte]
  | write arr idx val ih =>
    intro hn hwf hbase hbaseA hterm d hd
    simp only [CALArrayTerm.wellFormed_write, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rw [CALArrayTerm.newCount_write] at hbase
    have htermArr : ∀ k (hk : k < n + newTotal) f,
        termLookup a p v base arr k = some f → a' ⟨k, hk⟩ = f := by
      intro k hk f hlu
      have hr := termLookup_range a p v base arr k f hlu
      refine hterm k hk f ?_
      simp [termLookup, show k ≠ base + arr.newCount by omega, hlu]
    simp only [flattenTermRec_write, List.mem_cons] at hd
    rcases hd with rfl | hd
    · obtain ⟨hsrc, ha_src⟩ := termAgrees_root a' a p v base arr hn hwf.1.1 (by omega)
        hbaseA htermArr
      have hnext : base + arr.newCount < n + newTotal := by omega
      have ha_next : a' ⟨base + arr.newCount, hnext⟩ =
          (CALArrayTerm.write arr idx val).eval a p v :=
        hterm (base + arr.newCount) hnext _ (by simp [termLookup])
      refine ⟨hnext, hsrc, hwf.1.2, hwf.2, fun i => ?_⟩
      rw [ha_next, ha_src]
      simp only [CALArrayTerm.eval_write, hwf.1.2, hwf.2, ↓reduceDIte]
    · exact ih base hn hwf.1.1 (by omega) hbaseA htermArr d hd
  | smul c t ih =>
    intro hn hwf hbase hbaseA hterm d hd
    rw [CALArrayTerm.newCount_smul] at hbase
    have htermT : ∀ k (hk : k < n + newTotal) f,
        termLookup a p v base t k = some f → a' ⟨k, hk⟩ = f := by
      intro k hk f hlu
      have hr := termLookup_range a p v base t k f hlu
      refine hterm k hk f ?_
      simp [termLookup, show k ≠ base + t.newCount by omega, hlu]
    simp only [flattenTermRec_smul, List.mem_cons] at hd
    rcases hd with rfl | hd
    · obtain ⟨hr, har⟩ := termAgrees_root a' a p v base t hn hwf (by omega) hbaseA htermT
      have hnext : base + t.newCount < n + newTotal := by omega
      have ha_next : a' ⟨base + t.newCount, hnext⟩ = (CALArrayTerm.smul c t).eval a p v :=
        hterm (base + t.newCount) hnext _ (by simp [termLookup])
      intro i
      rw [nestedSmulQFLIA_holds (base + t.newCount) c (flattenTermRec n newTotal base t).1
        (by omega) (by omega)]
      simp only [appendFin_of_lt _ _ (⟨base + t.newCount, by omega⟩ : Fin (n + newTotal + e))
          hnext,
        appendFin_of_lt _ _ (⟨(flattenTermRec n newTotal base t).1, by omega⟩ :
          Fin (n + newTotal + e)) hr]
      rw [ha_next, har]
      rw [CALArrayTerm.eval_smul]
    · exact ih base hn hwf (by omega) hbaseA htermT d hd
  | add t₁ t₂ ih₁ ih₂ =>
    intro hn hwf hbase hbaseA hterm d hd
    simp only [CALArrayTerm.wellFormed_add, Bool.and_eq_true] at hwf
    rw [CALArrayTerm.newCount_add] at hbase
    obtain ⟨hterm₂, hterm₁⟩ := termLookup_bin_split a p v a' base t₁ t₂ _
      (fun k hk f hlu => hterm k hk f (by simpa [termLookup] using hlu))
    simp only [flattenTermRec_add, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | (hd | hd)
    · obtain ⟨hr₂, har₂⟩ := termAgrees_root a' a p v base t₂ hn hwf.2 (by omega) hbaseA hterm₂
      obtain ⟨hr₁, har₁⟩ := termAgrees_root a' a p v (base + t₂.newCount) t₁ (by omega) hwf.1
        (by omega) hbaseA hterm₁
      have hnext : base + t₂.newCount + t₁.newCount < n + newTotal := by omega
      have ha_next : a' ⟨base + t₂.newCount + t₁.newCount, hnext⟩ =
          (CALArrayTerm.add t₁ t₂).eval a p v :=
        hterm (base + t₂.newCount + t₁.newCount) hnext _ (by simp [termLookup])
      intro i
      rw [nestedAddQFLIA_eq]
      rw [nestedAddVarsEqQFLIA_holds (flattenTermRec n newTotal (base + t₂.newCount) t₁).1
        (flattenTermRec n newTotal base t₂).1 (base + t₂.newCount + t₁.newCount)
        (by omega) (by omega) (by omega)]
      simp only [appendFin_of_lt _ _ (⟨base + t₂.newCount + t₁.newCount, by omega⟩ :
          Fin (n + newTotal + e)) hnext,
        appendFin_of_lt _ _ (⟨(flattenTermRec n newTotal (base + t₂.newCount) t₁).1, by omega⟩ :
          Fin (n + newTotal + e)) hr₁,
        appendFin_of_lt _ _ (⟨(flattenTermRec n newTotal base t₂).1, by omega⟩ :
          Fin (n + newTotal + e)) hr₂]
      rw [ha_next, har₁, har₂]
      rw [CALArrayTerm.eval_add]
    · exact ih₁ (base + t₂.newCount) (by omega) hwf.1 (by omega) hbaseA hterm₁ d hd
    · exact ih₂ base hn hwf.2 (by omega) hbaseA hterm₂ d hd
  | sub t₁ t₂ ih₁ ih₂ =>
    intro hn hwf hbase hbaseA hterm d hd
    simp only [CALArrayTerm.wellFormed_sub, Bool.and_eq_true] at hwf
    rw [CALArrayTerm.newCount_sub] at hbase
    obtain ⟨hterm₂, hterm₁⟩ := termLookup_bin_split a p v a' base t₁ t₂ _
      (fun k hk f hlu => hterm k hk f (by simpa [termLookup] using hlu))
    simp only [flattenTermRec_sub, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | (hd | hd)
    · obtain ⟨hr₂, har₂⟩ := termAgrees_root a' a p v base t₂ hn hwf.2 (by omega) hbaseA hterm₂
      obtain ⟨hr₁, har₁⟩ := termAgrees_root a' a p v (base + t₂.newCount) t₁ (by omega) hwf.1
        (by omega) hbaseA hterm₁
      have hnext : base + t₂.newCount + t₁.newCount < n + newTotal := by omega
      have ha_next : a' ⟨base + t₂.newCount + t₁.newCount, hnext⟩ =
          (CALArrayTerm.sub t₁ t₂).eval a p v :=
        hterm (base + t₂.newCount + t₁.newCount) hnext _ (by simp [termLookup])
      intro i
      rw [nestedSubQFLIA_holds (base + t₂.newCount + t₁.newCount)
        (flattenTermRec n newTotal (base + t₂.newCount) t₁).1
        (flattenTermRec n newTotal base t₂).1 (by omega) (by omega) (by omega)]
      simp only [appendFin_of_lt _ _ (⟨base + t₂.newCount + t₁.newCount, by omega⟩ :
          Fin (n + newTotal + e)) hnext,
        appendFin_of_lt _ _ (⟨(flattenTermRec n newTotal (base + t₂.newCount) t₁).1, by omega⟩ :
          Fin (n + newTotal + e)) hr₁,
        appendFin_of_lt _ _ (⟨(flattenTermRec n newTotal base t₂).1, by omega⟩ :
          Fin (n + newTotal + e)) hr₂]
      rw [ha_next, har₁, har₂]
      rw [CALArrayTerm.eval_sub]
    · exact ih₁ (base + t₂.newCount) (by omega) hwf.1 (by omega) hbaseA hterm₁ d hd
    · exact ih₂ base hn hwf.2 (by omega) hbaseA hterm₂ d hd
  | ite cond t₁ t₂ ih₁ ih₂ =>
    intro hn hwf hbase hbaseA hterm d hd
    simp only [CALArrayTerm.wellFormed_ite, Bool.and_eq_true] at hwf
    rw [CALArrayTerm.newCount_ite] at hbase
    obtain ⟨hterm₂, hterm₁⟩ := termLookup_bin_split a p v a' base t₁ t₂ _
      (fun k hk f hlu => hterm k hk f (by simpa [termLookup] using hlu))
    simp only [flattenTermRec_ite, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | (hd | hd)
    · obtain ⟨hr₂, har₂⟩ := termAgrees_root a' a p v base t₂ hn hwf.2 (by omega) hbaseA hterm₂
      obtain ⟨hr₁, har₁⟩ := termAgrees_root a' a p v (base + t₂.newCount) t₁ (by omega) hwf.1
        (by omega) hbaseA hterm₁
      have hnext : base + t₂.newCount + t₁.newCount < n + newTotal := by omega
      have ha_next : a' ⟨base + t₂.newCount + t₁.newCount, hnext⟩ =
          (CALArrayTerm.ite cond t₁ t₂).eval a p v :=
        hterm (base + t₂.newCount + t₁.newCount) hnext _ (by simp [termLookup])
      intro i
      rw [nestedIteQFLIA_holds (base + t₂.newCount + t₁.newCount) cond
        (flattenTermRec n newTotal (base + t₂.newCount) t₁).1
        (flattenTermRec n newTotal base t₂).1 hnext hr₁ hr₂ (fun j => a' j i) v]
      have hsub : (fun j : Fin n => a' ⟨j.1, by omega⟩ i) = (fun j => a j i) := by
        ext j; exact congrFun (hbaseA j) i
      rw [hsub, ha_next, har₁, har₂]
      rw [CALArrayTerm.eval_ite]
    · exact ih₁ (base + t₂.newCount) (by omega) hwf.1 (by omega) hbaseA hterm₁ d hd
    · exact ih₂ base hn hwf.2 (by omega) hbaseA hterm₂ d hd

private lemma flattenFormulaRec_forward {n newTotal m e : ℕ}
    (a' : Fin (n + newTotal) → ℕ → ℕ) (p : Fin m → ℕ) (v : Fin e → ℕ)
    (a : Fin n → ℕ → ℕ)
    (hbaseA : ∀ j : Fin n, a' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n newTotal)⟩ = a j) :
    ∀ (base : ℕ) (φ : CALNestedFormula),
      n ≤ base →
      φ.toRPN.all (CALNestedToken.wellFormed n m e) = true →
      base + φ.newCount ≤ n + newTotal →
      (∀ k (hk : k < n + newTotal) f, formulaLookup a p v base φ k = some f → a' ⟨k, hk⟩ = f) →
      (∀ d ∈ (flattenFormulaRec n newTotal base φ).2, d.Holds a' p v) ∧
      ((flattenFormulaRec n newTotal base φ).1.Holds a' p v ↔ φ.Holds a p v) := by
  intro base φ
  induction φ generalizing base with
  | tt =>
    intro _ _ _ _
    simp only [flattenFormulaRec_tt, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      CALFormula.holds_tt, CALNestedFormula.holds_tt, and_self]
  | ff =>
    intro _ _ _ _
    simp only [flattenFormulaRec_ff, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      CALFormula.holds_ff, CALNestedFormula.holds_ff, and_self]
  | not ψ ih =>
    intro hn hwf hlen hlu
    simp only [CALNestedFormula.toRPN_not, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, CALNestedToken.wellFormed_not] at hwf
    rw [CALNestedFormula.newCount_not] at hlen
    obtain ⟨hdefs, hholds⟩ := ih base hn hwf hlen hlu
    rw [flattenFormulaRec_not]
    exact ⟨hdefs, not_congr hholds⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro hn hwf hlen hlu
    simp only [CALNestedFormula.toRPN_and, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, CALNestedToken.wellFormed_and, Bool.and_eq_true] at hwf
    rw [CALNestedFormula.newCount_and] at hlen
    have hlu₂ : ∀ k (hk : k < n + newTotal) f,
        formulaLookup a p v base ψ₂ k = some f → a' ⟨k, hk⟩ = f := by
      intro k hk f h
      have hr := formulaLookup_range a p v base ψ₂ k f h
      exact hlu k hk f (by simp [formulaLookup, hr.2, h])
    have hlu₁ : ∀ k (hk : k < n + newTotal) f,
        formulaLookup a p v (base + ψ₂.newCount) ψ₁ k = some f → a' ⟨k, hk⟩ = f := by
      intro k hk f h
      have hr := formulaLookup_range a p v (base + ψ₂.newCount) ψ₁ k f h
      exact hlu k hk f (by simp [formulaLookup, show ¬ k < base + ψ₂.newCount by omega, h])
    obtain ⟨hd₁, hh₁⟩ := ih₁ (base + ψ₂.newCount) (by omega) hwf.2 (by omega) hlu₁
    obtain ⟨hd₂, hh₂⟩ := ih₂ base hn hwf.1 (by omega) hlu₂
    rw [flattenFormulaRec_and, CALFormula.holds_and, CALNestedFormula.holds_and]
    refine ⟨fun d hd => ?_, and_congr hh₁ hh₂⟩
    simp only [List.mem_append] at hd
    rcases hd with hd | hd
    · exact hd₁ d hd
    · exact hd₂ d hd
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro hn hwf hlen hlu
    simp only [CALNestedFormula.toRPN_or, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, CALNestedToken.wellFormed_or, Bool.and_eq_true] at hwf
    rw [CALNestedFormula.newCount_or] at hlen
    have hlu₂ : ∀ k (hk : k < n + newTotal) f,
        formulaLookup a p v base ψ₂ k = some f → a' ⟨k, hk⟩ = f := by
      intro k hk f h
      have hr := formulaLookup_range a p v base ψ₂ k f h
      exact hlu k hk f (by simp [formulaLookup, hr.2, h])
    have hlu₁ : ∀ k (hk : k < n + newTotal) f,
        formulaLookup a p v (base + ψ₂.newCount) ψ₁ k = some f → a' ⟨k, hk⟩ = f := by
      intro k hk f h
      have hr := formulaLookup_range a p v (base + ψ₂.newCount) ψ₁ k f h
      exact hlu k hk f (by simp [formulaLookup, show ¬ k < base + ψ₂.newCount by omega, h])
    obtain ⟨hd₁, hh₁⟩ := ih₁ (base + ψ₂.newCount) (by omega) hwf.2 (by omega) hlu₁
    obtain ⟨hd₂, hh₂⟩ := ih₂ base hn hwf.1 (by omega) hlu₂
    rw [flattenFormulaRec_or, CALFormula.holds_or, CALNestedFormula.holds_or]
    refine ⟨fun d hd => ?_, or_congr hh₁ hh₂⟩
    simp only [List.mem_append] at hd
    rcases hd with hd | hd
    · exact hd₁ d hd
    · exact hd₂ d hd
  | atom at0 =>
    intro hn hwf hlen hlu
    cases at0 with
    | idxEq p₁ p₂ =>
      simp only [flattenFormulaRec_idxEq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        CALFormula.holds_atom, CALAtom.holds_idxEq, CALNestedFormula.holds_atom,
        CALNestedAtom.holds_idxEq, and_self]
    | elemIneq ineq =>
      simp only [flattenFormulaRec_elemIneq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        CALFormula.holds_atom, CALAtom.holds_elemIneq, CALNestedFormula.holds_atom,
        CALNestedAtom.holds_elemIneq, and_self]
    | readEq t idx val =>
      simp only [CALNestedFormula.toRPN_atom, List.all_cons, List.all_nil, Bool.and_true,
        CALNestedToken.wellFormed_atom, CALNestedAtom.wellFormed_readEq, Bool.and_eq_true] at hwf
      simp only [CALNestedFormula.newCount_atom, CALNestedAtom.newCount_readEq] at hlen
      simp only [formulaLookup] at hlu
      have hdefs := flattenTermRec_defs_forward a' a p v base t hn hwf.1.1 hlen hbaseA hlu
      obtain ⟨hr, har⟩ := termAgrees_root a' a p v base t hn hwf.1.1 hlen hbaseA hlu
      rw [flattenFormulaRec_readEq]
      refine ⟨hdefs, ?_⟩
      simp only [CALFormula.holds_atom, CALAtom.holds_readEq, CALNestedFormula.holds_atom,
        CALNestedAtom.holds_readEq]
      constructor
      · rintro ⟨ha, hp, hv, heq⟩
        refine ⟨hwf.1.1, hp, hv, ?_⟩
        have heq' : a' ⟨(flattenTermRec n newTotal base t).1, hr⟩ (p ⟨idx, hp⟩) =
            a' ⟨(flattenTermRec n newTotal base t).1, ha⟩ (p ⟨idx, hp⟩) := by congr 1
        rw [← har, heq', heq]
      · rintro ⟨_, hp, hv, heq⟩
        exact ⟨hr, hp, hv, by rw [har, heq]⟩
    | arrEq t₁ t₂ =>
      simp only [CALNestedFormula.toRPN_atom, List.all_cons, List.all_nil, Bool.and_true,
        CALNestedToken.wellFormed_atom, CALNestedAtom.wellFormed_arrEq, Bool.and_eq_true] at hwf
      simp only [CALNestedFormula.newCount_atom, CALNestedAtom.newCount_arrEq] at hlen
      have hterm₂ : ∀ k (hk : k < n + newTotal) f,
          termLookup a p v base t₂ k = some f → a' ⟨k, hk⟩ = f := by
        intro k hk f h
        have hr := termLookup_range a p v base t₂ k f h
        exact hlu k hk f (by simp [formulaLookup, hr.2, h])
      have hterm₁ : ∀ k (hk : k < n + newTotal) f,
          termLookup a p v (base + t₂.newCount) t₁ k = some f → a' ⟨k, hk⟩ = f := by
        intro k hk f h
        have hr := termLookup_range a p v (base + t₂.newCount) t₁ k f h
        exact hlu k hk f (by simp [formulaLookup, show ¬ k < base + t₂.newCount by omega, h])
      have hdefs₂ := flattenTermRec_defs_forward a' a p v base t₂ hn hwf.2 (by omega)
        hbaseA hterm₂
      have hdefs₁ := flattenTermRec_defs_forward a' a p v (base + t₂.newCount) t₁ (by omega)
        hwf.1 (by omega) hbaseA hterm₁
      obtain ⟨hr₂, har₂⟩ := termAgrees_root a' a p v base t₂ hn hwf.2 (by omega) hbaseA hterm₂
      obtain ⟨hr₁, har₁⟩ := termAgrees_root a' a p v (base + t₂.newCount) t₁ (by omega)
        hwf.1 (by omega) hbaseA hterm₁
      rw [flattenFormulaRec_arrEq]
      refine ⟨fun d hd => ?_, ?_⟩
      · simp only [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hdefs₁ d hd
        · exact hdefs₂ d hd
      · simp only [CALFormula.holds_atom, CALAtom.holds_arrEq, CALNestedFormula.holds_atom,
          CALNestedAtom.holds_arrEq]
        constructor
        · rintro ⟨h₁, h₂, heq⟩
          refine ⟨hwf.1, hwf.2, fun i => ?_⟩
          have h1' : a' ⟨(flattenTermRec n newTotal (base + t₂.newCount) t₁).1, h₁⟩ i =
              a' ⟨(flattenTermRec n newTotal (base + t₂.newCount) t₁).1, hr₁⟩ i := by congr 1
          have h2' : a' ⟨(flattenTermRec n newTotal base t₂).1, h₂⟩ i =
              a' ⟨(flattenTermRec n newTotal base t₂).1, hr₂⟩ i := by congr 1
          rw [← har₁, ← har₂, ← h1', ← h2', heq i]
        · rintro ⟨_, _, heq⟩
          exact ⟨hr₁, hr₂, fun i => by rw [har₁, har₂, heq i]⟩

/-- Satisfiability preservation of the flattening translation (`main.tex:165-167`). -/
theorem flattenCAL_sat_iff (I : CALNestedInstance) :
    I ∈ CALNestedSat ↔ flattenCAL I ∈ CALSat := by
  by_cases hwf : I.wellFormed = true
  · constructor
    · rintro ⟨_, a, p, v, hmaps, hform⟩
      have hflatWF := flattenCAL_wellFormed I hwf
      simp only [flattenCAL_eq, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hflatWF ⊢
      refine ⟨hflatWF, ?_⟩
      let a' : Fin (I.numArrays + I.formula.newCount) → ℕ → ℕ := fun j =>
        if hj : j.1 < I.numArrays then a ⟨j.1, hj⟩
        else (formulaLookup a p v I.numArrays I.formula j.1).getD (fun _ => 0)
      have hbaseA : ∀ j : Fin I.numArrays,
          a' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right I.numArrays I.formula.newCount)⟩ =
            a j := fun j => by simp [a', j.2]
      have hlu : ∀ k (hk : k < I.numArrays + I.formula.newCount) f,
          formulaLookup a p v I.numArrays I.formula k = some f → a' ⟨k, hk⟩ = f := by
        intro k hk f h
        have hge : I.numArrays ≤ k := (formulaLookup_range a p v I.numArrays I.formula k f h).1
        simp [a', show ¬ k < I.numArrays by omega, h]
      obtain ⟨hdefs, hh⟩ := flattenFormulaRec_forward a' p v a hbaseA I.numArrays I.formula
        le_rfl hwf le_rfl hlu
      refine ⟨a', p, v, ?_, hh.mpr hform⟩
      intro d hd
      simp only [List.mem_append, List.mem_map, List.mem_reverse] at hd
      rcases hd with ⟨spec, hspec, rfl⟩ | hd
      · intro i
        rw [shiftQFLIA_holds_nested]
        have heq : (fun j : Fin I.numArrays => a' ⟨j.1, by omega⟩ i) =
            (fun j : Fin I.numArrays => a j i) := by
          ext j; exact congrFun (hbaseA j) i
        rw [heq]
        exact hmaps spec hspec i
      · exact hdefs d hd
    · simp only [flattenCAL_eq, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rintro ⟨_, a', p, v, hdefs, hform⟩
      dsimp only at a' p v hdefs hform
      simp only [List.mem_append, List.mem_map, List.mem_reverse] at hdefs
      refine ⟨hwf, fun j => a' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩, p, v, ?_, ?_⟩
      · intro spec hspec i
        have hd := hdefs _ (Or.inl ⟨spec, hspec, rfl⟩) i
        exact (shiftQFLIA_holds_nested spec (fun j => a' j i) v).mp hd
      · exact (flattenFormulaRec_holds_backward a' p v I.numArrays I.formula hwf le_rfl
          fun d hd => hdefs d (Or.inr hd)).mp hform
  · have hwf_false : I.wellFormed = false := Bool.eq_false_iff.mpr hwf
    simp only [CALNestedSat_mem_iff, flattenCAL_eq, hwf_false, Bool.not_false, ↓reduceIte,
      unsatCAL_eq, CALSat_mem_iff, CALFormula.holds_ff, and_false, exists_const, iff_false]
    rintro ⟨h, _⟩
    exact Bool.false_ne_true h

end

end Papers.arxiv_2311_06582
