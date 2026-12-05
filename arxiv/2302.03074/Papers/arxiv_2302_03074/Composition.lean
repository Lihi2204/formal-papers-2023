module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Bhaskar, Jane Chandlee, Adam
   Jardine, "Rational functions via recursive schemes", arXiv:2302.03074,
   https://arxiv.org/abs/2302.03074. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03074.NormalForm
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Syntactic Composition: Strictification, De-strictification, and Strict Composition

This module formalizes Section 4 (`def:substitution`, `lem:fundamental adjunction`) and
Section 5 (`lem:strictification correctness`, `lem:destrictification correctness`,
`lem:strict comp correctness`) of Bhaskar, Chandlee, and Jardine,
*"Rational functions via recursive schemes"* (`arXiv:2302.03074`):

- Blank-character alphabet extension `Option α` (`none = □`, `some σ = σ`) and deletion
  `deleteBlanks : List (Option α) → List α`.
- Strictification (`strictify`) and Lemma `lem:strictification correctness`.
- De-strictification (`destrictify`) and Lemma `lem:destrictification correctness`.
- Compiling counterexamples showing that naive character-only substitution fails
  `lem:fundamental adjunction` and `lem:strict comp correctness` when `m > 1`.
- Copy-indexed normal-form substitution (`substTerm`, `substBMRS`), repaired
  `lem:fundamental adjunction` (`eval_substBMRS_iff`), strict composition (`strictComp`),
  and Lemma `lem:strict comp correctness` (`transduction_strictComp`).
-/

public section

namespace Papers.arxiv_2302_03074

/-! ## Blank deletion map `d : Σ_□⋆ → Σ⋆` -/

/-- The blank-deletion map `d : List (Option α) → List α` removing all `none` (`□`) entries. -/
def deleteBlanks {α : Type*} (s : List (Option α)) : List α :=
  s.filterMap id

theorem deleteBlanks_nil {α : Type*} : deleteBlanks ([] : List (Option α)) = [] := by
  rfl

theorem deleteBlanks_cons_none {α : Type*} (s : List (Option α)) :
    deleteBlanks (none :: s) = deleteBlanks s := by
  rfl

theorem deleteBlanks_cons_some {α : Type*} (a : α) (s : List (Option α)) :
    deleteBlanks (some a :: s) = a :: deleteBlanks s := by
  rfl

theorem deleteBlanks_append {α : Type*} (s t : List (Option α)) :
    deleteBlanks (s ++ t) = deleteBlanks s ++ deleteBlanks t := by
  simp [deleteBlanks, List.filterMap_append]

theorem deleteBlanks_flatMap {α ι : Type*} (l : List ι) (f : ι → List (Option α)) :
    deleteBlanks (l.flatMap f) = l.flatMap (fun i ↦ deleteBlanks (f i)) := by
  simp [deleteBlanks, List.filterMap_flatMap]

theorem deleteBlanks_filterMap {α ι : Type*} (l : List ι) (f : ι → Option (Option α)) :
    deleteBlanks (l.filterMap f) = l.filterMap (fun i ↦ (f i).join) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [deleteBlanks, List.filterMap_cons] at ih ⊢
      cases h : f a with
      | none => exact ih
      | some o =>
          cases o with
          | none => simpa [deleteBlanks] using ih
          | some x => simpa [deleteBlanks] using congrArg (x :: ·) ih

/-! ## Section 5.2: Strictification (`lem:strictification correctness`) -/

/-- Strictification `π' : Option α × m → β` of an interpretation `π : α × m → β`
(Definition in Section 5.2): `π'(some σ, i) = π(σ, i)` and
`π'(none, i) = ⋀_{σ : α} ¬π(σ, i)`. -/
noncomputable def strictify {α β F : Type*} {m : ℕ} [Fintype α]
    (π : Interpretation α β m F) : Interpretation (Option α) β m F where
  toHeadlessBMRS := π.toHeadlessBMRS
  head
    | some σ, i => π.head σ i
    | none, i =>
        Term.bigAnd ((List.ofFn (Fintype.equivFin α).symm).map (fun σ ↦ (π.head σ i).not))

/-- Lemma `lem:strictification correctness` (part 1): if `π` is well-defined, then
`strictify π` is well-defined and strict. -/
theorem strictify_strict {α β F : Type*} {m : ℕ} [Fintype α]
    {π : Interpretation α β m F} (hπ : π.WellDefined) :
    (strictify π).Strict := by
  rw [Interpretation.strict_iff_existsUnique]
  intro s i x
  by_cases hex : ∃ σ, π.Eval s x (π.head σ i) true
  · rcases hex with ⟨σ, hσ⟩
    refine ⟨some σ, hσ, ?_⟩
    intro τ hne
    cases τ with
    | some τ' =>
        exact hπ.eval_false_of_ne hσ (fun h ↦ hne (congrArg some h))
    | none =>
        unfold strictify
        dsimp only
        refine HeadlessBMRS.eval_bigAnd_false_of_mem ?_ (t₀ := (π.head σ i).not) ?_ ?_
        · intro t ht
          rcases List.mem_map.mp ht with ⟨σ', _, rfl⟩
          rcases (Interpretation.wellDefined_iff.mp hπ s i x).2 σ' with h1 | h2
          · exact ⟨false, HeadlessBMRS.eval_not_iff.mpr h1⟩
          · exact ⟨true, HeadlessBMRS.eval_not_iff.mpr h2⟩
        · refine List.mem_map.mpr ⟨σ, ?_, rfl⟩
          rw [List.mem_ofFn]
          exact ⟨Fintype.equivFin α σ, by simp⟩
        · exact HeadlessBMRS.eval_not_iff.mpr hσ
  · refine ⟨none, ?_, ?_⟩
    · unfold strictify
      dsimp only
      rw [HeadlessBMRS.eval_bigAnd_true_iff]
      intro t ht
      rcases List.mem_map.mp ht with ⟨σ', _, rfl⟩
      exact HeadlessBMRS.eval_not_iff.mpr (hπ.eval_false_of_not_exists hex σ')
    · intro τ hne
      cases τ with
      | none => exact absurd rfl hne
      | some σ' => exact hπ.eval_false_of_not_exists hex σ'

/-- Lemma `lem:strictification correctness` (part 2): `d ∘ ⟦π'⟧ = ⟦π⟧`. -/
theorem deleteBlanks_transduction_strictify {α β F : Type*} {m : ℕ} [Fintype α]
    {π : Interpretation α β m F} (hπ : π.WellDefined) (s : List β) :
    deleteBlanks ((strictify π).transduction s) = π.transduction s := by
  have hstr := strictify_strict hπ
  rw [Interpretation.transduction_eq_flatMap_emitBlock,
    Interpretation.transduction_eq_flatMap_emitBlock, deleteBlanks_flatMap]
  congr 1
  funext q
  rw [Interpretation.emitBlock_eq_filterMap, Interpretation.emitBlock_eq_filterMap,
    deleteBlanks_filterMap]
  congr 1
  funext r
  cases h : π.emitAt s q r with
  | some σ =>
      have hσ : π.Eval s q (π.head σ r) true := (Interpretation.emitAt_eq_some_iff hπ).mp h
      have h' : (strictify π).emitAt s q r = some (some σ) :=
        (Interpretation.emitAt_eq_some_iff hstr.wellDefined).mpr hσ
      simp [h']
  | none =>
      have hnone : ¬ ∃ σ, π.Eval s q (π.head σ r) true :=
        (Interpretation.emitAt_eq_none_iff π).mp h
      have hnot : (strictify π).Eval s q ((strictify π).head none r) true := by
        unfold strictify
        dsimp only
        rw [HeadlessBMRS.eval_bigAnd_true_iff]
        intro t ht
        rcases List.mem_map.mp ht with ⟨σ', _, rfl⟩
        exact HeadlessBMRS.eval_not_iff.mpr (hπ.eval_false_of_not_exists hnone σ')
      have h' : (strictify π).emitAt s q r = some none :=
        (Interpretation.emitAt_eq_some_iff hstr.wellDefined).mpr hnot
      simp [h']

/-! ## Section 5.3: De-strictification (`lem:destrictification correctness`) -/

/-- De-strictification `π† : α × m → β` of `π : Option α × m → β` (Definition in Section 5.3):
forgets the blank head `π(none, i)`. -/
def destrictify {α β F : Type*} {m : ℕ} (π : Interpretation (Option α) β m F) :
    Interpretation α β m F where
  toHeadlessBMRS := π.toHeadlessBMRS
  head σ i := π.head (some σ) i

/-- Lemma `lem:destrictification correctness` (part 1): `π†` is well-defined whenever `π` is
well-defined (even without strictness, matching the remark in Section 5.3). -/
theorem destrictify_wellDefined {α β F : Type*} {m : ℕ}
    {π : Interpretation (Option α) β m F} (hπ : π.WellDefined) :
    (destrictify π).WellDefined := by
  rw [Interpretation.wellDefined_iff] at hπ ⊢
  intro s i x
  refine ⟨fun σ₁ σ₂ h₁ h₂ ↦ Option.some.inj ((hπ s i x).1 (some σ₁) (some σ₂) h₁ h₂),
    fun τ ↦ (hπ s i x).2 (some τ)⟩

/-- Lemma `lem:destrictification correctness` (part 2): `⟦π†⟧ = d ∘ ⟦π⟧`. -/
theorem transduction_destrictify {α β F : Type*} {m : ℕ}
    {π : Interpretation (Option α) β m F} (hπ : π.WellDefined) (s : List β) :
    (destrictify π).transduction s = deleteBlanks (π.transduction s) := by
  have hwd := destrictify_wellDefined hπ
  rw [Interpretation.transduction_eq_flatMap_emitBlock,
    Interpretation.transduction_eq_flatMap_emitBlock, deleteBlanks_flatMap]
  congr 1
  funext q
  rw [Interpretation.emitBlock_eq_filterMap, Interpretation.emitBlock_eq_filterMap,
    deleteBlanks_filterMap]
  congr 1
  funext r
  cases h : π.emitAt s q r with
  | none =>
      have hnone : ¬ ∃ o, π.Eval s q (π.head o r) true :=
        (Interpretation.emitAt_eq_none_iff π).mp h
      have h' : (destrictify π).emitAt s q r = none := by
        rw [Interpretation.emitAt_eq_none_iff]
        rintro ⟨σ, hσ⟩
        exact hnone ⟨some σ, hσ⟩
      simp [h']
  | some o =>
      have ho : π.Eval s q (π.head o r) true := (Interpretation.emitAt_eq_some_iff hπ).mp h
      cases o with
      | some σ =>
          have h' : (destrictify π).emitAt s q r = some σ :=
            (Interpretation.emitAt_eq_some_iff hwd).mpr ho
          simp [h']
      | none =>
          have h' : (destrictify π).emitAt s q r = none := by
            rw [Interpretation.emitAt_eq_none_iff]
            rintro ⟨σ, hσ⟩
            have heq := (Interpretation.wellDefined_iff.mp hπ s r q).1 (some σ) none hσ ho
            cases heq
          simp [h']

/-! ## Source note: Counterexamples to naive substitution for `m > 1` -/

/-- Literal character-only substitution of `π(·, r)` into a term `t`, leaving `min`, `max`,
`S`, and `P` unchanged (Definition `def:substitution` / Section 5.4 for `m > 1`). -/
def naiveSubstTerm {α β F₁ F₂ : Type*} {m : ℕ} (π : Interpretation α β m F₂) (r : Fin m) :
    {τ : SortType} → Term α F₁ τ → Term β (F₁ ⊕ F₂) τ
  | _, .var => .var
  | _, .pred t => .pred (naiveSubstTerm π r t)
  | _, .succ t => .succ (naiveSubstTerm π r t)
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .call f t => .call (Sum.inl f) (naiveSubstTerm π r t)
  | _, .char σ _ => (π.head σ r).mapFun Sum.inr
  | _, .isMax t => .isMax (naiveSubstTerm π r t)
  | _, .isMin t => .isMin (naiveSubstTerm π r t)
  | _, .ite c t₁ t₂ =>
      .ite (naiveSubstTerm π r c) (naiveSubstTerm π r t₁) (naiveSubstTerm π r t₂)

/-- Naive substituted body `p^π_r` from Definition `def:substitution`. -/
def naiveSubstBMRS {α β F₁ F₂ : Type*} {m : ℕ} (p : HeadlessBMRS α F₁)
    (π : Interpretation α β m F₂) (r : Fin m) : HeadlessBMRS β (F₁ ⊕ F₂) where
  defs
    | Sum.inl f => naiveSubstTerm π r (p.defs f)
    | Sum.inr g => (π.defs g).mapFun Sum.inr

/-- Naive strict composition from Section 5.4 Definition 14. -/
def naiveStrictComp {α β γ F₁ F₂ : Type*} {m n : ℕ} (hn : 0 < n)
    (ρ : Interpretation γ α n F₁) (π : Interpretation α β m F₂) :
    Interpretation γ β (m * n) ((Fin m × F₁) ⊕ F₂) where
  defs
    | Sum.inl (q, f) =>
        (naiveSubstTerm π q (ρ.defs f)).mapFun (Sum.map (fun f' ↦ (q, f')) id)
    | Sum.inr g => (π.defs g).mapFun Sum.inr
  head δ i :=
    let q : Fin m := ⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ i.isLt)⟩
    let r : Fin n := ⟨i.val % n, Nat.mod_lt _ hn⟩
    (naiveSubstTerm π q (ρ.head δ r)).mapFun (Sum.map (fun f' ↦ (q, f')) id)

/-- Witness 2-fold strict interpretation `π : Bool × 2 → Unit` emitting `[false, true]`
per input position. -/
def counterexPi : Interpretation Bool Unit 2 Empty where
  defs := Empty.elim
  head b i := if b = (i.val == 1) then .tt else .ff

theorem counterexPi_strict : counterexPi.Strict := by
  rw [Interpretation.strict_iff_existsUnique]
  intro s i x
  refine ⟨i.val == 1, ?_, fun τ hne ↦ ?_⟩
  · simp only [counterexPi, ↓reduceIte]; exact .tt x
  · simp only [counterexPi, hne, ↓reduceIte]; exact .ff x

/-- Witness 1-fold strict interpretation `ρ : Bool × 1 → Bool` marking the final index
with `true` (`ρ(true, 0) = max(x)`). -/
def counterexRho : Interpretation Bool Bool 1 Empty where
  defs := Empty.elim
  head
    | true, _ => .isMax .var
    | false, _ => .ite (.isMax .var) .ff .tt

theorem counterexRho_strict : counterexRho.Strict := by
  rw [Interpretation.strict_iff_existsUnique]
  intro s i x
  cases h : strMax s x with
  | true =>
      refine ⟨true, ?_, fun τ hne ↦ ?_⟩
      · have h1 : counterexRho.Eval s x (.isMax .var) (strMax s x) := .isMax (.var x)
        rw [h] at h1; exact h1
      · cases τ with
        | true => exact absurd rfl hne
        | false =>
            have h1 : counterexRho.Eval s x (.isMax .var) (strMax s x) := .isMax (.var x)
            rw [h] at h1
            exact .iteTrue h1 (.ff x)
  | false =>
      refine ⟨false, ?_, fun τ hne ↦ ?_⟩
      · have h1 : counterexRho.Eval s x (.isMax .var) (strMax s x) := .isMax (.var x)
        rw [h] at h1
        exact .iteFalse h1 (.tt x)
      · cases τ with
        | false => exact absurd rfl hne
        | true =>
            have h1 : counterexRho.Eval s x (.isMax .var) (strMax s x) := .isMax (.var x)
            rw [h] at h1; exact h1

/-- Counterexample to literal Lemma `lem:fundamental adjunction` for `m = 2`:
at `s = [()]` and `x = 0` (`q = 0, r = 0`), `⟦π⟧(s), 0 ⊢ max(x) → false`
while `s, 0 ⊢_{p^π_0} max(x) → true`. -/
theorem naiveSubst_counterexample_fundamental_adjunction :
    let p : HeadlessBMRS Bool Empty := ⟨Empty.elim⟩
    let s : List Unit := [()]
    let x0 : Fin (counterexPi.transduction s).length :=
      ⟨0, by rw [Interpretation.length_transduction_of_strict counterexPi_strict]; decide⟩
    p.Eval (counterexPi.transduction s) x0 (.isMax .var) false ∧
      (naiveSubstBMRS p counterexPi 0).Eval s ⟨0, by decide⟩
        (naiveSubstTerm counterexPi 0 (.isMax .var)) true := by
  intro p s x0
  have hlen : (counterexPi.transduction s).length = 2 := by
    rw [Interpretation.length_transduction_of_strict counterexPi_strict]; rfl
  refine ⟨?_, ?_⟩
  · have hmax : strMax (counterexPi.transduction s) x0 = false := by
      rw [strMax_eq_false_iff]; dsimp [x0]; omega
    exact hmax ▸ HeadlessBMRS.Eval.isMax (.var x0)
  · exact HeadlessBMRS.Eval.isMax (.var ⟨0, by decide⟩)

/-- Counterexample to literal Definition 14 / Lemma `lem:strict comp correctness` for `m = 2`:
`⟦naiveStrictComp ρ π⟧([()]) = [true, true] ≠ [false, true] = ⟦ρ⟧(⟦π⟧([()]))`. -/
theorem naiveStrictComp_counterexample :
    (naiveStrictComp (by decide : 0 < 1) counterexRho counterexPi).transduction [()] ≠
      counterexRho.transduction (counterexPi.transduction [()]) := by
  have hnaive_head : ∀ (δ : Bool) (i : Fin (2 * 1)),
      (naiveStrictComp (by decide : 0 < 1) counterexRho counterexPi).head δ i =
        if δ then Term.isMax .var else Term.ite (.isMax .var) .ff .tt := by
    intro δ i
    cases δ <;> simp [naiveStrictComp, counterexRho, naiveSubstTerm]
  have hnaive_strict : (naiveStrictComp (by decide : 0 < 1) counterexRho counterexPi).Strict := by
    rw [Interpretation.strict_iff_existsUnique]
    intro s i x
    have hmax : (naiveStrictComp (by decide : 0 < 1) counterexRho counterexPi).Eval s x
        (.isMax .var) (strMax s x) := .isMax (.var x)
    cases h : strMax s x with
    | true =>
        rw [h] at hmax
        refine ⟨true, ?_, fun τ hne ↦ ?_⟩
        · rw [hnaive_head]; simp only [↓reduceIte]; exact hmax
        · cases τ with
          | true => exact absurd rfl hne
          | false =>
              rw [hnaive_head]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact .iteTrue hmax (.ff x)
    | false =>
        rw [h] at hmax
        refine ⟨false, ?_, fun τ hne ↦ ?_⟩
        · rw [hnaive_head]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact .iteFalse hmax (.tt x)
        · cases τ with
          | false => exact absurd rfl hne
          | true =>
              rw [hnaive_head]; simp only [↓reduceIte]; exact hmax
  intro heq
  have hlen1 :
      ((naiveStrictComp (by decide : 0 < 1) counterexRho counterexPi).transduction [()]).length =
        2 := by
    rw [Interpretation.length_transduction_of_strict hnaive_strict]; rfl
  have hlen2 :
      (counterexRho.transduction (counterexPi.transduction [()])).length = 2 := by
    rw [Interpretation.length_transduction_of_strict counterexRho_strict,
      Interpretation.length_transduction_of_strict counterexPi_strict]
    rfl
  have h0_lhs :
      ((naiveStrictComp (by decide : 0 < 1) counterexRho counterexPi).transduction [()])[0]'(
        by omega) = true := by
    refine (Interpretation.transduction_getElem_of_strict hnaive_strict [()]
      ⟨0, by omega⟩ true).mpr ?_
    rw [hnaive_head]
    simp only [↓reduceIte]
    exact HeadlessBMRS.Eval.isMax (.var ⟨0, by decide⟩)
  have h0_rhs :
      (counterexRho.transduction (counterexPi.transduction [()]))[0]'(by omega) = false := by
    refine (Interpretation.transduction_getElem_of_strict counterexRho_strict
      (counterexPi.transduction [()]) ⟨0, by omega⟩ false).mpr ?_
    have hpi_len : (counterexPi.transduction [()]).length = 2 := by
      rw [Interpretation.length_transduction_of_strict counterexPi_strict]; rfl
    have hmax : strMax (counterexPi.transduction [()]) ⟨0 / 1, by omega⟩ = false := by
      rw [strMax_eq_false_iff]; dsimp; omega
    have hev : counterexRho.Eval (counterexPi.transduction [()]) ⟨0 / 1, by omega⟩
        (.isMax .var) false := by
      have h1 : counterexRho.Eval (counterexPi.transduction [()]) ⟨0 / 1, by omega⟩
          (.isMax .var) (strMax (counterexPi.transduction [()]) ⟨0 / 1, by omega⟩) :=
        .isMax (.var _)
      rwa [hmax] at h1
    exact .iteFalse hev (.tt _)
  have hget : ((naiveStrictComp (by decide : 0 < 1) counterexRho counterexPi).transduction
      [()])[0]'(by omega) =
      (counterexRho.transduction (counterexPi.transduction [()]))[0]'(by omega) := by
    congr 1
  rw [h0_lhs, h0_rhs] at hget
  cases hget

/-! ## Repaired copy-indexed substitution (`lem:fundamental adjunction`) -/

/-- Copy-indexed substitution of a strict `m`-fold interpretation `π` into a normal-form
boolean `α`-term at remainder coordinate `r : Fin m`. -/
def substTerm {α β F₁ F₂ : Type*} {m : ℕ} (π : Interpretation α β m F₂) (hm : 0 < m)
    (r : Fin m) : Term α F₁ .bool → Term β ((Fin m × F₁) ⊕ F₂) .bool
  | .tt => .tt
  | .ff => .ff
  | .char σ .var => (π.head σ r).mapFun Sum.inr
  | .isMin .var => if r.val = 0 then .isMin .var else .ff
  | .isMax .var => if r.val + 1 = m then .isMax .var else .ff
  | .call f .var => .call (Sum.inl (r, f)) .var
  | .call f (.succ .var) =>
      if hr : r.val + 1 < m then
        .call (Sum.inl (⟨r.val + 1, hr⟩, f)) .var
      else
        .ite (.isMax .var) (.call (Sum.inl (r, f)) .var)
          (.call (Sum.inl (⟨0, hm⟩, f)) (.succ .var))
  | .call f (.pred .var) =>
      if hr : 0 < r.val then
        .call (Sum.inl (⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩, f)) .var
      else
        .ite (.isMin .var) (.call (Sum.inl (r, f)) .var)
          (.call (Sum.inl (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, f)) (.pred .var))
  | .ite c t₁ t₂ => .ite (substTerm π hm r c) (substTerm π hm r t₁) (substTerm π hm r t₂)
  | _ => .ff

/-- Copy-indexed substituted headless BMRS combining `m` copies of `p` with the body of `π`. -/
def substBMRS {α β F₁ F₂ : Type*} {m : ℕ} (p : HeadlessBMRS α F₁)
    (π : Interpretation α β m F₂) (hm : 0 < m) :
    HeadlessBMRS β ((Fin m × F₁) ⊕ F₂) where
  defs
    | Sum.inl (r, f) => substTerm π hm r (p.defs f)
    | Sum.inr g => (π.defs g).mapFun Sum.inr

private theorem eval_substBMRS_inr_iff {α β F₁ F₂ : Type*} {m : ℕ}
    (p : HeadlessBMRS α F₁) (π : Interpretation α β m F₂) (hm : 0 < m)
    {s : List β} {x : Fin s.length} {τ : SortType} {t : Term β F₂ τ} {v : Term.Value s τ} :
    (substBMRS p π hm).Eval s x (t.mapFun Sum.inr) v ↔ π.Eval s x t v :=
  HeadlessBMRS.eval_mapFun_iff_of_defs Sum.inr (fun _ ↦ rfl)

/-- Arithmetic helper relating `strSucc` on `Fin (m * n)` to quotient/remainder coordinates. -/
private theorem div_mod_succ {m n k : ℕ} (hm : 0 < m) (hk : k < m * n) :
    let q := k / m
    let r := k % m
    let k' := if k + 1 < m * n then k + 1 else k
    (r + 1 < m → k' / m = q ∧ k' % m = r + 1) ∧
    (r + 1 = m → q + 1 = n → k' / m = q ∧ k' % m = r) ∧
    (r + 1 = m → q + 1 < n → k' / m = q + 1 ∧ k' % m = 0) := by
  intro q r k'
  have hqr : m * q + r = k := Nat.div_add_mod k m
  have hrlt : r < m := Nat.mod_lt k hm
  refine ⟨?_, ?_, ?_⟩
  · intro hr1
    have hlt : k + 1 < m * n := by
      have hq : q < n := Nat.div_lt_of_lt_mul hk
      have hmn : m * (q + 1) ≤ m * n := Nat.mul_le_mul_left m hq
      have : m * (q + 1) = m * q + m := by ring
      omega
    have hk' : k' = k + 1 := by simp [k', hlt]
    rw [hk']
    have heq : k + 1 = (r + 1) + m * q := by omega
    rw [heq, Nat.add_mul_div_left _ _ hm, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt hr1, Nat.mod_eq_of_lt hr1]
    omega
  · intro hr1 hq1
    have hnot : ¬ k + 1 < m * n := by
      have : m * n = m * q + m := by rw [← hq1]; ring
      omega
    have hk' : k' = k := by simp [k', hnot]
    rw [hk']
    exact ⟨rfl, rfl⟩
  · intro hr1 hq1
    have hlt : k + 1 < m * n := by
      have hmn : m * (q + 2) ≤ m * n := Nat.mul_le_mul_left m (by omega)
      have : m * (q + 2) = m * q + m + m := by ring
      omega
    have hk' : k' = k + 1 := by simp [k', hlt]
    rw [hk']
    have heq : k + 1 = m * (q + 1) := by
      have : m * (q + 1) = m * q + m := by ring
      omega
    rw [heq, Nat.mul_div_right _ hm, Nat.mul_mod_right]
    exact ⟨rfl, rfl⟩

/-- Arithmetic helper relating `strPred` on `Fin (m * n)` to quotient/remainder coordinates. -/
private theorem div_mod_pred {m n k : ℕ} (hm : 0 < m) (_hk : k < m * n) :
    let q := k / m
    let r := k % m
    let k' := k - 1
    (0 < r → k' / m = q ∧ k' % m = r - 1) ∧
    (r = 0 → q = 0 → k' / m = q ∧ k' % m = r) ∧
    (r = 0 → 0 < q → k' / m = q - 1 ∧ k' % m = m - 1) := by
  intro q r k'
  have hqr : m * q + r = k := Nat.div_add_mod k m
  have hrlt : r < m := Nat.mod_lt k hm
  refine ⟨?_, ?_, ?_⟩
  · intro hr0
    have heq : k' = (r - 1) + m * q := by omega
    rw [heq, Nat.add_mul_div_left _ _ hm, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · intro hr0 hq0
    have hk0 : k = 0 := by rw [← hqr, hr0, hq0]; simp
    have hk'0 : k' = 0 := by simp [k', hk0]
    rw [hk'0, hr0, hq0]
    simp
  · intro hr0 hq0
    have hmul : m * q = m * (q - 1) + m := by
      conv_lhs => rw [← Nat.sub_add_cancel hq0]
      ring
    have heq : k' = (m - 1) + m * (q - 1) := by omega
    rw [heq, Nat.add_mul_div_left _ _ hm, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem evalN_isMax_var {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {n : ℕ} {x : Fin s.length} {b : Bool} (h : EvalN p s n x (.isMax .var) b) :
    strMax s x = b :=
  (HeadlessBMRS.Eval.isMax (.var x)).deterministic (eval_iff_exists_evalN.mpr ⟨n, h⟩)

private theorem evalN_isMin_var {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {n : ℕ} {x : Fin s.length} {b : Bool} (h : EvalN p s n x (.isMin .var) b) :
    strMin s x = b :=
  (HeadlessBMRS.Eval.isMin (.var x)).deterministic (eval_iff_exists_evalN.mpr ⟨n, h⟩)

/-- Repaired Lemma `lem:fundamental adjunction` for arbitrary `m > 0`:
for any strict `m`-fold interpretation `π`, normal-form headless BMRS `p`, normal-form
boolean `p`-term `t`, string `s`, index `x < m |s|`, and boolean `b`,
`⟦π⟧(s), x ⊢_p t → b ↔ s, (x / m) ⊢_{substBMRS p π} substTerm π (x % m) t → b`. -/
theorem eval_substBMRS_iff {α β F₁ F₂ : Type*} {m : ℕ}
    {p : HeadlessBMRS α F₁} (hp : p.IsNormalForm)
    {π : Interpretation α β m F₂} (hπ : π.Strict) (hm : 0 < m)
    {s : List β} {x : Fin (π.transduction s).length}
    {t : Term α F₁ .bool} (ht : t.IsNormalForm) {b : Bool} :
    p.Eval (π.transduction s) x t b ↔
      (substBMRS p π hm).Eval s
        ⟨x.val / m,
          Nat.div_lt_of_lt_mul (Interpretation.length_transduction_of_strict hπ s ▸ x.isLt)⟩
        (substTerm π hm ⟨x.val % m, Nat.mod_lt _ hm⟩ t) b := by
  have hlen : (π.transduction s).length = m * s.length :=
    Interpretation.length_transduction_of_strict hπ s
  constructor
  · intro hev
    obtain ⟨n, hn⟩ := eval_iff_exists_evalN.mp hev
    have hfwd : ∀ n, ∀ (x : Fin (π.transduction s).length) (t : Term α F₁ .bool)
        (_ : t.IsNormalForm) (b : Bool),
        EvalN p (π.transduction s) n x t b →
        (substBMRS p π hm).Eval s
          ⟨x.val / m, Nat.div_lt_of_lt_mul (hlen ▸ x.isLt)⟩
          (substTerm π hm ⟨x.val % m, Nat.mod_lt _ hm⟩ t) b := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro x t ht b hn
        have hx : x.val < m * s.length := hlen ▸ x.isLt
        have hqx : x.val / m < s.length := Nat.div_lt_of_lt_mul hx
        let q : Fin s.length := ⟨x.val / m, hqx⟩
        let r : Fin m := ⟨x.val % m, Nat.mod_lt _ hm⟩
        cases ht with
        | tt => simp only [substTerm]; cases hn; exact .tt q
        | ff => simp only [substTerm]; cases hn; exact .ff q
        | char σ =>
            simp only [substTerm]
            rw [eval_substBMRS_inr_iff]
            cases hn with
            | charTrue hv hch =>
                cases hv
                exact (Interpretation.transduction_getElem_of_strict hπ s x σ).mp hch
            | charFalse hv hne =>
                cases hv
                have hnot : ¬ π.Eval s q (π.head σ r) true := fun htr ↦
                  hne ((Interpretation.transduction_getElem_of_strict hπ s x σ).mpr htr)
                rcases (Interpretation.wellDefined_iff.mp hπ.wellDefined s r q).2 σ with ht' | hf'
                · exact absurd ht' hnot
                · exact hf'
        | isMin =>
            simp only [substTerm]
            cases hn with
            | isMin hv =>
                cases hv
                have hqr : m * (x.val / m) + x.val % m = x.val := Nat.div_add_mod x.val m
                split_ifs with hr0
                · have hmin : strMin (π.transduction s) x = strMin s q := by
                    apply Bool.eq_iff_iff.mpr
                    simp only [strMin_eq_true_iff, q]
                    constructor
                    · intro hx0; rw [hx0]; simp
                    · intro hq0; rw [hq0, hr0] at hqr; simpa using hqr.symm
                  rw [hmin]
                  exact .isMin (.var q)
                · have hmin : strMin (π.transduction s) x = false := by
                    rw [strMin_eq_false_iff]; omega
                  rw [hmin]
                  exact .ff q
        | isMax =>
            simp only [substTerm]
            cases hn with
            | isMax hv =>
                cases hv
                have hqr : m * (x.val / m) + x.val % m = x.val := Nat.div_add_mod x.val m
                split_ifs with hrm
                · have hmax : strMax (π.transduction s) x = strMax s q := by
                    apply Bool.eq_iff_iff.mpr
                    simp only [strMax_eq_true_iff, hlen, q]
                    have hmul : m * (x.val / m + 1) = m * (x.val / m) + m := by ring
                    constructor
                    · intro hx1
                      have : m * (x.val / m + 1) = m * s.length := by omega
                      exact Nat.eq_of_mul_eq_mul_left hm this
                    · intro hq1
                      rw [← hq1, hmul]; omega
                  rw [hmax]
                  exact .isMax (.var q)
                · have hmax : strMax (π.transduction s) x = false := by
                    rw [strMax_eq_false_iff]
                    have hmn : m * (x.val / m + 1) ≤ m * s.length := Nat.mul_le_mul_left m hqx
                    have : m * (x.val / m + 1) = m * (x.val / m) + m := by ring
                    have : x.val % m < m := Nat.mod_lt _ hm
                    omega
                  rw [hmax]
                  exact .ff q
        | callVar f =>
            simp only [substTerm]
            cases hn with
            | call hv hb =>
                cases hv
                exact .call (.var q)
                  (ih _ (by omega) x (p.defs f) (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb)
        | callSucc f =>
            simp only [substTerm]
            cases hn with
            | call hv hb =>
                cases hv with
                | succ hv' =>
                    cases hv'
                    have hih := ih _ (by omega) (strSucc (π.transduction s) x) (p.defs f)
                      (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb
                    have hdm := div_mod_succ hm hx
                    have hsv : (strSucc (π.transduction s) x).val =
                        if x.val + 1 < m * s.length then x.val + 1 else x.val := by
                      rw [strSucc_val]; simp only [hlen]
                    split_ifs with hrm
                    · rcases hdm.1 hrm with ⟨hd, hm'⟩
                      have hqeq : (⟨(strSucc (π.transduction s) x).val / m,
                          Nat.div_lt_of_lt_mul (hlen ▸ (strSucc (π.transduction s) x).isLt)⟩ :
                          Fin s.length) = q := by ext; dsimp [q]; rw [hsv]; exact hd
                      have hreq : (⟨(strSucc (π.transduction s) x).val % m,
                          Nat.mod_lt _ hm⟩ : Fin m) = ⟨x.val % m + 1, hrm⟩ := by
                        ext; dsimp; rw [hsv]; exact hm'
                      rw [hqeq, hreq] at hih
                      exact .call (.var q) hih
                    · have hrm_eq : x.val % m + 1 = m := by
                        have := Nat.mod_lt x.val hm; omega
                      by_cases hqm : x.val / m + 1 = s.length
                      · have hmax : strMax s q = true := strMax_eq_true_iff.mpr hqm
                        rcases hdm.2.1 hrm_eq hqm with ⟨hd, hm'⟩
                        have hqeq : (⟨(strSucc (π.transduction s) x).val / m,
                            Nat.div_lt_of_lt_mul (hlen ▸ (strSucc (π.transduction s) x).isLt)⟩ :
                            Fin s.length) = q := by ext; dsimp [q]; rw [hsv]; exact hd
                        have hreq : (⟨(strSucc (π.transduction s) x).val % m,
                            Nat.mod_lt _ hm⟩ : Fin m) = r := by ext; dsimp [r]; rw [hsv]; exact hm'
                        rw [hqeq, hreq] at hih
                        exact .iteTrue (hmax ▸ .isMax (.var q)) (.call (.var q) hih)
                      · have hqlt : x.val / m + 1 < s.length := by omega
                        have hmax : strMax s q = false := strMax_eq_false_iff.mpr hqlt
                        rcases hdm.2.2 hrm_eq hqlt with ⟨hd, hm'⟩
                        have hqeq : (⟨(strSucc (π.transduction s) x).val / m,
                            Nat.div_lt_of_lt_mul (hlen ▸ (strSucc (π.transduction s) x).isLt)⟩ :
                            Fin s.length) = strSucc s q := by
                          ext; dsimp [q]; rw [hsv, hd, strSucc_eq_of_lt hqlt]
                        have hreq : (⟨(strSucc (π.transduction s) x).val % m,
                            Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := by
                          ext; dsimp; rw [hsv]; exact hm'
                        rw [hqeq, hreq] at hih
                        exact .iteFalse (hmax ▸ .isMax (.var q)) (.call (.succ (.var q)) hih)
        | callPred f =>
            simp only [substTerm]
            cases hn with
            | call hv hb =>
                cases hv with
                | pred hv' =>
                    cases hv'
                    have hih := ih _ (by omega) (strPred (π.transduction s) x) (p.defs f)
                      (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb
                    have hdm := div_mod_pred hm hx
                    have hpv : (strPred (π.transduction s) x).val = x.val - 1 := rfl
                    split_ifs with hr0
                    · rcases hdm.1 hr0 with ⟨hd, hm'⟩
                      have hqeq : (⟨(strPred (π.transduction s) x).val / m,
                          Nat.div_lt_of_lt_mul (hlen ▸ (strPred (π.transduction s) x).isLt)⟩ :
                          Fin s.length) = q := by ext; dsimp [q]; rw [hpv]; exact hd
                      have hreq : (⟨(strPred (π.transduction s) x).val % m,
                          Nat.mod_lt _ hm⟩ : Fin m) =
                          ⟨x.val % m - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ := by
                        ext; dsimp; rw [hpv]; exact hm'
                      rw [hqeq, hreq] at hih
                      exact .call (.var q) hih
                    · have hr0_eq : x.val % m = 0 := by omega
                      by_cases hq0 : x.val / m = 0
                      · have hmin : strMin s q = true := strMin_eq_true_iff.mpr hq0
                        rcases hdm.2.1 hr0_eq hq0 with ⟨hd, hm'⟩
                        have hqeq : (⟨(strPred (π.transduction s) x).val / m,
                            Nat.div_lt_of_lt_mul (hlen ▸ (strPred (π.transduction s) x).isLt)⟩ :
                            Fin s.length) = q := by ext; dsimp [q]; rw [hpv]; exact hd
                        have hreq : (⟨(strPred (π.transduction s) x).val % m,
                            Nat.mod_lt _ hm⟩ : Fin m) = r := by ext; dsimp [r]; rw [hpv]; exact hm'
                        rw [hqeq, hreq] at hih
                        exact .iteTrue (hmin ▸ .isMin (.var q)) (.call (.var q) hih)
                      · have hqpos : 0 < x.val / m := Nat.pos_of_ne_zero hq0
                        have hmin : strMin s q = false := strMin_eq_false_iff.mpr hqpos
                        rcases hdm.2.2 hr0_eq hqpos with ⟨hd, hm'⟩
                        have hqeq : (⟨(strPred (π.transduction s) x).val / m,
                            Nat.div_lt_of_lt_mul (hlen ▸ (strPred (π.transduction s) x).isLt)⟩ :
                            Fin s.length) = strPred s q := by
                          ext; dsimp [q]; rw [hpv, hd]; rfl
                        have hreq : (⟨(strPred (π.transduction s) x).val % m,
                            Nat.mod_lt _ hm⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
                          ext; dsimp; rw [hpv]; exact hm'
                        rw [hqeq, hreq] at hih
                        exact .iteFalse (hmin ▸ .isMin (.var q)) (.call (.pred (.var q)) hih)
        | ite hc h₁ h₂ =>
            simp only [substTerm]
            cases hn with
            | iteTrue hc' ht₁ =>
                exact .iteTrue (ih _ (by omega) x _ hc true hc') (ih _ (by omega) x _ h₁ b ht₁)
            | iteFalse hc' ht₂ =>
                exact .iteFalse (ih _ (by omega) x _ hc false hc') (ih _ (by omega) x _ h₂ b ht₂)
    exact hfwd n x t ht b hn
  · intro hev
    obtain ⟨n, hn⟩ := eval_iff_exists_evalN.mp hev
    have hback : ∀ n, ∀ (x : Fin (π.transduction s).length) (t : Term α F₁ .bool)
        (_ : t.IsNormalForm) (b : Bool),
        EvalN (substBMRS p π hm) s n
          ⟨x.val / m, Nat.div_lt_of_lt_mul (hlen ▸ x.isLt)⟩
          (substTerm π hm ⟨x.val % m, Nat.mod_lt _ hm⟩ t) b →
        p.Eval (π.transduction s) x t b := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro x t ht b hn
        have hx : x.val < m * s.length := hlen ▸ x.isLt
        have hqx : x.val / m < s.length := Nat.div_lt_of_lt_mul hx
        let q : Fin s.length := ⟨x.val / m, hqx⟩
        let r : Fin m := ⟨x.val % m, Nat.mod_lt _ hm⟩
        cases ht with
        | tt => simp only [substTerm] at hn; cases hn; exact .tt x
        | ff => simp only [substTerm] at hn; cases hn; exact .ff x
        | char σ =>
            simp only [substTerm] at hn
            have hpi : π.Eval s q (π.head σ r) b :=
              (eval_substBMRS_inr_iff p π hm).mp (eval_iff_exists_evalN.mpr ⟨n, hn⟩)
            cases b with
            | true =>
                exact .charTrue (.var x)
                  ((Interpretation.transduction_getElem_of_strict hπ s x σ).mpr hpi)
            | false =>
                refine .charFalse (.var x) (fun hch ↦ ?_)
                have htr := (Interpretation.transduction_getElem_of_strict hπ s x σ).mp hch
                exact absurd (htr.deterministic hpi) Bool.false_ne_true.symm
        | isMin =>
            simp only [substTerm] at hn
            have hqr : m * (x.val / m) + x.val % m = x.val := Nat.div_add_mod x.val m
            split_ifs at hn with hr0
            · have hb_eq := evalN_isMin_var hn
              have hmin : strMin s q = strMin (π.transduction s) x := by
                apply Bool.eq_iff_iff.mpr
                simp only [strMin_eq_true_iff, q]
                constructor
                · intro hq0; rw [hq0, hr0] at hqr; simpa using hqr.symm
                · intro hx0; rw [hx0]; simp
              rw [← hb_eq, hmin]
              exact .isMin (.var x)
            · cases hn
              have hmin : strMin (π.transduction s) x = false := by
                rw [strMin_eq_false_iff]; omega
              exact hmin ▸ HeadlessBMRS.Eval.isMin (.var x)
        | isMax =>
            simp only [substTerm] at hn
            have hqr : m * (x.val / m) + x.val % m = x.val := Nat.div_add_mod x.val m
            split_ifs at hn with hrm
            · have hb_eq := evalN_isMax_var hn
              have hmax : strMax s q = strMax (π.transduction s) x := by
                apply Bool.eq_iff_iff.mpr
                simp only [strMax_eq_true_iff, hlen, q]
                have hmul : m * (x.val / m + 1) = m * (x.val / m) + m := by ring
                constructor
                · intro hq1; rw [← hq1, hmul]; omega
                · intro hx1
                  have : m * (x.val / m + 1) = m * s.length := by omega
                  exact Nat.eq_of_mul_eq_mul_left hm this
              rw [← hb_eq, hmax]
              exact .isMax (.var x)
            · cases hn
              have hmax : strMax (π.transduction s) x = false := by
                rw [strMax_eq_false_iff]
                have hmn : m * (x.val / m + 1) ≤ m * s.length := Nat.mul_le_mul_left m hqx
                have : m * (x.val / m + 1) = m * (x.val / m) + m := by ring
                have : x.val % m < m := Nat.mod_lt _ hm
                omega
              exact hmax ▸ HeadlessBMRS.Eval.isMax (.var x)
        | callVar f =>
            simp only [substTerm] at hn
            cases hn with
            | call hv hb =>
                cases hv
                exact .call (.var x)
                  (ih _ (by omega) x (p.defs f) (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb)
        | callSucc f =>
            simp only [substTerm] at hn
            have hdm := div_mod_succ hm hx
            have hsv : (strSucc (π.transduction s) x).val =
                if x.val + 1 < m * s.length then x.val + 1 else x.val := by
              rw [strSucc_val]; simp only [hlen]
            split_ifs at hn with hrm
            · rcases hdm.1 hrm with ⟨hd, hm'⟩
              cases hn with
              | call hv hb =>
                  cases hv
                  simp only [substBMRS] at hb
                  have hqeq : (⟨x.val / m, hqx⟩ : Fin s.length) =
                      ⟨(strSucc (π.transduction s) x).val / m,
                        Nat.div_lt_of_lt_mul (hlen ▸ (strSucc (π.transduction s) x).isLt)⟩ := by
                    ext; dsimp; rw [hsv]; exact hd.symm
                  have hreq : (⟨x.val % m + 1, hrm⟩ : Fin m) =
                      ⟨(strSucc (π.transduction s) x).val % m, Nat.mod_lt _ hm⟩ := by
                    ext; dsimp; rw [hsv]; exact hm'.symm
                  rw [hqeq, hreq] at hb
                  exact .call (.succ (.var x))
                    (ih _ (by omega) (strSucc (π.transduction s) x) (p.defs f)
                      (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb)
            · have hrm_eq : x.val % m + 1 = m := by
                have := Nat.mod_lt x.val hm; omega
              cases hn with
              | iteTrue hc hcall =>
                  have hqm : x.val / m + 1 = s.length :=
                    strMax_eq_true_iff.mp (evalN_isMax_var hc)
                  rcases hdm.2.1 hrm_eq hqm with ⟨hd, hm'⟩
                  cases hcall with
                  | call hv' hb =>
                      cases hv'
                      simp only [substBMRS] at hb
                      have hqeq : (⟨x.val / m, hqx⟩ : Fin s.length) =
                          ⟨(strSucc (π.transduction s) x).val / m,
                            Nat.div_lt_of_lt_mul (hlen ▸ (strSucc (π.transduction s) x).isLt)⟩ := by
                        ext; dsimp; rw [hsv]; exact hd.symm
                      have hreq : (⟨x.val % m, Nat.mod_lt _ hm⟩ : Fin m) =
                          ⟨(strSucc (π.transduction s) x).val % m, Nat.mod_lt _ hm⟩ := by
                        ext; dsimp; rw [hsv]; exact hm'.symm
                      rw [hqeq, hreq] at hb
                      exact .call (.succ (.var x))
                        (ih _ (by omega) (strSucc (π.transduction s) x) (p.defs f)
                          (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb)
              | iteFalse hc hcall =>
                  have hqlt : x.val / m + 1 < s.length :=
                    strMax_eq_false_iff.mp (evalN_isMax_var hc)
                  rcases hdm.2.2 hrm_eq hqlt with ⟨hd, hm'⟩
                  cases hcall with
                  | call hsuc hb =>
                      cases hsuc with
                      | succ hv' =>
                          cases hv'
                          simp only [substBMRS] at hb
                          have hqeq : strSucc s ⟨x.val / m, hqx⟩ =
                              ⟨(strSucc (π.transduction s) x).val / m,
                                Nat.div_lt_of_lt_mul
                                  (hlen ▸ (strSucc (π.transduction s) x).isLt)⟩ := by
                            ext; dsimp; rw [hsv, hd, strSucc_eq_of_lt hqlt]
                          have hreq : (⟨0, hm⟩ : Fin m) =
                              ⟨(strSucc (π.transduction s) x).val % m, Nat.mod_lt _ hm⟩ := by
                            ext; dsimp; rw [hsv]; exact hm'.symm
                          rw [hqeq, hreq] at hb
                          exact .call (.succ (.var x))
                            (ih _ (by omega) (strSucc (π.transduction s) x) (p.defs f)
                              (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb)
        | callPred f =>
            simp only [substTerm] at hn
            have hdm := div_mod_pred hm hx
            have hpv : (strPred (π.transduction s) x).val = x.val - 1 := rfl
            split_ifs at hn with hr0
            · rcases hdm.1 hr0 with ⟨hd, hm'⟩
              cases hn with
              | call hv hb =>
                  cases hv
                  simp only [substBMRS] at hb
                  have hqeq : (⟨x.val / m, hqx⟩ : Fin s.length) =
                      ⟨(strPred (π.transduction s) x).val / m,
                        Nat.div_lt_of_lt_mul (hlen ▸ (strPred (π.transduction s) x).isLt)⟩ := by
                    ext; dsimp; rw [hpv]; exact hd.symm
                  have hreq : (⟨x.val % m - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ :
                      Fin m) = ⟨(strPred (π.transduction s) x).val % m, Nat.mod_lt _ hm⟩ := by
                    ext; dsimp; rw [hpv]; exact hm'.symm
                  rw [hqeq, hreq] at hb
                  exact .call (.pred (.var x))
                    (ih _ (by omega) (strPred (π.transduction s) x) (p.defs f)
                      (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb)
            · have hr0_eq : x.val % m = 0 := by omega
              cases hn with
              | iteTrue hc hcall =>
                  have hq0 : x.val / m = 0 := strMin_eq_true_iff.mp (evalN_isMin_var hc)
                  rcases hdm.2.1 hr0_eq hq0 with ⟨hd, hm'⟩
                  cases hcall with
                  | call hv' hb =>
                      cases hv'
                      simp only [substBMRS] at hb
                      have hqeq : (⟨x.val / m, hqx⟩ : Fin s.length) =
                          ⟨(strPred (π.transduction s) x).val / m,
                            Nat.div_lt_of_lt_mul (hlen ▸ (strPred (π.transduction s) x).isLt)⟩ := by
                        ext; dsimp; rw [hpv]; exact hd.symm
                      have hreq : (⟨x.val % m, Nat.mod_lt _ hm⟩ : Fin m) =
                          ⟨(strPred (π.transduction s) x).val % m, Nat.mod_lt _ hm⟩ := by
                        ext; dsimp; rw [hpv]; exact hm'.symm
                      rw [hqeq, hreq] at hb
                      exact .call (.pred (.var x))
                        (ih _ (by omega) (strPred (π.transduction s) x) (p.defs f)
                          (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb)
              | iteFalse hc hcall =>
                  have hqpos : 0 < x.val / m := strMin_eq_false_iff.mp (evalN_isMin_var hc)
                  rcases hdm.2.2 hr0_eq hqpos with ⟨hd, hm'⟩
                  cases hcall with
                  | call hpre hb =>
                      cases hpre with
                      | pred hv' =>
                          cases hv'
                          simp only [substBMRS] at hb
                          have hqeq : strPred s ⟨x.val / m, hqx⟩ =
                              ⟨(strPred (π.transduction s) x).val / m,
                                Nat.div_lt_of_lt_mul
                                  (hlen ▸ (strPred (π.transduction s) x).isLt)⟩ := by
                            ext; dsimp; rw [hpv, hd]; rfl
                          have hreq : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) =
                              ⟨(strPred (π.transduction s) x).val % m, Nat.mod_lt _ hm⟩ := by
                            ext; dsimp; rw [hpv]; exact hm'.symm
                          rw [hqeq, hreq] at hb
                          exact .call (.pred (.var x))
                            (ih _ (by omega) (strPred (π.transduction s) x) (p.defs f)
                              (HeadlessBMRS.isNormalForm_iff.mp hp f) b hb)
        | ite hc h₁ h₂ =>
            simp only [substTerm] at hn
            cases hn with
            | iteTrue hc' ht₁ =>
                exact .iteTrue (ih _ (by omega) x _ hc true hc') (ih _ (by omega) x _ h₁ b ht₁)
            | iteFalse hc' ht₂ =>
                exact .iteFalse (ih _ (by omega) x _ hc false hc') (ih _ (by omega) x _ h₂ b ht₂)
    exact hback n x t ht b hn

/-! ## Section 5.4: Strict composition (`lem:strict comp correctness`) -/

/-- Recursive function-name type for `strictComp ρ π`. -/
abbrev StrictCompFun {α γ F₁ : Type*} {m n : ℕ} [Fintype γ] [Fintype F₁]
    (ρ : Interpretation γ α n F₁) (F₂ : Type*) :=
  (Fin m × NormFun α F₁ (interpChainBound ρ) true true) ⊕ F₂

/-- Strict composition `ρ ⊗ π : γ × (m * n) → β` for strict interpretations
`ρ : γ × n → α` and `π : α × m → β` (Section 5.4, repaired for arbitrary `m, n`). -/
def strictComp {α β γ F₁ F₂ : Type*} {m n : ℕ} [Fintype γ] [Fintype F₁]
    (ρ : Interpretation γ α n F₁) (π : Interpretation α β m F₂) :
    Interpretation γ β (m * n) (StrictCompFun (m := m) ρ F₂) :=
  if h : 0 < m ∧ 0 < n then
    let ρN := normalize ρ
    { toHeadlessBMRS := substBMRS ρN.toHeadlessBMRS π h.1
      head := fun δ i ↦
        let q' : Fin m := ⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ i.isLt)⟩
        let r' : Fin n := ⟨i.val % n, Nat.mod_lt _ h.2⟩
        substTerm π h.1 q' (ρN.head δ r') }
  else
    { defs := fun _ ↦ .ff
      head := fun _ i ↦
        False.elim (by
          have hi := i.isLt
          by_cases hm : m = 0
          · simp [hm] at hi
          · have hn : n = 0 := by omega
            simp [hn] at hi) }

/-- Observation (Section 5.4, line 711): strict composition preserves strictness. -/
theorem strictComp_strict {α β γ F₁ F₂ : Type*} {m n : ℕ} [Fintype γ] [Fintype F₁]
    {ρ : Interpretation γ α n F₁} {π : Interpretation α β m F₂}
    (hρ : ρ.Strict) (hπ : π.Strict) :
    (strictComp ρ π).Strict := by
  unfold strictComp
  split_ifs with h
  · dsimp only
    rw [Interpretation.strict_iff_existsUnique]
    intro s i q
    have hρN_str : (normalize ρ).Strict := (strict_normalize_iff ρ).mpr hρ
    have hρN_nf := Interpretation.isNormalForm_iff.mp (isNormalForm_normalize ρ)
    let q' : Fin m := ⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ i.isLt)⟩
    let r' : Fin n := ⟨i.val % n, Nat.mod_lt _ h.2⟩
    have hlen : (π.transduction s).length = m * s.length :=
      Interpretation.length_transduction_of_strict hπ s
    have hqdag_lt : m * q.val + q'.val < (π.transduction s).length := by
      rw [hlen]
      have h1 : m * (q.val + 1) ≤ m * s.length := Nat.mul_le_mul_left m q.isLt
      have h2 : m * (q.val + 1) = m * q.val + m := by ring
      have h3 := q'.isLt
      omega
    let qdag : Fin (π.transduction s).length := ⟨m * q.val + q'.val, hqdag_lt⟩
    have hdiv : qdag.val / m = q.val := by
      change (m * q.val + q'.val) / m = q.val
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ h.1, Nat.div_eq_of_lt q'.isLt]
      omega
    have hmod : qdag.val % m = q'.val := by
      change (m * q.val + q'.val) % m = q'.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q'.isLt]
    rcases Interpretation.strict_iff_existsUnique.mp hρN_str (π.transduction s) r' qdag with
      ⟨δ, hδ, hne⟩
    refine ⟨δ, ?_, fun τ hτ ↦ ?_⟩
    · have h1 := (eval_substBMRS_iff hρN_nf.1 hπ h.1 (hρN_nf.2 δ r') (x := qdag) (b := true)).mp hδ
      have hqeq : (⟨qdag.val / m,
          Nat.div_lt_of_lt_mul (hlen ▸ qdag.isLt)⟩ : Fin s.length) = q := Fin.ext hdiv
      have hreq : (⟨qdag.val % m, Nat.mod_lt _ h.1⟩ : Fin m) = q' := Fin.ext hmod
      simpa only [hqeq, hreq] using h1
    · have h1 := (eval_substBMRS_iff hρN_nf.1 hπ h.1 (hρN_nf.2 τ r') (x := qdag) (b := false)).mp
        (hne τ hτ)
      have hqeq : (⟨qdag.val / m,
          Nat.div_lt_of_lt_mul (hlen ▸ qdag.isLt)⟩ : Fin s.length) = q := Fin.ext hdiv
      have hreq : (⟨qdag.val % m, Nat.mod_lt _ h.1⟩ : Fin m) = q' := Fin.ext hmod
      simpa only [hqeq, hreq] using h1
  · rw [Interpretation.strict_iff_existsUnique]
    intro s i
    exfalso
    have hi := i.isLt
    by_cases hm : m = 0
    · simp [hm] at hi
    · have hn : n = 0 := by omega
      simp [hn] at hi

/-- Lemma `lem:strict comp correctness`: for any strict interpretations `ρ : γ × n → α` and
`π : α × m → β`, `⟦ρ ⊗ π⟧ = ⟦ρ⟧ ∘ ⟦π⟧`. -/
theorem transduction_strictComp {α β γ F₁ F₂ : Type*} {m n : ℕ} [Fintype γ] [Fintype F₁]
    {ρ : Interpretation γ α n F₁} {π : Interpretation α β m F₂}
    (hρ : ρ.Strict) (hπ : π.Strict) (s : List β) :
    (strictComp ρ π).transduction s = ρ.transduction (π.transduction s) := by
  have hstr := strictComp_strict hρ hπ
  have hlen1 : ((strictComp ρ π).transduction s).length = (m * n) * s.length :=
    Interpretation.length_transduction_of_strict hstr s
  have hlen2 : (ρ.transduction (π.transduction s)).length = (m * n) * s.length := by
    rw [Interpretation.length_transduction_of_strict hρ,
      Interpretation.length_transduction_of_strict hπ]
    ring
  refine List.ext_getElem (by rw [hlen1, hlen2]) ?_
  intro x hx₁ hx₂
  by_cases h : 0 < m ∧ 0 < n
  · have hρN_str : (normalize ρ).Strict := (strict_normalize_iff ρ).mpr hρ
    have hρN_nf := Interpretation.isNormalForm_iff.mp (isNormalForm_normalize ρ)
    have hlen_pi : (π.transduction s).length = m * s.length :=
      Interpretation.length_transduction_of_strict hπ s
    -- Quotient-remainder arithmetic from Section 5.4 proof (line 721)
    let q := x / (m * n)
    let r := x % (m * n)
    let q' := r / n
    let r' := r % n
    let qdag := m * q + q'
    have hmn : 0 < m * n := Nat.mul_pos h.1 h.2
    have hq_lt : q < s.length := Nat.div_lt_of_lt_mul (hlen1 ▸ hx₁)
    have hr_lt : r < m * n := Nat.mod_lt x hmn
    have hq'_lt : q' < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ hr_lt)
    have hr'_lt : r' < n := Nat.mod_lt r h.2
    have hx_eq : x = n * qdag + r' := by
      have h1 : m * n * q + r = x := Nat.div_add_mod x (m * n)
      have h2 : n * q' + r' = r := Nat.div_add_mod r n
      have h3 : n * qdag = m * n * q + n * q' := by dsimp [qdag]; ring
      omega
    have hdiv_n : x / n = qdag := by
      rw [hx_eq, Nat.add_comm, Nat.add_mul_div_left _ _ h.2, Nat.div_eq_of_lt hr'_lt]
      omega
    have hmod_n : x % n = r' := by
      rw [hx_eq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr'_lt]
    have hqdag_lt : qdag < (π.transduction s).length := by
      rw [hlen_pi]
      have h1 : m * (q + 1) ≤ m * s.length := Nat.mul_le_mul_left m hq_lt
      have h2 : m * (q + 1) = m * q + m := by ring
      omega
    have hdiv_m : qdag / m = q := by
      change (m * q + q') / m = q
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ h.1, Nat.div_eq_of_lt hq'_lt]
      omega
    have hmod_m : qdag % m = q' := by
      change (m * q + q') % m = q'
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq'_lt]
    -- Show LHS[x] = RHS[x] via `transduction_getElem_of_strict`
    let δ := (ρ.transduction (π.transduction s))[x]'hx₂
    change ((strictComp ρ π).transduction s)[x]'hx₁ = δ
    refine (Interpretation.transduction_getElem_of_strict hstr s ⟨x, hx₁⟩ δ).mpr ?_
    have hrhs : (normalize ρ).Eval (π.transduction s) ⟨qdag, hqdag_lt⟩
        ((normalize ρ).head δ ⟨r', hr'_lt⟩) true := by
      have h1 : ((normalize ρ).transduction (π.transduction s))[x]'(by
          rw [transduction_normalize]; exact hx₂) = δ := by
        simp [δ, transduction_normalize]
      have h2 := (Interpretation.transduction_getElem_of_strict hρN_str
        (π.transduction s) ⟨x, by rw [transduction_normalize]; exact hx₂⟩ δ).mp h1
      have hqeq : (⟨x / n, Nat.div_lt_of_lt_mul
          (Interpretation.length_transduction_of_strict hρN_str (π.transduction s) ▸
            (by rw [transduction_normalize]; exact hx₂))⟩ : Fin (π.transduction s).length) =
          ⟨qdag, hqdag_lt⟩ := Fin.ext hdiv_n
      have hreq : (⟨x % n, Nat.mod_lt _ h.2⟩ : Fin n) = ⟨r', hr'_lt⟩ := Fin.ext hmod_n
      simpa only [hqeq, hreq] using h2
    have hadj := (eval_substBMRS_iff hρN_nf.1 hπ h.1 (hρN_nf.2 δ ⟨r', hr'_lt⟩)
      (x := ⟨qdag, hqdag_lt⟩) (b := true)).mp hrhs
    have hqeq : (⟨qdag / m,
        Nat.div_lt_of_lt_mul (hlen_pi ▸ hqdag_lt)⟩ : Fin s.length) = ⟨x / (m * n), hq_lt⟩ :=
      Fin.ext hdiv_m
    have hreq : (⟨qdag % m, Nat.mod_lt _ h.1⟩ : Fin m) = ⟨r / n, hq'_lt⟩ := Fin.ext hmod_m
    have hadj' : (substBMRS (normalize ρ).toHeadlessBMRS π h.1).Eval s ⟨x / (m * n), hq_lt⟩
        (substTerm π h.1 ⟨r / n, hq'_lt⟩ ((normalize ρ).head δ ⟨r', hr'_lt⟩)) true := by
      simpa only [hqeq, hreq] using hadj
    have hbody : (strictComp ρ π).toHeadlessBMRS =
        substBMRS (normalize ρ).toHeadlessBMRS π h.1 := by
      simp [strictComp, h]
    have hhead : (strictComp ρ π).head δ ⟨x % (m * n), Nat.mod_lt _ hmn⟩ =
        substTerm π h.1 ⟨r / n, hq'_lt⟩ ((normalize ρ).head δ ⟨r', hr'_lt⟩) := by
      simp [strictComp, h, r, r']
    rw [hhead]
    simpa only [← hbody] using hadj'
  · exfalso
    rw [hlen1] at hx₁
    by_cases hm : m = 0
    · simp [hm] at hx₁
    · have hn : n = 0 := by omega
      simp [hn] at hx₁

end Papers.arxiv_2302_03074

end
