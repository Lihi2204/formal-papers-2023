module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Bidlingmaier, "An Evaluation
   Algorithm for Datalog with Equality", arXiv:2302.05792, https://arxiv.org/abs/2302.05792.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05792.Defs

/-!
# Partial Horn Logic Signatures, Structures, and Functionality/Totality Axioms

Formalizes Section 1 of Martin E. Bidlingmaier, *An Evaluation Algorithm for Datalog with
Equality* (`arXiv:2302.05792`, `main.tex:110-151`): partial functions encoded as graph relations
with functionality and totality RHL axioms, multi-sorted partial Horn logic (PHL) structures,
composite terms, atomic formulas, and sequents.

## Main definitions

* `Papers.arxiv_2302_05792.PHLSignature`, `PHLStructure`, `PHLTerm`, `PHLAtom`, `PHLSequent`:
  multi-sorted partial Horn logic syntax and partial-algebra semantics.
* `Papers.arxiv_2302_05792.functionalitySequent`, `totalitySequent`: graph functionality
  (`eq:functionality`, `main.tex:113-116`) and totality (`eq:totality`, `main.tex:133-136`) RHL
  sequents.

## Main results

* `satisfies_functionalitySequent_iff`: graph functionality characterizes single-valuedness.
* `functionality_totality_isStrong`: the RHL theory of functionality and totality is strong
  (`main.tex:132-137`).
* `toRHLStructure_ofFunctionalRHL`: functional RHL structures correspond bijectively to partial
  structures.
-/

public section

namespace Papers.arxiv_2302_05792

universe u v w

/-- A multi-sorted partial Horn logic (PHL) signature with predicates and partial function
symbols (`main.tex:143-145`). -/
structure PHLSignature where
  /-- Sorts of the signature. -/
  Sorts : Type u
  /-- Predicate symbols. -/
  Preds : Type v
  /-- Partial function symbols. -/
  Funcs : Type v
  /-- Argument sorts of each predicate symbol. -/
  predArity : Preds → List Sorts
  /-- Domain argument sorts of each partial function symbol. -/
  funcDom : Funcs → List Sorts
  /-- Codomain sort of each partial function symbol. -/
  funcCod : Funcs → Sorts

namespace PHLSignature

/-- Lower a PHL signature to an RHL signature by encoding each partial function as its graph
relation (`main.tex:110-112, 144-145`). -/
abbrev toRHLSignature (sig : PHLSignature.{u, v}) : RHLSignature.{u, v} where
  Sorts := sig.Sorts
  Rels := sig.Preds ⊕ sig.Funcs
  arity
    | .inl p => sig.predArity p
    | .inr f => sig.funcDom f ++ [sig.funcCod f]

end PHLSignature

/-- Transport a carrier element along a sort equality, independent of relation interpretations. -/
@[expose]
def castVal {S : Type u} {carrier : S → Type w} {s₁ s₂ : S} (h : s₁ = s₂)
    (x : carrier s₁) : carrier s₂ :=
  h ▸ x

@[simp]
theorem castVal_rfl {S : Type u} {carrier : S → Type w} {s : S} (x : carrier s) :
    castVal (carrier := carrier) rfl x = x := rfl

theorem castVal_trans {S : Type u} {carrier : S → Type w} {s₁ s₂ s₃ : S}
    (h₁ : s₁ = s₂) (h₂ : s₂ = s₃) (x : carrier s₁) :
    castVal h₂ (castVal h₁ x) = castVal (h₁.trans h₂) x := by
  cases h₁; cases h₂; rfl

/-- Domain argument sort lookup for the graph arity of a PHL function symbol. -/
theorem funcArity_getElem_left (sig : PHLSignature.{u, v}) (f : sig.Funcs)
    {i : ℕ} (hi : i < (sig.funcDom f).length) :
    (sig.funcDom f ++ [sig.funcCod f])[i]'(by simp; omega) = (sig.funcDom f)[i] :=
  List.getElem_append_left (bs := [sig.funcCod f]) hi

/-- Codomain (last) sort lookup for the graph arity of a PHL function symbol. -/
theorem funcArity_getElem_last (sig : PHLSignature.{u, v}) (f : sig.Funcs)
    {i : ℕ} (hi : i = (sig.funcDom f).length) :
    (sig.funcDom f ++ [sig.funcCod f])[i]'(by simp [hi]) = sig.funcCod f := by
  subst hi
  change (sig.funcDom f ++ [sig.funcCod f])[(sig.funcDom f).length] = sig.funcCod f
  simp

/-- Helper sort assignment for the `k + 2` premise variables of the functionality axiom for `f`. -/
@[expose]
def funcAxPremSort (sig : PHLSignature.{u, v}) (f : sig.Funcs) :
    Fin ((sig.funcDom f).length + 2) → sig.Sorts := fun i ↦
  if h : i.1 < (sig.funcDom f).length then (sig.funcDom f)[i.1] else sig.funcCod f

/-- For `i < k`, `funcAxPremSort sig f i` is the `i`-th domain sort of `f`. -/
theorem funcAxPremSort_lt (sig : PHLSignature.{u, v}) (f : sig.Funcs)
    {i : Fin ((sig.funcDom f).length + 2)} (h : i.1 < (sig.funcDom f).length) :
    funcAxPremSort sig f i = (sig.funcDom f)[i.1] := by
  change (if _ : i.1 < (sig.funcDom f).length then (sig.funcDom f)[i.1] else sig.funcCod f) = _
  simp only [h, ↓reduceDIte]

/-- For `i ≥ k`, `funcAxPremSort sig f i` is the codomain sort of `f`. -/
theorem funcAxPremSort_ge (sig : PHLSignature.{u, v}) (f : sig.Funcs)
    {i : Fin ((sig.funcDom f).length + 2)} (h : ¬ i.1 < (sig.funcDom f).length) :
    funcAxPremSort sig f i = sig.funcCod f := by
  change (if _ : i.1 < (sig.funcDom f).length then (sig.funcDom f)[i.1] else sig.funcCod f) = _
  simp only [h, ↓reduceDIte]

/-- The functionality RHL sequent for partial function symbol `f`:
`f(v₁, ..., vₙ, u) ∧ f(v₁, ..., vₙ, w) ⟹ u ≡ w` (`eq:functionality`, `main.tex:113-116`). -/
@[expose]
def functionalitySequent (sig : PHLSignature.{u, v}) (f : sig.Funcs) :
    RHLSequent sig.toRHLSignature :=
  let k := (sig.funcDom f).length
  let uVar : Fin (k + 2) := ⟨k, by omega⟩
  let wVar : Fin (k + 2) := ⟨k + 1, by omega⟩
  let mkArgs (outVar : Fin (k + 2)) (hout : funcAxPremSort sig f outVar = sig.funcCod f) :
      RHLAtom sig.toRHLSignature (funcAxPremSort sig f) :=
    .rel (.inr f)
      (fun i ↦ if h : i.1 < k then ⟨i.1, by omega⟩ else outVar)
      (fun i ↦ by
        by_cases h : i.1 < k
        · simp only [h, ↓reduceDIte]
          exact (funcAxPremSort_lt sig f h).trans (funcArity_getElem_left sig f h).symm
        · have hi : i.1 = k := by
            have hlt := i.2
            simp only [List.length_append, List.length_singleton] at hlt
            omega
          simp only [h, ↓reduceDIte, hout]
          exact (funcArity_getElem_last sig f hi).symm)
  { nPrem := k + 2
    nExt := 0
    premSort := funcAxPremSort sig f
    extSort := Fin.elim0
    premise :=
      [ mkArgs uVar (funcAxPremSort_ge sig f (Nat.lt_irrefl _)),
        mkArgs wVar (funcAxPremSort_ge sig f (Nat.not_lt.mpr (Nat.le_succ _))) ]
    conclusion :=
      [ .eq (.inl uVar) (.inl wVar)
          (show Sum.elim (funcAxPremSort sig f) Fin.elim0 (.inl uVar) =
              Sum.elim (funcAxPremSort sig f) Fin.elim0 (.inl wVar) from
            (funcAxPremSort_ge sig f (Nat.lt_irrefl _)).trans
              (funcAxPremSort_ge sig f (Nat.not_lt.mpr (Nat.le_succ _))).symm) ] }

/-- The totality RHL sequent for partial function symbol `f`:
`v₁ : s₁ ∧ ... ∧ vₙ : sₙ ⟹ f(v₁, ..., vₙ, v)` (`eq:totality`, `main.tex:133-136`). -/
@[expose]
def totalitySequent (sig : PHLSignature.{u, v}) (f : sig.Funcs) :
    RHLSequent sig.toRHLSignature :=
  let k := (sig.funcDom f).length
  let premSort : Fin k → sig.Sorts := fun i ↦ (sig.funcDom f)[i]
  let extSort : Fin 1 → sig.Sorts := fun _ ↦ sig.funcCod f
  { nPrem := k
    nExt := 1
    premSort := premSort
    extSort := extSort
    premise := (List.finRange k).map RHLAtom.sort
    conclusion :=
      [ .rel (.inr f)
          (fun i ↦ if h : i.1 < k then .inl ⟨i.1, h⟩ else .inr 0)
          (fun i ↦ by
            by_cases h : i.1 < k
            · simp only [h, ↓reduceDIte, Sum.elim_inl, premSort]
              exact (funcArity_getElem_left sig f h).symm
            · have hi : i.1 = k := by
                have hlt := i.2
                simp only [List.length_append, List.length_singleton] at hlt
                omega
              simp only [h, ↓reduceDIte, Sum.elim_inr, extSort]
              exact (funcArity_getElem_last sig f hi).symm) ] }

/-- A relational structure satisfies `functionalitySequent sig f` if and only if the graph
relation for `f` is single-valued in its last component. -/
theorem satisfies_functionalitySequent_iff {sig : PHLSignature.{u, v}}
    (M : RHLStructure.{u, v, w} sig.toRHLSignature) (f : sig.Funcs) :
    SatisfiesSequent M (functionalitySequent sig f) ↔
      ∀ (t₁ t₂ : Tuple sig.toRHLSignature M.carrier (.inr f)),
        t₁ ∈ M.interp (.inr f) → t₂ ∈ M.interp (.inr f) →
        (∀ (i : Fin (sig.funcDom f).length),
          t₁ ⟨i.1, by simp; omega⟩ = t₂ ⟨i.1, by simp; omega⟩) →
        t₁ ⟨(sig.funcDom f).length, by simp⟩ =
          t₂ ⟨(sig.funcDom f).length, by simp⟩ := by
  set k := (sig.funcDom f).length
  have hcod : (sig.funcDom f ++ [sig.funcCod f])[k]'(by simp [k]) = sig.funcCod f :=
    funcArity_getElem_last sig f rfl
  rw [satisfiesSequent_iff]
  constructor
  · intro h t₁ t₂ ht₁ ht₂ hdom
    let ρ : ∀ v : Fin (k + 2), M.carrier (funcAxPremSort sig f v) := fun v ↦
      if hv : v.1 < k then
        castSort ((funcArity_getElem_left sig f hv).trans (funcAxPremSort_lt sig f hv).symm)
          (t₁ ⟨v.1, by simp [k]; omega⟩)
      else if hv2 : v.1 = k then
        castSort (hcod.trans (funcAxPremSort_ge sig f hv).symm) (t₁ ⟨k, by simp [k]⟩)
      else
        castSort (hcod.trans (funcAxPremSort_ge sig f hv).symm) (t₂ ⟨k, by simp [k]⟩)
    have hρ_lt : ∀ (i : Fin (sig.funcDom f ++ [sig.funcCod f]).length) (hi : i.1 < k)
        (v : Fin (k + 2)) (hv : v = ⟨i.1, by omega⟩)
        (hp : funcAxPremSort sig f v = (sig.funcDom f ++ [sig.funcCod f])[i]),
        castSort (M := M) hp (ρ v) = t₁ i := by
      rintro i hi _ rfl _
      simp only [ρ, hi, ↓reduceDIte, castSort_trans]; rfl
    have hρ_k : ∀ (j : ℕ) (hjlt : j < (sig.funcDom f ++ [sig.funcCod f]).length) (hj : k = j)
        (v : Fin (k + 2)) (hv : v = ⟨k, by omega⟩)
        (hp : funcAxPremSort sig f v = (sig.funcDom f ++ [sig.funcCod f])[j]'hjlt),
        castSort (M := M) hp (ρ v) = t₁ ⟨j, hjlt⟩ := by
      rintro j hjlt rfl _ rfl _
      simp only [ρ, Nat.lt_irrefl, ↓reduceDIte, castSort_trans]; rfl
    have hρ_k1 : ∀ (j : ℕ) (hjlt : j < (sig.funcDom f ++ [sig.funcCod f]).length) (hj : k = j)
        (v : Fin (k + 2)) (hv : v = ⟨k + 1, by omega⟩)
        (hp : funcAxPremSort sig f v = (sig.funcDom f ++ [sig.funcCod f])[j]'hjlt),
        castSort (M := M) hp (ρ v) = t₂ ⟨j, hjlt⟩ := by
      rintro j hjlt rfl _ rfl _
      have hne1 : ¬ k + 1 < k := by omega
      have hne2 : ¬ k + 1 = k := by omega
      simp only [ρ, hne1, hne2, ↓reduceDIte, castSort_trans]; rfl
    have hprem : SatisfiesFormula M ρ (functionalitySequent sig f).premise := by
      dsimp only [functionalitySequent]
      rw [satisfiesFormula_iff]
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [satisfiesAtom_rel]; convert ht₁ using 1; funext i
        by_cases hi : i.1 < k
        · exact hρ_lt i hi _ (by simp [k, hi]) _
        · have hik : k = i.1 := by
            have hlt := i.2; simp only [List.length_append, List.length_singleton] at hlt; omega
          exact hρ_k i.1 i.2 hik _ (by simp [k, hi]) _
      · rw [satisfiesAtom_rel]; convert ht₂ using 1; funext i
        by_cases hi : i.1 < k
        · exact (hρ_lt i hi _ (by simp [k, hi]) _).trans (hdom ⟨i.1, hi⟩)
        · have hik : k = i.1 := by
            have hlt := i.2; simp only [List.length_append, List.length_singleton] at hlt; omega
          exact hρ_k1 i.1 i.2 hik _ (by simp [k, hi]) _
    obtain ⟨w, hτ⟩ := h ρ hprem
    dsimp only [functionalitySequent] at w hτ
    have heq := (satisfiesFormula_iff _ _ _).mp hτ _ List.mem_cons_self
    change SatisfiesAtom M (combineAssign ρ w)
      (RHLAtom.eq (.inl ⟨k, by omega⟩) (.inl ⟨k + 1, by omega⟩) _) at heq
    rw [satisfiesAtom_eq] at heq
    have hne1 : ¬ k + 1 < k := by omega
    have hne2 : ¬ k + 1 = k := by omega
    rw [combineAssign_inl, combineAssign_inl] at heq
    dsimp only [ρ] at heq
    simp only [Nat.lt_irrefl, hne1, hne2, ↓reduceDIte] at heq
    have hc_inj : ∀ {s₁ s₂ s₃ : sig.Sorts} (h1 : s₁ = s₂) (h2 : s₂ = s₃) (h3 : s₁ = s₃)
        (x y : M.carrier s₁),
        castSort (M := M) h2 (castSort (M := M) h1 x) = castSort (M := M) h3 y → x = y := by
      rintro _ _ _ rfl rfl _ _ _ h; exact h
    exact hc_inj _ _ _ _ _ heq
  · intro h ρ hρ
    dsimp only [functionalitySequent] at ρ hρ ⊢
    refine ⟨fun x ↦ Fin.elim0 x, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
    simp only [List.mem_singleton] at ha
    subst ha
    have h1 := (satisfiesFormula_iff _ _ _).mp hρ _ List.mem_cons_self
    have h2 := (satisfiesFormula_iff _ _ _).mp hρ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [satisfiesAtom_rel] at h1 h2
    have hdom_eq : ∀ (i : Fin (sig.funcDom f).length) (v₁ v₂ : Fin (k + 2))
        (hv₁ : v₁ = ⟨i.1, by omega⟩) (hv₂ : v₂ = ⟨i.1, by omega⟩)
        (hp₁ : funcAxPremSort sig f v₁ = (sig.funcDom f ++ [sig.funcCod f])[i.1]'(by simp; omega))
        (hp₂ : funcAxPremSort sig f v₂ = (sig.funcDom f ++ [sig.funcCod f])[i.1]'(by simp; omega)),
        castSort (M := M) hp₁ (ρ v₁) = castSort (M := M) hp₂ (ρ v₂) := by
      rintro _ _ _ rfl rfl _ _; rfl
    have hres := h _ _ h1 h2 (fun i ↦ hdom_eq i _ _ (by simp [i.2]) (by simp [i.2]) _ _)
    rw [satisfiesAtom_eq, combineAssign_inl, combineAssign_inl]
    have hlast_eq : ∀ (v₁ v₂ : Fin (k + 2)) (hv₁ : v₁ = ⟨k, by omega⟩)
        (hv₂ : v₂ = ⟨k + 1, by omega⟩)
        (hp₁ : funcAxPremSort sig f v₁ = (sig.funcDom f ++ [sig.funcCod f])[k]'(by simp [k]))
        (hp₂ : funcAxPremSort sig f v₂ = (sig.funcDom f ++ [sig.funcCod f])[k]'(by simp [k]))
        (h_eq : castSort (M := M) hp₁ (ρ v₁) = castSort (M := M) hp₂ (ρ v₂))
        (h_concl : Sum.elim (funcAxPremSort sig f) Fin.elim0 (.inl ⟨k, by omega⟩) =
          Sum.elim (funcAxPremSort sig f) Fin.elim0 (.inl ⟨k + 1, by omega⟩)),
        castSort (M := M) h_concl (ρ ⟨k, by omega⟩) = ρ ⟨k + 1, by omega⟩ := by
      rintro _ _ rfl rfl hp₁ hp₂ h_eq h_concl
      have hc' := congrArg (castSort (M := M) hp₂.symm) h_eq
      rw [castSort_trans, castSort_trans] at hc'
      exact hc'
    exact hlast_eq _ _ (by simp [k]) (by simp [k]) _ _ hres _

/-- The RHL theory consisting of the functionality (`eq:functionality`) and totality
(`eq:totality`) axioms for a function symbol `f` is strong (`main.tex:132-137`). -/
theorem functionality_totality_isStrong (sig : PHLSignature.{u, v}) (f : sig.Funcs) :
    IsStrongTheory.{u, v, w} [functionalitySequent sig f, totalitySequent sig f] := by
  rw [isStrongTheory_iff]
  intro M hM seq hseq ρ _ τ₁ τ₂ hτ₁ hτ₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hseq
  rcases hseq with rfl | rfl
  · dsimp only [functionalitySequent] at τ₁ τ₂ ⊢; funext x; exact Fin.elim0 x
  · dsimp only [totalitySequent] at ρ τ₁ τ₂ hτ₁ hτ₂ ⊢
    have hfunc :=
      (satisfies_functionalitySequent_iff M f).mp
        ((satisfiesTheory_iff _ _).mp hM _ List.mem_cons_self)
    have h1 := (satisfiesFormula_iff _ _ _).mp hτ₁ _ List.mem_cons_self
    have h2 := (satisfiesFormula_iff _ _ _).mp hτ₂ _ List.mem_cons_self
    rw [satisfiesAtom_rel] at h1 h2
    have hdom_eq : ∀ (i : Fin (sig.funcDom f).length)
        (x : Fin (sig.funcDom f).length ⊕ Fin 1) (hx : x = .inl i)
        (hp : Sum.elim (fun j : Fin (sig.funcDom f).length ↦ (sig.funcDom f)[j])
          (fun _ : Fin 1 ↦ sig.funcCod f) x =
            (sig.funcDom f ++ [sig.funcCod f])[i.1]'(by simp; omega)),
        castSort (M := M) hp (combineAssign ρ τ₁ x) =
          castSort (M := M) hp (combineAssign ρ τ₂ x) := by
      rintro _ _ rfl _; rfl
    have hres := hfunc _ _ h1 h2 (fun i ↦ hdom_eq i _ (by simp [i.2]) _)
    have hcod := funcArity_getElem_last sig f rfl
    have hc := congrArg (castSort (M := M) hcod) hres
    have hout_eq : ∀ (τ : Fin 1 → M.carrier (sig.funcCod f))
        (x : Fin (sig.funcDom f).length ⊕ Fin 1) (hx : x = .inr 0)
        (hp : Sum.elim (fun j : Fin (sig.funcDom f).length ↦ (sig.funcDom f)[j])
          (fun _ : Fin 1 ↦ sig.funcCod f) x =
            (sig.funcDom f ++ [sig.funcCod f])[(sig.funcDom f).length]'(by simp)),
        castSort (M := M) hcod (castSort (M := M) hp (combineAssign ρ τ x)) = τ 0 := by
      rintro τ _ rfl _
      rw [castSort_trans]
      rfl
    have h0 : τ₁ 0 = τ₂ 0 :=
      (hout_eq τ₁ _ (by simp) _).symm.trans (hc.trans (hout_eq τ₂ _ (by simp) _))
    funext x
    rcases x with ⟨k, hk⟩
    match k with
    | 0 => exact h0

/-! ### Partial Horn Logic structures, terms, and formulas (`main.tex:143-151`) -/

/-- A partial structure interpreting a PHL signature: each predicate is a relation and each
function symbol is a genuine partial function returning `Option` (`main.tex:144-145`). -/
structure PHLStructure (sig : PHLSignature.{u, v}) where
  /-- Carrier set for each sort. -/
  carrier : sig.Sorts → Type w
  /-- Interpretation of predicate symbols. -/
  pred : (p : sig.Preds) → Set (Tuple sig.toRHLSignature carrier (.inl p))
  /-- Interpretation of partial function symbols. -/
  func : (f : sig.Funcs) →
    (∀ i : Fin (sig.funcDom f).length, carrier ((sig.funcDom f)[i])) →
      Option (carrier (sig.funcCod f))

namespace PHLStructure

/-- Encode a PHL partial structure as an RHL structure by replacing each partial function with
its graph relation (`main.tex:110-112, 145`). -/
abbrev toRHLStructure {sig : PHLSignature.{u, v}} (P : PHLStructure.{u, v, w} sig) :
    RHLStructure.{u, v, w} sig.toRHLSignature where
  carrier := P.carrier
  interp
    | .inl p => P.pred p
    | .inr f => { t |
        let k := (sig.funcDom f).length
        let args : ∀ i : Fin k, P.carrier ((sig.funcDom f)[i]) := fun i ↦
          castVal (funcArity_getElem_left sig f i.2) (t ⟨i.1, by simp; omega⟩)
        let out : P.carrier (sig.funcCod f) :=
          castVal (funcArity_getElem_last sig f rfl) (t ⟨k, by simp [k]⟩)
        P.func f args = some out }

/-- Predicate relation interpretation in `PHLStructure.toRHLStructure`. -/
theorem toRHLStructure_interp_inl {sig : PHLSignature.{u, v}} (P : PHLStructure.{u, v, w} sig)
    (p : sig.Preds) (t : Tuple sig.toRHLSignature P.carrier (.inl p)) :
    t ∈ P.toRHLStructure.interp (.inl p) ↔ t ∈ P.pred p :=
  by rfl

/-- Function graph relation interpretation in `PHLStructure.toRHLStructure`. -/
theorem toRHLStructure_interp_inr {sig : PHLSignature.{u, v}} (P : PHLStructure.{u, v, w} sig)
    (f : sig.Funcs) (t : Tuple sig.toRHLSignature P.carrier (.inr f)) :
    t ∈ P.toRHLStructure.interp (.inr f) ↔
      P.func f (fun i ↦
        castVal (funcArity_getElem_left sig f i.2) (t ⟨i.1, by simp; omega⟩)) =
      some (castVal (funcArity_getElem_last sig f rfl)
        (t ⟨(sig.funcDom f).length, by simp⟩)) :=
  by rfl

/-- The graph encoding of any `PHLStructure` satisfies every functionality axiom. -/
theorem toRHLStructure_satisfies_functionality {sig : PHLSignature.{u, v}}
    (P : PHLStructure.{u, v, w} sig) (f : sig.Funcs) :
    SatisfiesSequent P.toRHLStructure (functionalitySequent sig f) := by
  rw [satisfies_functionalitySequent_iff]
  intro t₁ t₂ ht₁ ht₂ hdom
  dsimp only [toRHLStructure, Set.mem_ofPred_eq] at ht₁ ht₂
  have hargs : (fun i : Fin (sig.funcDom f).length ↦
      castVal (funcArity_getElem_left sig f i.2) (t₁ ⟨i.1, by simp; omega⟩)) =
      (fun i : Fin (sig.funcDom f).length ↦
      castVal (funcArity_getElem_left sig f i.2) (t₂ ⟨i.1, by simp; omega⟩)) := by
    funext i
    rw [hdom i]
  rw [hargs] at ht₁
  have hout := Option.some.inj (ht₁.symm.trans ht₂)
  have hcod := funcArity_getElem_last sig f rfl
  have hc := congrArg (castVal (carrier := P.carrier) hcod.symm) hout
  simpa [castVal_trans] using hc

/-- Recover a `PHLStructure` from an `RHLStructure` satisfying all functionality axioms. -/
noncomputable def ofFunctionalRHL {sig : PHLSignature.{u, v}}
    (M : RHLStructure.{u, v, w} sig.toRHLSignature) : PHLStructure.{u, v, w} sig where
  carrier := M.carrier
  pred p := M.interp (.inl p)
  func f args := by
    classical
    let P_ex := ∃ y : M.carrier (sig.funcCod f),
      ((fun i ↦
        if h : i.1 < (sig.funcDom f).length then
          castVal (funcArity_getElem_left sig f h).symm (args ⟨i.1, h⟩)
        else
          castVal (funcArity_getElem_last sig f (by
            have hlt := i.2
            simp only [List.length_append, List.length_singleton] at hlt
            omega)).symm y) : Tuple sig.toRHLSignature M.carrier (.inr f)) ∈ M.interp (.inr f)
    exact if h : P_ex then some h.choose else none

end PHLStructure

/-- For an RHL structure satisfying all functionality axioms, converting to `PHLStructure`
and back to `RHLStructure` recovers the exact same structure. -/
theorem toRHLStructure_ofFunctionalRHL {sig : PHLSignature.{u, v}}
    (M : RHLStructure.{u, v, w} sig.toRHLSignature)
    (hfunc : ∀ f : sig.Funcs, SatisfiesSequent M (functionalitySequent sig f)) :
    (PHLStructure.ofFunctionalRHL M).toRHLStructure = M := by
  cases M with
  | mk carrier interp =>
    dsimp only [PHLStructure.toRHLStructure, PHLStructure.ofFunctionalRHL]
    congr 1
    funext r
    ext t
    cases r with
    | inl p => rfl
    | inr f =>
      classical
      set k := (sig.funcDom f).length
      let args : ∀ i : Fin k, carrier ((sig.funcDom f)[i]) := fun i ↦
        castVal (funcArity_getElem_left sig f i.2) (t ⟨i.1, by simp [k]; omega⟩)
      let out : carrier (sig.funcCod f) :=
        castVal (funcArity_getElem_last sig f rfl) (t ⟨k, by simp [k]⟩)
      let mkTup : carrier (sig.funcCod f) → Tuple sig.toRHLSignature carrier (.inr f) :=
        fun y i ↦
          if h : i.1 < k then
            castVal (funcArity_getElem_left sig f h).symm (args ⟨i.1, h⟩)
          else
            castVal (funcArity_getElem_last sig f (by
              have hlt := i.2
              simp only [List.length_append, List.length_singleton] at hlt
              omega)).symm y
      have hmk_out : mkTup out = t := by
        funext i
        by_cases hi : i.1 < k
        · simp only [mkTup, hi, ↓reduceDIte, args]
          rw [castVal_trans (carrier := carrier)]
          rfl
        · have hik : i.1 = k := by
            have hlt := i.2
            simp only [List.length_append, List.length_singleton] at hlt
            omega
          simp only [mkTup, hi, ↓reduceDIte, out]
          rw [castVal_trans (carrier := carrier)]
          have hgen : ∀ (j : Fin (sig.funcDom f ++ [sig.funcCod f]).length) (hj : j.1 = k)
              (hp : (sig.funcDom f ++ [sig.funcCod f])[k]'(by simp [k]) =
                (sig.funcDom f ++ [sig.funcCod f])[j.1]'(j.2)),
              castVal (carrier := carrier) hp (t ⟨k, by simp [k]⟩) = t j := by
            rintro ⟨j, hjlt⟩ rfl _; rfl
          exact hgen i hik _
      constructor
      · intro h
        dsimp only [Set.mem_ofPred_eq] at h
        split_ifs at h with hex
        · have heq := Option.some.inj h
          have hch := hex.choose_spec
          rw [heq] at hch
          change mkTup out ∈ interp (.inr f) at hch
          rwa [hmk_out] at hch
      · intro ht
        have hex : ∃ y, mkTup y ∈ interp (.inr f) := ⟨out, by rwa [hmk_out]⟩
        have hchoose : (if h : ∃ y, mkTup y ∈ interp (.inr f) then some h.choose else none) =
            some hex.choose := by
          simp only [hex, ↓reduceDIte]
        change (if h : ∃ y, mkTup y ∈ interp (.inr f) then some h.choose else none) = some out
        rw [hchoose]
        congr 1
        have hf := (satisfies_functionalitySequent_iff ⟨carrier, interp⟩ f).mp (hfunc f)
        have hres := hf (mkTup hex.choose) (mkTup out) hex.choose_spec
          (by rwa [hmk_out]) (fun i ↦ by
            have hi : i.1 < k := i.2
            simp only [mkTup, hi, ↓reduceDIte])
        have hres' : mkTup hex.choose ⟨k, by simp [k]⟩ = mkTup out ⟨k, by simp [k]⟩ := hres
        simp only [mkTup, Nat.lt_irrefl, ↓reduceDIte] at hres'
        have hcod := funcArity_getElem_last sig f rfl
        have hc := congrArg (castVal (carrier := carrier) hcod) hres'
        rw [castVal_trans (carrier := carrier), castVal_trans (carrier := carrier)] at hc
        exact hc

/-- Well-sorted composite PHL terms built from variables and partial function applications
(`main.tex:147-151`). -/
inductive PHLTerm (sig : PHLSignature.{u, v}) {α : Type*} (varSort : α → sig.Sorts) :
    sig.Sorts → Type max u v _ where
  /-- A typed variable. -/
  | var (v : α) : PHLTerm sig varSort (varSort v)
  /-- Application of a partial function symbol to well-sorted argument terms. -/
  | app (f : sig.Funcs)
      (args : ∀ i : Fin (sig.funcDom f).length, PHLTerm sig varSort ((sig.funcDom f)[i])) :
      PHLTerm sig varSort (sig.funcCod f)

/-- Helper combining evaluated option values into a dependent `Fin k` tuple. -/
def sequenceFinOption {S : Type u} {carrier : S → Type w} (dom : List S)
    (evalAt : ∀ i : Fin dom.length, Option (carrier dom[i])) :
    (k : ℕ) → (hk : k ≤ dom.length) →
      Option (∀ i : Fin k, carrier (dom[i.1]'(by omega)))
  | 0, _ => some (fun i ↦ Fin.elim0 i)
  | k + 1, hk =>
      match sequenceFinOption dom evalAt k (by omega), evalAt ⟨k, hk⟩ with
      | some prev, some cur =>
          some fun i ↦
            if hi : i.1 < k then
              prev ⟨i.1, hi⟩
            else
              castVal (by
                have hik : k = i.1 := Nat.le_antisymm (Nat.not_lt.mp hi) (Nat.lt_succ_iff.mp i.2)
                simp only [Fin.getElem_fin, hik]) cur
      | _, _ => none

private theorem sequenceFinOption_eq_some_iff {S : Type u} {carrier : S → Type w} (dom : List S)
    (evalAt : ∀ i : Fin dom.length, Option (carrier dom[i]))
    (k : ℕ) (hk : k ≤ dom.length)
    (vals : ∀ i : Fin k, carrier (dom[i.1]'(by omega))) :
    sequenceFinOption dom evalAt k hk = some vals ↔
      ∀ i : Fin k, evalAt ⟨i.1, by omega⟩ = some (vals i) := by
  induction k with
  | zero =>
    simp only [sequenceFinOption]
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [sequenceFinOption]
    cases h1 : sequenceFinOption dom evalAt k (by omega) with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      have hprev := (ih (by omega) (fun i ↦ vals ⟨i.1, by omega⟩)).mpr
        (fun i ↦ hall ⟨i.1, by omega⟩)
      rw [h1] at hprev
      cases hprev
    | some prev =>
      have hprev := (ih (by omega) prev).mp h1
      cases h2 : evalAt ⟨k, hk⟩ with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro hall
        have hk' := hall ⟨k, Nat.lt_succ_self k⟩
        rw [h2] at hk'
        cases hk'
      | some cur =>
        simp only [Option.some.injEq]
        constructor
        · intro hfun i
          by_cases hi : i.1 < k
          · have hv := congrFun hfun i
            simp only [hi, ↓reduceDIte] at hv
            rw [← hv]
            exact hprev ⟨i.1, hi⟩
          · have hik : i.1 = k := by omega
            have hv := congrFun hfun i
            simp only [hi, ↓reduceDIte] at hv
            rw [← hv]
            have hgen : ∀ (j : ℕ) (hjlt : j < k + 1) (hj : j = k)
                (hp : dom[k]'(by omega) = dom[j]'(by omega)),
                evalAt ⟨j, by omega⟩ = some (castVal (carrier := carrier) hp cur) := by
              rintro _ _ rfl _; exact h2
            exact hgen i.1 i.2 hik _
        · intro hall
          funext i
          by_cases hi : i.1 < k
          · simp only [hi, ↓reduceDIte]
            exact Option.some.inj ((hprev ⟨i.1, hi⟩).symm.trans (hall ⟨i.1, by omega⟩))
          · have hik : i.1 = k := by omega
            simp only [hi, ↓reduceDIte]
            have hcur : cur = vals ⟨k, Nat.lt_succ_self k⟩ :=
              Option.some.inj (h2.symm.trans (hall ⟨k, Nat.lt_succ_self k⟩))
            rw [hcur]
            have hgen : ∀ (j : ℕ) (hjlt : j < k + 1) (hj : j = k)
                (hp : dom[k]'(by omega) = dom[j]'(by omega)),
                castVal (carrier := carrier) hp (vals ⟨k, Nat.lt_succ_self k⟩) =
                  vals ⟨j, hjlt⟩ := by
              rintro _ _ rfl _; rfl
            exact hgen i.1 i.2 hik _

/-- Strict evaluation of a composite PHL term in a partial structure `P`. -/
def PHLTerm.eval {sig : PHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (P : PHLStructure.{u, v, w} sig) (ρ : ∀ v : α, P.carrier (varSort v)) :
    {s : sig.Sorts} → PHLTerm sig varSort s → Option (P.carrier s)
  | _, .var v => some (ρ v)
  | _, .app f args =>
      match sequenceFinOption (sig.funcDom f)
        (fun i ↦ PHLTerm.eval P ρ (args i)) (sig.funcDom f).length (Nat.le_refl _) with
      | none => none
      | some vals => P.func f vals

/-- Characterization of `PHLTerm.eval` on a function application `f(t₁, ..., tₙ)`. -/
theorem PHLTerm.eval_app_eq_some_iff {sig : PHLSignature.{u, v}} {α : Type*}
    {varSort : α → sig.Sorts} (P : PHLStructure.{u, v, w} sig)
    (ρ : ∀ v : α, P.carrier (varSort v)) (f : sig.Funcs)
    (args : ∀ i : Fin (sig.funcDom f).length, PHLTerm sig varSort ((sig.funcDom f)[i]))
    (y : P.carrier (sig.funcCod f)) :
    PHLTerm.eval P ρ (.app f args) = some y ↔
      ∃ (vals : ∀ i : Fin (sig.funcDom f).length, P.carrier ((sig.funcDom f)[i])),
        (∀ i, PHLTerm.eval P ρ (args i) = some (vals i)) ∧ P.func f vals = some y := by
  simp only [PHLTerm.eval]
  cases h : sequenceFinOption (sig.funcDom f)
      (fun i ↦ PHLTerm.eval P ρ (args i)) (sig.funcDom f).length (Nat.le_refl _) with
  | none =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro vals hvals _
    have hs := (sequenceFinOption_eq_some_iff (sig.funcDom f)
      (fun i ↦ PHLTerm.eval P ρ (args i)) (sig.funcDom f).length (Nat.le_refl _) vals).mpr
      (fun i ↦ hvals i)
    rw [h] at hs
    cases hs
  | some vals =>
    have hvals := (sequenceFinOption_eq_some_iff (sig.funcDom f)
      (fun i ↦ PHLTerm.eval P ρ (args i)) (sig.funcDom f).length (Nat.le_refl _) vals).mp h
    constructor
    · intro hfy; exact ⟨vals, fun i ↦ hvals i, hfy⟩
    · rintro ⟨vals', hvals', hfy⟩
      have heq : vals' = vals := by
        funext i
        exact Option.some.inj ((hvals' i).symm.trans (hvals i))
      rwa [← heq]

/-- Atomic formulas of partial Horn logic (`main.tex:144-151`). -/
inductive PHLAtom (sig : PHLSignature.{u, v}) {α : Type*} (varSort : α → sig.Sorts) where
  /-- Predicate application `p(t₁, ..., tₙ)`. -/
  | pred (p : sig.Preds)
      (args : ∀ i : Fin (sig.predArity p).length, PHLTerm sig varSort ((sig.predArity p)[i]))
  /-- Strict partial equality `t₁ ≡ t₂` (both terms defined and equal). -/
  | eq (s : sig.Sorts) (t₁ t₂ : PHLTerm sig varSort s)
  /-- Definedness assertion `t ↓`. -/
  | defined (s : sig.Sorts) (t : PHLTerm sig varSort s)

/-- Satisfaction of a PHL atom in a partial structure `P`. -/
def SatisfiesPHLAtom {sig : PHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (P : PHLStructure.{u, v, w} sig) (ρ : ∀ v : α, P.carrier (varSort v)) :
    PHLAtom sig varSort → Prop
  | .pred p args =>
      ∃ (vals : Tuple sig.toRHLSignature P.carrier (.inl p)),
        (∀ i, PHLTerm.eval P ρ (args i) = some (vals i)) ∧ vals ∈ P.pred p
  | .eq _ t₁ t₂ =>
      ∃ val, PHLTerm.eval P ρ t₁ = some val ∧ PHLTerm.eval P ρ t₂ = some val
  | .defined _ t =>
      ∃ val, PHLTerm.eval P ρ t = some val

/-- Satisfaction of a finite conjunction of PHL atoms. -/
def SatisfiesPHLFormula {sig : PHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (P : PHLStructure.{u, v, w} sig) (ρ : ∀ v : α, P.carrier (varSort v))
    (φ : List (PHLAtom sig varSort)) : Prop :=
  ∀ a ∈ φ, SatisfiesPHLAtom P ρ a

/-- A partial Horn logic sequent (`main.tex:158`). -/
structure PHLSequent (sig : PHLSignature.{u, v}) where
  /-- Number of premise variables. -/
  nPrem : ℕ
  /-- Number of conclusion-only variables. -/
  nExt : ℕ
  /-- Sorts of premise variables. -/
  premSort : Fin nPrem → sig.Sorts
  /-- Sorts of conclusion-only variables. -/
  extSort : Fin nExt → sig.Sorts
  /-- Premise atoms. -/
  premise : List (PHLAtom sig premSort)
  /-- Conclusion atoms. -/
  conclusion : List (PHLAtom sig (Sum.elim premSort extSort))

/-- A PHL sequent is *epic* if every conclusion variable already occurs in the premise
(`main.tex:158`). -/
def PHLSequent.IsEpic {sig : PHLSignature.{u, v}} (seq : PHLSequent sig) : Prop :=
  seq.nExt = 0

/-- Combine assignments for a PHL structure. -/
@[expose]
def combinePHLAssign {sig : PHLSignature.{u, v}} {P : PHLStructure.{u, v, w} sig}
    {nPrem nExt : ℕ} {premSort : Fin nPrem → sig.Sorts} {extSort : Fin nExt → sig.Sorts}
    (ρ : ∀ v : Fin nPrem, P.carrier (premSort v))
    (τ : ∀ x : Fin nExt, P.carrier (extSort x)) :
    ∀ x : Fin nPrem ⊕ Fin nExt, P.carrier (Sum.elim premSort extSort x)
  | .inl v => ρ v
  | .inr x => τ x

/-- Satisfaction of a PHL sequent in a partial structure `P`. -/
def SatisfiesPHLSequent {sig : PHLSignature.{u, v}} (P : PHLStructure.{u, v, w} sig)
    (seq : PHLSequent sig) : Prop :=
  ∀ (ρ : ∀ v : Fin seq.nPrem, P.carrier (seq.premSort v)),
    SatisfiesPHLFormula P ρ seq.premise →
    ∃ (τ : ∀ x : Fin seq.nExt, P.carrier (seq.extSort x)),
      SatisfiesPHLFormula P (combinePHLAssign ρ τ) seq.conclusion

/-- Satisfaction of a PHL theory in a partial structure `P`. -/
def SatisfiesPHLTheory {sig : PHLSignature.{u, v}} (P : PHLStructure.{u, v, w} sig)
    (T : List (PHLSequent sig)) : Prop :=
  ∀ seq ∈ T, SatisfiesPHLSequent P seq


/-- Characterization of `PHLTerm.eval` on a variable. -/
@[simp]
theorem PHLTerm.eval_var {sig : PHLSignature.{u, v}} {α : Type*} {varSort : α → sig.Sorts}
    (P : PHLStructure.{u, v, w} sig) (ρ : ∀ v : α, P.carrier (varSort v)) (v : α) :
    PHLTerm.eval P ρ (.var v) = some (ρ v) := by rfl

/-- Characterization of `SatisfiesPHLAtom` on a predicate application. -/
theorem satisfiesPHLAtom_pred_iff {sig : PHLSignature.{u, v}} {α : Type*}
    {varSort : α → sig.Sorts} (P : PHLStructure.{u, v, w} sig)
    (ρ : ∀ v : α, P.carrier (varSort v)) (p : sig.Preds)
    (args : ∀ i : Fin (sig.predArity p).length, PHLTerm sig varSort ((sig.predArity p)[i])) :
    SatisfiesPHLAtom P ρ (.pred p args) ↔
      ∃ (vals : Tuple sig.toRHLSignature P.carrier (.inl p)),
        (∀ i, PHLTerm.eval P ρ (args i) = some (vals i)) ∧ vals ∈ P.pred p := by rfl

/-- Characterization of `SatisfiesPHLAtom` on a strict partial equality. -/
theorem satisfiesPHLAtom_eq_iff {sig : PHLSignature.{u, v}} {α : Type*}
    {varSort : α → sig.Sorts} (P : PHLStructure.{u, v, w} sig)
    (ρ : ∀ v : α, P.carrier (varSort v)) (s : sig.Sorts)
    (t₁ t₂ : PHLTerm sig varSort s) :
    SatisfiesPHLAtom P ρ (.eq s t₁ t₂) ↔
      ∃ val, PHLTerm.eval P ρ t₁ = some val ∧ PHLTerm.eval P ρ t₂ = some val := by rfl

/-- Characterization of `SatisfiesPHLAtom` on a definedness assertion. -/
theorem satisfiesPHLAtom_defined_iff {sig : PHLSignature.{u, v}} {α : Type*}
    {varSort : α → sig.Sorts} (P : PHLStructure.{u, v, w} sig)
    (ρ : ∀ v : α, P.carrier (varSort v)) (s : sig.Sorts) (t : PHLTerm sig varSort s) :
    SatisfiesPHLAtom P ρ (.defined s t) ↔ ∃ val, PHLTerm.eval P ρ t = some val := by rfl

/-- Characterization of `SatisfiesPHLFormula`. -/
theorem satisfiesPHLFormula_iff {sig : PHLSignature.{u, v}} {α : Type*}
    {varSort : α → sig.Sorts} (P : PHLStructure.{u, v, w} sig)
    (ρ : ∀ v : α, P.carrier (varSort v)) (φ : List (PHLAtom sig varSort)) :
    SatisfiesPHLFormula P ρ φ ↔ ∀ a ∈ φ, SatisfiesPHLAtom P ρ a := by rfl

/-- Characterization of `PHLSequent.IsEpic`. -/
theorem PHLSequent.isEpic_iff {sig : PHLSignature.{u, v}} (seq : PHLSequent sig) :
    seq.IsEpic ↔ seq.nExt = 0 := by rfl

/-- Characterization of `SatisfiesPHLSequent`. -/
theorem satisfiesPHLSequent_iff {sig : PHLSignature.{u, v}} (P : PHLStructure.{u, v, w} sig)
    (seq : PHLSequent sig) :
    SatisfiesPHLSequent P seq ↔
      ∀ (ρ : ∀ v : Fin seq.nPrem, P.carrier (seq.premSort v)),
        SatisfiesPHLFormula P ρ seq.premise →
        ∃ (τ : ∀ x : Fin seq.nExt, P.carrier (seq.extSort x)),
          SatisfiesPHLFormula P (combinePHLAssign ρ τ) seq.conclusion := by rfl

/-- Characterization of `SatisfiesPHLTheory`. -/
theorem satisfiesPHLTheory_iff {sig : PHLSignature.{u, v}} (P : PHLStructure.{u, v, w} sig)
    (T : List (PHLSequent sig)) :
    SatisfiesPHLTheory P T ↔ ∀ seq ∈ T, SatisfiesPHLSequent P seq := by rfl

end Papers.arxiv_2302_05792
