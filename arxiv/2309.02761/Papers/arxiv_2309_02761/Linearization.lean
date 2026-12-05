module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea-Teodora Nász, "Solving the Weighted
   HOM-Problem With the Help of Unambiguity", arXiv:2309.02761,
   https://arxiv.org/abs/2309.02761, DOI: https://doi.org/10.4204/EPTCS.386.16. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02761.Booleanization
import Papers.arxiv_2309_02761.WTGToWTA

/-!
# Linearization of Eq-Restricted `WTAh` and `TAHom`

This file formalizes the linearization construction and its fundamental lemmas from Section 3 of
Andreea-Teodora Nász, *Solving the Weighted HOM-Problem With the Help of Unambiguity*
(`arXiv:2309.02761`):

* Unweighted linearization `TAHom.linearize` (`linearize(U, h)`, Godoy et al. 2013, Def. 7.1) and
  weighted linearization `WTAh.linearize` (`lin(A, h)`, `main.tex:691-713`).
* Regularity of linearizations via `WTGToWTA` (`WTAh.isRegularSeries_linearize`,
  `TAHom.isRegular_linearize`).
* Lemma `lm:lin is unambiguous` (`main.tex:739-759`): for every ground tree `t`,
  `((A.linearize bot hEqR h).acceptingRuns t).card ≤ (A.acceptingRuns t).card`; in particular,
  unambiguity is preserved and every `t` either has `(A.linearize bot hEqR h).series t = A.series t`
  or admits no accepting runs in `lin(A, h)`.
* Lemma `lm:linB-Blin` (`main.tex:766-772`):
  - Exact automaton equality
    `((A.linearize bot hEqR h).toTAHom _) = (A.booleanize bot hEqR).linearize h`
    under `[Subsingleton (AddUnits S)]` (zero-sum free) or under co-accessibility of all
    non-sink states over any commutative semiring `S`.
  - Unconditional language equality
    `((A.linearize bot hEqR h).toTAHom _).language = ((A.booleanize bot hEqR).linearize h).language`
    and `Function.support (A.linearize bot hEqR h).series =`
    `((A.booleanize bot hEqR).linearize h).language`
    for every unambiguous, eq-restricted, zero-divisor-free `WTAh` over any commutative semiring
    `S` (see `Examples.lean` for a counterexample over `ℤ` showing literal rule equality can fail
    at non-co-accessible cancelling states).

## Main definitions

* `Papers.arxiv_2309_02761.TAHom.linRule`
* `Papers.arxiv_2309_02761.TAHom.linearize`
* `Papers.arxiv_2309_02761.WTAh.linRule`
* `Papers.arxiv_2309_02761.WTAh.linearize`

## Main results

* `Papers.arxiv_2309_02761.WTAh.card_acceptingRuns_linearize_le`
* `Papers.arxiv_2309_02761.WTAh.isUnambiguous_linearize`
* `Papers.arxiv_2309_02761.WTAh.series_linearize_eq_or_empty`
* `Papers.arxiv_2309_02761.WTAh.toTAHom_linearize_eq_linearize_booleanize_of_zeroSumFree`
* `Papers.arxiv_2309_02761.WTAh.toTAHom_linearize_eq_linearize_booleanize_of_coAccessible`
* `Papers.arxiv_2309_02761.WTAh.language_toTAHom_linearize_eq_language_linearize_booleanize`
* `Papers.arxiv_2309_02761.WTAh.support_series_linearize_eq_language_linearize_booleanize`

## References

* Andreea-Teodora Nász, *Solving the Weighted HOM-Problem With the Help of Unambiguity*,
  EPTCS 386 (AFL 2023), `arXiv:2309.02761`, Section 3.
-/

namespace Papers.arxiv_2309_02761

public section

universe u v w

/-! ### Dependent `substAtVars` helpers for mixed ground/variable instantiation -/

private theorem substAtVarsDep_ofGround {Γ : Type u} {rk : Γ → ℕ} {Z : Type*} :
    ∀ (t : GroundTree rk)
      (f : (p : Pos) → p ∈ (RankedTree.ofGround (Z := Z) t).posVar → GroundTree rk),
      (RankedTree.ofGround (Z := Z) t).substAtVarsDep f = t
  | .var e, _ => Empty.elim e
  | .node σ ch, f => by
    have heq : (RankedTree.node σ ch).ofGround (Z := Z) =
        .node σ fun i ↦ (ch i).ofGround := RankedTree.ofGround_node σ ch
    revert f
    rw [heq]
    intro f
    rw [RankedTree.substAtVarsDep_node]
    exact congrArg (RankedTree.node σ) (funext fun i ↦ substAtVarsDep_ofGround (ch i) _)

private theorem substAtVars_not_var {Γ : Type u} {rk : Γ → ℕ} {Z Z' : Type*}
    (t : RankedTree rk Z) (f : Pos → RankedTree rk Z') (h : t.isVar = false) :
    (t.substAtVars f).isVar = false := by
  cases t with
  | var _ => simp [RankedTree.isVar_var] at h
  | node σ ch => simp [RankedTree.substAtVars_node, RankedTree.isVar_node]

private theorem posVar_substAtVars_dite {Γ : Type u} {rk : Γ → ℕ} {Z Z' : Type*}
    (t : RankedTree rk Z) (P : Pos → Prop) [DecidablePred P]
    (g : (p : Pos) → P p → GroundTree rk) (v : Pos → Z') :
    (t.substAtVars fun p ↦
        if hp : P p then RankedTree.ofGround (g p hp) else RankedTree.var (v p)).posVar =
      t.posVar.filter (fun p ↦ ¬ P p) := by
  induction t generalizing P g v with
  | var z =>
    simp only [RankedTree.substAtVars_var, RankedTree.posVar_var]
    by_cases hP : P []
    · simp only [hP, ↓reduceDIte, RankedTree.posVar_ofGround]
      ext q; simp only [Finset.notMem_empty, Finset.mem_filter, Finset.mem_singleton, false_iff,
        not_and, not_not]
      rintro rfl; exact hP
    · simp only [hP, ↓reduceDIte, RankedTree.posVar_var]
      ext q; simp only [Finset.mem_singleton, Finset.mem_filter, iff_self_and]
      rintro rfl; exact hP
  | node σ ch ih =>
    simp only [RankedTree.substAtVars_node, RankedTree.posVar_node]
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨i, q, hq, rfl⟩
      rw [ih i (fun r ↦ P (i.val :: r)) (fun r hr ↦ g (i.val :: r) hr) (fun r ↦ v (i.val :: r)),
        Finset.mem_filter] at hq
      exact ⟨⟨i, q, hq.1, rfl⟩, hq.2⟩
    · rintro ⟨⟨i, q, hq, rfl⟩, hnot⟩
      refine ⟨i, q, ?_, rfl⟩
      rw [ih i (fun r ↦ P (i.val :: r)) (fun r hr ↦ g (i.val :: r) hr) (fun r ↦ v (i.val :: r)),
        Finset.mem_filter]
      exact ⟨hq, hnot⟩

private theorem varAt_substAtVars_dite {Γ : Type u} {rk : Γ → ℕ} {Z Z' : Type*}
    (t : RankedTree rk Z) (P : Pos → Prop) [DecidablePred P]
    (g : (p : Pos) → P p → GroundTree rk) (v : Pos → Z') (p : Pos) :
    (t.substAtVars fun q ↦
        if hq : P q then RankedTree.ofGround (g q hq) else RankedTree.var (v q)).varAt p =
      if p ∈ t.posVar ∧ ¬ P p then some (v p) else none := by
  induction t generalizing P g v p with
  | var z =>
    simp only [RankedTree.substAtVars_var, RankedTree.posVar_var, Finset.mem_singleton]
    cases p with
    | nil =>
      by_cases hP : P []
      · simp only [hP, ↓reduceDIte, not_true_eq_false, and_false, ↓reduceIte]
        have hnot : [] ∉ (RankedTree.ofGround (Z := Z') (g [] hP)).posVar := by
          rw [RankedTree.posVar_ofGround]; exact Finset.notMem_empty _
        have hnone := (RankedTree.mem_posVar_iff_isSome_varAt _ []).not.mp hnot
        cases hv : (RankedTree.ofGround (Z := Z') (g [] hP)).varAt [] with
        | none => rfl
        | some _ => rw [hv] at hnone; simp at hnone
      · simp only [hP, ↓reduceDIte, not_false_eq_true, and_self, ↓reduceIte]; rfl
    | cons a rest =>
      simp only [List.cons_ne_nil, false_and, ↓reduceIte]
      by_cases hP : P []
      · simp only [hP, ↓reduceDIte]
        have hnot : a :: rest ∉ (RankedTree.ofGround (Z := Z') (g [] hP)).posVar := by
          rw [RankedTree.posVar_ofGround]; exact Finset.notMem_empty _
        have hnone := (RankedTree.mem_posVar_iff_isSome_varAt _ _).not.mp hnot
        cases hv : (RankedTree.ofGround (Z := Z') (g [] hP)).varAt (a :: rest) with
        | none => rfl
        | some _ => rw [hv] at hnone; simp at hnone
      · simp only [hP, ↓reduceDIte]; rfl
  | node σ ch ih =>
    cases p with
    | nil => simp [RankedTree.substAtVars_node, RankedTree.posVar_node]
    | cons a rest =>
      simp only [RankedTree.substAtVars_node, RankedTree.varAt_node_cons]
      by_cases ha : a < rk σ
      · simp only [ha, ↓reduceDIte,
          ih ⟨a, ha⟩ (fun q ↦ P (a :: q)) (fun q hq ↦ g (a :: q) hq) (fun q ↦ v (a :: q)) rest]
        have hmem : a :: rest ∈ (RankedTree.node σ ch).posVar ↔ rest ∈ (ch ⟨a, ha⟩).posVar := by
          simp only [RankedTree.posVar_node, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image]
          constructor
          · rintro ⟨i, q, hq, heq⟩
            have hi : i = ⟨a, ha⟩ := Fin.ext (List.cons.inj heq).1
            subst hi; rwa [← (List.cons.inj heq).2]
          · intro hq; exact ⟨⟨a, ha⟩, rest, hq, rfl⟩
        simp only [hmem]
      · simp only [ha, ↓reduceDIte]
        have hnot : a :: rest ∉ (RankedTree.node σ ch).posVar := by
          simp only [RankedTree.posVar_node, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, not_exists, not_and]
          intro i q _ heq; exact ha ((List.cons.inj heq).1 ▸ i.isLt)
        simp only [hnot, false_and, ↓reduceIte]

private theorem substAtVarsDep_substAtVars_dite {Γ : Type u} {rk : Γ → ℕ} {Z Z' : Type*}
    (t : RankedTree rk Z) (P : Pos → Prop) [DecidablePred P]
    (g : (p : Pos) → P p → GroundTree rk) (v : Pos → Z')
    (f_u : (p : Pos) →
      p ∈ (t.substAtVars fun q ↦
        if hq : P q then RankedTree.ofGround (g q hq) else RankedTree.var (v q)).posVar →
      GroundTree rk)
    (f_all : (p : Pos) → p ∈ t.posVar → GroundTree rk)
    (h_P : ∀ p (hp : p ∈ t.posVar) (hPp : P p), f_all p hp = g p hPp)
    (h_nP : ∀ p (hp : p ∈ t.posVar)
      (hp' : p ∈ (t.substAtVars fun q ↦
        if hq : P q then RankedTree.ofGround (g q hq) else RankedTree.var (v q)).posVar),
      ¬ P p → f_u p hp' = f_all p hp) :
    (t.substAtVars fun q ↦
        if hq : P q then RankedTree.ofGround (g q hq) else RankedTree.var (v q)).substAtVarsDep
      f_u = t.substAtVarsDep f_all := by
  induction t generalizing P g v with
  | var z =>
    simp only [RankedTree.substAtVarsDep_var]
    by_cases hP : P []
    · have heq : ((RankedTree.var (rk := rk) z).substAtVars fun q ↦
          if hq : P q then RankedTree.ofGround (g q hq) else RankedTree.var (v q)) =
          RankedTree.ofGround (g [] hP) := by
        simp [RankedTree.substAtVars_var, hP]
      revert f_u h_nP
      rw [heq]
      intro f_u _
      exact (substAtVarsDep_ofGround (g [] hP) f_u).trans
        (h_P [] (Finset.mem_singleton_self []) hP).symm
    · have heq : ((RankedTree.var (rk := rk) z).substAtVars fun q ↦
          if hq : P q then RankedTree.ofGround (g q hq) else RankedTree.var (v q)) =
          RankedTree.var (v []) := by
        simp [RankedTree.substAtVars_var, hP]
      revert f_u h_nP
      rw [heq]
      intro f_u h_nP
      rw [RankedTree.substAtVarsDep_var]
      exact h_nP [] (Finset.mem_singleton_self []) (Finset.mem_singleton_self []) hP
  | node σ ch ih =>
    simp only [RankedTree.substAtVars_node, RankedTree.substAtVarsDep_node]
    refine congrArg (RankedTree.node σ) (funext fun i ↦ ?_)
    exact ih i (fun q ↦ P (i.val :: q)) (fun q hq ↦ g (i.val :: q) hq) (fun q ↦ v (i.val :: q))
      _ _ (fun p hp hPp ↦ h_P (i.val :: p) _ hPp) (fun p hp hp' hnP ↦ h_nP (i.val :: p) _ _ hnP)

private theorem substAtVarsDep_eq_of_eq {Γ : Type u} {rk : Γ → ℕ} {Z : Type*}
    {t₁ t₂ : RankedTree rk Z} (heq : t₁ = t₂)
    (f₁ : (p : Pos) → p ∈ t₁.posVar → GroundTree rk)
    (f₂ : (p : Pos) → p ∈ t₂.posVar → GroundTree rk)
    (h : ∀ p h₁ h₂, f₁ p h₁ = f₂ p h₂) :
    t₁.substAtVarsDep f₁ = t₂.substAtVarsDep f₂ := by
  subst heq
  exact RankedTree.substAtVarsDep_congr fun p hp ↦ h p hp hp

private theorem isValidRun_mono {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}
    {R₁ R₂ : Finset (Rule rk Q)} (hsub : R₁ ⊆ R₂) :
    ∀ {ρ : PreRun rk Q}, PreRun.IsValidRun R₁ ρ → PreRun.IsValidRun R₂ ρ
  | .mk r sub, hval => by
    have hmk := (PreRun.isValidRun_mk R₁ r sub).mp hval
    exact (PreRun.isValidRun_mk R₂ r sub).mpr
      ⟨hsub hmk.1, hmk.2.1, hmk.2.2.1, fun p hp ↦ isValidRun_mono hsub (hmk.2.2.2 p hp)⟩

private theorem eq_yield_of_constrained {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}
    (r : Rule rk Q)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk)
    (hf_eq : ∀ p₁ (h₁ : p₁ ∈ r.constrainedPos) p₂ (h₂ : p₂ ∈ r.constrainedPos),
      (p₁, p₂) ∈ r.equiv → f p₁ h₁ = f p₂ h₂)
    (g : (p : Pos) → p ∈ r.lhs.posVar → GroundTree rk)
    (hg : ∀ p (hp : p ∈ r.lhs.posVar) (hc : p ∈ r.constrainedPos), g p hp = f p hc)
    {p₁ p₂ : Pos} (hp₁ : p₁ ∈ r.lhs.posVar) (hp₂ : p₂ ∈ r.lhs.posVar)
    (hrel : (p₁, p₂) ∈ r.equiv) :
    g p₁ hp₁ = g p₂ hp₂ := by
  by_cases h12 : p₁ = p₂
  · subst h12; rfl
  · have hc₁ : p₁ ∈ r.constrainedPos :=
      (Rule.mem_constrainedPos_iff r p₁).mpr ⟨hp₁, p₂, hp₂, Ne.symm h12, hrel⟩
    have hc₂ : p₂ ∈ r.constrainedPos :=
      (Rule.mem_constrainedPos_iff r p₂).mpr ⟨hp₂, p₁, hp₁, h12, r.equiv_symm p₁ p₂ hrel⟩
    rw [hg p₁ hp₁ hc₁, hg p₂ hp₂ hc₂]
    exact hf_eq p₁ hc₁ p₂ hc₂ hrel

/-! ### Unweighted linearization `TAHom.linearize` (Godoy et al. 2013, Definition 7.1) -/

namespace TAHom

variable {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

/-- Linear rule obtained from `r : Rule rk Q` by instantiating every constrained position
`p ∈ r.constrainedPos` with a ground tree `f p`. -/
def linRule (r : Rule rk Q)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) : Rule rk Q :=
  Rule.mkLinear
    (r.lhs.substAtVars fun p ↦
      if hp : p ∈ r.constrainedPos then
        RankedTree.ofGround (f p hp)
      else
        RankedTree.var ((r.lhs.varAt p).getD r.target))
    (substAtVars_not_var r.lhs _ r.lhs_not_var)
    r.target

theorem linRule_isLinear (r : Rule rk Q)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :
    (linRule r f).IsLinear :=
  Rule.isLinear_mkLinear _ _ _

theorem linRule_target (r : Rule rk Q)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :
    (linRule r f).target = r.target := by
  unfold linRule; rfl

theorem linRule_lhs_posVar (r : Rule rk Q)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :
    (linRule r f).lhs.posVar = r.lhs.posVar.filter (fun p ↦ p ∉ r.constrainedPos) := by
  unfold linRule; rw [Rule.mkLinear_lhs]
  exact posVar_substAtVars_dite r.lhs (· ∈ r.constrainedPos) f _

theorem linRule_lhs_varAt (r : Rule rk Q)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) (p : Pos) :
    (linRule r f).lhs.varAt p =
      if p ∈ r.lhs.posVar ∧ p ∉ r.constrainedPos then r.lhs.varAt p else none := by
  unfold linRule; rw [Rule.mkLinear_lhs]
  rw [varAt_substAtVars_dite r.lhs (· ∈ r.constrainedPos) f _ p]
  by_cases h : p ∈ r.lhs.posVar ∧ p ∉ r.constrainedPos
  · simp only [h]
    have hs := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp h.1
    cases hvp : r.lhs.varAt p with
    | none => rw [hvp] at hs; cases hs
    | some q => rfl
  · simp [h]

theorem yield_linRule_eq (r : Rule rk Q)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk)
    (f_u : (p : Pos) → p ∈ (linRule r f).lhs.posVar → GroundTree rk)
    (f_all : (p : Pos) → p ∈ r.lhs.posVar → GroundTree rk)
    (h_c : ∀ p (hp : p ∈ r.lhs.posVar) (hc : p ∈ r.constrainedPos), f_all p hp = f p hc)
    (h_nc : ∀ p (hp : p ∈ r.lhs.posVar) (hp' : p ∈ (linRule r f).lhs.posVar),
      p ∉ r.constrainedPos → f_u p hp' = f_all p hp) :
    (linRule r f).lhs.substAtVarsDep f_u = r.lhs.substAtVarsDep f_all := by
  have hlhs : (linRule r f).lhs = r.lhs.substAtVars fun p ↦
      if hp : p ∈ r.constrainedPos then RankedTree.ofGround (f p hp)
      else RankedTree.var ((r.lhs.varAt p).getD r.target) := by
    unfold linRule; exact Rule.mkLinear_lhs _ _ _
  refine (substAtVarsDep_eq_of_eq hlhs f_u (fun p hp ↦ f_u p (hlhs.symm ▸ hp))
    (fun _ _ _ ↦ rfl)).trans ?_
  exact substAtVarsDep_substAtVars_dite r.lhs (· ∈ r.constrainedPos) f _ _ f_all h_c
    (fun p hp hp' hnc ↦ h_nc p hp (hlhs.symm ▸ hp') hnc)

/-- Finite set of admissible constrained-position assignments of height `≤ h` for rule `r` in
`U.linearize h` (Godoy et al. 2013, Definition 7.1). -/
def linAdmissible [Fintype Γ] [DecidableEq Γ] [DecidableEq Q]
    (U : TAHom rk Q) (h : ℕ) (r : Rule rk Q) :
    Finset ((p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :=
  ((r.constrainedPos.pi fun _ ↦ RankedTree.treesOfHeightLe rk h).filter fun f ↦
      ∀ p₁ (h₁ : p₁ ∈ r.constrainedPos), ∀ p₂ (h₂ : p₂ ∈ r.constrainedPos),
        (p₁, p₂) ∈ r.equiv → f p₁ h₁ = f p₂ h₂).filter fun f ↦
    ∀ p (hp : p ∈ r.constrainedPos),
      (match r.lhs.varAt p with
      | some q => decide ((PreRun.runsFor U.rules (f p hp) q).Nonempty)
      | none => false) = true

theorem mem_linAdmissible_iff [Fintype Γ] [DecidableEq Γ] [DecidableEq Q]
    (U : TAHom rk Q) (h : ℕ) (r : Rule rk Q)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :
    f ∈ linAdmissible U h r ↔
      (∀ p (hp : p ∈ r.constrainedPos), (f p hp).height ≤ h) ∧
      (∀ p₁ (h₁ : p₁ ∈ r.constrainedPos) p₂ (h₂ : p₂ ∈ r.constrainedPos),
        (p₁, p₂) ∈ r.equiv → f p₁ h₁ = f p₂ h₂) ∧
      (∀ p (hp : p ∈ r.constrainedPos),
        match r.lhs.varAt p with
        | some q => f p hp ∈ U.stateLanguage q
        | none => False) := by
  simp only [linAdmissible, Finset.mem_filter, Finset.mem_pi, RankedTree.mem_treesOfHeightLe,
    and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun p ↦
    forall_congr' fun hp ↦ ?_
  cases r.lhs.varAt p with
  | none => simp
  | some q =>
    simp only [decide_eq_true_eq, mem_stateLanguage_iff]
    exact ⟨fun ⟨ρ, hρ⟩ ↦ ⟨ρ, (PreRun.mem_runsFor U.rules _ q ρ).mp hρ⟩,
      fun ⟨ρ, hval, hy, htg⟩ ↦ ⟨ρ, (PreRun.mem_runsFor U.rules _ q ρ).mpr ⟨hval, hy, htg⟩⟩⟩

/-- Unweighted linearization `linearize(U, h)` of a `TAHom` by height bound `h`
(Godoy et al. 2013, Definition 7.1, `main.tex:769-771`). -/
def linearize [Fintype Γ] [DecidableEq Γ] [DecidableEq Q]
    (U : TAHom rk Q) (h : ℕ) : TAHom rk Q where
  final := U.final
  rules := U.rules.biUnion fun r ↦ (linAdmissible U h r).image (linRule r)
  hom_cond := by
    intro r' hr' p₁ p₂ hrel
    simp only [Finset.mem_biUnion, Finset.mem_image] at hr'
    obtain ⟨r, _, f, _, rfl⟩ := hr'
    have h12 : p₁ = p₂ := (Rule.isLinear_iff _).mp (linRule_isLinear r f) (p₁, p₂) hrel
    subst h12; rfl

theorem linearize_final [Fintype Γ] [DecidableEq Γ] [DecidableEq Q]
    (U : TAHom rk Q) (h : ℕ) :
    (U.linearize h).final = U.final := by
  unfold linearize; rfl

theorem mem_linearize_rules_iff [Fintype Γ] [DecidableEq Γ] [DecidableEq Q]
    (U : TAHom rk Q) (h : ℕ) (r' : Rule rk Q) :
    r' ∈ (U.linearize h).rules ↔
      ∃ (r : Rule rk Q) (_ : r ∈ U.rules)
        (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk),
        f ∈ linAdmissible U h r ∧ linRule r f = r' := by
  simp only [linearize, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨fun ⟨r, hr, f, hf, heq⟩ ↦ ⟨r, hr, f, hf, heq⟩,
    fun ⟨r, hr, f, hf, heq⟩ ↦ ⟨r, hr, f, hf, heq⟩⟩

theorem isWTG_linearize [Fintype Γ] [DecidableEq Γ] [DecidableEq Q]
    (U : TAHom rk Q) (h : ℕ) :
    (U.linearize h).IsWTG := by
  rw [isWTG_iff]
  intro r' hr'
  obtain ⟨r, _, f, _, rfl⟩ := (mem_linearize_rules_iff U h r').mp hr'
  exact linRule_isLinear r f

theorem isRegular_linearize [Fintype Γ] [Finite Q] [DecidableEq Γ] [DecidableEq Q]
    (U : TAHom rk Q) (h : ℕ) :
    IsRegular (U.linearize h).language :=
  isRegular_of_isWTG (isWTG_linearize U h)

/-- Every valid run of `U.linearize h` expands to a valid run of `U` with the same yield and
target state. -/
theorem stateLanguage_linearize_subset [Fintype Γ] [DecidableEq Γ] [DecidableEq Q]
    (U : TAHom rk Q) (h : ℕ) (q : Q) :
    (U.linearize h).stateLanguage q ⊆ U.stateLanguage q := by
  intro t ht
  obtain ⟨ρL, hvalL, hyL, htgL⟩ := (mem_stateLanguage_iff _ q t).mp ht
  have haux : ∀ ρ : PreRun rk Q, PreRun.IsValidRun (U.linearize h).rules ρ →
      ∃ τ : PreRun rk Q, PreRun.IsValidRun U.rules τ ∧ τ.yield = ρ.yield ∧ τ.target = ρ.target := by
    intro ρ
    induction ρ with
    | mk rL subL ih =>
      intro hval
      have hmk := (PreRun.isValidRun_mk (U.linearize h).rules rL subL).mp hval
      obtain ⟨r, hr, f, hf, rfl⟩ := (mem_linearize_rules_iff U h rL).mp hmk.1
      have hsub : ∀ p (hp : p ∈ r.lhs.posVar),
          ∃ τp : PreRun rk Q,
            PreRun.IsValidRun U.rules τp ∧
            r.lhs.varAt p = some τp.target ∧
            (∀ hc : p ∈ r.constrainedPos, τp.yield = f p hc) ∧
            (∀ hp' : p ∈ (linRule r f).lhs.posVar, τp.yield = (subL p hp').yield) := by
        intro p hp
        by_cases hc : p ∈ r.constrainedPos
        · have hcf := ((mem_linAdmissible_iff U h r f).mp hf).2.2 p hc
          cases hvp : r.lhs.varAt p with
          | none => rw [hvp] at hcf; cases hcf
          | some qp =>
            rw [hvp] at hcf; dsimp only at hcf
            obtain ⟨τp, hv, hy, ht⟩ := (mem_stateLanguage_iff U qp _).mp hcf
            refine ⟨τp, hv, congrArg some ht.symm, fun _ ↦ hy, fun hp' ↦ ?_⟩
            rw [linRule_lhs_posVar] at hp'
            exact False.elim ((Finset.mem_filter.mp hp').2 hc)
        · have hp' : p ∈ (linRule r f).lhs.posVar := by
            rw [linRule_lhs_posVar]; exact Finset.mem_filter.mpr ⟨hp, hc⟩
          obtain ⟨τp, hv, hy, ht⟩ := ih p hp' (hmk.2.2.2 p hp')
          have hvL := hmk.2.1 p hp'
          rw [linRule_lhs_varAt] at hvL
          simp only [hp, hc, not_false_eq_true, and_self, ↓reduceIte] at hvL
          exact ⟨τp, hv, hvL.trans (congrArg some ht.symm), fun h' ↦ False.elim (hc h'),
            fun _ ↦ hy⟩
      refine ⟨PreRun.mk r (fun p hp ↦ (hsub p hp).choose), ?_, ?_,
        by rw [PreRun.target_mk, PreRun.target_mk, linRule_target]⟩
      · rw [PreRun.isValidRun_mk]
        refine ⟨hr, fun p hp ↦ (hsub p hp).choose_spec.2.1,
          fun _ hp₁ _ hp₂ hrel ↦
            eq_yield_of_constrained r f ((mem_linAdmissible_iff U h r f).mp hf).2.1
              (fun p hp ↦ (hsub p hp).choose.yield) (fun p hp hc ↦ (hsub p hp).choose_spec.2.2.1 hc)
              hp₁ hp₂ hrel,
          fun p hp ↦ (hsub p hp).choose_spec.1⟩
      · rw [PreRun.yield_mk, PreRun.yield_mk]
        symm
        exact yield_linRule_eq r f _ _ (fun p hp hc ↦ (hsub p hp).choose_spec.2.2.1 hc)
          (fun p hp hp' _ ↦ ((hsub p hp).choose_spec.2.2.2 hp').symm)
  obtain ⟨τ, hv, hy, ht⟩ := haux ρL hvalL
  exact (mem_stateLanguage_iff U q t).mpr ⟨τ, hv, hy.trans hyL, ht.trans htgL⟩

theorem language_linearize_subset [Fintype Γ] [DecidableEq Γ] [DecidableEq Q]
    (U : TAHom rk Q) (h : ℕ) :
    (U.linearize h).language ⊆ U.language := by
  intro t ht
  obtain ⟨q, hfin, hst⟩ := (mem_language_iff _ t).mp ht
  rw [linearize_final] at hfin
  exact (mem_language_iff U t).mpr ⟨q, hfin, stateLanguage_linearize_subset U h q hst⟩

end TAHom

/-! ### Constrained-position properties and weighted linearization `WTAh.linearize` -/

namespace WTAh

variable {S : Type w} [CommSemiring S] {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

/-- In a non-sink rule of an eq-restricted `WTAh`, a variable position is constrained iff its
`E`-equivalence class contains a sink-labeled position (`main.tex:702-703`). -/
theorem mem_constrainedPos_iff_exists_bot {A : WTAh S rk Q} {bot : Q}
    (hEqR : A.IsEqRestricted bot) {r : Rule rk Q} (hr : r ∈ A.rules) (hr_ne : r.target ≠ bot)
    (p : Pos) :
    p ∈ r.constrainedPos ↔
      ∃ p' ∈ r.lhs.posVar, r.lhs.varAt p' = some bot ∧ p ∈ r.equivClass p' := by
  constructor
  · intro hp_c
    obtain ⟨hp, p', hp', hne, hrel⟩ := (Rule.mem_constrainedPos_iff r p).mp hp_c
    have huniq := hEqR.unique_non_sink r hr hr_ne p hp
    by_cases hbot_p : r.lhs.varAt p = some bot
    · exact ⟨p, hp, hbot_p, (r.mem_equivClass_iff p p).mpr ⟨hp, r.equiv_refl p hp⟩⟩
    · have hbot_p' : r.lhs.varAt p' = some bot := by
        by_contra hnb
        have heq := huniq.unique
          ⟨(r.mem_equivClass_iff p p').mpr ⟨hp', hrel⟩, hnb⟩
          ⟨(r.mem_equivClass_iff p p).mpr ⟨hp, r.equiv_refl p hp⟩, hbot_p⟩
        exact hne heq
      exact ⟨p', hp', hbot_p', (r.mem_equivClass_iff p' p).mpr ⟨hp, r.equiv_symm p p' hrel⟩⟩
  · rintro ⟨p', hp', hbot_p', hp_cls⟩
    obtain ⟨hp, hrel⟩ := (r.mem_equivClass_iff p' p).mp hp_cls
    obtain ⟨p₀, ⟨hp₀_cls, hp₀_ne⟩, _⟩ := hEqR.unique_non_sink r hr hr_ne p' hp'
    obtain ⟨hp₀, hrel₀⟩ := (r.mem_equivClass_iff p' p₀).mp hp₀_cls
    have hp₀_ne_p' : p₀ ≠ p' := fun h ↦ hp₀_ne (h ▸ hbot_p')
    by_cases hpp' : p = p'
    · subst hpp'
      exact (Rule.mem_constrainedPos_iff r p).mpr ⟨hp, p₀, hp₀, hp₀_ne_p', hrel₀⟩
    · exact (Rule.mem_constrainedPos_iff r p).mpr
        ⟨hp, p', hp', Ne.symm hpp', r.equiv_symm p' p hrel⟩

/-- Every unconstrained variable position of a non-sink rule in an eq-restricted `WTAh` is labeled
with a non-sink state, matching `booleanizeRule`. -/
theorem unconstrained_varAt_ne_bot {A : WTAh S rk Q} {bot : Q}
    (hEqR : A.IsEqRestricted bot) {r : Rule rk Q} (hr : r ∈ A.rules) (hr_ne : r.target ≠ bot)
    {p : Pos} (hp : p ∈ r.lhs.posVar) (hnc : p ∉ r.constrainedPos) :
    r.lhs.varAt p ≠ some bot := by
  intro hbot
  exact hnc ((mem_constrainedPos_iff_exists_bot hEqR hr hr_ne p).mpr
    ⟨p, hp, hbot, (r.mem_equivClass_iff p p).mpr ⟨hp, r.equiv_refl p hp⟩⟩)

theorem booleanizeRule_varAt_of_unconstrained [DecidableEq Q]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot)
    {r : Rule rk Q} (hr : r ∈ A.rules) (hr_ne : r.target ≠ bot)
    {p : Pos} (hp : p ∈ r.lhs.posVar) (hnc : p ∉ r.constrainedPos) :
    ((booleanizeRule bot r hr_ne).lhs.varAt p).map Subtype.val = r.lhs.varAt p := by
  have hnb := unconstrained_varAt_ne_bot hEqR hr hr_ne hp hnc
  have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp
  cases hvp : r.lhs.varAt p with
  | none => rw [hvp] at hsome; cases hsome
  | some q =>
    have hq_ne : q ≠ bot := fun hb ↦ hnb (hvp.trans (congrArg some hb))
    rw [booleanizeRule_lhs_varAt hEqR hr hr_ne hp
      ((r.mem_equivClass_iff p p).mpr ⟨hp, r.equiv_refl p hp⟩) hq_ne hvp, Option.map_some]

theorem constrainedPos_booleanizeRule [DecidableEq Q]
    (bot : Q) (r : Rule rk Q) (hr_ne : r.target ≠ bot) :
    (booleanizeRule bot r hr_ne).constrainedPos = r.constrainedPos := by
  ext p
  simp only [Rule.mem_constrainedPos_iff, booleanizeRule_lhs_posVar, booleanizeRule_equiv]

/-- Linear rule obtained from a non-sink rule `r` of an eq-restricted `WTAh` by instantiating
every constrained position `p ∈ r.constrainedPos` with a ground tree `f p`, defined directly as
`TAHom.linRule (booleanizeRule bot r hr_ne)` (agreeing identically on unconstrained positions,
which are all non-sink). -/
def linRule [DecidableEq Q] (bot : Q) (r : Rule rk Q) (hr_ne : r.target ≠ bot)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) : Rule rk { q : Q // q ≠ bot } :=
  TAHom.linRule (booleanizeRule bot r hr_ne)
    (fun p hp ↦ f p (by rwa [constrainedPos_booleanizeRule] at hp))

theorem linRule_eq_taHom_linRule_booleanizeRule [DecidableEq Q]
    (bot : Q) (r : Rule rk Q) (hr_ne : r.target ≠ bot)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :
    linRule bot r hr_ne f =
      TAHom.linRule (booleanizeRule bot r hr_ne)
        (fun p hp ↦ f p (by rwa [constrainedPos_booleanizeRule] at hp)) := by
  unfold linRule; rfl

theorem linRule_lhs_posVar [DecidableEq Q] (bot : Q) (r : Rule rk Q)
    (hr_ne : r.target ≠ bot) (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :
    (linRule bot r hr_ne f).lhs.posVar = r.lhs.posVar.filter (fun p ↦ p ∉ r.constrainedPos) := by
  rw [linRule_eq_taHom_linRule_booleanizeRule, TAHom.linRule_lhs_posVar,
    booleanizeRule_lhs_posVar, constrainedPos_booleanizeRule]

theorem linRule_target [DecidableEq Q] (bot : Q) (r : Rule rk Q)
    (hr_ne : r.target ≠ bot) (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :
    (linRule bot r hr_ne f).target = ⟨r.target, hr_ne⟩ := by
  rw [linRule_eq_taHom_linRule_booleanizeRule, TAHom.linRule_target, booleanizeRule_target]

theorem linRule_isLinear [DecidableEq Q] (bot : Q) (r : Rule rk Q)
    (hr_ne : r.target ≠ bot) (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :
    (linRule bot r hr_ne f).IsLinear := by
  rw [linRule_eq_taHom_linRule_booleanizeRule]
  exact TAHom.linRule_isLinear _ _

theorem linRule_lhs_varAt [DecidableEq Q] (bot : Q) (r : Rule rk Q)
    (hr_ne : r.target ≠ bot) (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) (p : Pos) :
    (linRule bot r hr_ne f).lhs.varAt p =
      if p ∈ r.lhs.posVar ∧ p ∉ r.constrainedPos then
        (booleanizeRule bot r hr_ne).lhs.varAt p
      else none := by
  rw [linRule_eq_taHom_linRule_booleanizeRule, TAHom.linRule_lhs_varAt,
    booleanizeRule_lhs_posVar, constrainedPos_booleanizeRule]

private theorem yield_linRule_eq [DecidableEq Q] (bot : Q) (r : Rule rk Q)
    (hr_ne : r.target ≠ bot) (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk)
    (f_u : (p : Pos) → p ∈ (linRule bot r hr_ne f).lhs.posVar → GroundTree rk)
    (f_all : (p : Pos) → p ∈ r.lhs.posVar → GroundTree rk)
    (h_c : ∀ p (hp : p ∈ r.lhs.posVar) (hc : p ∈ r.constrainedPos), f_all p hp = f p hc)
    (h_nc : ∀ p (hp : p ∈ r.lhs.posVar) (hp' : p ∈ (linRule bot r hr_ne f).lhs.posVar),
      p ∉ r.constrainedPos → f_u p hp' = f_all p hp) :
    (linRule bot r hr_ne f).lhs.substAtVarsDep f_u = r.lhs.substAtVarsDep f_all := by
  have h1 := TAHom.yield_linRule_eq (booleanizeRule bot r hr_ne)
    (fun p hp ↦ f p (by rwa [constrainedPos_booleanizeRule] at hp))
    f_u (fun p hp ↦ f_all p (by rwa [booleanizeRule_lhs_posVar] at hp))
    (fun p hp hc ↦ h_c p (by rwa [booleanizeRule_lhs_posVar] at hp)
      (by rwa [constrainedPos_booleanizeRule] at hc))
    (fun p hp hp' hnc ↦ h_nc p (by rwa [booleanizeRule_lhs_posVar] at hp) hp'
      (by rwa [constrainedPos_booleanizeRule] at hnc))
  refine h1.trans ?_
  have haux : ∀ (t : RankedTree rk Q) (v : Pos → { q : Q // q ≠ bot })
      (fa : (p : Pos) → p ∈ (t.substAtVars fun p ↦ RankedTree.var (v p)).posVar → GroundTree rk)
      (fb : (p : Pos) → p ∈ t.posVar → GroundTree rk),
      (∀ p hp₁ hp₂, fa p hp₁ = fb p hp₂) →
      (t.substAtVars fun p ↦ RankedTree.var (v p)).substAtVarsDep fa = t.substAtVarsDep fb := by
    intro t v
    induction t generalizing v with
    | var _ =>
      intro fa fb h
      simp only [RankedTree.substAtVars_var, RankedTree.substAtVarsDep_var]
      exact h [] (Finset.mem_singleton_self []) (Finset.mem_singleton_self [])
    | node σ ch ih =>
      intro fa fb h
      simp only [RankedTree.substAtVars_node, RankedTree.substAtVarsDep_node]
      exact congrArg (RankedTree.node σ) (funext fun i ↦
        ih i (fun p ↦ v (i.val :: p)) _ _ fun p _ _ ↦ h (i.val :: p) _ _)
  have hlhs := booleanizeRule_lhs bot r hr_ne
  refine (substAtVarsDep_eq_of_eq hlhs _
    (fun p hp ↦ f_all p (by rw [← hlhs, booleanizeRule_lhs_posVar] at hp; exact hp))
    (fun _ _ _ ↦ rfl)).trans ?_
  exact haux r.lhs (booleanizeState bot r hr_ne) _ f_all fun _ _ _ ↦ rfl

/-- Finite set of admissible constrained-position assignments of height `≤ h` for rule `r` in
`A.linearize bot hEqR h` (`main.tex:698-707`). -/
def linAdmissible [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (h : ℕ) (r : Rule rk Q) :
    Finset ((p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :=
  ((r.constrainedPos.pi fun _ ↦ RankedTree.treesOfHeightLe rk h).filter fun f ↦
      ∀ p₁ (h₁ : p₁ ∈ r.constrainedPos), ∀ p₂ (h₂ : p₂ ∈ r.constrainedPos),
        (p₁, p₂) ∈ r.equiv → f p₁ h₁ = f p₂ h₂).filter fun f ↦
    ∀ p (hp : p ∈ r.constrainedPos),
      (match r.lhs.varAt p with
      | some q => decide (A.wtState q (f p hp) ≠ 0)
      | none => false) = true

theorem mem_linAdmissible_iff [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (h : ℕ) (r : Rule rk Q)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) :
    f ∈ linAdmissible A h r ↔
      (∀ p (hp : p ∈ r.constrainedPos), (f p hp).height ≤ h) ∧
      (∀ p₁ (h₁ : p₁ ∈ r.constrainedPos) p₂ (h₂ : p₂ ∈ r.constrainedPos),
        (p₁, p₂) ∈ r.equiv → f p₁ h₁ = f p₂ h₂) ∧
      (∀ p (hp : p ∈ r.constrainedPos),
        match r.lhs.varAt p with
        | some q => A.wtState q (f p hp) ≠ 0
        | none => False) := by
  simp only [linAdmissible, Finset.mem_filter, Finset.mem_pi, RankedTree.mem_treesOfHeightLe,
    and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun p ↦
    forall_congr' fun hp ↦ ?_
  cases r.lhs.varAt p <;> simp

/-- Weight contribution `wt(r) · ∏_{p ∈ C(r)} wt^{r(p)}(f p)` of `(r, f)` (`main.tex:710-711`). -/
def linAssignWeight [DecidableEq Γ] [DecidableEq Q] (A : WTAh S rk Q) (r : Rule rk Q)
    (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk) : S :=
  A.wt r * ∏ p ∈ r.constrainedPos.attach,
    match r.lhs.varAt p.1 with
    | some q => A.wtState q (f p.1 p.2)
    | none => 0

/-- Weighted linearization `lin(A, h)` of an eq-restricted `WTAh` `A` by height bound `h`
(Definition, `main.tex:691-713`). -/
def linearize [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) (h : ℕ) :
    WTAh S rk { q : Q // q ≠ bot } where
  final := A.final.attach.image fun q ↦ ⟨q.1, fun hb ↦ hEqR.bot_not_final (hb ▸ q.2)⟩
  rules := (A.rules.filter fun r ↦ r.target ≠ bot).attach.biUnion fun r ↦
    (linAdmissible A h r.1).image
      (linRule bot r.1 ((Finset.mem_filter (p := fun r : Rule rk Q ↦ r.target ≠ bot)).mp r.2).2)
  wt := fun r' ↦
    ∑ r ∈ (A.rules.filter fun r ↦ r.target ≠ bot).attach,
      ∑ f ∈ (linAdmissible A h r.1).filter (fun f ↦
          linRule bot r.1
            ((Finset.mem_filter (p := fun r : Rule rk Q ↦ r.target ≠ bot)).mp r.2).2 f = r'),
        linAssignWeight A r.1 f

theorem mem_linearize_final_iff [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) (h : ℕ)
    (q : { q : Q // q ≠ bot }) :
    q ∈ (A.linearize bot hEqR h).final ↔ q.1 ∈ A.final := by
  simp only [linearize, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ by cases heq; exact ha, fun hq ↦ ⟨q.1, hq, Subtype.ext rfl⟩⟩

theorem mem_linearize_rules_iff [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) (h : ℕ)
    (r' : Rule rk { q : Q // q ≠ bot }) :
    r' ∈ (A.linearize bot hEqR h).rules ↔
      ∃ (r : Rule rk Q) (_ : r ∈ A.rules) (hr_ne : r.target ≠ bot)
        (f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk),
        f ∈ linAdmissible A h r ∧ linRule bot r hr_ne f = r' := by
  simp only [linearize, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨hr, hr_ne⟩, f, hf, rfl⟩; exact ⟨r, hr, hr_ne, f, hf, rfl⟩
  · rintro ⟨r, hr, hr_ne, f, hf, rfl⟩; exact ⟨r, ⟨hr, hr_ne⟩, f, hf, rfl⟩

/-- `A.linearize bot hEqR h` is a linear `WTG` (`main.tex:715`). -/
theorem isWTG_linearize [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) (h : ℕ) :
    (A.linearize bot hEqR h).IsWTG := by
  rw [isWTG_iff]
  intro r' hr'
  obtain ⟨r, _, hr_ne, f, _, rfl⟩ := (mem_linearize_rules_iff A bot hEqR h r').mp hr'
  exact linRule_isLinear bot r hr_ne f

/-- `A.linearize bot hEqR h` recognizes a regular tree series (`main.tex:715`). -/
theorem isRegularSeries_linearize [Fintype Γ] [Finite Q] [DecidableEq Γ] [DecidableEq Q]
    [DecidableEq S] (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) (h : ℕ) :
    IsRegularSeries (A.linearize bot hEqR h).series :=
  isRegularSeries_of_isWTG (isWTG_linearize A bot hEqR h)

/-! ### Simulation relation and exact fiber-sum weight identity (Lemma `lm:lin is unambiguous`) -/

private def SimulatesRun [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (h : ℕ) :
    PreRun rk { q : Q // q ≠ bot } → PreRun rk Q → Prop
  | .mk r_lin sub_lin, .mk r sub =>
    r ∈ A.rules ∧ ∃ (hr_ne : r.target ≠ bot),
      let f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk :=
        fun p hp ↦ (sub p (r.constrainedPos_subset_posVar hp)).yield
      f ∈ linAdmissible A h r ∧
      linRule bot r hr_ne f = r_lin ∧
      ∀ p (hp_lin : p ∈ r_lin.lhs.posVar) (hp_r : p ∈ r.lhs.posVar),
        SimulatesRun A bot h (sub_lin p hp_lin) (sub p hp_r)

private theorem simulatesRun_unique [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    {A : WTAh S rk Q} {bot : Q} {h : ℕ} :
    ∀ {ρ₁ ρ₂ : PreRun rk { q : Q // q ≠ bot }} {ρ : PreRun rk Q},
      SimulatesRun A bot h ρ₁ ρ → SimulatesRun A bot h ρ₂ ρ → ρ₁ = ρ₂ := by
  intro ρ₁
  induction ρ₁ with
  | mk r₁ sub₁ ih =>
    intro ρ₂ ρ h₁ h₂
    cases ρ₂ with
    | mk r₂ sub₂ =>
      cases ρ with
      | mk r sub =>
        obtain ⟨_, hr_ne₁, _, hrule₁, hsub₁⟩ := h₁
        obtain ⟨_, hr_ne₂, _, hrule₂, hsub₂⟩ := h₂
        have hr_eq : r₁ = r₂ := hrule₁.symm.trans hrule₂
        subst hr_eq
        refine PreRun.mk_eq_of_eq rfl fun p hp₁ hp₂ ↦ ?_
        have hp_r : p ∈ r.lhs.posVar := by
          rw [← hrule₁, linRule_lhs_posVar] at hp₁
          exact (Finset.mem_filter.mp hp₁).1
        exact ih p hp₁ (hsub₁ p hp₁ hp_r) (hsub₂ p hp₂ hp_r)

private theorem simulatesRun_target [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    {A : WTAh S rk Q} {bot : Q} {h : ℕ}
    {ρ_lin : PreRun rk { q : Q // q ≠ bot }} {ρ : PreRun rk Q}
    (hsim : SimulatesRun A bot h ρ_lin ρ) :
    ρ_lin.target.1 = ρ.target := by
  cases ρ_lin with
  | mk r_lin sub_lin =>
    cases ρ with
    | mk r sub =>
      obtain ⟨_, hr_ne, _, hrule, _⟩ := hsim
      rw [PreRun.target_mk, PreRun.target_mk, ← hrule, linRule_target]

private theorem runWeight_linearize_eq_sum_fiber
    [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot) (h : ℕ) :
    ∀ ρ_lin : PreRun rk { q : Q // q ≠ bot },
      PreRun.IsValidRun (A.linearize bot hEqR h).rules ρ_lin →
      (A.linearize bot hEqR h).runWeight ρ_lin =
        ∑ ρ ∈ @Finset.filter _ (SimulatesRun A bot h ρ_lin) (Classical.decPred _)
            (PreRun.runsFor A.rules ρ_lin.yield ρ_lin.target.1), A.runWeight ρ := by
  intro ρ_lin
  induction ρ_lin with
  | mk r_lin sub_lin ih =>
    intro hval
    have hmk := (PreRun.isValidRun_mk (A.linearize bot hEqR h).rules r_lin sub_lin).mp hval
    let R_ns := (A.rules.filter fun r ↦ r.target ≠ bot).attach
    let fSet (r : { r // r ∈ A.rules.filter fun r ↦ r.target ≠ bot }) :
        Finset ((p : Pos) → p ∈ r.1.constrainedPos → GroundTree rk) :=
      (linAdmissible A h r.1).filter fun f ↦
        linRule bot r.1
          ((Finset.mem_filter (p := fun r : Rule rk Q ↦ r.target ≠ bot)).mp r.2).2 f = r_lin
    have hwt_def : (A.linearize bot hEqR h).wt r_lin =
        ∑ r ∈ R_ns, ∑ f ∈ fSet r, linAssignWeight A r.1 f := rfl
    classical
    rw [runWeight_mk]
    let F_sub (p : { p // p ∈ r_lin.lhs.posVar }) : Finset (PreRun rk Q) :=
      @Finset.filter _ (SimulatesRun A bot h (sub_lin p.1 p.2)) (Classical.decPred _)
        (PreRun.runsFor A.rules (sub_lin p.1 p.2).yield (sub_lin p.1 p.2).target.1)
    have hprod_ih :
        (∏ p ∈ r_lin.lhs.posVar.attach, (A.linearize bot hEqR h).runWeight (sub_lin p.1 p.2)) =
        ∏ p ∈ r_lin.lhs.posVar.attach, ∑ ρp ∈ F_sub p, A.runWeight ρp :=
      Finset.prod_congr rfl fun p _ ↦ ih p.1 p.2 (hmk.2.2.2 p.1 p.2)
    rw [hprod_ih, hwt_def, Finset.sum_mul]
    let fullFib : Finset (PreRun rk Q) :=
      @Finset.filter _ (SimulatesRun A bot h (PreRun.mk r_lin sub_lin)) (Classical.decPred _)
        (PreRun.runsFor A.rules (PreRun.mk r_lin sub_lin).yield
          (PreRun.mk r_lin sub_lin).target.1)
    let fiberRF (r : { r // r ∈ A.rules.filter fun r ↦ r.target ≠ bot })
        (f : (p : Pos) → p ∈ r.1.constrainedPos → GroundTree rk) : Finset (PreRun rk Q) :=
      fullFib.filter fun ρ ↦
        match ρ with
        | .mk r₀ sub₀ =>
          ∃ hr_eq : r₀ = r.1,
            (fun p hp ↦ (sub₀ p (r₀.constrainedPos_subset_posVar (hr_eq.symm ▸ hp))).yield) = f
    have hrhs_part :
        (∑ ρ ∈ fullFib, A.runWeight ρ) =
        ∑ r ∈ R_ns, ∑ f ∈ fSet r, ∑ ρ ∈ fiberRF r f, A.runWeight ρ := by
      rw [← Finset.sum_sigma R_ns fSet (fun rf ↦ ∑ ρ ∈ fiberRF rf.1 rf.2, A.runWeight ρ)]
      have hunion : (R_ns.sigma fSet).biUnion (fun rf ↦ fiberRF rf.1 rf.2) = fullFib := by
        ext ρ
        simp only [Finset.mem_biUnion, Finset.mem_sigma, R_ns, fSet, Finset.mem_attach,
          true_and, Finset.mem_filter, fiberRF]
        refine ⟨fun ⟨_, _, hρ, _⟩ ↦ hρ, fun hρ ↦ ?_⟩
        cases ρ with
        | mk r₀ sub₀ =>
          obtain ⟨_, hr₀_mem, hr₀_ne, hf_adm, hrule, _⟩ := Finset.mem_filter.mp hρ
          exact ⟨⟨⟨r₀, Finset.mem_filter.mpr ⟨hr₀_mem, hr₀_ne⟩⟩,
            fun p hp ↦ (sub₀ p (r₀.constrainedPos_subset_posVar hp)).yield⟩,
            ⟨hf_adm, hrule⟩, hρ, rfl, rfl⟩
      rw [← hunion, Finset.sum_biUnion]
      intro ⟨r₁, f₁⟩ _ ⟨r₂, f₂⟩ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ρ h₁ h₂
      cases ρ with
      | mk r₀ sub₀ =>
        obtain ⟨_, hr₁, hf₁⟩ := Finset.mem_filter.mp h₁
        obtain ⟨_, hr₂, hf₂⟩ := Finset.mem_filter.mp h₂
        have hr12 : r₁ = r₂ := Subtype.ext (hr₁.symm.trans hr₂)
        subst hr12; subst hr₁
        have hf12 : f₁ = f₂ := hf₁.symm.trans hf₂
        subst hf12; exact hne rfl
    rw [hrhs_part]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf_filt ↦ ?_
    obtain ⟨hf_adm, hrule⟩ := Finset.mem_filter.mp hf_filt
    have hr_mem : r.1 ∈ A.rules := (Finset.mem_filter.mp r.2).1
    have hr_ne : r.1.target ≠ bot := (Finset.mem_filter.mp r.2).2
    have hpos_lin : r_lin.lhs.posVar = r.1.lhs.posVar.filter (· ∉ r.1.constrainedPos) := by
      rw [← hrule, linRule_lhs_posVar]
    let slotSet (p : Pos) : Finset (PreRun rk Q) :=
      if hp_c : p ∈ r.1.constrainedPos then
        match r.1.lhs.varAt p with
        | some q => PreRun.runsFor A.rules (f p hp_c) q
        | none => ∅
      else if hp_u : p ∈ r_lin.lhs.posVar then
        F_sub ⟨p, hp_u⟩
      else ∅
    have hprod_split :
        linAssignWeight A r.1 f *
          (∏ p ∈ r_lin.lhs.posVar.attach, ∑ ρp ∈ F_sub p, A.runWeight ρp) =
        A.wt r.1 * ∏ p ∈ r.1.lhs.posVar, ∑ ρp ∈ slotSet p, A.runWeight ρp := by
      unfold linAssignWeight
      rw [mul_assoc]
      congr 1
      have hdisj_cu : Disjoint r.1.constrainedPos r_lin.lhs.posVar := by
        rw [hpos_lin, Finset.disjoint_left]
        intro p hp_c hp_u
        exact (Finset.mem_filter.mp hp_u).2 hp_c
      have hunion_cu : r.1.constrainedPos ∪ r_lin.lhs.posVar = r.1.lhs.posVar := by
        rw [hpos_lin]
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h' ↦ h'.elim (fun hc ↦ r.1.constrainedPos_subset_posVar hc) (·.1),
          fun hp ↦ if hc : p ∈ r.1.constrainedPos then Or.inl hc else Or.inr ⟨hp, hc⟩⟩
      rw [← hunion_cu, Finset.prod_union hdisj_cu]
      congr 1
      · rw [← Finset.prod_attach (s := r.1.constrainedPos)]
        refine Finset.prod_congr rfl fun ⟨p, hp_c⟩ _ ↦ ?_
        simp only [slotSet, hp_c, ↓reduceDIte]
        cases r.1.lhs.varAt p with
        | none => simp
        | some q => dsimp only; rw [wtState_eq_sum]
      · rw [← Finset.prod_attach (s := r_lin.lhs.posVar)]
        refine Finset.prod_congr rfl fun ⟨p, hp_u⟩ _ ↦ ?_
        have hnc : p ∉ r.1.constrainedPos := by
          rw [hpos_lin] at hp_u; exact (Finset.mem_filter.mp hp_u).2
        simp only [slotSet, hnc, hp_u, ↓reduceDIte]
    rw [hprod_split, Finset.prod_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun sub _ ↦ PreRun.mk r.1 sub) ?_ ?_ ?_ ?_
    · intro sub hsub
      rw [Finset.mem_pi] at hsub
      have hsub_c : ∀ p (hp : p ∈ r.1.lhs.posVar) (hp_c : p ∈ r.1.constrainedPos),
          PreRun.IsValidRun A.rules (sub p hp) ∧
          (sub p hp).yield = f p hp_c ∧
          r.1.lhs.varAt p = some (sub p hp).target := by
        intro p hp hp_c
        have hmem := hsub p hp
        simp only [slotSet, hp_c, ↓reduceDIte] at hmem
        cases hvp : r.1.lhs.varAt p with
        | none => rw [hvp] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
        | some q =>
          rw [hvp] at hmem
          obtain ⟨hv, hy, ht⟩ := (PreRun.mem_runsFor A.rules _ q _).mp hmem
          exact ⟨hv, hy, congrArg some ht.symm⟩
      have hsub_u : ∀ p (hp : p ∈ r.1.lhs.posVar) (hp_u : p ∈ r_lin.lhs.posVar),
          PreRun.IsValidRun A.rules (sub p hp) ∧
          (sub p hp).yield = (sub_lin p hp_u).yield ∧
          (sub p hp).target = (sub_lin p hp_u).target.1 ∧
          SimulatesRun A bot h (sub_lin p hp_u) (sub p hp) := by
        intro p hp hp_u
        have hnc : p ∉ r.1.constrainedPos := by
          rw [hpos_lin] at hp_u; exact (Finset.mem_filter.mp hp_u).2
        have hmem := hsub p hp
        simp only [slotSet, hnc, hp_u, ↓reduceDIte] at hmem
        obtain ⟨hrun, hsim⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hv, hy, ht⟩ := (PreRun.mem_runsFor A.rules _ _ _).mp hrun
        exact ⟨hv, hy, ht, hsim⟩
      have hval_mk : PreRun.IsValidRun A.rules (PreRun.mk r.1 sub) := by
        rw [PreRun.isValidRun_mk]
        refine ⟨hr_mem, ?_, ?_, ?_⟩
        · intro p hp
          by_cases hc : p ∈ r.1.constrainedPos
          · exact (hsub_c p hp hc).2.2
          · have hp_u : p ∈ r_lin.lhs.posVar := by
              rw [hpos_lin]; exact Finset.mem_filter.mpr ⟨hp, hc⟩
            have hv_lin := hmk.2.1 p hp_u
            rw [← hrule, linRule_lhs_varAt] at hv_lin
            simp only [hp, hc, not_false_eq_true, and_self, ↓reduceIte] at hv_lin
            rw [← booleanizeRule_varAt_of_unconstrained hEqR hr_mem hr_ne hp hc, hv_lin,
              Option.map_some, (hsub_u p hp hp_u).2.2.1]
        · intro p₁ hp₁ p₂ hp₂ hrel
          by_cases h12 : p₁ = p₂
          · subst h12; rfl
          · have hc₁ : p₁ ∈ r.1.constrainedPos :=
              (Rule.mem_constrainedPos_iff r.1 p₁).mpr ⟨hp₁, p₂, hp₂, Ne.symm h12, hrel⟩
            have hc₂ : p₂ ∈ r.1.constrainedPos :=
              (Rule.mem_constrainedPos_iff r.1 p₂).mpr
                ⟨hp₂, p₁, hp₁, h12, r.1.equiv_symm p₁ p₂ hrel⟩
            rw [(hsub_c p₁ hp₁ hc₁).2.1, (hsub_c p₂ hp₂ hc₂).2.1]
            exact ((mem_linAdmissible_iff A h r.1 f).mp hf_adm).2.1 p₁ hc₁ p₂ hc₂ hrel
        · intro p hp
          by_cases hc : p ∈ r.1.constrainedPos
          · exact (hsub_c p hp hc).1
          · have hp_u : p ∈ r_lin.lhs.posVar := by
              rw [hpos_lin]; exact Finset.mem_filter.mpr ⟨hp, hc⟩
            exact (hsub_u p hp hp_u).1
      have hy_mk : (PreRun.mk r.1 sub).yield = (PreRun.mk r_lin sub_lin).yield := by
        rw [PreRun.yield_mk, PreRun.yield_mk]
        have hcongr_sub : (linRule bot r.1 hr_ne f).lhs.substAtVarsDep
            (fun p hp ↦ (sub_lin p (hrule ▸ hp)).yield) =
            r_lin.lhs.substAtVarsDep (fun p hp ↦ (sub_lin p hp).yield) := by
          subst hrule; rfl
        rw [← hcongr_sub]
        symm
        exact yield_linRule_eq bot r.1 hr_ne f _ _ (fun p hp hc ↦ (hsub_c p hp hc).2.1)
          (fun p hp hp' _ ↦ ((hsub_u p hp (hrule ▸ hp')).2.1).symm)
      have hf_eq : (fun p (hp : p ∈ r.1.constrainedPos) ↦
          (sub p (r.1.constrainedPos_subset_posVar hp)).yield) = f := by
        funext p hp; exact (hsub_c p (r.1.constrainedPos_subset_posVar hp) hp).2.1
      have htg_mk : (PreRun.mk r.1 sub).target = (PreRun.mk r_lin sub_lin).target.1 := by
        rw [PreRun.target_mk, PreRun.target_mk, ← hrule, linRule_target]
      have hsim_mk : SimulatesRun A bot h (PreRun.mk r_lin sub_lin) (PreRun.mk r.1 sub) := by
        refine ⟨hr_mem, hr_ne, ?_, ?_, ?_⟩
        · simpa only [hf_eq] using hf_adm
        · simpa only [hf_eq] using hrule
        · intro p hp_lin hp_r; exact (hsub_u p hp_r hp_lin).2.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(PreRun.mem_runsFor A.rules _ _ _).mpr ⟨hval_mk, hy_mk, htg_mk⟩, hsim_mk⟩, rfl, hf_eq⟩
    · intro sub₁ _ sub₂ _ heq
      funext p hp
      have hch : ∀ {r_a r_b : Rule rk Q}
          {s_a : (p : Pos) → p ∈ r_a.lhs.posVar → PreRun rk Q}
          {s_b : (p : Pos) → p ∈ r_b.lhs.posVar → PreRun rk Q},
          PreRun.mk r_a s_a = PreRun.mk r_b s_b →
          ∀ p (ha : p ∈ r_a.lhs.posVar) (hb : p ∈ r_b.lhs.posVar), s_a p ha = s_b p hb := by
        intro _ _ _ _ h' _ _ _; cases h'; rfl
      exact hch heq p hp hp
    · intro ρ hρ
      cases ρ with
      | mk r₀ sub₀ =>
        obtain ⟨hρ_mem, hr_eq, hf_eq⟩ := Finset.mem_filter.mp hρ
        subst hr_eq
        obtain ⟨hrun, hsim⟩ := Finset.mem_filter.mp hρ_mem
        obtain ⟨hval₀, hy₀, htg₀⟩ := (PreRun.mem_runsFor A.rules _ _ _).mp hrun
        have hmk₀ := (PreRun.isValidRun_mk A.rules r.1 sub₀).mp hval₀
        obtain ⟨_, _, _, _, hsub_sim⟩ := hsim
        refine ⟨sub₀, ?_, rfl⟩
        rw [Finset.mem_pi]
        intro p hp
        by_cases hc : p ∈ r.1.constrainedPos
        · simp only [slotSet, hc, ↓reduceDIte]
          rw [hmk₀.2.1 p hp, PreRun.mem_runsFor]
          exact ⟨hmk₀.2.2.2 p hp, congrFun (congrFun hf_eq p) hc, rfl⟩
        · have hp_u : p ∈ r_lin.lhs.posVar := by
            rw [hpos_lin]; exact Finset.mem_filter.mpr ⟨hp, hc⟩
          simp only [slotSet, hc, hp_u, ↓reduceDIte, Finset.mem_filter, PreRun.mem_runsFor, F_sub]
          have hsim_p := hsub_sim p hp_u hp
          have htg_p : (sub₀ p hp).target = (sub_lin p hp_u).target.1 :=
            (simulatesRun_target hsim_p).symm
          have hy_p : (sub₀ p hp).yield = (sub_lin p hp_u).yield := by
            have hy_lin_eq : (PreRun.mk r_lin sub_lin).yield =
                (linRule bot r.1 hr_ne f).lhs.substAtVarsDep
                  (fun q hq ↦ (sub_lin q (hrule ▸ hq)).yield) := by
              rw [PreRun.yield_mk]; subst hrule; rfl
            have hy_eq' : r.1.lhs.substAtVarsDep (fun q hq ↦ (sub₀ q hq).yield) =
                (linRule bot r.1 hr_ne f).lhs.substAtVarsDep
                  (fun q hq ↦ (sub_lin q (hrule ▸ hq)).yield) := by
              rw [← PreRun.yield_mk, hy₀, hy_lin_eq]
            have h1 := RankedTree.subtree_substAtVarsDep_of_mem_posVar (t := r.1.lhs)
              (f := fun q hq ↦ (sub₀ q hq).yield) hp
            have h2 := RankedTree.subtree_substAtVarsDep_of_mem_posVar
              (t := (linRule bot r.1 hr_ne f).lhs)
              (f := fun q hq ↦ (sub_lin q (hrule ▸ hq)).yield) (hrule.symm ▸ hp_u)
            rw [hy_eq', h2] at h1
            exact (Option.some.inj h1).symm
          exact ⟨⟨hmk₀.2.2.2 p hp, hy_p, htg_p⟩, hsim_p⟩
    · intro sub _
      rw [runWeight_mk]

/-- Lemma `lm:lin is unambiguous` (Part 1, `main.tex:739-744`): for every eq-restricted `WTAh` `A`
over any commutative semiring `S`, height bound `h`, and ground tree `t`, `lin(A, h)` has at most
as many accepting runs for `t` as `A`. -/
theorem card_acceptingRuns_linearize_le [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) (h : ℕ) (t : GroundTree rk) :
    ((A.linearize bot hEqR h).acceptingRuns t).card ≤ (A.acceptingRuns t).card := by
  classical
  have hex : ∀ ρ_lin ∈ (A.linearize bot hEqR h).acceptingRuns t,
      ∃ ρ ∈ A.acceptingRuns t, SimulatesRun A bot h ρ_lin ρ := by
    intro ρ_lin hρ_lin
    obtain ⟨hacc, hy⟩ := (mem_acceptingRuns (A.linearize bot hEqR h) t ρ_lin).mp hρ_lin
    obtain ⟨hval, hne, hfin⟩ := (isAcceptingRun_iff (A.linearize bot hEqR h) ρ_lin).mp hacc
    rw [runWeight_linearize_eq_sum_fiber hEqR h ρ_lin hval] at hne
    obtain ⟨ρ, hρ_fib, hρ_wt⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hρ_run, hsim⟩ := Finset.mem_filter.mp hρ_fib
    obtain ⟨hρ_val, hρ_y, hρ_tg⟩ := (PreRun.mem_runsFor A.rules _ _ _).mp hρ_run
    have hρ_fin : ρ.target ∈ A.final := by
      rw [hρ_tg]; exact (mem_linearize_final_iff A bot hEqR h _).mp hfin
    refine ⟨ρ, (mem_acceptingRuns A t ρ).mpr
      ⟨(isAcceptingRun_iff A ρ).mpr ⟨hρ_val, hρ_wt, hρ_fin⟩, hρ_y.trans hy⟩, hsim⟩
  let g : PreRun rk { q : Q // q ≠ bot } → PreRun rk Q := fun ρ_lin ↦
    if hm : ρ_lin ∈ (A.linearize bot hEqR h).acceptingRuns t then (hex ρ_lin hm).choose
    else ρ_lin.mapState Subtype.val
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro ρ_lin hm
    rw [Finset.mem_coe] at hm ⊢
    simp only [g, hm, ↓reduceDIte]
    exact (hex ρ_lin hm).choose_spec.1
  · intro ρ₁ h₁ ρ₂ h₂ hgeq
    rw [Finset.mem_coe] at h₁ h₂
    simp only [g, h₁, h₂, ↓reduceDIte] at hgeq
    exact simulatesRun_unique (hex ρ₁ h₁).choose_spec.2 (hgeq ▸ (hex ρ₂ h₂).choose_spec.2)

/-- Lemma `lm:lin is unambiguous` (Part 2, `main.tex:744-745`): if `A` is unambiguous, then
`A.linearize bot hEqR h` is also unambiguous. -/
theorem isUnambiguous_linearize [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot) (h : ℕ)
    (hunamb : A.IsUnambiguous) :
    (A.linearize bot hEqR h).IsUnambiguous := by
  rw [isUnambiguous_iff]
  intro t ρ₁ ρ₂ hacc₁ hacc₂ hy₁ hy₂
  have h1 : ρ₁ ∈ (A.linearize bot hEqR h).acceptingRuns t :=
    (mem_acceptingRuns (A.linearize bot hEqR h) t ρ₁).mpr ⟨hacc₁, hy₁⟩
  have h2 : ρ₂ ∈ (A.linearize bot hEqR h).acceptingRuns t :=
    (mem_acceptingRuns (A.linearize bot hEqR h) t ρ₂).mpr ⟨hacc₂, hy₂⟩
  have hcardA : (A.acceptingRuns t).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨haa, hya⟩ := (mem_acceptingRuns A t a).mp ha
    obtain ⟨hab, hyb⟩ := (mem_acceptingRuns A t b).mp hb
    exact (isUnambiguous_iff A).mp hunamb t a b haa hab hya hyb
  exact Finset.card_le_one.mp ((card_acceptingRuns_linearize_le A bot hEqR h t).trans hcardA)
    ρ₁ h1 ρ₂ h2

private theorem acceptingRuns_eq_singleton [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    {A : WTAh S rk Q} (hunamb : A.IsUnambiguous) {t : GroundTree rk} {ρ : PreRun rk Q}
    (hρ : ρ ∈ A.acceptingRuns t) : A.acceptingRuns t = {ρ} := by
  ext ρ'
  rw [Finset.mem_singleton]
  exact ⟨fun hρ' ↦ (isUnambiguous_iff A).mp hunamb t ρ' ρ
      ((mem_acceptingRuns A t ρ').mp hρ').1 ((mem_acceptingRuns A t ρ).mp hρ).1
      ((mem_acceptingRuns A t ρ').mp hρ').2 ((mem_acceptingRuns A t ρ).mp hρ).2,
    fun h' ↦ h' ▸ hρ⟩

/-- Lemma `lm:lin is unambiguous` (Part 3, `main.tex:746-748`): for an unambiguous eq-restricted
`WTAh` `A` and every ground tree `t`, either `(A.linearize bot hEqR h).series t = A.series t`, or
`A.linearize bot hEqR h` has no accepting runs for `t`. -/
theorem series_linearize_eq_or_empty [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot) (h : ℕ)
    (hunamb : A.IsUnambiguous) (t : GroundTree rk) :
    (A.linearize bot hEqR h).series t = A.series t ∨
      (A.linearize bot hEqR h).acceptingRuns t = ∅ := by
  classical
  by_cases hemp : (A.linearize bot hEqR h).acceptingRuns t = ∅
  · exact Or.inr hemp
  · left
    obtain ⟨ρ_lin, hρ_lin⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨hacc_lin, hy_lin⟩ := (mem_acceptingRuns (A.linearize bot hEqR h) t ρ_lin).mp hρ_lin
    obtain ⟨hval_lin, hne_lin, hfin_lin⟩ :=
      (isAcceptingRun_iff (A.linearize bot hEqR h) ρ_lin).mp hacc_lin
    rw [series_eq_sum_acceptingRuns,
      acceptingRuns_eq_singleton (isUnambiguous_linearize hEqR h hunamb) hρ_lin,
      Finset.sum_singleton, runWeight_linearize_eq_sum_fiber hEqR h ρ_lin hval_lin]
    have hne_sum :
        ∑ ρ ∈ @Finset.filter _ (SimulatesRun A bot h ρ_lin) (Classical.decPred _)
            (PreRun.runsFor A.rules ρ_lin.yield ρ_lin.target.1), A.runWeight ρ ≠ 0 := by
      rw [← runWeight_linearize_eq_sum_fiber hEqR h ρ_lin hval_lin]; exact hne_lin
    obtain ⟨ρ₀, hρ₀_fib, hρ₀_wt⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
    obtain ⟨hρ₀_run, _⟩ := Finset.mem_filter.mp hρ₀_fib
    obtain ⟨hρ₀_val, hρ₀_y, hρ₀_tg⟩ := (PreRun.mem_runsFor A.rules _ _ _).mp hρ₀_run
    have hρ₀_acc : A.IsAcceptingRun ρ₀ := (isAcceptingRun_iff A ρ₀).mpr
      ⟨hρ₀_val, hρ₀_wt, hρ₀_tg ▸ (mem_linearize_final_iff A bot hEqR h _).mp hfin_lin⟩
    have hρ₀_mem : ρ₀ ∈ A.acceptingRuns t :=
      (mem_acceptingRuns A t ρ₀).mpr ⟨hρ₀_acc, hρ₀_y.trans hy_lin⟩
    rw [series_eq_sum_acceptingRuns, acceptingRuns_eq_singleton hunamb hρ₀_mem,
      Finset.sum_singleton]
    refine Finset.sum_eq_single ρ₀ ?_ (fun hnot ↦ False.elim (hnot hρ₀_fib))
    intro ρ hρ_fib hne₀
    by_contra hwt_ne
    obtain ⟨hρ_run, _⟩ := Finset.mem_filter.mp hρ_fib
    obtain ⟨hρ_val, hρ_y, hρ_tg⟩ := (PreRun.mem_runsFor A.rules _ _ _).mp hρ_run
    have hρ_acc : A.IsAcceptingRun ρ := (isAcceptingRun_iff A ρ).mpr
      ⟨hρ_val, hwt_ne, hρ_tg ▸ (mem_linearize_final_iff A bot hEqR h _).mp hfin_lin⟩
    exact hne₀ ((isUnambiguous_iff A).mp hunamb t ρ ρ₀ hρ_acc hρ₀_acc
      (hρ_y.trans hy_lin) (hρ₀_y.trans hy_lin))

/-! ### Lemma `lm:linB-Blin` (`main.tex:766-772`): Interchanging linearization and booleanization -/

/-- Unconditional rule inclusion: every rule of `lin(A, h)^𝔹` belongs to
`linearize(A^𝔹, h)`. -/
theorem linearize_rules_subset_linearize_booleanize [Fintype Γ] [DecidableEq Γ] [DecidableEq Q]
    [DecidableEq S] (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) (h : ℕ) :
    ((A.linearize bot hEqR h).toTAHom (isWTG_linearize A bot hEqR h)).rules ⊆
      ((A.booleanize bot hEqR).linearize h).rules := by
  intro r' hr'
  rw [toTAHom_rules, mem_linearize_rules_iff] at hr'
  obtain ⟨r, hr, hr_ne, f, hf, rfl⟩ := hr'
  rw [TAHom.mem_linearize_rules_iff]
  refine ⟨booleanizeRule bot r hr_ne,
    (mem_booleanize_rules_iff A bot hEqR _).mpr ⟨r, hr, hr_ne, rfl⟩,
    fun p hp ↦ f p (by rwa [constrainedPos_booleanizeRule] at hp), ?_,
    (linRule_eq_taHom_linRule_booleanizeRule bot r hr_ne f).symm⟩
  obtain ⟨hht, heq_f, hwt_f⟩ := (mem_linAdmissible_iff A h r f).mp hf
  rw [TAHom.mem_linAdmissible_iff]
  refine ⟨fun p hp ↦ hht p (by rwa [constrainedPos_booleanizeRule] at hp),
    fun p₁ h₁ p₂ h₂ hrel ↦ heq_f p₁ _ p₂ _ (by rwa [booleanizeRule_equiv] at hrel), ?_⟩
  intro p hpB
  have hp_c : p ∈ r.constrainedPos := by rwa [constrainedPos_booleanizeRule] at hpB
  have hp : p ∈ r.lhs.posVar := r.constrainedPos_subset_posVar hp_c
  obtain ⟨p₀, ⟨hp₀_cls, hp₀_ne⟩, _⟩ := hEqR.unique_non_sink r hr hr_ne p hp
  obtain ⟨hp₀, hrel₀⟩ := (r.mem_equivClass_iff p p₀).mp hp₀_cls
  have hp₀_c : p₀ ∈ r.constrainedPos := by
    by_cases h0 : p₀ = p
    · subst h0; exact hp_c
    · exact (Rule.mem_constrainedPos_iff r p₀).mpr ⟨hp₀, p, hp, Ne.symm h0, r.equiv_symm p p₀ hrel₀⟩
  have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p₀).mp hp₀
  cases hv₀ : r.lhs.varAt p₀ with
  | none => rw [hv₀] at hsome; cases hsome
  | some q₀ =>
    have hq₀_ne : q₀ ≠ bot := fun hb ↦ hp₀_ne (hv₀.trans (congrArg some hb))
    rw [booleanizeRule_lhs_varAt hEqR hr hr_ne hp hp₀_cls hq₀_ne hv₀]
    dsimp only
    have hwt₀ := hwt_f p₀ hp₀_c
    rw [hv₀] at hwt₀; dsimp only at hwt₀
    rw [wtState_eq_sum] at hwt₀
    obtain ⟨τ, hτ_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwt₀
    obtain ⟨hτ_val, hτ_y, hτ_tg⟩ := (PreRun.mem_runsFor A.rules _ q₀ τ).mp hτ_mem
    rw [stateLanguage_booleanize]
    exact ⟨τ, hτ_val, hτ_y.trans (heq_f p hp_c p₀ hp₀_c hrel₀).symm, hτ_tg⟩

/-- Helper turning a pointwise non-vanishing property `∃ τ valid → wtState ≠ 0` into literal
automaton equality `lin(A, h)^𝔹 = linearize(A^𝔹, h)`. -/
private theorem toTAHom_linearize_eq_of_wtState_ne_zero
    [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hzd : A.AvoidsZeroDivisors) (h : ℕ)
    (hwt_ne : ∀ (q : Q), q ≠ bot → ∀ (u : GroundTree rk),
      (∃ τ : PreRun rk Q, PreRun.IsValidRun A.rules τ ∧ τ.yield = u ∧ τ.target = q) →
      A.wtState q u ≠ 0) :
    (A.linearize bot hEqR h).toTAHom (isWTG_linearize A bot hEqR h) =
      (A.booleanize bot hEqR).linearize h := by
  have hfin : ((A.linearize bot hEqR h).toTAHom (isWTG_linearize A bot hEqR h)).final =
      ((A.booleanize bot hEqR).linearize h).final := by
    ext q
    rw [toTAHom_final, mem_linearize_final_iff, TAHom.linearize_final, mem_booleanize_final_iff]
  have hrules : ((A.linearize bot hEqR h).toTAHom (isWTG_linearize A bot hEqR h)).rules =
      ((A.booleanize bot hEqR).linearize h).rules := by
    refine Finset.Subset.antisymm (linearize_rules_subset_linearize_booleanize A bot hEqR h) ?_
    intro r' hr'
    obtain ⟨rB, hrB, fB, hfB, rfl⟩ := (TAHom.mem_linearize_rules_iff _ h r').mp hr'
    obtain ⟨r, hr, hr_ne, rfl⟩ := (mem_booleanize_rules_iff A bot hEqR rB).mp hrB
    obtain ⟨hht, heq_f, hlang_f⟩ := (TAHom.mem_linAdmissible_iff _ h _ fB).mp hfB
    let f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk :=
      fun p hp ↦ fB p (by rwa [constrainedPos_booleanizeRule])
    rw [toTAHom_rules, mem_linearize_rules_iff]
    refine ⟨r, hr, hr_ne, f, ?_, linRule_eq_taHom_linRule_booleanizeRule bot r hr_ne f⟩
    rw [mem_linAdmissible_iff]
    refine ⟨fun p hp ↦ hht p (by rwa [constrainedPos_booleanizeRule]),
      fun p₁ h₁ p₂ h₂ hrel ↦ heq_f p₁ _ p₂ _ (by rwa [booleanizeRule_equiv]), ?_⟩
    intro p hp_c
    have hp : p ∈ r.lhs.posVar := r.constrainedPos_subset_posVar hp_c
    have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp
    cases hvp : r.lhs.varAt p with
    | none => rw [hvp] at hsome; cases hsome
    | some qp =>
      dsimp only
      rcases eq_or_ne qp bot with rfl | hqp_ne
      · rw [wtState_bot hEqR]
        have hsink_ne : A.runWeight (sinkRun qp (f p hp_c)) ≠ 0 :=
          (avoidsZeroDivisors_iff A).mp hzd _ (isValidRun_sinkRun hEqR _)
        rwa [runWeight_sinkRun hEqR] at hsink_ne
      · have hpB : p ∈ (booleanizeRule bot r hr_ne).constrainedPos := by
          rw [constrainedPos_booleanizeRule]; exact hp_c
        have hst := hlang_f p hpB
        rw [booleanizeRule_lhs_varAt hEqR hr hr_ne hp
          ((r.mem_equivClass_iff p p).mpr ⟨hp, r.equiv_refl p hp⟩) hqp_ne hvp] at hst
        dsimp only at hst
        rw [stateLanguage_booleanize] at hst
        exact hwt_ne qp hqp_ne (f p hp_c) hst
  cases hA : (A.linearize bot hEqR h).toTAHom (isWTG_linearize A bot hEqR h)
  cases hB : (A.booleanize bot hEqR).linearize h
  rw [hA, hB] at hfin hrules
  dsimp only at hfin hrules
  subst hfin hrules; rfl

/-- Sharp Lemma `lm:linB-Blin` (`main.tex:766-772`) over a zero-sum free commutative semiring:
`lin(A, h)^𝔹 = linearize(A^𝔹, h)` literally as `TAHom` automata. -/
theorem toTAHom_linearize_eq_linearize_booleanize_of_zeroSumFree
    [Subsingleton (AddUnits S)] [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hzd : A.AvoidsZeroDivisors) (h : ℕ) :
    (A.linearize bot hEqR h).toTAHom (isWTG_linearize A bot hEqR h) =
      (A.booleanize bot hEqR).linearize h := by
  refine toTAHom_linearize_eq_of_wtState_ne_zero A bot hEqR hzd h ?_
  rintro q _ u ⟨τ, hτ_val, hτ_y, hτ_tg⟩ hzero
  rw [wtState_eq_sum] at hzero
  have hτ_mem : τ ∈ PreRun.runsFor A.rules u q :=
    (PreRun.mem_runsFor A.rules u q τ).mpr ⟨hτ_val, hτ_y, hτ_tg⟩
  exact (avoidsZeroDivisors_iff A).mp hzd τ hτ_val
    ((finset_sum_eq_zero_iff_of_zeroSumFree _ A.runWeight).mp hzero τ hτ_mem)

/-- Sharp Lemma `lm:linB-Blin` (`main.tex:766-772`) over an arbitrary commutative semiring `S`
when every non-sink state of `A` is co-accessible (trim): `lin(A, h)^𝔹 = linearize(A^𝔹, h)`
literally as `TAHom` automata. -/
theorem toTAHom_linearize_eq_linearize_booleanize_of_coAccessible
    [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hzd : A.AvoidsZeroDivisors) (hunamb : A.IsUnambiguous)
    (hcoacc : ∀ q : Q, q ≠ bot → Nonempty (A.AcceptingContext q)) (h : ℕ) :
    (A.linearize bot hEqR h).toTAHom (isWTG_linearize A bot hEqR h) =
      (A.booleanize bot hEqR).linearize h := by
  refine toTAHom_linearize_eq_of_wtState_ne_zero A bot hEqR hzd h ?_
  rintro q hq_ne u ⟨τ, hτ_val, hτ_y, hτ_tg⟩
  obtain ⟨C⟩ := hcoacc q hq_ne
  have hne := (C.wtState_eq_runWeight hzd hunamb hτ_val hτ_tg).2
  rwa [hτ_y] at hne

/-- Unconditional language-level Lemma `lm:linB-Blin` (`main.tex:766-772`, `790-792`): for every
unambiguous, eq-restricted, zero-divisor-free `WTAh` `A` over any commutative semiring `S`
(neither zero-sum freeness nor trimness required), `lin(A, h)^𝔹` and `linearize(A^𝔹, h)` recognize
the exact same tree language. -/
theorem language_toTAHom_linearize_eq_language_linearize_booleanize
    [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hzd : A.AvoidsZeroDivisors) (hunamb : A.IsUnambiguous) (h : ℕ) :
    ((A.linearize bot hEqR h).toTAHom (isWTG_linearize A bot hEqR h)).language =
      ((A.booleanize bot hEqR).linearize h).language := by
  ext t
  rw [TAHom.mem_language_iff_exists_run, TAHom.mem_language_iff_exists_run]
  constructor
  · rintro ⟨ρ, hval, hy, hfin⟩
    rw [toTAHom_rules] at hval
    rw [toTAHom_final] at hfin
    have hsub := linearize_rules_subset_linearize_booleanize A bot hEqR h
    rw [toTAHom_rules] at hsub
    refine ⟨ρ, isValidRun_mono hsub hval, hy, ?_⟩
    rw [TAHom.linearize_final, mem_booleanize_final_iff]
    exact (mem_linearize_final_iff A bot hEqR h _).mp hfin
  · rintro ⟨ρ, hval, hy, hfin⟩
    rw [TAHom.linearize_final, mem_booleanize_final_iff] at hfin
    have haux : ∀ ρL : PreRun rk { q : Q // q ≠ bot },
        PreRun.IsValidRun ((A.booleanize bot hEqR).linearize h).rules ρL →
        A.AcceptingContext ρL.target.1 →
        PreRun.IsValidRun (A.linearize bot hEqR h).rules ρL := by
      intro ρL
      induction ρL with
      | mk rL subL ih =>
        intro hvalL C
        have hmkL := (PreRun.isValidRun_mk _ rL subL).mp hvalL
        obtain ⟨rB, hrB, fB, hfB, rfl⟩ := (TAHom.mem_linearize_rules_iff _ h rL).mp hmkL.1
        obtain ⟨r, hr, hr_ne, rfl⟩ := (mem_booleanize_rules_iff A bot hEqR rB).mp hrB
        obtain ⟨hht, heq_f, hlang_f⟩ := (TAHom.mem_linAdmissible_iff _ h _ fB).mp hfB
        let f : (p : Pos) → p ∈ r.constrainedPos → GroundTree rk :=
          fun p hp ↦ fB p (by rwa [constrainedPos_booleanizeRule])
        have hrule_eq : linRule bot r hr_ne f = TAHom.linRule (booleanizeRule bot r hr_ne) fB :=
          linRule_eq_taHom_linRule_booleanizeRule bot r hr_ne f
        have hpos_L : (TAHom.linRule (booleanizeRule bot r hr_ne) fB).lhs.posVar =
            r.lhs.posVar.filter (· ∉ r.constrainedPos) := by
          rw [← hrule_eq, linRule_lhs_posVar]
        have hsubA : ∀ p (hp : p ∈ r.lhs.posVar),
            ∃ τp : PreRun rk Q,
              PreRun.IsValidRun A.rules τp ∧
              r.lhs.varAt p = some τp.target ∧
              (∀ hc : p ∈ r.constrainedPos, τp.yield = f p hc) := by
          intro p hp
          by_cases hc : p ∈ r.constrainedPos
          · have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp
            cases hvp : r.lhs.varAt p with
            | none => rw [hvp] at hsome; cases hsome
            | some qp =>
              rcases eq_or_ne qp bot with rfl | hqp_ne
              · exact ⟨sinkRun qp (f p hc), isValidRun_sinkRun hEqR _, by rw [target_sinkRun],
                  fun _ ↦ yield_sinkRun qp _⟩
              · have hpB : p ∈ (booleanizeRule bot r hr_ne).constrainedPos := by
                  rw [constrainedPos_booleanizeRule]; exact hc
                have hst := hlang_f p hpB
                rw [booleanizeRule_lhs_varAt hEqR hr hr_ne hp
                  ((r.mem_equivClass_iff p p).mpr ⟨hp, r.equiv_refl p hp⟩) hqp_ne hvp] at hst
                dsimp only at hst
                rw [stateLanguage_booleanize] at hst
                obtain ⟨τp, hv, hy', ht⟩ := hst
                exact ⟨τp, hv, congrArg some ht.symm, fun _ ↦ hy'⟩
          · have hp_u : p ∈ (TAHom.linRule (booleanizeRule bot r hr_ne) fB).lhs.posVar := by
              rw [hpos_L]; exact Finset.mem_filter.mpr ⟨hp, hc⟩
            have hst_B : (subL p hp_u).yield ∈
                (A.booleanize bot hEqR).stateLanguage (subL p hp_u).target :=
              TAHom.stateLanguage_linearize_subset _ h _
                ((TAHom.mem_stateLanguage_iff _ _ _).mpr ⟨subL p hp_u, hmkL.2.2.2 p hp_u, rfl, rfl⟩)
            rw [stateLanguage_booleanize] at hst_B
            obtain ⟨τp, hv, _, ht⟩ := hst_B
            have hvL := hmkL.2.1 p hp_u
            rw [← hrule_eq, linRule_lhs_varAt] at hvL
            simp only [hp, hc, not_false_eq_true, and_self, ↓reduceIte] at hvL
            have hvar : r.lhs.varAt p = some τp.target := by
              rw [← booleanizeRule_varAt_of_unconstrained hEqR hr hr_ne hp hc, hvL,
                Option.map_some, ht]
            exact ⟨τp, hv, hvar, fun h' ↦ False.elim (hc h')⟩
        let subA : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦ (hsubA p hp).choose
        have hvalA : PreRun.IsValidRun A.rules (PreRun.mk r subA) := by
          rw [PreRun.isValidRun_mk]
          refine ⟨hr, fun p hp ↦ (hsubA p hp).choose_spec.2.1,
            fun _ hp₁ _ hp₂ hrel ↦ eq_yield_of_constrained r f
              (fun p₁ h₁ p₂ h₂ hr' ↦ heq_f p₁ (by rwa [constrainedPos_booleanizeRule])
                p₂ (by rwa [constrainedPos_booleanizeRule]) (by rwa [booleanizeRule_equiv]))
              (fun p hp ↦ (subA p hp).yield) (fun p hp hc ↦ (hsubA p hp).choose_spec.2.2 hc)
              hp₁ hp₂ hrel,
            fun p hp ↦ (hsubA p hp).choose_spec.1⟩
        have htgC : (PreRun.mk (TAHom.linRule (booleanizeRule bot r hr_ne) fB) subL).target.1 =
            r.target := by
          rw [PreRun.target_mk, TAHom.linRule_target, booleanizeRule_target]
        let C_r : A.AcceptingContext r.target := htgC ▸ C
        have hf_adm : f ∈ linAdmissible A h r := by
          rw [mem_linAdmissible_iff]
          refine ⟨fun p hp ↦ hht p (by rwa [constrainedPos_booleanizeRule]),
            fun p₁ h₁ p₂ h₂ hrel ↦ heq_f p₁ _ p₂ _ (by rwa [booleanizeRule_equiv]), ?_⟩
          intro p hp_c
          have hp : p ∈ r.lhs.posVar := r.constrainedPos_subset_posVar hp_c
          have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp
          cases hvp : r.lhs.varAt p with
          | none => rw [hvp] at hsome; cases hsome
          | some qp =>
            dsimp only
            rcases eq_or_ne qp bot with rfl | hqp_ne
            · rw [wtState_bot hEqR]
              have hsink_ne :=
                (avoidsZeroDivisors_iff A).mp hzd _ (isValidRun_sinkRun hEqR (f p hp_c))
              rwa [runWeight_sinkRun hEqR] at hsink_ne
            · let Cp : A.AcceptingContext qp :=
                AcceptingContext.stepOfRule hEqR hvalA hr_ne C_r hp hqp_ne hvp
              have htg_p : (subA p hp).target = qp :=
                Option.some.inj ((hsubA p hp).choose_spec.2.1.symm.trans hvp)
              have hne_wt :=
                (Cp.wtState_eq_runWeight hzd hunamb (hsubA p hp).choose_spec.1 htg_p).2
              rwa [(hsubA p hp).choose_spec.2.2 hp_c] at hne_wt
        rw [PreRun.isValidRun_mk]
        refine ⟨(mem_linearize_rules_iff A bot hEqR h _).mpr ⟨r, hr, hr_ne, f, hf_adm, hrule_eq⟩,
          hmkL.2.1, hmkL.2.2.1, ?_⟩
        intro p hp_u
        have hp_filt : p ∈ r.lhs.posVar ∧ p ∉ r.constrainedPos := by
          rw [hpos_L] at hp_u; exact Finset.mem_filter.mp hp_u
        have hvL := hmkL.2.1 p hp_u
        rw [← hrule_eq, linRule_lhs_varAt] at hvL
        simp only [hp_filt.1, hp_filt.2, not_false_eq_true, and_self, ↓reduceIte] at hvL
        have hvar_p : r.lhs.varAt p = some (subL p hp_u).target.1 := by
          rw [← booleanizeRule_varAt_of_unconstrained hEqR hr hr_ne hp_filt.1 hp_filt.2, hvL,
            Option.map_some]
        let Cp : A.AcceptingContext (subL p hp_u).target.1 :=
          AcceptingContext.stepOfRule hEqR hvalA hr_ne C_r hp_filt.1 (subL p hp_u).target.2 hvar_p
        exact ih p hp_u (hmkL.2.2.2 p hp_u) Cp
    refine ⟨ρ, ?_, hy, ?_⟩
    · rw [toTAHom_rules]; exact haux ρ hval (AcceptingContext.ofFinal hfin)
    · rw [toTAHom_final, mem_linearize_final_iff]; exact hfin

/-- Over any commutative semiring `S`, for an unambiguous eq-restricted zero-divisor-free `WTAh`
`A`, `Function.support (A.linearize bot hEqR h).series` equals
`((A.booleanize bot hEqR).linearize h).language`. -/
theorem support_series_linearize_eq_language_linearize_booleanize
    [Fintype Γ] [DecidableEq Γ] [DecidableEq Q] [DecidableEq S]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hzd : A.AvoidsZeroDivisors) (hunamb : A.IsUnambiguous) (h : ℕ) :
    Function.support (A.linearize bot hEqR h).series =
      ((A.booleanize bot hEqR).linearize h).language := by
  classical
  rw [← language_toTAHom_linearize_eq_language_linearize_booleanize A bot hEqR hzd hunamb h]
  ext t
  rw [Function.mem_support, TAHom.mem_language_iff_exists_run, toTAHom_rules, toTAHom_final]
  constructor
  · intro hne
    rw [series_eq_sum_acceptingRuns] at hne
    obtain ⟨ρ, hρ_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hacc, hy⟩ := (mem_acceptingRuns _ t ρ).mp hρ_mem
    obtain ⟨hval, _, hfin⟩ := (isAcceptingRun_iff _ ρ).mp hacc
    exact ⟨ρ, hval, hy, hfin⟩
  · rintro ⟨ρ_lin, hval_lin, hy_lin, hfin_lin⟩
    have hex_sim : ∀ ρL : PreRun rk { q : Q // q ≠ bot },
        PreRun.IsValidRun (A.linearize bot hEqR h).rules ρL →
        ∃ ρ : PreRun rk Q,
          PreRun.IsValidRun A.rules ρ ∧ ρ.yield = ρL.yield ∧ ρ.target = ρL.target.1 ∧
          SimulatesRun A bot h ρL ρ := by
      intro ρL
      induction ρL with
      | mk rL subL ih =>
        intro hvalL
        have hmkL := (PreRun.isValidRun_mk _ rL subL).mp hvalL
        obtain ⟨r, hr, hr_ne, f, hf, rfl⟩ := (mem_linearize_rules_iff A bot hEqR h rL).mp hmkL.1
        obtain ⟨_, heq_f, hwt_f⟩ := (mem_linAdmissible_iff A h r f).mp hf
        have hsub : ∀ p (hp : p ∈ r.lhs.posVar),
            ∃ τp : PreRun rk Q,
              PreRun.IsValidRun A.rules τp ∧
              r.lhs.varAt p = some τp.target ∧
              (∀ hc : p ∈ r.constrainedPos, τp.yield = f p hc) ∧
              (∀ hp' : p ∈ (linRule bot r hr_ne f).lhs.posVar,
                τp.yield = (subL p hp').yield ∧ SimulatesRun A bot h (subL p hp') τp) := by
          intro p hp
          by_cases hc : p ∈ r.constrainedPos
          · have hwt := hwt_f p hc
            cases hvp : r.lhs.varAt p with
            | none => rw [hvp] at hwt; cases hwt
            | some qp =>
              rw [hvp] at hwt; dsimp only at hwt
              rw [wtState_eq_sum] at hwt
              obtain ⟨τp, hτp_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwt
              obtain ⟨hv, hy', ht⟩ := (PreRun.mem_runsFor A.rules _ qp τp).mp hτp_mem
              refine ⟨τp, hv, congrArg some ht.symm, fun _ ↦ hy', fun hp' ↦ ?_⟩
              rw [linRule_lhs_posVar] at hp'
              exact False.elim ((Finset.mem_filter.mp hp').2 hc)
          · have hp' : p ∈ (linRule bot r hr_ne f).lhs.posVar := by
              rw [linRule_lhs_posVar]; exact Finset.mem_filter.mpr ⟨hp, hc⟩
            obtain ⟨τp, hv, hy', ht, hsim⟩ := ih p hp' (hmkL.2.2.2 p hp')
            have hvL := hmkL.2.1 p hp'
            rw [linRule_lhs_varAt] at hvL
            simp only [hp, hc, not_false_eq_true, and_self, ↓reduceIte] at hvL
            have hvar : r.lhs.varAt p = some τp.target := by
              rw [← booleanizeRule_varAt_of_unconstrained hEqR hr hr_ne hp hc, hvL,
                Option.map_some, ht]
            exact ⟨τp, hv, hvar, fun h' ↦ False.elim (hc h'), fun _ ↦ ⟨hy', hsim⟩⟩
        let subA : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦ (hsub p hp).choose
        refine ⟨PreRun.mk r subA, ?_, ?_,
          by rw [PreRun.target_mk, PreRun.target_mk, linRule_target], ?_⟩
        · rw [PreRun.isValidRun_mk]
          refine ⟨hr, fun p hp ↦ (hsub p hp).choose_spec.2.1,
            fun _ hp₁ _ hp₂ hrel ↦ eq_yield_of_constrained r f heq_f
              (fun p hp ↦ (subA p hp).yield) (fun p hp hc ↦ (hsub p hp).choose_spec.2.2.1 hc)
              hp₁ hp₂ hrel,
            fun p hp ↦ (hsub p hp).choose_spec.1⟩
        · rw [PreRun.yield_mk, PreRun.yield_mk]
          symm
          exact yield_linRule_eq bot r hr_ne f _ _
            (fun p hp hc ↦ (hsub p hp).choose_spec.2.2.1 hc)
            (fun p hp hp' _ ↦ ((hsub p hp).choose_spec.2.2.2 hp').1.symm)
        · have hf_eq : (fun p (hp : p ∈ r.constrainedPos) ↦
              (subA p (r.constrainedPos_subset_posVar hp)).yield) = f := by
            funext p hp; exact (hsub p (r.constrainedPos_subset_posVar hp)).choose_spec.2.2.1 hp
          refine ⟨hr, hr_ne, ?_, ?_, ?_⟩
          · simpa only [hf_eq] using hf
          · simp only [hf_eq]
          · intro p hp_lin hp_r; exact ((hsub p hp_r).choose_spec.2.2.2 hp_lin).2
    obtain ⟨ρ₀, hρ₀_val, hρ₀_y, hρ₀_tg, hρ₀_sim⟩ := hex_sim ρ_lin hval_lin
    have hρ₀_wt : A.runWeight ρ₀ ≠ 0 := (avoidsZeroDivisors_iff A).mp hzd ρ₀ hρ₀_val
    have hρ₀_fin : ρ₀.target ∈ A.final :=
      hρ₀_tg ▸ (mem_linearize_final_iff A bot hEqR h _).mp hfin_lin
    have hρ₀_acc : A.IsAcceptingRun ρ₀ :=
      (isAcceptingRun_iff A ρ₀).mpr ⟨hρ₀_val, hρ₀_wt, hρ₀_fin⟩
    have hwt_lin : (A.linearize bot hEqR h).runWeight ρ_lin = A.runWeight ρ₀ := by
      rw [runWeight_linearize_eq_sum_fiber hEqR h ρ_lin hval_lin]
      have hρ₀_fib : ρ₀ ∈ @Finset.filter _ (SimulatesRun A bot h ρ_lin) (Classical.decPred _)
          (PreRun.runsFor A.rules ρ_lin.yield ρ_lin.target.1) :=
        Finset.mem_filter.mpr ⟨(PreRun.mem_runsFor A.rules _ _ _).mpr ⟨hρ₀_val, hρ₀_y, hρ₀_tg⟩,
          hρ₀_sim⟩
      refine Finset.sum_eq_single ρ₀ ?_ (fun hnot ↦ False.elim (hnot hρ₀_fib))
      intro ρ hρ_fib hne₀
      by_contra hwt_ne
      obtain ⟨hρ_run, _⟩ := Finset.mem_filter.mp hρ_fib
      obtain ⟨hρ_val, hρ_y, hρ_tg⟩ := (PreRun.mem_runsFor A.rules _ _ _).mp hρ_run
      have hρ_fin : ρ.target ∈ A.final :=
        hρ_tg ▸ (mem_linearize_final_iff A bot hEqR h _).mp hfin_lin
      have hρ_acc : A.IsAcceptingRun ρ := (isAcceptingRun_iff A ρ).mpr ⟨hρ_val, hwt_ne, hρ_fin⟩
      exact hne₀ ((isUnambiguous_iff A).mp hunamb t ρ ρ₀ hρ_acc hρ₀_acc
        (hρ_y.trans hy_lin) (hρ₀_y.trans hy_lin))
    have hacc_lin : (A.linearize bot hEqR h).IsAcceptingRun ρ_lin :=
      (isAcceptingRun_iff _ ρ_lin).mpr ⟨hval_lin, hwt_lin ▸ hρ₀_wt, hfin_lin⟩
    have hmem_lin : ρ_lin ∈ (A.linearize bot hEqR h).acceptingRuns t :=
      (mem_acceptingRuns _ t ρ_lin).mpr ⟨hacc_lin, hy_lin⟩
    rw [series_eq_sum_acceptingRuns,
      acceptingRuns_eq_singleton (isUnambiguous_linearize hEqR h hunamb) hmem_lin,
      Finset.sum_singleton, hwt_lin]
    exact hρ₀_wt

end WTAh

end

end Papers.arxiv_2309_02761
