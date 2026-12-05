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

public import Papers.arxiv_2309_02761.WTAh
import Papers.arxiv_2309_02761.ZeroDivisors

/-!
# Booleanization of Eq-Restricted `WTAh` and Classical `WTA`

This file formalizes Lemma `lm:booleanization` (`main.tex:642-665`) of Andreea-Teodora Nász,
*Solving the Weighted HOM-Problem With the Help of Unambiguity* (`arXiv:2309.02761`), together
with the accepting-context uniqueness machinery needed for unambiguity preservation and
linearization equivalence.

## Main definitions

* `Papers.arxiv_2309_02761.RankedTree.posVarList`: computable list of variable positions of a
  ranked tree.
* `Papers.arxiv_2309_02761.WTAh.booleanizeRule`: computable replacement of sink occurrences by
  the unique non-sink state in each `E`-equivalence class.
* `Papers.arxiv_2309_02761.WTAh.booleanize`: computable booleanization
  `A^𝔹 : TAHom rk {q // q ≠ bot}` of an eq-restricted `WTAh`.
* `Papers.arxiv_2309_02761.WTAh.toTAHom`: computable underlying unweighted automaton of a `WTG`
  or `WTA`.
* `Papers.arxiv_2309_02761.WTAh.AcceptingContext`: injective yield-extensional embedding of
  valid subruns targeting a state `q` into valid runs targeting `A.final`.

## Main results

* `Papers.arxiv_2309_02761.WTAh.stateLanguage_booleanize`: exact state-language characterization
  of `A^𝔹`.
* `Papers.arxiv_2309_02761.WTAh.isUnambiguous_booleanize`: `A^𝔹` is unambiguous whenever `A` is
  unambiguous and avoids zero-divisors.
* `Papers.arxiv_2309_02761.WTAh.language_booleanize`: computable Lemma `lm:booleanization`
  (`(A.booleanize bot hEqR).language = Function.support A.series`).
* `Papers.arxiv_2309_02761.WTAh.exists_taHom_booleanize`: unconditional Lemma `lm:booleanization`
  combining `removeZeroDivisors_eqRestricted` and `booleanize`.
* `Papers.arxiv_2309_02761.WTAh.exists_ta_booleanize_of_isWTA`: classical `WTA → TA` part of
  Lemma `lm:booleanization` (`main.tex:647-648`).
* `Papers.arxiv_2309_02761.isRegular_support_of_isRegularSeries`: forward direction of
  Theorem `thm:regularity` over zero-sum free commutative semirings.

## References

* Andreea-Teodora Nász, *Solving the Weighted HOM-Problem With the Help of Unambiguity*,
  EPTCS 386 (AFL 2023), `arXiv:2309.02761`, Lemma `lm:booleanization`.
-/

namespace Papers.arxiv_2309_02761

public section

universe u v w

/-! ### Zero-sum free semiring helper -/

/-- In a zero-sum free additive commutative monoid (`Subsingleton (AddUnits S)`), a finite sum
vanishes iff every summand vanishes. -/
theorem finset_sum_eq_zero_iff_of_zeroSumFree {S : Type w} [AddCommMonoid S]
    [Subsingleton (AddUnits S)] {ι : Type*} (s : Finset ι) (f : ι → S) :
    ∑ x ∈ s, f x = 0 ↔ ∀ x ∈ s, f x = 0 := by
  classical
  have hadd : ∀ a b : S, a + b = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    let u : AddUnits S := ⟨a, b, h, add_comm a b ▸ h⟩
    have hu : u = 0 := Subsingleton.elim u 0
    have ha : a = 0 := congrArg AddUnits.val hu
    exact ⟨ha, by simpa [ha] using h⟩
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    constructor
    · intro h x hx
      obtain ⟨hfa, hsum⟩ := hadd _ _ h
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact hfa
      · exact ih.mp hsum x hxt
    · intro h
      rw [h a (Finset.mem_insert_self a t), zero_add]
      exact ih.mpr fun x hx ↦ h x (Finset.mem_insert_of_mem hx)

/-! ### Computable variable-position list -/

namespace RankedTree

variable {Γ : Type u} {rk : Γ → ℕ} {Z Z' : Type*}

/-- Computable list of all variable positions of a ranked tree. -/
@[expose]
def posVarList : RankedTree rk Z → List Pos
  | .var _ => [[]]
  | .node σ ch => (List.finRange (rk σ)).flatMap fun i ↦ (posVarList (ch i)).map (i.val :: ·)

theorem mem_posVarList_iff : ∀ (t : RankedTree rk Z) (p : Pos), p ∈ t.posVarList ↔ p ∈ t.posVar
  | .var _, p => by simp [posVarList, posVar_var]
  | .node σ ch, p => by
    simp only [posVarList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, posVar_node,
      Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image]
    constructor
    · rintro ⟨i, q, hq, rfl⟩
      exact ⟨i, q, (mem_posVarList_iff (ch i) q).mp hq, rfl⟩
    · rintro ⟨i, q, hq, rfl⟩
      exact ⟨i, q, (mem_posVarList_iff (ch i) q).mpr hq, rfl⟩

end RankedTree

/-! ### Private `substAtVars` variable-renaming helpers -/

private theorem posVar_substAtVars_var {Γ : Type u} {rk : Γ → ℕ} {Z Z' : Type*}
    (t : RankedTree rk Z) (f : Pos → Z') :
    (t.substAtVars (fun p ↦ RankedTree.var (f p))).posVar = t.posVar := by
  induction t generalizing f with
  | var z => simp [RankedTree.substAtVars_var, RankedTree.posVar_var]
  | node σ ch ih =>
    simp only [RankedTree.substAtVars_node, RankedTree.posVar_node]
    congr 1; funext i; rw [ih i (fun p ↦ f (i.val :: p))]

private theorem varAt_substAtVars_var {Γ : Type u} {rk : Γ → ℕ} {Z Z' : Type*}
    (t : RankedTree rk Z) (f : Pos → Z') (p : Pos) :
    (t.substAtVars (fun q ↦ RankedTree.var (f q))).varAt p =
      if p ∈ t.posVar then some (f p) else none := by
  induction t generalizing f p with
  | var z =>
    cases p with
    | nil => simp [RankedTree.substAtVars_var, RankedTree.posVar_var]
    | cons a rest =>
      simp only [RankedTree.substAtVars_var, RankedTree.posVar_var, Finset.mem_singleton,
        List.cons_ne_nil, ↓reduceIte]
      rfl
  | node σ ch ih =>
    cases p with
    | nil => simp [RankedTree.substAtVars_node, RankedTree.posVar_node]
    | cons a rest =>
      simp only [RankedTree.substAtVars_node, RankedTree.varAt_node_cons]
      by_cases ha : a < rk σ
      · simp only [ha, ↓reduceDIte, ih ⟨a, ha⟩ (fun q ↦ f (a :: q)) rest]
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
        simp only [hnot, ↓reduceIte]

private theorem substAtVars_var_not_var {Γ : Type u} {rk : Γ → ℕ} {Z Z' : Type*}
    (t : RankedTree rk Z) (f : Pos → Z') (h : t.isVar = false) :
    (t.substAtVars (fun p ↦ RankedTree.var (f p))).isVar = false := by
  cases t with
  | var _ => simp [RankedTree.isVar_var] at h
  | node σ ch => simp [RankedTree.substAtVars_node, RankedTree.isVar_node]

private theorem substAtVarsDep_eq_yield_inj {Γ : Type u} {rk : Γ → ℕ} {Z : Type*}
    (pat : RankedTree rk Z)
    {f g : (p : Pos) → p ∈ pat.posVar → GroundTree rk}
    (h : pat.substAtVarsDep f = pat.substAtVarsDep g)
    (p : Pos) (hp : p ∈ pat.posVar) :
    f p hp = g p hp := by
  have h1 := RankedTree.subtree_substAtVarsDep_of_mem_posVar (t := pat) (f := f) hp
  have h2 := RankedTree.subtree_substAtVarsDep_of_mem_posVar (t := pat) (f := g) hp
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

/-! ### Computable booleanization of eq-restricted `WTAh` -/

namespace WTAh

variable {S : Type w} [CommSemiring S] {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

/-- Computably look up the unique non-sink state labeling an `E`-equivalent position of `p` in `r`.
Returns `none` if no such position exists. -/
def booleanizeRepState [DecidableEq Q] (bot : Q) (r : Rule rk Q) (p : Pos) :
    Option { q : Q // q ≠ bot } :=
  r.lhs.posVarList.findSome? fun p' ↦
    if (p, p') ∈ r.equiv then
      match r.lhs.varAt p' with
      | some q => if hq : q ≠ bot then some ⟨q, hq⟩ else none
      | none => none
    else none

/-- Computable state placed at position `p` in `booleanizeRule bot r hr_ne`. Falls back to
`⟨r.target, hr_ne⟩` outside `r.lhs.posVar`. -/
def booleanizeState [DecidableEq Q] (bot : Q) (r : Rule rk Q)
    (hr_ne : r.target ≠ bot) (p : Pos) : { q : Q // q ≠ bot } :=
  (booleanizeRepState bot r p).getD ⟨r.target, hr_ne⟩

private theorem findSome?_eq_some_of_unique {α β : Type*} {l : List α} {f : α → Option β}
    {a₀ : α} {b₀ : β} (ha₀ : a₀ ∈ l) (hfa₀ : f a₀ = some b₀)
    (huniq : ∀ a ∈ l, ∀ b, f a = some b → b = b₀) :
    l.findSome? f = some b₀ := by
  induction l with
  | nil => cases ha₀
  | cons x xs ih =>
    simp only [List.findSome?_cons]
    cases hfx : f x with
    | some b =>
      exact congrArg some (huniq x (List.mem_cons_self ..) b hfx)
    | none =>
      have ha₀' : a₀ ∈ xs := by
        rcases List.mem_cons.mp ha₀ with rfl | hmem
        · rw [hfa₀] at hfx; cases hfx
        · exact hmem
      exact ih ha₀' fun a ha b hfa ↦ huniq a (List.mem_cons_of_mem x ha) b hfa

theorem booleanizeRepState_eq_some [DecidableEq Q]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot)
    {r : Rule rk Q} (hr : r ∈ A.rules) (hr_ne : r.target ≠ bot)
    {p p₀ : Pos} (hp : p ∈ r.lhs.posVar)
    (hp₀_cls : p₀ ∈ r.equivClass p) {q₀ : Q} (hq₀ : q₀ ≠ bot)
    (hvar₀ : r.lhs.varAt p₀ = some q₀) :
    booleanizeRepState bot r p = some ⟨q₀, hq₀⟩ := by
  unfold booleanizeRepState
  have hp₀_pos : p₀ ∈ r.lhs.posVar := ((r.mem_equivClass_iff p p₀).mp hp₀_cls).1
  have hrel₀ : (p, p₀) ∈ r.equiv := ((r.mem_equivClass_iff p p₀).mp hp₀_cls).2
  have huniq_spec := hEqR.unique_non_sink r hr hr_ne p hp
  have hp₀_ne : r.lhs.varAt p₀ ≠ some bot := by
    rw [hvar₀]; exact fun h ↦ hq₀ (Option.some.inj h)
  refine findSome?_eq_some_of_unique
    ((RankedTree.mem_posVarList_iff r.lhs p₀).mpr hp₀_pos) ?_ ?_
  · simp [hrel₀, hvar₀, hq₀]
  · intro a ha b hfa
    by_cases hrel : (p, a) ∈ r.equiv
    · simp only [hrel, ↓reduceIte] at hfa
      cases hva : r.lhs.varAt a with
      | none => rw [hva] at hfa; cases hfa
      | some qa =>
        rw [hva] at hfa
        dsimp only at hfa
        split at hfa
        · rename_i hqa
          have ha_pos : a ∈ r.lhs.posVar := (RankedTree.mem_posVarList_iff r.lhs a).mp ha
          have ha_cls : a ∈ r.equivClass p := (r.mem_equivClass_iff p a).mpr ⟨ha_pos, hrel⟩
          have ha_ne : r.lhs.varAt a ≠ some bot := by
            rw [hva]; exact fun h ↦ hqa (Option.some.inj h)
          have ha_eq : a = p₀ :=
            (huniq_spec.unique ⟨ha_cls, ha_ne⟩ ⟨hp₀_cls, hp₀_ne⟩)
          subst ha_eq
          rw [hvar₀] at hva
          have hq_eq : qa = q₀ := Option.some.inj hva.symm
          rw [← Option.some.inj hfa]
          exact Subtype.ext hq_eq
        · cases hfa
    · simp [hrel] at hfa

theorem booleanizeState_eq [DecidableEq Q]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot)
    {r : Rule rk Q} (hr : r ∈ A.rules) (hr_ne : r.target ≠ bot)
    {p p₀ : Pos} (hp : p ∈ r.lhs.posVar)
    (hp₀_cls : p₀ ∈ r.equivClass p) {q₀ : Q} (hq₀ : q₀ ≠ bot)
    (hvar₀ : r.lhs.varAt p₀ = some q₀) :
    booleanizeState bot r hr_ne p = ⟨q₀, hq₀⟩ := by
  unfold booleanizeState
  rw [booleanizeRepState_eq_some hEqR hr hr_ne hp hp₀_cls hq₀ hvar₀]
  rfl

/-- Computable booleanized rule replacing every `bot` occurrence by the unique non-sink state
in its `E`-equivalence class (`main.tex:651-658`). -/
def booleanizeRule [DecidableEq Q] (bot : Q) (r : Rule rk Q)
    (hr_ne : r.target ≠ bot) : Rule rk { q : Q // q ≠ bot } where
  lhs := r.lhs.substAtVars fun p ↦ RankedTree.var (booleanizeState bot r hr_ne p)
  lhs_not_var := substAtVars_var_not_var r.lhs _ r.lhs_not_var
  target := ⟨r.target, hr_ne⟩
  equiv := r.equiv
  equiv_mem := by
    intro e he
    rw [posVar_substAtVars_var]
    exact r.equiv_mem e he
  equiv_refl := by
    intro p hp
    rw [posVar_substAtVars_var] at hp
    exact r.equiv_refl p hp
  equiv_symm := r.equiv_symm
  equiv_trans := r.equiv_trans

theorem booleanizeRule_lhs [DecidableEq Q]
    (bot : Q) (r : Rule rk Q) (hr_ne : r.target ≠ bot) :
    (booleanizeRule bot r hr_ne).lhs =
      r.lhs.substAtVars fun p ↦ RankedTree.var (booleanizeState bot r hr_ne p) := by
  unfold booleanizeRule; rfl

theorem booleanizeRule_lhs_posVar [DecidableEq Q]
    (bot : Q) (r : Rule rk Q) (hr_ne : r.target ≠ bot) :
    (booleanizeRule bot r hr_ne).lhs.posVar = r.lhs.posVar :=
  posVar_substAtVars_var r.lhs _

theorem booleanizeRule_target [DecidableEq Q]
    (bot : Q) (r : Rule rk Q) (hr_ne : r.target ≠ bot) :
    (booleanizeRule bot r hr_ne).target = ⟨r.target, hr_ne⟩ := by
  unfold booleanizeRule; rfl

theorem booleanizeRule_equiv [DecidableEq Q]
    (bot : Q) (r : Rule rk Q) (hr_ne : r.target ≠ bot) :
    (booleanizeRule bot r hr_ne).equiv = r.equiv := by
  unfold booleanizeRule; rfl

theorem booleanizeRule_lhs_varAt [DecidableEq Q]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot)
    {r : Rule rk Q} (hr : r ∈ A.rules) (hr_ne : r.target ≠ bot)
    {p p₀ : Pos} (hp : p ∈ r.lhs.posVar)
    (hp₀_cls : p₀ ∈ r.equivClass p) {q₀ : Q} (hq₀ : q₀ ≠ bot)
    (hvar₀ : r.lhs.varAt p₀ = some q₀) :
    (booleanizeRule bot r hr_ne).lhs.varAt p = some ⟨q₀, hq₀⟩ := by
  dsimp only [booleanizeRule]
  rw [varAt_substAtVars_var]
  simp only [hp, ↓reduceIte,
    booleanizeState_eq hEqR hr hr_ne hp hp₀_cls hq₀ hvar₀]

/-- Computable booleanization `A^𝔹 : TAHom rk {q // q ≠ bot}` of an eq-restricted `WTAh`
(Lemma `lm:booleanization`, `main.tex:651-664`). -/
def booleanize [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) :
    TAHom rk { q : Q // q ≠ bot } where
  final := A.final.attach.image fun q ↦ ⟨q.1, fun hb ↦ hEqR.bot_not_final (hb ▸ q.2)⟩
  rules := (A.rules.filter fun r ↦ r.target ≠ bot).attach.image fun r ↦
    booleanizeRule bot r.1 ((Finset.mem_filter (p := fun r : Rule rk Q ↦ r.target ≠ bot)).mp r.2).2
  hom_cond := by
    intro r' hr' p₁ p₂ hrel
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter] at hr'
    obtain ⟨r, ⟨hr, hr_ne⟩, rfl⟩ := hr'
    have hrel' : (p₁, p₂) ∈ r.equiv := hrel
    have hmem := r.equiv_mem (p₁, p₂) hrel'
    obtain ⟨p₀, ⟨hp₀_cls, hp₀_ne⟩, _⟩ := hEqR.unique_non_sink r hr hr_ne p₁ hmem.1
    have hp₀_pos : p₀ ∈ r.lhs.posVar := ((r.mem_equivClass_iff p₁ p₀).mp hp₀_cls).1
    have hrel₁₀ : (p₁, p₀) ∈ r.equiv := ((r.mem_equivClass_iff p₁ p₀).mp hp₀_cls).2
    have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p₀).mp hp₀_pos
    cases hv₀ : r.lhs.varAt p₀ with
    | none => rw [hv₀] at hsome; cases hsome
    | some q₀ =>
      have hq₀ : q₀ ≠ bot := fun hb ↦ hp₀_ne (hv₀.trans (congrArg some hb))
      have hp₀_cls₂ : p₀ ∈ r.equivClass p₂ :=
        (r.mem_equivClass_iff p₂ p₀).mpr
          ⟨hp₀_pos, r.equiv_trans p₂ p₁ p₀ (r.equiv_symm p₁ p₂ hrel') hrel₁₀⟩
      rw [booleanizeRule_lhs_varAt hEqR hr hr_ne hmem.1 hp₀_cls hq₀ hv₀,
        booleanizeRule_lhs_varAt hEqR hr hr_ne hmem.2 hp₀_cls₂ hq₀ hv₀]

theorem mem_booleanize_final_iff [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) (q : { q : Q // q ≠ bot }) :
    q ∈ (A.booleanize bot hEqR).final ↔ q.1 ∈ A.final := by
  simp only [booleanize, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ by cases heq; exact ha, fun hq ↦ ⟨q.1, hq, Subtype.ext rfl⟩⟩

theorem mem_booleanize_rules_iff [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (r' : Rule rk { q : Q // q ≠ bot }) :
    r' ∈ (A.booleanize bot hEqR).rules ↔
      ∃ (r : Rule rk Q) (_ : r ∈ A.rules) (hr_ne : r.target ≠ bot),
        booleanizeRule bot r hr_ne = r' := by
  simp only [booleanize, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter]
  exact ⟨fun ⟨r, ⟨hr, hr_ne⟩, heq⟩ ↦ ⟨r, hr, hr_ne, heq⟩,
    fun ⟨r, hr, hr_ne, heq⟩ ↦ ⟨r, ⟨hr, hr_ne⟩, heq⟩⟩

/-! ### Run translation between `A` and `A.booleanize` -/

private theorem yield_substAtVars_var_eq {Z Z' : Type*} (pat : RankedTree rk Z) (g : Pos → Z')
    (f₁ : (p : Pos) → p ∈ (pat.substAtVars fun p ↦ RankedTree.var (g p)).posVar → GroundTree rk)
    (f₂ : (p : Pos) → p ∈ pat.posVar → GroundTree rk)
    (h : ∀ p (hp₁ : p ∈ (pat.substAtVars fun p ↦ RankedTree.var (g p)).posVar)
      (hp₂ : p ∈ pat.posVar), f₁ p hp₁ = f₂ p hp₂) :
    (pat.substAtVars fun p ↦ RankedTree.var (g p)).substAtVarsDep f₁ =
      pat.substAtVarsDep f₂ := by
  induction pat generalizing g with
  | var z =>
    simp only [RankedTree.substAtVars_var, RankedTree.substAtVarsDep_var]
    exact h [] (Finset.mem_singleton_self []) (Finset.mem_singleton_self [])
  | node σ ch ih =>
    simp only [RankedTree.substAtVars_node, RankedTree.substAtVarsDep_node]
    exact congrArg (RankedTree.node σ) (funext fun i ↦
      ih i (fun p ↦ g (i.val :: p)) _ _ fun p _ _ ↦ h (i.val :: p) _ _)

/-- Lift a structurally valid run of `A.booleanize bot hEqR` to a structurally valid run of `A`
with the same yield and corresponding target state. -/
theorem exists_validRun_of_booleanize [DecidableEq Γ] [DecidableEq Q]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot) :
    ∀ ρB : PreRun rk { q : Q // q ≠ bot },
      PreRun.IsValidRun (A.booleanize bot hEqR).rules ρB →
      ∃ ρ : PreRun rk Q,
        PreRun.IsValidRun A.rules ρ ∧ ρ.yield = ρB.yield ∧ ρ.target = ρB.target.1 := by
  intro ρB
  induction ρB with
  | mk rB subB ih =>
    intro hvalB
    have hmkB := (PreRun.isValidRun_mk (A.booleanize bot hEqR).rules rB subB).mp hvalB
    obtain ⟨r, hr, hr_ne, rfl⟩ := (mem_booleanize_rules_iff A bot hEqR rB).mp hmkB.1
    have hsub_lift : ∀ p (hp : p ∈ r.lhs.posVar),
        ∃ ρp : PreRun rk Q,
          PreRun.IsValidRun A.rules ρp ∧
          ρp.yield = (subB p (by rw [booleanizeRule_lhs_posVar]; exact hp)).yield ∧
          r.lhs.varAt p = some ρp.target := by
      intro p hp
      have hpB : p ∈ (booleanizeRule bot r hr_ne).lhs.posVar := by
        rw [booleanizeRule_lhs_posVar]; exact hp
      have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r.lhs p).mp hp
      cases hvp : r.lhs.varAt p with
      | none => rw [hvp] at hsome; cases hsome
      | some qp =>
        rcases eq_or_ne qp bot with rfl | hbot
        · exact ⟨sinkRun qp (subB p hpB).yield, isValidRun_sinkRun hEqR _, yield_sinkRun qp _,
            by rw [target_sinkRun]⟩
        · obtain ⟨ρp, hvalp, hyp, htgp⟩ := ih p hpB (hmkB.2.2.2 p hpB)
          have hvpB := booleanizeRule_lhs_varAt hEqR hr hr_ne hp
            ((r.mem_equivClass_iff p p).mpr ⟨hp, r.equiv_refl p hp⟩) hbot hvp
          have htgB : (subB p hpB).target = ⟨qp, hbot⟩ :=
            Option.some.inj ((hmkB.2.1 p hpB).symm.trans hvpB)
          exact ⟨ρp, hvalp, hyp, by rw [htgp, htgB]⟩
    let sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦ (hsub_lift p hp).choose
    refine ⟨PreRun.mk r sub, ?_, ?_, rfl⟩
    · rw [PreRun.isValidRun_mk]
      refine ⟨hr, fun p hp ↦ (hsub_lift p hp).choose_spec.2.2, ?_,
        fun p hp ↦ (hsub_lift p hp).choose_spec.1⟩
      intro p₁ hp₁ p₂ hp₂ hrel
      rw [(hsub_lift p₁ hp₁).choose_spec.2.1, (hsub_lift p₂ hp₂).choose_spec.2.1]
      exact hmkB.2.2.1 p₁ (by rw [booleanizeRule_lhs_posVar]; exact hp₁)
        p₂ (by rw [booleanizeRule_lhs_posVar]; exact hp₂) hrel
    · rw [PreRun.yield_mk, PreRun.yield_mk]
      symm
      exact yield_substAtVars_var_eq r.lhs _ _ _ fun p hp₁ hp₂ ↦
        ((hsub_lift p hp₂).choose_spec.2.1).symm

/-- Project a structurally valid non-sink run of `A` to a structurally valid run of
`A.booleanize bot hEqR` with the same yield and target state. -/
theorem exists_booleanize_of_validRun [DecidableEq Γ] [DecidableEq Q]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot) :
    ∀ ρ : PreRun rk Q,
      PreRun.IsValidRun A.rules ρ →
      ∀ hne : ρ.target ≠ bot,
        ∃ ρB : PreRun rk { q : Q // q ≠ bot },
          PreRun.IsValidRun (A.booleanize bot hEqR).rules ρB ∧
          ρB.yield = ρ.yield ∧ ρB.target = ⟨ρ.target, hne⟩ := by
  intro ρ
  induction ρ with
  | mk r sub ih =>
    intro hval hne
    have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
    have hr_ne : r.target ≠ bot := hne
    have hsub_proj : ∀ p (hp : p ∈ (booleanizeRule bot r hr_ne).lhs.posVar),
        ∃ ρBp : PreRun rk { q : Q // q ≠ bot },
          PreRun.IsValidRun (A.booleanize bot hEqR).rules ρBp ∧
          ρBp.yield = (sub p (by rwa [booleanizeRule_lhs_posVar] at hp)).yield ∧
          (booleanizeRule bot r hr_ne).lhs.varAt p = some ρBp.target := by
      intro p hpB
      have hp : p ∈ r.lhs.posVar := by rwa [booleanizeRule_lhs_posVar] at hpB
      obtain ⟨p₀, ⟨hp₀_cls, hp₀_ne⟩, _⟩ := hEqR.unique_non_sink r hmk.1 hr_ne p hp
      have hp₀_pos : p₀ ∈ r.lhs.posVar := ((r.mem_equivClass_iff p p₀).mp hp₀_cls).1
      have hrel₀ : (p, p₀) ∈ r.equiv := ((r.mem_equivClass_iff p p₀).mp hp₀_cls).2
      have htg₀_ne : (sub p₀ hp₀_pos).target ≠ bot := by
        intro hb; exact hp₀_ne ((hmk.2.1 p₀ hp₀_pos).trans (congrArg some hb))
      obtain ⟨ρBp, hvalBp, hyBp, htgBp⟩ := ih p₀ hp₀_pos (hmk.2.2.2 p₀ hp₀_pos) htg₀_ne
      refine ⟨ρBp, hvalBp, hyBp.trans (hmk.2.2.1 p hp p₀ hp₀_pos hrel₀).symm, ?_⟩
      rw [booleanizeRule_lhs_varAt hEqR hmk.1 hr_ne hp hp₀_cls htg₀_ne (hmk.2.1 p₀ hp₀_pos), htgBp]
    let subB : (p : Pos) → p ∈ (booleanizeRule bot r hr_ne).lhs.posVar →
        PreRun rk { q : Q // q ≠ bot } := fun p hp ↦ (hsub_proj p hp).choose
    refine ⟨PreRun.mk (booleanizeRule bot r hr_ne) subB, ?_, ?_, rfl⟩
    · rw [PreRun.isValidRun_mk]
      refine ⟨(mem_booleanize_rules_iff A bot hEqR _).mpr ⟨r, hmk.1, hr_ne, rfl⟩,
        fun p hp ↦ (hsub_proj p hp).choose_spec.2.2, ?_,
        fun p hp ↦ (hsub_proj p hp).choose_spec.1⟩
      intro p₁ hp₁ p₂ hp₂ hrel
      rw [(hsub_proj p₁ hp₁).choose_spec.2.1, (hsub_proj p₂ hp₂).choose_spec.2.1]
      exact hmk.2.2.1 p₁ (by rwa [booleanizeRule_lhs_posVar] at hp₁)
        p₂ (by rwa [booleanizeRule_lhs_posVar] at hp₂) hrel
    · rw [PreRun.yield_mk, PreRun.yield_mk]
      exact yield_substAtVars_var_eq r.lhs _ _ _ fun p hp₁ _ ↦
        (hsub_proj p hp₁).choose_spec.2.1

/-- State-language characterization of `A.booleanize bot hEqR`: for every non-sink state `q`,
`L_{A^𝔹}(q)` consists of precisely the trees admitting a structurally valid run of `A` to `q`. -/
theorem stateLanguage_booleanize [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) (q : { q : Q // q ≠ bot }) :
    (A.booleanize bot hEqR).stateLanguage q =
      { t | ∃ ρ : PreRun rk Q, PreRun.IsValidRun A.rules ρ ∧ ρ.yield = t ∧ ρ.target = q.1 } := by
  ext t
  rw [TAHom.mem_stateLanguage_iff]
  constructor
  · rintro ⟨ρB, hvalB, hyB, htgB⟩
    obtain ⟨ρ, hval, hy, htg⟩ := exists_validRun_of_booleanize hEqR ρB hvalB
    exact ⟨ρ, hval, hy.trans hyB, htg.trans (congrArg Subtype.val htgB)⟩
  · rintro ⟨ρ, hval, hy, htg⟩
    obtain ⟨ρB, hvalB, hyB, htgB⟩ :=
      exists_booleanize_of_validRun hEqR ρ hval (htg ▸ q.2)
    exact ⟨ρB, hvalB, hyB.trans hy, htgB.trans (Subtype.ext htg)⟩

/-- Unconditional language characterization of `A.booleanize bot hEqR` in terms of structurally
valid runs of `A` targeting `A.final`. -/
theorem language_booleanize_eq_exists_validRun [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot) :
    (A.booleanize bot hEqR).language =
      { t | ∃ ρ : PreRun rk Q,
        PreRun.IsValidRun A.rules ρ ∧ ρ.yield = t ∧ ρ.target ∈ A.final } := by
  ext t
  rw [TAHom.mem_language_iff]
  constructor
  · rintro ⟨q, hfin, ht⟩
    rw [stateLanguage_booleanize] at ht
    obtain ⟨ρ, hval, hy, htg⟩ := ht
    exact ⟨ρ, hval, hy, htg ▸ (mem_booleanize_final_iff A bot hEqR q).mp hfin⟩
  · rintro ⟨ρ, hval, hy, hfin⟩
    have hne : ρ.target ≠ bot := fun hb ↦ hEqR.bot_not_final (hb ▸ hfin)
    refine ⟨⟨ρ.target, hne⟩, (mem_booleanize_final_iff A bot hEqR _).mpr hfin, ?_⟩
    rw [stateLanguage_booleanize]
    exact ⟨ρ, hval, hy, rfl⟩

/-! ### Accepting contexts and unambiguity preservation -/

/-- An accepting context for state `q` in `A`: an injective, yield-extensional map sending every
structurally valid run of `A` targeting `q` to a structurally valid run of `A` targeting
`A.final`. -/
structure AcceptingContext (A : WTAh S rk Q) (q : Q) where
  /-- Plugging a valid subrun targeting `q` into the surrounding context. -/
  apply : { ρ : PreRun rk Q // PreRun.IsValidRun A.rules ρ ∧ ρ.target = q } → PreRun rk Q
  /-- The resulting run is structurally valid in `A`. -/
  valid : ∀ τ, PreRun.IsValidRun A.rules (apply τ)
  /-- The resulting run targets a final state of `A`. -/
  final : ∀ τ, (apply τ).target ∈ A.final
  /-- Different subruns produce different complete runs. -/
  injective : Function.Injective apply
  /-- Equal subrun yields produce equal complete-run yields. -/
  yield_congr : ∀ τ₁ τ₂, τ₁.1.yield = τ₂.1.yield → (apply τ₁).yield = (apply τ₂).yield

/-- Every final state admits the identity accepting context. -/
def AcceptingContext.ofFinal {A : WTAh S rk Q} {q : Q} (hq : q ∈ A.final) :
    A.AcceptingContext q where
  apply := Subtype.val
  valid τ := τ.2.1
  final τ := by rw [τ.2.2]; exact hq
  injective _ _ h := Subtype.ext h
  yield_congr _ _ h := h

/-- Extend an accepting context one step downward along a valid run of an eq-restricted `WTAh`
to the unique non-sink position `p₀` of any `E`-equivalence class. -/
noncomputable def AcceptingContext.stepOfRule [DecidableEq Q]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot)
    {r : Rule rk Q} {sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q}
    (hval : PreRun.IsValidRun A.rules (PreRun.mk r sub))
    (hr_ne : r.target ≠ bot)
    (C : A.AcceptingContext r.target)
    {p₀ : Pos} (hp₀ : p₀ ∈ r.lhs.posVar) {q₀ : Q} (hq₀ : q₀ ≠ bot)
    (hvar₀ : r.lhs.varAt p₀ = some q₀) :
    A.AcceptingContext q₀ := by
  classical
  have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
  let plug : { σ : PreRun rk Q // PreRun.IsValidRun A.rules σ ∧ σ.target = q₀ } →
      { ρ : PreRun rk Q // PreRun.IsValidRun A.rules ρ ∧ ρ.target = r.target } := fun σ ↦
    let sub' : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦
      if p = p₀ then σ.1
      else if (p₀, p) ∈ r.equiv then sinkRun bot σ.1.yield
      else sub p hp
    ⟨PreRun.mk r sub', by
      rw [PreRun.isValidRun_mk]
      refine ⟨hmk.1, ?_, ?_, ?_⟩
      · intro p hp
        dsimp only [sub']
        by_cases hp_eq : p = p₀
        · subst hp_eq; simp only [↓reduceIte, σ.2.2, hvar₀]
        · simp only [hp_eq, ↓reduceIte]
          by_cases hrel : (p₀, p) ∈ r.equiv
          · simp only [hrel, ↓reduceIte, target_sinkRun]
            have huniq := hEqR.unique_non_sink r hmk.1 hr_ne p₀ hp₀
            have hne_p₀ : r.lhs.varAt p₀ ≠ some bot := by
              rw [hvar₀]; exact fun h ↦ hq₀ (Option.some.inj h)
            by_contra hne_p
            have heq := huniq.unique
              ⟨(r.mem_equivClass_iff p₀ p).mpr ⟨hp, hrel⟩, hne_p⟩
              ⟨(r.mem_equivClass_iff p₀ p₀).mpr ⟨hp₀, r.equiv_refl p₀ hp₀⟩, hne_p₀⟩
            exact hp_eq heq
          · simp only [hrel, ↓reduceIte]; exact hmk.2.1 p hp
      · intro p₁ hp₁ p₂ hp₂ hrel
        dsimp only [sub']
        by_cases h1 : (p₀, p₁) ∈ r.equiv
        · have h2 : (p₀, p₂) ∈ r.equiv := r.equiv_trans p₀ p₁ p₂ h1 hrel
          have hy1 : (if p₁ = p₀ then σ.1 else if (p₀, p₁) ∈ r.equiv then
              sinkRun bot σ.1.yield else sub p₁ hp₁).yield = σ.1.yield := by
            by_cases he : p₁ = p₀ <;> simp [he, h1, yield_sinkRun]
          have hy2 : (if p₂ = p₀ then σ.1 else if (p₀, p₂) ∈ r.equiv then
              sinkRun bot σ.1.yield else sub p₂ hp₂).yield = σ.1.yield := by
            by_cases he : p₂ = p₀ <;> simp [he, h2, yield_sinkRun]
          exact hy1.trans hy2.symm
        · have h2 : (p₀, p₂) ∉ r.equiv :=
            fun h2 ↦ h1 (r.equiv_trans p₀ p₂ p₁ h2 (r.equiv_symm p₁ p₂ hrel))
          have h1ne : p₁ ≠ p₀ := fun he ↦ h1 (he ▸ r.equiv_refl p₀ hp₀)
          have h2ne : p₂ ≠ p₀ := fun he ↦ h2 (he ▸ r.equiv_refl p₀ hp₀)
          simp only [h1ne, h2ne, h1, h2, ↓reduceIte]
          exact hmk.2.2.1 p₁ hp₁ p₂ hp₂ hrel
      · intro p hp
        dsimp only [sub']
        by_cases hp_eq : p = p₀
        · simp [hp_eq, σ.2.1]
        · by_cases hrel : (p₀, p) ∈ r.equiv
          · simp [hp_eq, hrel, isValidRun_sinkRun hEqR]
          · simp [hp_eq, hrel, hmk.2.2.2 p hp],
      rfl⟩
  exact
    { apply := fun σ ↦ C.apply (plug σ)
      valid := fun σ ↦ C.valid (plug σ)
      final := fun σ ↦ C.final (plug σ)
      injective := by
        intro σ₁ σ₂ h
        have hplug : (plug σ₁).1 = (plug σ₂).1 := congrArg Subtype.val (C.injective h)
        have hch : ∀ {r_a r_b : Rule rk Q}
            {s_a : (p : Pos) → p ∈ r_a.lhs.posVar → PreRun rk Q}
            {s_b : (p : Pos) → p ∈ r_b.lhs.posVar → PreRun rk Q},
            PreRun.mk r_a s_a = PreRun.mk r_b s_b →
            ∀ p (ha : p ∈ r_a.lhs.posVar) (hb : p ∈ r_b.lhs.posVar), s_a p ha = s_b p hb := by
          intro _ _ _ _ heq _ _ _; cases heq; rfl
        have hp_eq := hch hplug p₀ hp₀ hp₀
        simp only [↓reduceIte] at hp_eq
        exact Subtype.ext hp_eq
      yield_congr := by
        intro σ₁ σ₂ hy
        refine C.yield_congr (plug σ₁) (plug σ₂) ?_
        dsimp only [plug]
        rw [PreRun.yield_mk, PreRun.yield_mk]
        refine RankedTree.substAtVarsDep_congr fun p hp ↦ ?_
        by_cases hp_eq : p = p₀
        · simp [hp_eq, hy]
        · by_cases hrel : (p₀, p) ∈ r.equiv
          · simp [hp_eq, hrel, yield_sinkRun, hy]
          · simp [hp_eq, hrel] }

/-- In an unambiguous zero-divisor-free `WTAh`, any state with an accepting context has at most
one structurally valid run for every ground tree. -/
theorem AcceptingContext.unique_validRun {A : WTAh S rk Q}
    (hzd : A.AvoidsZeroDivisors) (hunamb : A.IsUnambiguous) {q : Q} (C : A.AcceptingContext q)
    {ρ₁ ρ₂ : PreRun rk Q} (hval₁ : PreRun.IsValidRun A.rules ρ₁)
    (hval₂ : PreRun.IsValidRun A.rules ρ₂) (htg₁ : ρ₁.target = q) (htg₂ : ρ₂.target = q)
    (hy : ρ₁.yield = ρ₂.yield) :
    ρ₁ = ρ₂ := by
  let τ₁ : { ρ : PreRun rk Q // PreRun.IsValidRun A.rules ρ ∧ ρ.target = q } := ⟨ρ₁, hval₁, htg₁⟩
  let τ₂ : { ρ : PreRun rk Q // PreRun.IsValidRun A.rules ρ ∧ ρ.target = q } := ⟨ρ₂, hval₂, htg₂⟩
  have hacc₁ : A.IsAcceptingRun (C.apply τ₁) :=
    (isAcceptingRun_iff A _).mpr
      ⟨C.valid τ₁, (avoidsZeroDivisors_iff A).mp hzd _ (C.valid τ₁), C.final τ₁⟩
  have hacc₂ : A.IsAcceptingRun (C.apply τ₂) :=
    (isAcceptingRun_iff A _).mpr
      ⟨C.valid τ₂, (avoidsZeroDivisors_iff A).mp hzd _ (C.valid τ₂), C.final τ₂⟩
  have hC_eq : C.apply τ₁ = C.apply τ₂ :=
    (isUnambiguous_iff A).mp hunamb (C.apply τ₁).yield _ _ hacc₁ hacc₂ rfl
      (C.yield_congr τ₁ τ₂ hy).symm
  exact congrArg Subtype.val (C.injective hC_eq)

/-- At a co-accessible state `q` of an unambiguous zero-divisor-free `WTAh`, if `τ` is a valid run
targeting `q` on `t`, then `A.wtState q t = A.runWeight τ ≠ 0`. -/
theorem AcceptingContext.wtState_eq_runWeight [DecidableEq Γ] [DecidableEq Q]
    {A : WTAh S rk Q} (hzd : A.AvoidsZeroDivisors) (hunamb : A.IsUnambiguous)
    {q : Q} (C : A.AcceptingContext q)
    {τ : PreRun rk Q} (hval : PreRun.IsValidRun A.rules τ) (htg : τ.target = q) :
    A.wtState q τ.yield = A.runWeight τ ∧ A.wtState q τ.yield ≠ 0 := by
  have hmem : τ ∈ PreRun.runsFor A.rules τ.yield q :=
    (PreRun.mem_runsFor A.rules τ.yield q τ).mpr ⟨hval, rfl, htg⟩
  have hsing : PreRun.runsFor A.rules τ.yield q = {τ} := by
    ext ρ
    rw [PreRun.mem_runsFor, Finset.mem_singleton]
    exact ⟨fun ⟨hv, hy, ht⟩ ↦ C.unique_validRun hzd hunamb hv hval ht htg hy,
      fun h ↦ by subst h; exact ⟨hval, rfl, htg⟩⟩
  have hwt : A.wtState q τ.yield = A.runWeight τ := by
    rw [wtState_eq_sum, hsing, Finset.sum_singleton]
  exact ⟨hwt, hwt ▸ (avoidsZeroDivisors_iff A).mp hzd τ hval⟩

/-- Unambiguity preservation under booleanization: if `A` is eq-restricted, avoids zero-divisors,
and is unambiguous, then `A.booleanize bot hEqR` is unambiguous (`TAHom.IsUnambiguous`). -/
theorem isUnambiguous_booleanize [DecidableEq Γ] [DecidableEq Q]
    {A : WTAh S rk Q} {bot : Q} (hEqR : A.IsEqRestricted bot)
    (hzd : A.AvoidsZeroDivisors) (hunamb : A.IsUnambiguous) :
    (A.booleanize bot hEqR).IsUnambiguous := by
  have haux : ∀ (ρ₁ : PreRun rk { q : Q // q ≠ bot }) (ρ₂ : PreRun rk { q : Q // q ≠ bot }),
      PreRun.IsValidRun (A.booleanize bot hEqR).rules ρ₁ →
      PreRun.IsValidRun (A.booleanize bot hEqR).rules ρ₂ →
      ρ₁.target = ρ₂.target →
      ρ₁.yield = ρ₂.yield →
      A.AcceptingContext ρ₁.target.1 →
      ρ₁ = ρ₂ := by
    intro ρ₁
    induction ρ₁ with
    | mk r₁ sub₁ ih =>
      intro ρ₂ hval₁ hval₂ htg hy C
      cases ρ₂ with
      | mk r₂ sub₂ =>
        have hmk₁ := (PreRun.isValidRun_mk (A.booleanize bot hEqR).rules r₁ sub₁).mp hval₁
        have hmk₂ := (PreRun.isValidRun_mk (A.booleanize bot hEqR).rules r₂ sub₂).mp hval₂
        obtain ⟨r₁A, hr₁A, hr₁_ne, hr₁_eq⟩ := (mem_booleanize_rules_iff A bot hEqR r₁).mp hmk₁.1
        obtain ⟨r₂A, hr₂A, hr₂_ne, hr₂_eq⟩ := (mem_booleanize_rules_iff A bot hEqR r₂).mp hmk₂.1
        -- Lift `PreRun.mk r₁ sub₁` using `r₁A`, and `PreRun.mk r₂ sub₂` using `r₂A`.
        have liftWith : ∀ {rB : Rule rk { q : Q // q ≠ bot }}
            {subB : (p : Pos) → p ∈ rB.lhs.posVar → PreRun rk { q : Q // q ≠ bot }}
            {rA : Rule rk Q} (_ : rA ∈ A.rules) (hr_ne : rA.target ≠ bot)
            (_ : booleanizeRule bot rA hr_ne = rB),
            PreRun.IsValidRun (A.booleanize bot hEqR).rules (PreRun.mk rB subB) →
            ∃ subA : (p : Pos) → p ∈ rA.lhs.posVar → PreRun rk Q,
              PreRun.IsValidRun A.rules (PreRun.mk rA subA) ∧
              (PreRun.mk rA subA).yield = (PreRun.mk rB subB).yield := by
          intro rB subB rA hrA hr_ne hrB hvalB
          subst hrB
          have hmkB := (PreRun.isValidRun_mk (A.booleanize bot hEqR).rules _ subB).mp hvalB
          have hsub : ∀ p (hp : p ∈ rA.lhs.posVar),
              ∃ ρp : PreRun rk Q,
                PreRun.IsValidRun A.rules ρp ∧
                ρp.yield = (subB p (by rw [booleanizeRule_lhs_posVar]; exact hp)).yield ∧
                rA.lhs.varAt p = some ρp.target := by
            intro p hp
            have hpB : p ∈ (booleanizeRule bot rA hr_ne).lhs.posVar := by
              rw [booleanizeRule_lhs_posVar]; exact hp
            have hsome := (RankedTree.mem_posVar_iff_isSome_varAt rA.lhs p).mp hp
            cases hvp : rA.lhs.varAt p with
            | none => rw [hvp] at hsome; cases hsome
            | some qp =>
              rcases eq_or_ne qp bot with rfl | hbot
              · exact ⟨sinkRun qp (subB p hpB).yield, isValidRun_sinkRun hEqR _,
                  yield_sinkRun qp _, by rw [target_sinkRun]⟩
              · obtain ⟨ρp, hvalp, hyp, htgp⟩ :=
                  exists_validRun_of_booleanize hEqR (subB p hpB) (hmkB.2.2.2 p hpB)
                have hvpB := booleanizeRule_lhs_varAt hEqR hrA hr_ne hp
                  ((rA.mem_equivClass_iff p p).mpr ⟨hp, rA.equiv_refl p hp⟩) hbot hvp
                have htgB : (subB p hpB).target = ⟨qp, hbot⟩ :=
                  Option.some.inj ((hmkB.2.1 p hpB).symm.trans hvpB)
                exact ⟨ρp, hvalp, hyp, by rw [htgp, htgB]⟩
          refine ⟨fun p hp ↦ (hsub p hp).choose, ?_, ?_⟩
          · rw [PreRun.isValidRun_mk]
            refine ⟨hrA, fun p hp ↦ (hsub p hp).choose_spec.2.2, ?_,
              fun p hp ↦ (hsub p hp).choose_spec.1⟩
            intro p₁ hp₁ p₂ hp₂ hrel
            rw [(hsub p₁ hp₁).choose_spec.2.1, (hsub p₂ hp₂).choose_spec.2.1]
            exact hmkB.2.2.1 p₁ (by rw [booleanizeRule_lhs_posVar]; exact hp₁)
              p₂ (by rw [booleanizeRule_lhs_posVar]; exact hp₂) hrel
          · rw [PreRun.yield_mk, PreRun.yield_mk]
            symm
            exact yield_substAtVars_var_eq rA.lhs _ _ _ fun p _ hp₂ ↦
              ((hsub p hp₂).choose_spec.2.1).symm
        obtain ⟨sub₁A, hval₁A, hy₁A⟩ := liftWith hr₁A hr₁_ne hr₁_eq hval₁
        obtain ⟨sub₂A, hval₂A, hy₂A⟩ := liftWith hr₂A hr₂_ne hr₂_eq hval₂
        have htg₁A : (PreRun.mk r₁A sub₁A).target = (PreRun.mk r₁ sub₁).target.1 := by
          rw [PreRun.target_mk, PreRun.target_mk, ← hr₁_eq]; rfl
        have htg₂A : (PreRun.mk r₂A sub₂A).target = (PreRun.mk r₁ sub₁).target.1 := by
          rw [PreRun.target_mk, htg, PreRun.target_mk, ← hr₂_eq]; rfl
        have hrunA_eq : PreRun.mk r₁A sub₁A = PreRun.mk r₂A sub₂A :=
          C.unique_validRun hzd hunamb hval₁A hval₂A htg₁A htg₂A
            (hy₁A.trans (hy.trans hy₂A.symm))
        have hrA_eq : r₁A = r₂A := congrArg PreRun.rootRule hrunA_eq
        have hr_eq : r₁ = r₂ := by
          rw [← hr₁_eq, ← hr₂_eq]
          subst hrA_eq; rfl
        subst hr_eq
        refine PreRun.mk_eq_of_eq rfl fun p hp₁ hp₂ ↦ ?_
        have hsub_y : (sub₁ p hp₁).yield = (sub₂ p hp₂).yield := by
          rw [PreRun.yield_mk, PreRun.yield_mk] at hy
          exact substAtVarsDep_eq_yield_inj r₁.lhs hy p hp₁
        have hsub_tg : (sub₁ p hp₁).target = (sub₂ p hp₂).target :=
          Option.some.inj ((hmk₁.2.1 p hp₁).symm.trans (hmk₂.2.1 p hp₂))
        -- Construct an accepting context for `(sub₁ p hp₁).target.1`.
        have hpA : p ∈ r₁A.lhs.posVar := by
          rw [← hr₁_eq, booleanizeRule_lhs_posVar] at hp₁; exact hp₁
        obtain ⟨p₀, ⟨hp₀_cls, hp₀_ne⟩, _⟩ := hEqR.unique_non_sink r₁A hr₁A hr₁_ne p hpA
        have hp₀_pos : p₀ ∈ r₁A.lhs.posVar := ((r₁A.mem_equivClass_iff p p₀).mp hp₀_cls).1
        have hsome := (RankedTree.mem_posVar_iff_isSome_varAt r₁A.lhs p₀).mp hp₀_pos
        cases hv₀ : r₁A.lhs.varAt p₀ with
        | none => rw [hv₀] at hsome; cases hsome
        | some q₀ =>
          have hq₀_ne : q₀ ≠ bot := fun hb ↦ hp₀_ne (hv₀.trans (congrArg some hb))
          have htg_eq_q₀ : (sub₁ p hp₁).target = ⟨q₀, hq₀_ne⟩ := by
            have hvB := booleanizeRule_lhs_varAt hEqR hr₁A hr₁_ne hpA hp₀_cls hq₀_ne hv₀
            rw [hr₁_eq] at hvB
            exact Option.some.inj ((hmk₁.2.1 p hp₁).symm.trans hvB)
          have hC_tg : (PreRun.mk r₁ sub₁).target.1 = r₁A.target := by
            rw [PreRun.target_mk, ← hr₁_eq]; rfl
          let C' : A.AcceptingContext r₁A.target := hC_tg ▸ C
          let C₀ : A.AcceptingContext q₀ :=
            AcceptingContext.stepOfRule hEqR hval₁A hr₁_ne C' hp₀_pos hq₀_ne hv₀
          have hq₀_eq : q₀ = (sub₁ p hp₁).target.1 := (congrArg Subtype.val htg_eq_q₀).symm
          exact ih p hp₁ (sub₂ p hp₂) (hmk₁.2.2.2 p hp₁) (hmk₂.2.2.2 p hp₂)
            hsub_tg hsub_y (hq₀_eq ▸ C₀)
  rw [TAHom.isUnambiguous_iff]
  intro t ρ₁ ρ₂ hval₁ hval₂ hfin₁ hfin₂ hy₁ hy₂
  have hfin₁A : ρ₁.target.1 ∈ A.final := (mem_booleanize_final_iff A bot hEqR _).mp hfin₁
  have hfin₂A : ρ₂.target.1 ∈ A.final := (mem_booleanize_final_iff A bot hEqR _).mp hfin₂
  -- First establish `ρ₁.target = ρ₂.target` using `A.IsUnambiguous` on lifted runs.
  obtain ⟨τ₁, hτ₁_val, hτ₁_y, hτ₁_tg⟩ := exists_validRun_of_booleanize hEqR ρ₁ hval₁
  obtain ⟨τ₂, hτ₂_val, hτ₂_y, hτ₂_tg⟩ := exists_validRun_of_booleanize hEqR ρ₂ hval₂
  have hτ₁_acc : A.IsAcceptingRun τ₁ :=
    (isAcceptingRun_iff A τ₁).mpr
      ⟨hτ₁_val, (avoidsZeroDivisors_iff A).mp hzd τ₁ hτ₁_val, hτ₁_tg ▸ hfin₁A⟩
  have hτ₂_acc : A.IsAcceptingRun τ₂ :=
    (isAcceptingRun_iff A τ₂).mpr
      ⟨hτ₂_val, (avoidsZeroDivisors_iff A).mp hzd τ₂ hτ₂_val, hτ₂_tg ▸ hfin₂A⟩
  have hτ_eq : τ₁ = τ₂ :=
    (isUnambiguous_iff A).mp hunamb t τ₁ τ₂ hτ₁_acc hτ₂_acc (hτ₁_y.trans hy₁) (hτ₂_y.trans hy₂)
  have htg_eq : ρ₁.target = ρ₂.target :=
    Subtype.ext (hτ₁_tg.symm.trans ((congrArg PreRun.target hτ_eq).trans hτ₂_tg))
  exact haux ρ₁ ρ₂ hval₁ hval₂ htg_eq (hy₁.trans hy₂.symm) (AcceptingContext.ofFinal hfin₁A)

/-! ### Lemma `lm:booleanization` (computable and existential forms) -/

/-- Under `A.AvoidsZeroDivisors` and (`A.IsUnambiguous ∨ Subsingleton (AddUnits S)`), `t` lies in
`Function.support A.series` iff there exists a structurally valid run of `A` on `t` targeting
`A.final`. -/
theorem mem_support_series_iff_exists_validRun [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (hzd : A.AvoidsZeroDivisors)
    (hcond : A.IsUnambiguous ∨ Subsingleton (AddUnits S)) (t : GroundTree rk) :
    t ∈ Function.support A.series ↔
      ∃ ρ : PreRun rk Q, PreRun.IsValidRun A.rules ρ ∧ ρ.yield = t ∧ ρ.target ∈ A.final := by
  classical
  rw [Function.mem_support, series_eq_sum_acceptingRuns]
  constructor
  · intro hne
    have hnonempty : (A.acceptingRuns t).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hne
    obtain ⟨ρ, hρ⟩ := hnonempty
    obtain ⟨hacc, hy⟩ := (mem_acceptingRuns A t ρ).mp hρ
    obtain ⟨hval, _, hfin⟩ := (isAcceptingRun_iff A ρ).mp hacc
    exact ⟨ρ, hval, hy, hfin⟩
  · rintro ⟨ρ, hval, hy, hfin⟩
    have hρ_wt : A.runWeight ρ ≠ 0 := (avoidsZeroDivisors_iff A).mp hzd ρ hval
    have hρ_mem : ρ ∈ A.acceptingRuns t :=
      (mem_acceptingRuns A t ρ).mpr ⟨(isAcceptingRun_iff A ρ).mpr ⟨hval, hρ_wt, hfin⟩, hy⟩
    rcases hcond with hunamb | hzsf
    · have hsing : A.acceptingRuns t = {ρ} := by
        ext ρ'
        rw [mem_acceptingRuns, Finset.mem_singleton]
        constructor
        · rintro ⟨hacc', hy'⟩
          exact (isUnambiguous_iff A).mp hunamb t ρ' ρ hacc'
            ((mem_acceptingRuns A t ρ).mp hρ_mem).1 hy' hy
        · intro h; rw [h]; exact (mem_acceptingRuns A t ρ).mp hρ_mem
      rw [hsing, Finset.sum_singleton]
      exact hρ_wt
    · intro hzero
      have : Subsingleton (AddUnits S) := hzsf
      exact hρ_wt ((finset_sum_eq_zero_iff_of_zeroSumFree (A.acceptingRuns t) A.runWeight).mp
        hzero ρ hρ_mem)

/-- Computable Lemma `lm:booleanization` (`main.tex:642-665`): if an eq-restricted `WTAh` `A`
avoids zero-divisors and either `A` is unambiguous or `S` is zero-sum free, then
`A.booleanize bot hEqR` recognizes `Function.support A.series`. -/
theorem language_booleanize [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hzd : A.AvoidsZeroDivisors)
    (hcond : A.IsUnambiguous ∨ Subsingleton (AddUnits S)) :
    (A.booleanize bot hEqR).language = Function.support A.series := by
  ext t
  rw [language_booleanize_eq_exists_validRun, Set.mem_ofPred_eq,
    mem_support_series_iff_exists_validRun A hzd hcond t]

/-- Unconditional existential Lemma `lm:booleanization` (`main.tex:642-649`) for eq-restricted
`WTAh` without assuming `A.AvoidsZeroDivisors` or `[Nontrivial S]`. -/
theorem exists_taHom_booleanize [Finite Γ] [Finite Q] [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (bot : Q) (hEqR : A.IsEqRestricted bot)
    (hcond : A.IsUnambiguous ∨ Subsingleton (AddUnits S)) :
    ∃ (Q' : Type v) (_ : Fintype Q') (_ : DecidableEq Q') (U : TAHom rk Q'),
      U.language = Function.support A.series ∧ (A.IsUnambiguous → U.IsUnambiguous) := by
  by_cases hnt : Nontrivial S
  · obtain ⟨Q₁, hF₁, hD₁, A₁, bot₁, hEqR₁, hzd₁, hser₁, _, hunamb₁⟩ :=
      removeZeroDivisors_eqRestricted A bot hEqR
    have hcond₁ : A₁.IsUnambiguous ∨ Subsingleton (AddUnits S) :=
      hcond.imp hunamb₁ id
    let U := A₁.booleanize bot₁ hEqR₁
    refine ⟨{ q : Q₁ // q ≠ bot₁ }, inferInstance, inferInstance, U, ?_, ?_⟩
    · rw [language_booleanize A₁ bot₁ hEqR₁ hzd₁ hcond₁, hser₁]
    · intro hu; exact isUnambiguous_booleanize hEqR₁ hzd₁ (hunamb₁ hu)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    let U0 : TAHom rk PEmpty :=
      { final := ∅, rules := ∅, hom_cond := fun _ hr ↦ False.elim (Finset.notMem_empty _ hr) }
    refine ⟨PEmpty, inferInstance, inferInstance, U0, ?_, ?_⟩
    · ext t
      simp only [TAHom.mem_language_iff_exists_run, Function.mem_support, ne_eq,
        Subsingleton.elim (A.series t) 0, not_true_eq_false, iff_false, not_exists, not_and]
      intro ρ _ _ hfin; exact Finset.notMem_empty _ hfin
    · intro _; rw [TAHom.isUnambiguous_iff]
      intro _ _ _ _ _ hfin; exact False.elim (Finset.notMem_empty _ hfin)

/-! ### Underlying unweighted automaton `toTAHom` for `WTG` / `WTA` -/

/-- Computable unweighted automaton obtained by dropping the weights of a `WTG` (or `WTA`). -/
def toTAHom (A : WTAh S rk Q) (hWTG : A.IsWTG) : TAHom rk Q where
  final := A.final
  rules := A.rules
  hom_cond := by
    intro r hr p₁ p₂ hrel
    have h12 : p₁ = p₂ := (Rule.isLinear_iff r).mp ((isWTG_iff A).mp hWTG r hr) (p₁, p₂) hrel
    subst h12; rfl

theorem toTAHom_final (A : WTAh S rk Q) (hWTG : A.IsWTG) :
    (A.toTAHom hWTG).final = A.final := by
  unfold toTAHom; rfl

theorem toTAHom_rules (A : WTAh S rk Q) (hWTG : A.IsWTG) :
    (A.toTAHom hWTG).rules = A.rules := by
  unfold toTAHom; rfl

theorem isWTG_toTAHom (A : WTAh S rk Q) (hWTG : A.IsWTG) :
    (A.toTAHom hWTG).IsWTG :=
  (TAHom.isWTG_iff _).mpr ((isWTG_iff A).mp hWTG)

theorem isTA_toTAHom (A : WTAh S rk Q) (hWTA : A.IsWTA) :
    (A.toTAHom (isWTG_of_isWTA hWTA)).IsTA :=
  (TAHom.isTA_iff _).mpr ((isWTA_iff A).mp hWTA)

theorem stateLanguage_toTAHom (A : WTAh S rk Q) (hWTG : A.IsWTG) (q : Q) :
    (A.toTAHom hWTG).stateLanguage q =
      { t | ∃ ρ : PreRun rk Q, PreRun.IsValidRun A.rules ρ ∧ ρ.yield = t ∧ ρ.target = q } := by
  ext t
  rw [TAHom.mem_stateLanguage_iff, toTAHom_rules]
  rfl

theorem language_toTAHom [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (hWTG : A.IsWTG) (hzd : A.AvoidsZeroDivisors)
    (hcond : A.IsUnambiguous ∨ Subsingleton (AddUnits S)) :
    (A.toTAHom hWTG).language = Function.support A.series := by
  ext t
  rw [TAHom.mem_language_iff_exists_run, toTAHom_rules, toTAHom_final,
    mem_support_series_iff_exists_validRun A hzd hcond t]

theorem isUnambiguous_toTAHom (A : WTAh S rk Q) (hWTG : A.IsWTG)
    (hzd : A.AvoidsZeroDivisors) (hunamb : A.IsUnambiguous) :
    (A.toTAHom hWTG).IsUnambiguous := by
  rw [TAHom.isUnambiguous_iff]
  intro t ρ₁ ρ₂ hval₁ hval₂ hfin₁ hfin₂ hy₁ hy₂
  exact (isUnambiguous_iff A).mp hunamb t ρ₁ ρ₂
    ((isAcceptingRun_iff A ρ₁).mpr ⟨hval₁, (avoidsZeroDivisors_iff A).mp hzd ρ₁ hval₁, hfin₁⟩)
    ((isAcceptingRun_iff A ρ₂).mpr ⟨hval₂, (avoidsZeroDivisors_iff A).mp hzd ρ₂ hval₂, hfin₂⟩)
    hy₁ hy₂

/-- Second part of Lemma `lm:booleanization` (`main.tex:647-648`): for every classical `WTA` `A`
that is unambiguous or over a zero-sum free semiring, there is an unconstrained classical `TA`
recognizing `Function.support A.series`. -/
theorem exists_ta_booleanize_of_isWTA [Finite Γ] [Finite Q] [DecidableEq Γ] [DecidableEq Q]
    (A : WTAh S rk Q) (hWTA : A.IsWTA)
    (hcond : A.IsUnambiguous ∨ Subsingleton (AddUnits S)) :
    ∃ (Q' : Type v) (_ : Fintype Q') (_ : DecidableEq Q') (U : TAHom rk Q'),
      U.IsTA ∧ U.language = Function.support A.series ∧ (A.IsUnambiguous → U.IsUnambiguous) := by
  obtain ⟨Q', hF', hD', A', hWTA', hzd', hser', hunamb'⟩ := removeZeroDivisors_isWTA A hWTA
  have hcond' : A'.IsUnambiguous ∨ Subsingleton (AddUnits S) := hcond.imp hunamb' id
  let U := A'.toTAHom (isWTG_of_isWTA hWTA')
  refine ⟨Q', hF', hD', U, isTA_toTAHom A' hWTA', ?_, ?_⟩
  · rw [language_toTAHom A' (isWTG_of_isWTA hWTA') hzd' hcond', hser']
  · intro hu; exact isUnambiguous_toTAHom A' (isWTG_of_isWTA hWTA') hzd' (hunamb' hu)

end WTAh

/-- Forward direction of Theorem `thm:regularity` (`main.tex:782-784`): over a zero-sum free
commutative semiring, the support of every regular tree series is a regular tree language. -/
theorem isRegular_support_of_isRegularSeries {S : Type w} [CommSemiring S]
    [Subsingleton (AddUnits S)] {Γ : Type u} {rk : Γ → ℕ} [Finite Γ] [DecidableEq Γ]
    {φ : GroundTree rk → S} (hreg : IsRegularSeries φ) :
    IsRegular (Function.support φ) := by
  obtain ⟨n, B, hWTA, rfl⟩ := (isRegularSeries_iff φ).mp hreg
  obtain ⟨Q', _, _, U, hTA, hlang, _⟩ :=
    WTAh.exists_ta_booleanize_of_isWTA B hWTA (Or.inr inferInstance)
  rw [← hlang]
  exact TAHom.isRegular_of_isTA hTA

end

end Papers.arxiv_2309_02761
