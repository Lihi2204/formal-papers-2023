module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Churn-Jung Liau,
   "Two-sorted Modal Logic for Formal and Rough Concepts", arXiv:2309.04115v1,
   https://arxiv.org/abs/2309.04115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04115.ManySortedLindenbaum

/-!
# Canonical Model and Strong Completeness for Many-Sorted Modal Logic

This module formalizes the canonical model construction, truth and existence lemmas, and strong
completeness theorems for many-sorted polyadic modal logic from Subsection 1.1 of Howlader and
Liau (*Two-sorted Modal Logic for Formal and Rough Concepts*, `arXiv:2309.04115v1`):

- Maximally $\mathbf{K}\Lambda$-consistent worlds `CanonicalWorld` and canonical accessibility
  relation `canonicalRel` (Definition 5).
- Canonical model `canonicalMSModel`, box characterization `canonicalMSModel_box_iff`, and
  diamond existence lemma `canonicalMSModel_dia_exists` (Lemma 1).
- Truth lemma `canonicalMSModel_truth_iff`, canonical satisfiability
  `canonicalMSModel_satisfiesSet` (Proposition 3), consistency criterion
  `strongComplete_iff_consistent_satisfiable` (Proposition 2), and soundness and strong
  completeness of $\mathbf{K}_{(S, \Sigma)}$ (`kSystem_sound`,
  `kSystem_sound_and_strongly_complete`, Theorem 2).

## Main declarations

- `CanonicalWorld`, `canonicalRel`, `canonicalMSModel`: Definition 5.
- `canonicalMSModel_box_iff`, `canonicalMSModel_dia_exists`, `canonicalMSModel_truth_iff`: Lemma 1.
- `canonicalMSModel_satisfiesSet`, `strongComplete_iff_consistent_satisfiable`:
  Propositions 3 and 2.
- `uliftMSFrame`, `uliftMSModel`, `uliftMSModel_satisfies_iff`: universe-lifting helpers for
  many-sorted relational frames and models.
- `minimalMSLogic`, `kSystem_sound`, `kSystem_sound_and_strongly_complete`: Theorem 2.

## Source correspondence

- `main.tex` (Subsection 1.1, lines 209–245, Propositions 2 and 3,
  Definition 5, Lemma 1, Theorem 2).

## Formalization notes

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2309_04115

universe u v w u' u''

section CanonicalModel

variable {sig : ManySortedSignature.{u, v}} {P : sig.S → Type w} [∀ s, Nonempty (P s)]

/-- A canonical world of sort `s` is a maximally $\mathbf{K}\Lambda$-consistent set of
$s$-formulas. -/
abbrev CanonicalWorld (Λ : MSLogic sig P) (s : sig.S) :=
  {w : Set (MSFormula sig P s) // MSMaxConsistent Λ w}

/-- Membership of a formula in a canonical world. -/
def CanonicalWorld.Mem {Λ : MSLogic sig P} {s : sig.S}
    (φ : MSFormula sig P s) (w : CanonicalWorld Λ s) : Prop :=
  φ ∈ w.1

/-- Definition 5(b): canonical accessibility relation $R_\sigma^{\mathbf{K}\Lambda}$ for
modality $\sigma$. -/
def canonicalRel (Λ : MSLogic sig P) (m : sig.Mod)
    (w : CanonicalWorld Λ (sig.outSort m))
    (us : ∀ i : Fin (sig.inArity m).length, CanonicalWorld Λ ((sig.inArity m)[i])) : Prop :=
  ∀ ψ : ∀ i : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[i]),
    (∀ i, CanonicalWorld.Mem (ψ i) (us i)) → @MSFormula.dia sig P m ψ ∈ w.1

/-- Definition 5: the canonical model $\mathfrak{M}^{\mathbf{K}\Lambda}$ for a consistent normal
many-sorted modal logic $\mathbf{K}\Lambda$. -/
noncomputable def canonicalMSModel (Λ : MSLogic sig P)
    (hΛcons : ∀ s : sig.S, MSConsistent Λ (∅ : Set (MSFormula sig P s))) :
    MSModel sig P where
  frame :=
    { W := CanonicalWorld Λ
      nonempty := fun s ↦ by
        obtain ⟨Γ, _, hΓ⟩ := exists_msMaxConsistent_superset (Λ := Λ) (hΛcons s)
        exact ⟨⟨Γ, hΓ⟩⟩
      rel := fun m ↦ {(w, us) | canonicalRel Λ m w us} }
  val := fun s p ↦ {w : CanonicalWorld Λ s | MSFormula.var p ∈ w.1}

private lemma update_ite_lt {n : ℕ} {α : Fin n → Type*}
    (f g : ∀ i : Fin n, α i) (k : ℕ) (hk : k < n) :
    Function.update (fun i : Fin n ↦ if i.1 < k then f i else g i) ⟨k, hk⟩ (f ⟨k, hk⟩) =
      fun i : Fin n ↦ if i.1 < k + 1 then f i else g i := by
  ext i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi; simp
  · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
    have hlt : i.1 < k + 1 ↔ i.1 < k :=
      Nat.lt_succ_iff_lt_or_eq.trans ⟨fun h ↦ h.resolve_right hne, Or.inl⟩
    simp [hi, hlt]

/-- Lemma 1(a) (`truthlemma`): characterization of $R_\sigma^{\mathbf{K}\Lambda} w u_1 \ldots u_n$
via $\sigma^\square$. -/
theorem canonicalMSModel_box_iff (Λ : MSLogic sig P) (m : sig.Mod)
    (w : CanonicalWorld Λ (sig.outSort m))
    (us : ∀ i : Fin (sig.inArity m).length, CanonicalWorld Λ ((sig.inArity m)[i])) :
    canonicalRel Λ m w us ↔
      ∀ ψ : ∀ i : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[i]),
        @MSFormula.box sig P m ψ ∈ w.1 → ∃ i, CanonicalWorld.Mem (ψ i) (us i) := by
  constructor
  · intro hrel ψ hbox
    by_contra hnot
    push Not at hnot
    have hneg : ∀ i, CanonicalWorld.Mem (ψ i).neg (us i) :=
      fun i ↦ ((us i).2.neg_mem_iff (ψ i)).mpr (hnot i)
    have hdia : @MSFormula.dia sig P m (fun i ↦ (ψ i).neg) ∈ w.1 := hrel (fun i ↦ (ψ i).neg) hneg
    have hboxneg : (@MSFormula.box sig P m (fun i ↦ (ψ i).neg.neg)).neg ∈ w.1 :=
      w.2.mem_of_setProvable (msSetProvable_mp (msSetProvable_mem Λ hdia)
        (msSetProvable_of_msProvable w.1 (.mp (MSProvable.dual_ax m (fun i ↦ (ψ i).neg))
          (.pl fun b hb ↦ by
            simp only [MSFormula.iff_def, hb.imp, hb.and]
            cases b (@MSFormula.dia sig P m (fun i ↦ (ψ i).neg)) <;>
              cases b (@MSFormula.box sig P m (fun i ↦ (ψ i).neg.neg)).neg <;> rfl))))
    have hbox' : @MSFormula.box sig P m (fun i ↦ (ψ i).neg.neg) ∈ w.1 := by
      have hstep : ∀ k : ℕ, (hk : k ≤ (sig.inArity m).length) →
          @MSFormula.box sig P m (fun i : Fin (sig.inArity m).length ↦
            if i.1 < k then (ψ i).neg.neg else ψ i) ∈ w.1 := by
        intro k hk
        induction k with
        | zero => simpa using hbox
        | succ k ih =>
          have ih' := ih (Nat.le_of_succ_le hk)
          let idx : Fin (sig.inArity m).length := ⟨k, hk⟩
          have hmono := msProvable_box_mono Λ (m := m) (i := idx)
            (args := fun i ↦ if i.1 < k then (ψ i).neg.neg else ψ i)
            (ψ := (ψ idx).neg.neg) (by
              simp only [idx, lt_self_iff_false, ↓reduceIte]
              exact .pl fun b hb ↦ by simp only [hb.imp, hb.neg]; cases b (ψ idx) <;> rfl)
          rw [update_ite_lt (fun i ↦ (ψ i).neg.neg) ψ k hk] at hmono
          exact w.2.mem_of_setProvable
            (msSetProvable_mp (msSetProvable_mem Λ ih') (msSetProvable_of_msProvable w.1 hmono))
      simpa using hstep (sig.inArity m).length le_rfl
    exact (w.2.neg_mem_iff _).mp hboxneg hbox'
  · intro hbox ψ hψ
    by_contra hdia
    have hnegdia : (@MSFormula.dia sig P m ψ).neg ∈ w.1 := (w.2.neg_mem_iff _).mpr hdia
    have hboxneg : @MSFormula.box sig P m (fun i ↦ (ψ i).neg) ∈ w.1 :=
      w.2.mem_of_setProvable (msSetProvable_mp (msSetProvable_mem Λ hnegdia)
        (msSetProvable_of_msProvable w.1 (.mp (MSProvable.dual_ax m ψ)
          (.pl fun b hb ↦ by
            simp only [MSFormula.iff_def, hb.imp, hb.and, hb.neg]
            cases b (@MSFormula.dia sig P m ψ) <;>
              cases b (@MSFormula.box sig P m (fun i ↦ (ψ i).neg)) <;> rfl))))
    obtain ⟨i, hi⟩ := hbox (fun i ↦ (ψ i).neg) hboxneg
    exact ((us i).2.neg_mem_iff (ψ i)).mp hi (hψ i)

/-- Lemma 1(b) (`truthlemma`): existence of canonical successors when
$\sigma(\psi_1, \ldots, \psi_n) \in w$. -/
theorem canonicalMSModel_dia_exists (Λ : MSLogic sig P) (m : sig.Mod)
    (w : CanonicalWorld Λ (sig.outSort m))
    (ψ : ∀ i : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[i]))
    (hdia : @MSFormula.dia sig P m ψ ∈ w.1) :
    ∃ us : ∀ i : Fin (sig.inArity m).length, CanonicalWorld Λ ((sig.inArity m)[i]),
      (∀ i, CanonicalWorld.Mem (ψ i) (us i)) ∧ canonicalRel Λ m w us := by
  let n := (sig.inArity m).length
  let Elem := Σ i : Fin n, MSFormula sig P ((sig.inArity m)[i])
  let Tuple := Set Elem
  let proj (U : Tuple) (i : Fin n) : Set (MSFormula sig P ((sig.inArity m)[i])) :=
    {χ | ⟨i, χ⟩ ∈ U}
  let Compat (U : Tuple) : Prop :=
    ∀ L : ∀ i : Fin n, List (MSFormula sig P ((sig.inArity m)[i])),
      (∀ i, ∀ χ ∈ L i, ⟨i, χ⟩ ∈ U) →
      @MSFormula.dia sig P m (fun i ↦ MSFormula.conjList (Classical.arbitrary _) (L i)) ∈ w.1
  let U₀ : Tuple := {p | p.2 = ψ p.1}
  have hU₀ : Compat U₀ := by
    intro L hL
    have hstep : ∀ k : ℕ, (hk : k ≤ n) →
        @MSFormula.dia sig P m (fun i : Fin n ↦
          if i.1 < k then MSFormula.conjList (Classical.arbitrary _) (L i) else ψ i) ∈ w.1 := by
      intro k hk
      induction k with
      | zero => simpa using hdia
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hk)
        let idx : Fin n := ⟨k, hk⟩
        have himp : MSProvable Λ
            ((ψ idx).imp (MSFormula.conjList (Classical.arbitrary _) (L idx))) := by
          refine msProvable_conjList_intro Λ fun χ hχ ↦ ?_
          have hEq : χ = ψ idx := hL idx χ hχ
          subst hEq
          exact msProvable_imp_refl Λ _
        have hmono := msProvable_dia_mono Λ (m := m) (i := idx)
          (args := fun i ↦
            if i.1 < k then MSFormula.conjList (Classical.arbitrary _) (L i) else ψ i)
          (ψ := MSFormula.conjList (Classical.arbitrary _) (L idx)) (by
            simpa [idx] using himp)
        rw [update_ite_lt (fun i ↦ MSFormula.conjList (Classical.arbitrary _) (L i)) ψ k hk]
          at hmono
        exact w.2.mem_of_setProvable
          (msSetProvable_mp (msSetProvable_mem Λ ih') (msSetProvable_of_msProvable w.1 hmono))
    simpa using hstep n le_rfl
  let S₀ : Set Tuple := {U | U₀ ⊆ U ∧ Compat U}
  obtain ⟨U, hUmem, hUmax⟩ := zorn_subset_nonempty S₀ (fun c hcS hchain hne ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun V hVc ↦ Set.subset_sUnion_of_mem hVc⟩
    · obtain ⟨V₀, hV₀⟩ := hne
      exact (hcS hV₀).1.trans (Set.subset_sUnion_of_mem hV₀)
    · intro L hL
      have hchoose : ∀ i : Fin n, ∃ V ∈ c, ∀ χ ∈ L i, ⟨i, χ⟩ ∈ V := by
        intro i
        have hLi := hL i
        clear hL
        revert hLi
        induction L i with
        | nil =>
          intro _
          obtain ⟨V₀, hV₀⟩ := hne
          exact ⟨V₀, hV₀, by simp⟩
        | cons a tl ih =>
          intro hLi
          obtain ⟨V₁, hV₁c, htl⟩ := ih (fun χ hχ ↦ hLi χ (by simp [hχ]))
          obtain ⟨V₂, hV₂c, ha⟩ := Set.mem_sUnion.mp (hLi a (by simp))
          rcases hchain.total hV₁c hV₂c with h12 | h21
          · refine ⟨V₂, hV₂c, fun χ hχ ↦ ?_⟩
            rcases List.mem_cons.mp hχ with rfl | hrest
            · exact ha
            · exact h12 (htl χ hrest)
          · refine ⟨V₁, hV₁c, fun χ hχ ↦ ?_⟩
            rcases List.mem_cons.mp hχ with rfl | hrest
            · exact h21 ha
            · exact htl χ hrest
      have hsingle : ∀ k : ℕ, (hk : k ≤ n) →
          ∃ V ∈ c, ∀ i : Fin n, i.1 < k → ∀ χ ∈ L i, ⟨i, χ⟩ ∈ V := by
        intro k hk
        induction k with
        | zero =>
          obtain ⟨V₀, hV₀⟩ := hne
          exact ⟨V₀, hV₀, fun i hi ↦ by omega⟩
        | succ k ih =>
          obtain ⟨V₁, hV₁c, hprev⟩ := ih (Nat.le_of_succ_le hk)
          obtain ⟨V₂, hV₂c, hcur⟩ := hchoose ⟨k, hk⟩
          rcases hchain.total hV₁c hV₂c with h12 | h21
          · refine ⟨V₂, hV₂c, fun i hi χ hχ ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact h12 (hprev i hlt χ hχ)
            · have hidx : i = ⟨k, hk⟩ := Fin.ext heq
              subst hidx
              exact hcur χ hχ
          · refine ⟨V₁, hV₁c, fun i hi χ hχ ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact hprev i hlt χ hχ
            · have hidx : i = ⟨k, hk⟩ := Fin.ext heq
              subst hidx
              exact h21 (hcur χ hχ)
      obtain ⟨V, hVc, hLV⟩ := hsingle n le_rfl
      exact (hcS hVc).2 L (fun i χ hχ ↦ hLV i i.2 χ hχ)) U₀ ⟨Set.Subset.rfl, hU₀⟩
  have hU₀U : U₀ ⊆ U := hUmem
  have hUcomp : Compat U := hUmax.prop.2
  have hUcons : ∀ i : Fin n, MSConsistent Λ (proj U i) := by
    intro i ⟨L₀, hL₀, hbot⟩
    let L : ∀ j : Fin n, List (MSFormula sig P ((sig.inArity m)[j])) :=
      fun j ↦ if hji : j = i then hji ▸ L₀ else []
    have hdiaL : @MSFormula.dia sig P m
        (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L j)) ∈ w.1 := by
      refine hUcomp L fun j χ hχ ↦ ?_
      by_cases hji : j = i
      · subst hji
        simp only [L, dite_true] at hχ
        exact hL₀ χ hχ
      · simp [L, hji] at hχ
    have hneg_conj : MSProvable Λ
        ((MSFormula.conjList (Classical.arbitrary _) (L i)).neg) := by
      have hL_eq : L i = L₀ := by simp [L]
      rw [hL_eq]
      exact .mp hbot (.pl fun b hb ↦ by
        simp only [MSFormula.botOf_def, MSFormula.topOf_def, hb.imp, hb.neg, Bool.not_or_self]
        cases b (MSFormula.conjList (Classical.arbitrary _) L₀) <;> rfl)
    have hbox_neg : MSProvable Λ
        (@MSFormula.box sig P m (fun j ↦
          (MSFormula.conjList (Classical.arbitrary _) (L j)).neg)) :=
      MSProvable.ug m i _ hneg_conj
    have hneg_dia : (@MSFormula.dia sig P m
        (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L j))).neg ∈ w.1 :=
      w.2.mem_of_provable (.mp (MSProvable.dual_ax m _) (.mp hbox_neg (.pl fun b hb ↦ by
        simp only [MSFormula.iff_def, hb.imp, hb.and, hb.neg]
        generalize b (@MSFormula.dia _ _ m
          (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L j))) = d
        generalize b (@MSFormula.box _ _ m _) = bx
        cases d <;> cases bx <;> rfl)))
    exact (w.2.neg_mem_iff _).mp hneg_dia hdiaL
  have hUmax_coord : ∀ i : Fin n, MSMaxConsistent Λ (proj U i) := by
    intro i
    refine ⟨hUcons i, fun Δ hUΔ hΔcons ↦ ?_⟩
    apply Set.Subset.antisymm _ hUΔ
    intro φ hφΔ
    by_contra hφU
    have hnot_ins : ¬ Compat (insert ⟨i, φ⟩ U) := by
      intro hcomp
      have heq : insert ⟨i, φ⟩ U = U := (hUmax.eq_of_le
        ⟨hU₀U.trans (Set.subset_insert _ _), hcomp⟩ (Set.subset_insert _ _)).symm
      have hmem : (⟨i, φ⟩ : Elem) ∈ insert ⟨i, φ⟩ U := Set.mem_insert _ _
      rw [heq] at hmem
      exact hφU hmem
    simp only [Compat, not_forall] at hnot_ins
    obtain ⟨L₁, hL₁, hdia₁⟩ := hnot_ins
    have hnegφΔ : φ.neg ∉ Δ := fun hneg ↦
      (hΔcons ⟨[φ, φ.neg], by simp [hφΔ, hneg], .pl fun b hb ↦ by
        simp only [MSFormula.conjList_cons_cons, MSFormula.conjList_singleton,
          MSFormula.botOf_def, MSFormula.topOf_def, hb.imp, hb.and, hb.neg, Bool.not_or_self]
        cases b φ <;> rfl⟩)
    have hnegφU : φ.neg ∉ proj U i := fun hneg ↦ hnegφΔ (hUΔ hneg)
    have hnot_ins2 : ¬ Compat (insert ⟨i, φ.neg⟩ U) := by
      intro hcomp
      have heq : insert ⟨i, φ.neg⟩ U = U := (hUmax.eq_of_le
        ⟨hU₀U.trans (Set.subset_insert _ _), hcomp⟩ (Set.subset_insert _ _)).symm
      have hmem : (⟨i, φ.neg⟩ : Elem) ∈ insert ⟨i, φ.neg⟩ U := Set.mem_insert _ _
      rw [heq] at hmem
      exact hnegφU hmem
    simp only [Compat, not_forall] at hnot_ins2
    obtain ⟨L₂, hL₂, hdia₂⟩ := hnot_ins2
    classical
    let L₁' := (L₁ i).filter (fun χ ↦ decide (χ ≠ φ))
    let L₂' := (L₂ i).filter (fun χ ↦ decide (χ ≠ φ.neg))
    let L_comb : ∀ j : Fin n, List (MSFormula sig P ((sig.inArity m)[j])) :=
      fun j ↦ if hji : j = i then hji ▸ (L₁' ++ L₂') else L₁ j ++ L₂ j
    have hcomb_mem : ∀ j, ∀ χ ∈ L_comb j, (⟨j, χ⟩ : Elem) ∈ U := by
      intro j χ hχ
      by_cases hji : j = i
      · subst hji
        simp only [L_comb, dite_true, List.mem_append] at hχ
        rcases hχ with h1 | h2
        · have hm := List.mem_filter.mp h1
          have hne : χ ≠ φ := of_decide_eq_true hm.2
          rcases Set.mem_insert_iff.mp (hL₁ j χ hm.1) with heq | hU
          · cases heq; exact absurd rfl hne
          · exact hU
        · have hm := List.mem_filter.mp h2
          have hne : χ ≠ φ.neg := of_decide_eq_true hm.2
          rcases Set.mem_insert_iff.mp (hL₂ j χ hm.1) with heq | hU
          · cases heq; exact absurd rfl hne
          · exact hU
      · simp only [L_comb, dite_eq_right hji, List.mem_append] at hχ
        rcases hχ with h1 | h2
        · rcases Set.mem_insert_iff.mp (hL₁ j χ h1) with heq | hU
          · cases heq; exact absurd rfl hji
          · exact hU
        · rcases Set.mem_insert_iff.mp (hL₂ j χ h2) with heq | hU
          · cases heq; exact absurd rfl hji
          · exact hU
    have hdia_comb : @MSFormula.dia sig P m
        (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L_comb j)) ∈ w.1 :=
      hUcomp L_comb hcomb_mem
    let baseArgs : ∀ j : Fin n, MSFormula sig P ((sig.inArity m)[j]) :=
      fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L_comb j)
    have hsplit_i : MSProvable Λ
        ((baseArgs i).imp
          ((MSFormula.conjList (Classical.arbitrary _) (L₁ i)).or
            (MSFormula.conjList (Classical.arbitrary _) (L₂ i)))) := by
      have h1 : MSProvable Λ
          (((baseArgs i).and φ).imp (MSFormula.conjList (Classical.arbitrary _) (L₁ i))) := by
        refine msProvable_conjList_intro Λ fun χ hχ ↦ ?_
        by_cases hEq : χ = φ
        · subst hEq
          exact .pl fun b hb ↦ by
            simp only [hb.imp, hb.and]; cases b (baseArgs i) <;> cases b χ <;> rfl
        · have hχ' : χ ∈ L_comb i := by
            simp only [L_comb, dite_true, List.mem_append, L₁', List.mem_filter]
            exact Or.inl ⟨hχ, decide_eq_true hEq⟩
          exact msProvable_imp_trans (.pl fun b hb ↦ by
            simp only [hb.imp, hb.and]; cases b (baseArgs i) <;> cases b φ <;> rfl)
            (msProvable_conjList_mem Λ hχ')
      have h2 : MSProvable Λ
          (((baseArgs i).and φ.neg).imp
            (MSFormula.conjList (Classical.arbitrary _) (L₂ i))) := by
        refine msProvable_conjList_intro Λ fun χ hχ ↦ ?_
        by_cases hEq : χ = φ.neg
        · subst hEq
          exact .pl fun b hb ↦ by
            simp only [hb.imp, hb.and]
            cases b (baseArgs i) <;> cases b φ.neg <;> rfl
        · have hχ' : χ ∈ L_comb i := by
            simp only [L_comb, dite_true, List.mem_append, L₂', List.mem_filter]
            exact Or.inr ⟨hχ, decide_eq_true hEq⟩
          exact msProvable_imp_trans (.pl fun b hb ↦ by
            simp only [hb.imp, hb.and]; cases b (baseArgs i) <;> cases b φ.neg <;> rfl)
            (msProvable_conjList_mem Λ hχ')
      exact .mp h2 (.mp h1 (.pl fun b hb ↦ by
        simp only [MSFormula.or_def, hb.imp, hb.and, hb.neg]
        cases b (baseArgs i) <;> cases b φ <;>
          cases b (MSFormula.conjList (Classical.arbitrary _) (L₁ i)) <;>
          cases b (MSFormula.conjList (Classical.arbitrary _) (L₂ i)) <;> rfl))
    have hdia_or := msProvable_imp_trans
      (msProvable_dia_mono Λ (m := m) (i := i) (args := baseArgs) hsplit_i)
      (msProvable_dia_or Λ (m := m) (i := i) (args := baseArgs)
        (MSFormula.conjList (Classical.arbitrary _) (L₁ i))
        (MSFormula.conjList (Classical.arbitrary _) (L₂ i)))
    have hor_mem : ((@MSFormula.dia sig P m (Function.update baseArgs i
          (MSFormula.conjList (Classical.arbitrary _) (L₁ i)))).or
        (@MSFormula.dia sig P m (Function.update baseArgs i
          (MSFormula.conjList (Classical.arbitrary _) (L₂ i))))) ∈ w.1 :=
      w.2.mem_of_setProvable
        (msSetProvable_mp (msSetProvable_mem Λ hdia_comb) (msSetProvable_of_msProvable w.1 hdia_or))
    have hstep_to₁ : ∀ k : ℕ, (hk : k ≤ n) →
        MSProvable Λ ((@MSFormula.dia sig P m (Function.update baseArgs i
            (MSFormula.conjList (Classical.arbitrary _) (L₁ i)))).imp
          (@MSFormula.dia sig P m (fun j : Fin n ↦
            if j.1 < k then MSFormula.conjList (Classical.arbitrary _) (L₁ j)
            else Function.update baseArgs i
              (MSFormula.conjList (Classical.arbitrary _) (L₁ i)) j))) := by
      intro k hk
      induction k with
      | zero => simpa using msProvable_imp_refl Λ _
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hk)
        have hidx_imp : MSProvable Λ
            ((if (⟨k, hk⟩ : Fin n).1 < k then
                MSFormula.conjList (Classical.arbitrary _) (L₁ ⟨k, hk⟩)
              else Function.update baseArgs i
                (MSFormula.conjList (Classical.arbitrary _) (L₁ i)) ⟨k, hk⟩).imp
              (MSFormula.conjList (Classical.arbitrary _) (L₁ ⟨k, hk⟩))) := by
          simp only [lt_self_iff_false, ↓reduceIte]
          by_cases hidx_eq : (⟨k, hk⟩ : Fin n) = i
          · rw [hidx_eq, Function.update_self]
            exact msProvable_imp_refl Λ _
          · simp only [Function.update_of_ne hidx_eq, baseArgs, L_comb, dite_eq_right hidx_eq]
            exact msProvable_conjList_intro Λ fun χ hχ ↦
              msProvable_conjList_mem Λ (List.mem_append_left (L₂ ⟨k, hk⟩) hχ)
        have hmono := msProvable_dia_mono Λ (m := m) (i := ⟨k, hk⟩)
          (args := fun j : Fin n ↦
            if j.1 < k then MSFormula.conjList (Classical.arbitrary _) (L₁ j)
            else Function.update baseArgs i
              (MSFormula.conjList (Classical.arbitrary _) (L₁ i)) j)
          (ψ := MSFormula.conjList (Classical.arbitrary _) (L₁ ⟨k, hk⟩)) hidx_imp
        have hupd : Function.update (fun j : Fin n ↦
            if j.1 < k then MSFormula.conjList (Classical.arbitrary _) (L₁ j)
            else Function.update baseArgs i
              (MSFormula.conjList (Classical.arbitrary _) (L₁ i)) j) ⟨k, hk⟩
            (MSFormula.conjList (Classical.arbitrary _) (L₁ ⟨k, hk⟩)) =
            fun j : Fin n ↦
              if j.1 < k + 1 then MSFormula.conjList (Classical.arbitrary _) (L₁ j)
              else Function.update baseArgs i
                (MSFormula.conjList (Classical.arbitrary _) (L₁ i)) j := by
          ext j
          by_cases hj : j = ⟨k, hk⟩
          · subst hj; simp
          · have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
            have hlt : j.1 < k + 1 ↔ j.1 < k := Nat.lt_succ_iff_lt_or_eq.trans
              ⟨fun h ↦ h.resolve_right hne, Or.inl⟩
            simp [hj, hlt]
        rw [hupd] at hmono
        exact msProvable_imp_trans ih' hmono
    have hstep_to₂ : ∀ k : ℕ, (hk : k ≤ n) →
        MSProvable Λ ((@MSFormula.dia sig P m (Function.update baseArgs i
            (MSFormula.conjList (Classical.arbitrary _) (L₂ i)))).imp
          (@MSFormula.dia sig P m (fun j : Fin n ↦
            if j.1 < k then MSFormula.conjList (Classical.arbitrary _) (L₂ j)
            else Function.update baseArgs i
              (MSFormula.conjList (Classical.arbitrary _) (L₂ i)) j))) := by
      intro k hk
      induction k with
      | zero => simpa using msProvable_imp_refl Λ _
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hk)
        have hidx_imp : MSProvable Λ
            ((if (⟨k, hk⟩ : Fin n).1 < k then
                MSFormula.conjList (Classical.arbitrary _) (L₂ ⟨k, hk⟩)
              else Function.update baseArgs i
                (MSFormula.conjList (Classical.arbitrary _) (L₂ i)) ⟨k, hk⟩).imp
              (MSFormula.conjList (Classical.arbitrary _) (L₂ ⟨k, hk⟩))) := by
          simp only [lt_self_iff_false, ↓reduceIte]
          by_cases hidx_eq : (⟨k, hk⟩ : Fin n) = i
          · rw [hidx_eq, Function.update_self]
            exact msProvable_imp_refl Λ _
          · simp only [Function.update_of_ne hidx_eq, baseArgs, L_comb, dite_eq_right hidx_eq]
            exact msProvable_conjList_intro Λ fun χ hχ ↦
              msProvable_conjList_mem Λ (List.mem_append_right (L₁ ⟨k, hk⟩) hχ)
        have hmono := msProvable_dia_mono Λ (m := m) (i := ⟨k, hk⟩)
          (args := fun j : Fin n ↦
            if j.1 < k then MSFormula.conjList (Classical.arbitrary _) (L₂ j)
            else Function.update baseArgs i
              (MSFormula.conjList (Classical.arbitrary _) (L₂ i)) j)
          (ψ := MSFormula.conjList (Classical.arbitrary _) (L₂ ⟨k, hk⟩)) hidx_imp
        have hupd : Function.update (fun j : Fin n ↦
            if j.1 < k then MSFormula.conjList (Classical.arbitrary _) (L₂ j)
            else Function.update baseArgs i
              (MSFormula.conjList (Classical.arbitrary _) (L₂ i)) j) ⟨k, hk⟩
            (MSFormula.conjList (Classical.arbitrary _) (L₂ ⟨k, hk⟩)) =
            fun j : Fin n ↦
              if j.1 < k + 1 then MSFormula.conjList (Classical.arbitrary _) (L₂ j)
              else Function.update baseArgs i
                (MSFormula.conjList (Classical.arbitrary _) (L₂ i)) j := by
          ext j
          by_cases hj : j = ⟨k, hk⟩
          · subst hj; simp
          · have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
            have hlt : j.1 < k + 1 ↔ j.1 < k := Nat.lt_succ_iff_lt_or_eq.trans
              ⟨fun h ↦ h.resolve_right hne, Or.inl⟩
            simp [hj, hlt]
        rw [hupd] at hmono
        exact msProvable_imp_trans ih' hmono
    have hto₁ : MSProvable Λ
        ((@MSFormula.dia sig P m (Function.update baseArgs i
            (MSFormula.conjList (Classical.arbitrary _) (L₁ i)))).imp
          (@MSFormula.dia sig P m
            (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L₁ j)))) := by
      simpa using hstep_to₁ n le_rfl
    have hto₂ : MSProvable Λ
        ((@MSFormula.dia sig P m (Function.update baseArgs i
            (MSFormula.conjList (Classical.arbitrary _) (L₂ i)))).imp
          (@MSFormula.dia sig P m
            (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L₂ j)))) := by
      simpa using hstep_to₂ n le_rfl
    have hfinal : @MSFormula.dia sig P m
        (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L₁ j)) ∈ w.1 ∨
        @MSFormula.dia sig P m
          (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L₂ j)) ∈ w.1 := by
      have hor_mem' : ((@MSFormula.dia sig P m
            (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L₁ j))).or
          (@MSFormula.dia sig P m
            (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L₂ j)))) ∈ w.1 :=
        w.2.mem_of_setProvable (msSetProvable_mp (msSetProvable_mem Λ hor_mem)
          (msSetProvable_of_msProvable w.1 (.mp hto₂ (.mp hto₁ (.pl fun b hb ↦ by
            simp only [MSFormula.or_def, hb.imp, hb.neg, hb.and]
            cases b (@MSFormula.dia sig P m (Function.update baseArgs i
              (MSFormula.conjList (Classical.arbitrary _) (L₁ i)))) <;>
              cases b (@MSFormula.dia sig P m (Function.update baseArgs i
                (MSFormula.conjList (Classical.arbitrary _) (L₂ i)))) <;>
              cases b (@MSFormula.dia sig P m
                (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L₁ j))) <;>
              cases b (@MSFormula.dia sig P m
                (fun j ↦ MSFormula.conjList (Classical.arbitrary _) (L₂ j))) <;> rfl)))))
      by_contra hneither
      push Not at hneither
      have hn1 := (w.2.neg_mem_iff _).mpr hneither.1
      have hn2 := (w.2.neg_mem_iff _).mpr hneither.2
      have hboth := (w.2.and_mem_iff _ _).mpr ⟨hn1, hn2⟩
      exact (w.2.neg_mem_iff _).mp hor_mem' hboth
    exact hfinal.elim hdia₁ hdia₂
  refine ⟨fun i ↦ ⟨proj U i, hUmax_coord i⟩, fun i ↦ hU₀U (rfl : (⟨i, ψ i⟩ : Elem).2 = ψ i),
    fun χ hχ ↦ ?_⟩
  have hsingle : ∀ i : Fin n, ∀ φ ∈ [χ i], (⟨i, φ⟩ : Elem) ∈ U := by
    intro i φ hφ
    simp only [List.mem_singleton] at hφ
    subst hφ
    exact hχ i
  simpa [MSFormula.conjList_singleton] using hUcomp (fun i ↦ [χ i]) hsingle

/-- Lemma 1(c) (`truthlemma`): the truth lemma for the canonical model
$\mathfrak{M}^{\mathbf{K}\Lambda}$: $\mathfrak{M}^{\mathbf{K}\Lambda}, w \models_s \phi \iff
\phi \in w$. -/
theorem canonicalMSModel_truth_iff {Λ : MSLogic sig P}
    (hΛcons : ∀ s : sig.S, MSConsistent Λ (∅ : Set (MSFormula sig P s)))
    {s : sig.S} (w : CanonicalWorld Λ s) (φ : MSFormula sig P s) :
    (canonicalMSModel Λ hΛcons).Satisfies w φ ↔ φ ∈ w.1 := by
  induction φ with
  | var p => rfl
  | neg φ ih =>
    change ¬ (canonicalMSModel Λ hΛcons).Satisfies w φ ↔ φ.neg ∈ w.1
    rw [ih, w.2.neg_mem_iff]
  | and φ ψ ih₁ ih₂ =>
    change ((canonicalMSModel Λ hΛcons).Satisfies w φ ∧
      (canonicalMSModel Λ hΛcons).Satisfies w ψ) ↔ (φ.and ψ) ∈ w.1
    rw [ih₁, ih₂, w.2.and_mem_iff]
  | dia m args ih =>
    constructor
    · rintro ⟨us, hrel, hus⟩
      exact hrel args (fun i ↦ (ih i (us i)).mp (hus i))
    · intro hdia
      obtain ⟨us, hargs, hrel⟩ := canonicalMSModel_dia_exists Λ m w args hdia
      exact ⟨us, hrel, fun i ↦ (ih i (us i)).mpr (hargs i)⟩
  | box m args ih =>
    constructor
    · intro hbox
      by_contra hnot
      have hnot_nn : @MSFormula.box sig P m (fun i ↦ (args i).neg.neg) ∉ w.1 := by
        intro hnn
        apply hnot
        have hstep : ∀ k : ℕ, (hk : k ≤ (sig.inArity m).length) →
            @MSFormula.box sig P m (fun i : Fin (sig.inArity m).length ↦
              if i.1 < k then args i else (args i).neg.neg) ∈ w.1 := by
          intro k hk
          induction k with
          | zero => simpa using hnn
          | succ k ihk =>
            have ih' := ihk (Nat.le_of_succ_le hk)
            let idx : Fin (sig.inArity m).length := ⟨k, hk⟩
            have hmono := msProvable_box_mono Λ (m := m) (i := idx)
              (args := fun i ↦ if i.1 < k then args i else (args i).neg.neg)
              (ψ := args idx) (by
                simp only [idx, lt_self_iff_false, ↓reduceIte]
                exact .pl fun b hb ↦ by simp only [hb.imp, hb.neg]; cases b (args idx) <;> rfl)
            rw [update_ite_lt args (fun i ↦ (args i).neg.neg) k hk] at hmono
            exact w.2.mem_of_setProvable
              (msSetProvable_mp (msSetProvable_mem Λ ih') (msSetProvable_of_msProvable w.1 hmono))
        simpa using hstep (sig.inArity m).length le_rfl
      have hnegbox : (@MSFormula.box sig P m (fun i ↦ (args i).neg.neg)).neg ∈ w.1 :=
        (w.2.neg_mem_iff _).mpr hnot_nn
      have hdia : @MSFormula.dia sig P m (fun i ↦ (args i).neg) ∈ w.1 :=
        w.2.mem_of_setProvable (msSetProvable_mp (msSetProvable_mem Λ hnegbox)
          (msSetProvable_of_msProvable w.1 (.mp (MSProvable.dual_ax m (fun i ↦ (args i).neg))
            (.pl fun b hb ↦ by
              simp only [MSFormula.iff_def, hb.imp, hb.and, hb.neg]
              generalize b (@MSFormula.dia _ _ m (fun i ↦ (args i).neg)) = d
              generalize b (@MSFormula.box _ _ m _) = bx
              cases d <;> cases bx <;> rfl))))
      obtain ⟨us, hnegargs, hrel⟩ := canonicalMSModel_dia_exists Λ m w (fun i ↦ (args i).neg) hdia
      obtain ⟨i, hi⟩ := hbox us hrel
      exact ((us i).2.neg_mem_iff (args i)).mp (hnegargs i) ((ih i (us i)).mp hi)
    · intro hbox us hrel
      obtain ⟨i, hi⟩ := (canonicalMSModel_box_iff Λ m w us).mp hrel args hbox
      exact ⟨i, (ih i (us i)).mpr hi⟩

/-- Proposition 3 (`compcanonic`): every $\mathbf{K}\Lambda$-consistent set of formulas
$\Phi_s \subseteq Fm_s$ is satisfied in the canonical model $\mathfrak{M}^{\mathbf{K}\Lambda}$. -/
theorem canonicalMSModel_satisfiesSet {Λ : MSLogic sig P}
    (hΛcons : ∀ s : sig.S, MSConsistent Λ (∅ : Set (MSFormula sig P s)))
    {s : sig.S} {Φ : Set (MSFormula sig P s)} (hΦ : MSConsistent Λ Φ) :
    ∃ w : (canonicalMSModel Λ hΛcons).frame.W s,
      (canonicalMSModel Λ hΛcons).SatisfiesSet w Φ := by
  obtain ⟨Γ, hΦΓ, hΓmax⟩ := exists_msMaxConsistent_superset (Λ := Λ) hΦ
  refine ⟨⟨Γ, hΓmax⟩, fun φ hφ ↦ ?_⟩
  exact (canonicalMSModel_truth_iff hΛcons ⟨Γ, hΓmax⟩ φ).mpr (hΦΓ hφ)

omit [∀ s, Nonempty (P s)] in
/-- Lift the world domains of a many-sorted relational frame to a higher universe via `ULift`. -/
def uliftMSFrame (F : MSFrame.{u, v, u'} sig) :
    MSFrame.{u, v, max u' u''} sig where
  W s := ULift.{u''} (F.W s)
  nonempty s := let ⟨w⟩ := F.nonempty s; ⟨ULift.up w⟩
  rel m := {(w, us) | (w.down, fun i ↦ (us i).down) ∈ F.rel m}

omit [∀ s, Nonempty (P s)] in
/-- Lift the world domains of a many-sorted relational model to a higher universe via `ULift`. -/
def uliftMSModel (M : MSModel.{u, v, w, u'} sig P) :
    MSModel.{u, v, w, max u' u''} sig P where
  frame := uliftMSFrame.{u, v, u', u''} M.frame
  val s p := {w | w.down ∈ M.val s p}

omit [∀ s, Nonempty (P s)] in
/-- Lifting a model's world universe via `ULift` preserves formula satisfaction. -/
theorem uliftMSModel_satisfies_iff (M : MSModel.{u, v, w, u'} sig P)
    {s : sig.S} (w : M.frame.W s) (φ : MSFormula sig P s) :
    (uliftMSModel.{u, v, w, u', u''} M).Satisfies (ULift.up w) φ ↔ M.Satisfies w φ := by
  induction φ with
  | var p => rfl
  | neg φ ih => exact not_congr (ih w)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ w) (ih₂ w)
  | dia m args ih =>
    constructor
    · rintro ⟨us, hrel, hus⟩
      exact ⟨fun i ↦ (us i).down, hrel, fun i ↦ (ih i (us i).down).mp (hus i)⟩
    · rintro ⟨us, hrel, hus⟩
      exact ⟨fun i ↦ ULift.up (us i), hrel, fun i ↦ (ih i (us i)).mpr (hus i)⟩
  | box m args ih =>
    constructor
    · intro h us hrel
      obtain ⟨i, hi⟩ := h (fun i ↦ ULift.up (us i)) hrel
      exact ⟨i, (ih i (us i)).mp hi⟩
    · intro h us hrel
      obtain ⟨i, hi⟩ := h (fun i ↦ (us i).down) hrel
      exact ⟨i, (ih i (us i).down).mpr hi⟩

omit [∀ s, Nonempty (P s)] in
/-- Lifting a model's world universe via `ULift` preserves satisfaction of formula sets. -/
theorem uliftMSModel_satisfiesSet_iff (M : MSModel.{u, v, w, u'} sig P)
    {s : sig.S} (w : M.frame.W s) (Φ : Set (MSFormula sig P s)) :
    (uliftMSModel.{u, v, w, u', u''} M).SatisfiesSet (ULift.up w) Φ ↔ M.SatisfiesSet w Φ :=
  forall₂_congr fun φ _ ↦ uliftMSModel_satisfies_iff.{u, v, w, u', u''} M w φ

/-- Proposition 2 (`suffconstrongcomp`): $\mathbf{K}\Lambda$ is strongly complete with respect
to a class of models $\mathcal{C}$ if and only if every $\mathbf{K}\Lambda$-consistent set of
formulas is satisfied in some model in $\mathcal{C}$. -/
theorem strongComplete_iff_consistent_satisfiable {Λ : MSLogic sig P}
    (C : MSModel.{u, v, w, u'} sig P → Prop) :
    (∀ {s : sig.S} (Φ : Set (MSFormula sig P s)) (φ : MSFormula sig P s),
      SemConseq C Φ φ → MSSetProvable Λ Φ φ) ↔
      (∀ {s : sig.S} (Γ : Set (MSFormula sig P s)), MSConsistent Λ Γ →
        ∃ (M : MSModel.{u, v, w, u'} sig P) (_ : C M) (w : M.frame.W s),
          M.SatisfiesSet w Γ) := by
  constructor
  · intro hcomp s Γ hΓ
    by_contra hunsat
    push Not at hunsat
    have hconseq : SemConseq C Γ (MSFormula.botOf (Classical.arbitrary (P s))) := by
      intro M hCM w hw
      exact absurd hw (hunsat M hCM w)
    exact hΓ (hcomp Γ _ hconseq)
  · intro hsat s Φ φ hconseq
    by_contra hnot
    have hcons : MSConsistent Λ (insert φ.neg Φ) := by
      intro hins
      apply hnot
      have hded : MSSetProvable Λ Φ
          (φ.neg.imp (MSFormula.botOf (Classical.arbitrary (P s)))) :=
        msSetProvable_deduction.mp hins
      rcases hded with ⟨L, hL, hp⟩
      refine ⟨L, hL, msProvable_imp_trans hp (.pl fun b hb ↦ ?_)⟩
      simp only [MSFormula.botOf_def, MSFormula.topOf_def, hb.imp, hb.neg, Bool.not_or_self]
      cases b φ <;> rfl
    obtain ⟨M, hCM, w, hw⟩ := hsat (insert φ.neg Φ) hcons
    have hΦw : M.SatisfiesSet w Φ :=
      fun ψ hψ ↦ hw ψ (Set.mem_insert_of_mem _ hψ)
    have hnegw : M.Satisfies w φ.neg := hw φ.neg (Set.mem_insert _ _)
    exact absurd (hconseq M hCM w hΦw) hnegw

/-- The minimal normal many-sorted modal logic $\mathbf{K}_{(S, \Sigma)}$
($\Lambda = \emptyset$). -/
def minimalMSLogic (sig : ManySortedSignature.{u, v}) (P : sig.S → Type w) :
    MSLogic sig P :=
  fun _ ↦ ∅

/-- Soundness of the minimal system $\mathbf{K}_{(S, \Sigma)}$ with respect to the class of all
many-sorted relational models in an arbitrary world universe `u'`. -/
theorem kSystem_sound {s : sig.S} (Φ : Set (MSFormula sig P s)) (φ : MSFormula sig P s)
    (hp : MSSetProvable (minimalMSLogic sig P) Φ φ) :
    SemConseq (fun _ : MSModel.{u, v, w, u'} sig P ↦ True) Φ φ := by
  intro M _ w hΦ
  exact msSetProvable_sound (F := M.frame) (fun _ _ hax ↦ by simp [minimalMSLogic] at hax)
    hp M rfl w hΦ

/-- Theorem 2 (`mainsoundcomplete`): the minimal system $\mathbf{K}_{(S, \Sigma)}$ is sound and
strongly complete with respect to the class of all many-sorted relational models. -/
theorem kSystem_sound_and_strongly_complete {s : sig.S}
    (Φ : Set (MSFormula sig P s)) (φ : MSFormula sig P s) :
    MSSetProvable (minimalMSLogic sig P) Φ φ ↔
      SemConseq (fun _ : MSModel.{u, v, w, max u v w u'} sig P ↦ True) Φ φ := by
  have hcons_empty : ∀ s' : sig.S,
      MSConsistent (minimalMSLogic sig P) (∅ : Set (MSFormula sig P s')) := by
    intro s' hemp
    let F₀ : MSFrame.{u, v, 0} sig :=
      { W := fun _ ↦ PUnit
        nonempty := fun _ ↦ ⟨PUnit.unit⟩
        rel := fun _ ↦ ∅ }
    have hsound := kSystem_sound.{u, v, w, 0} (∅ : Set (MSFormula sig P s')) _ hemp
    have hbot := hsound ⟨F₀, fun _ _ ↦ ∅⟩ trivial PUnit.unit (fun _ h ↦ False.elim h)
    exact MSModel.not_satisfies_botOf hbot
  constructor
  · exact kSystem_sound Φ φ
  · intro hconseq
    refine (strongComplete_iff_consistent_satisfiable
      (fun _ : MSModel.{u, v, w, max u v w u'} sig P ↦ True)).mpr ?_ Φ φ hconseq
    intro s' Γ hΓ
    obtain ⟨w, hw⟩ := canonicalMSModel_satisfiesSet hcons_empty hΓ
    exact ⟨uliftMSModel.{u, v, w, max u v w, u'}
      (canonicalMSModel (minimalMSLogic sig P) hcons_empty),
      trivial, ULift.up w, (uliftMSModel_satisfiesSet_iff _ w Γ).mpr hw⟩

end CanonicalModel

end Papers.arxiv_2309_04115
