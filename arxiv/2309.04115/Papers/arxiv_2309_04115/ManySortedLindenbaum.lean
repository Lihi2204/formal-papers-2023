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

public import Mathlib.Order.Zorn
public import Papers.arxiv_2309_04115.ManySortedModal

/-!
# Deduction Theorem, Lindenbaum's Lemma, and Modal Distribution for $\mathbf{K}\Lambda$

This module establishes the proof-theoretic infrastructure for many-sorted normal modal logics
$\mathbf{K}\Lambda$ from Subsection 1.1 of Howlader and Liau (*Two-sorted Modal Logic for
Formal and Rough Concepts*, `arXiv:2309.04115v1`):

- Set-derivability rules, the deduction theorem `msSetProvable_deduction`, maximal consistency
  `MSMaxConsistent`, and Lindenbaum's extension lemma `exists_msMaxConsistent_superset`.
- Monotonicity and diamond-over-disjunction distribution lemmas `msProvable_box_mono`,
  `msProvable_dia_mono`, and `msProvable_dia_or` used in the canonical model truth lemma.

## Main declarations

- `msSetProvable_deduction`: deduction theorem for $\Phi \vdash_s^{\mathbf{K}\Lambda} \phi$.
- `MSMaxConsistent`, `exists_msMaxConsistent_superset`: Lindenbaum's lemma.
- `msProvable_box_mono`, `msProvable_dia_mono`, `msProvable_dia_or`: modal distribution lemmas.

## Source correspondence

- `main.tex` (Subsection 1.1, lines 209–245): proof-theoretic
  lemmas supporting Proposition 3, Lemma 1, and Theorem 2.

## Formalization notes

None. All proofs in this module rely only on standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2309_04115

universe u v w u'

section CanonicalModel

variable {sig : ManySortedSignature.{u, v}} {P : sig.S → Type w} [∀ s, Nonempty (P s)]

omit [∀ s, Nonempty (P s)] in
lemma msProvable_imp_refl (Λ : MSLogic sig P) {s : sig.S} (φ : MSFormula sig P s) :
    MSProvable Λ (φ.imp φ) :=
  .pl fun b hb ↦ by simp [hb.imp]

omit [∀ s, Nonempty (P s)] in
lemma msProvable_imp_and {Λ : MSLogic sig P} {s : sig.S} {χ φ ψ : MSFormula sig P s}
    (h1 : MSProvable Λ (χ.imp φ)) (h2 : MSProvable Λ (χ.imp ψ)) :
    MSProvable Λ (χ.imp (φ.and ψ)) :=
  .mp h2 (.mp h1 (.pl fun b hb ↦ by
    simp only [hb.imp, hb.and]
    cases b χ <;> cases b φ <;> cases b ψ <;> rfl))

omit [∀ s, Nonempty (P s)] in
lemma msProvable_imp_trans {Λ : MSLogic sig P} {s : sig.S} {φ ψ χ : MSFormula sig P s}
    (h1 : MSProvable Λ (φ.imp ψ)) (h2 : MSProvable Λ (ψ.imp χ)) :
    MSProvable Λ (φ.imp χ) :=
  .mp h2 (.mp h1 (.pl fun b hb ↦ by
    simp only [hb.imp]
    cases b φ <;> cases b ψ <;> cases b χ <;> rfl))

lemma msProvable_conjList_intro (Λ : MSLogic sig P) {s : sig.S}
    {L : List (MSFormula sig P s)} {χ : MSFormula sig P s}
    (h : ∀ φ ∈ L, MSProvable Λ (χ.imp φ)) :
    MSProvable Λ (χ.imp (MSFormula.conjList (Classical.arbitrary (P s)) L)) := by
  induction L with
  | nil =>
    exact .pl fun b hb ↦ by
      simp only [MSFormula.conjList_nil, MSFormula.topOf_def, hb.imp, Bool.not_or_self]
      cases b χ <;> rfl
  | cons a tl ih =>
    cases tl with
    | nil =>
      simpa [MSFormula.conjList_singleton] using h a (by simp)
    | cons d rest =>
      rw [MSFormula.conjList_cons_cons]
      exact msProvable_imp_and (h a (by simp)) (ih fun φ hφ ↦ h φ (by simp [hφ]))

lemma msProvable_conjList_mem (Λ : MSLogic sig P) {s : sig.S}
    {L : List (MSFormula sig P s)} {φ : MSFormula sig P s} (hφ : φ ∈ L) :
    MSProvable Λ ((MSFormula.conjList (Classical.arbitrary (P s)) L).imp φ) := by
  induction L with
  | nil => simp at hφ
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hφ
      subst hφ
      exact msProvable_imp_refl Λ _
    | cons d rest =>
      rw [MSFormula.conjList_cons_cons]
      rcases List.mem_cons.mp hφ with heq | hrest
      · subst heq
        exact .pl fun b hb ↦ by
          simp only [hb.imp, hb.and]
          cases b φ <;>
            cases b (MSFormula.conjList (Classical.arbitrary (P s)) (d :: rest)) <;> rfl
      · exact msProvable_imp_trans (.pl fun b hb ↦ by
          simp only [hb.imp, hb.and]
          cases b a <;>
            cases b (MSFormula.conjList (Classical.arbitrary (P s)) (d :: rest)) <;> rfl)
          (ih hrest)

lemma msSetProvable_of_msProvable {Λ : MSLogic sig P} {s : sig.S} (Φ : Set (MSFormula sig P s))
    {φ : MSFormula sig P s} (h : MSProvable Λ φ) : MSSetProvable Λ Φ φ := by
  refine ⟨[], by simp, .mp h (.pl fun b hb ↦ ?_)⟩
  simp only [hb.imp]
  cases b (MSFormula.conjList (Classical.arbitrary (P s)) []) <;> cases b φ <;> rfl

lemma msSetProvable_mem (Λ : MSLogic sig P) {s : sig.S} {Φ : Set (MSFormula sig P s)}
    {φ : MSFormula sig P s} (h : φ ∈ Φ) : MSSetProvable Λ Φ φ :=
  ⟨[φ], by simpa using h, msProvable_imp_refl Λ φ⟩

lemma msSetProvable_mono {Λ : MSLogic sig P} {s : sig.S} {Φ Ψ : Set (MSFormula sig P s)}
    (hsub : Φ ⊆ Ψ) {φ : MSFormula sig P s} (h : MSSetProvable Λ Φ φ) :
    MSSetProvable Λ Ψ φ := by
  rcases h with ⟨L, hL, hp⟩
  exact ⟨L, fun ψ hψ ↦ hsub (hL ψ hψ), hp⟩

lemma msSetProvable_mp {Λ : MSLogic sig P} {s : sig.S} {Φ : Set (MSFormula sig P s)}
    {φ ψ : MSFormula sig P s}
    (h1 : MSSetProvable Λ Φ φ) (h2 : MSSetProvable Λ Φ (φ.imp ψ)) :
    MSSetProvable Λ Φ ψ := by
  rcases h1 with ⟨L₁, hL₁, hp₁⟩
  rcases h2 with ⟨L₂, hL₂, hp₂⟩
  refine ⟨L₁ ++ L₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hL₁ χ) (hL₂ χ), ?_⟩
  have hL₁' : MSProvable Λ
      ((MSFormula.conjList (Classical.arbitrary (P s)) (L₁ ++ L₂)).imp
        (MSFormula.conjList (Classical.arbitrary (P s)) L₁)) :=
    msProvable_conjList_intro Λ fun χ hχ ↦
      msProvable_conjList_mem Λ (List.mem_append_left L₂ hχ)
  have hL₂' : MSProvable Λ
      ((MSFormula.conjList (Classical.arbitrary (P s)) (L₁ ++ L₂)).imp
        (MSFormula.conjList (Classical.arbitrary (P s)) L₂)) :=
    msProvable_conjList_intro Λ fun χ hχ ↦
      msProvable_conjList_mem Λ (List.mem_append_right L₁ hχ)
  exact .mp (msProvable_imp_and (msProvable_imp_trans hL₁' hp₁) (msProvable_imp_trans hL₂' hp₂))
    (.pl fun b hb ↦ by
      simp only [hb.imp, hb.and]
      cases b (MSFormula.conjList (Classical.arbitrary (P s)) (L₁ ++ L₂)) <;>
        cases b φ <;> cases b ψ <;> rfl)

lemma msSetProvable_deduction {Λ : MSLogic sig P} {s : sig.S} {Φ : Set (MSFormula sig P s)}
    {φ ψ : MSFormula sig P s} :
    MSSetProvable Λ (insert φ Φ) ψ ↔ MSSetProvable Λ Φ (φ.imp ψ) := by
  classical
  constructor
  · rintro ⟨L, hL, hp⟩
    let L' := L.filter (fun χ ↦ decide (χ ≠ φ))
    have hL'Φ : ∀ χ ∈ L', χ ∈ Φ := by
      intro χ hχ
      have hmem := List.mem_filter.mp hχ
      have hne : χ ≠ φ := of_decide_eq_true hmem.2
      exact (Set.mem_insert_iff.mp (hL χ hmem.1)).resolve_left hne
    refine ⟨L', hL'Φ, ?_⟩
    have hall : MSProvable Λ
        (((MSFormula.conjList (Classical.arbitrary (P s)) L').and φ).imp
          (MSFormula.conjList (Classical.arbitrary (P s)) L)) := by
      refine msProvable_conjList_intro Λ fun χ hχ ↦ ?_
      by_cases hEq : χ = φ
      · subst hEq
        exact .pl fun b hb ↦ by
          simp only [hb.imp, hb.and]
          cases b (MSFormula.conjList (Classical.arbitrary (P s)) L') <;> cases b χ <;> rfl
      · have hχ' : χ ∈ L' := List.mem_filter.mpr ⟨hχ, decide_eq_true hEq⟩
        exact msProvable_imp_trans (.pl fun b hb ↦ by
          simp only [hb.imp, hb.and]
          cases b (MSFormula.conjList (Classical.arbitrary (P s)) L') <;> cases b φ <;> rfl)
          (msProvable_conjList_mem Λ hχ')
    exact .mp (msProvable_imp_trans hall hp) (.pl fun b hb ↦ by
      simp only [hb.imp, hb.and]
      cases b (MSFormula.conjList (Classical.arbitrary (P s)) L') <;>
        cases b φ <;> cases b ψ <;> rfl)
  · rintro ⟨L, hL, hp⟩
    refine ⟨φ :: L, ?_, ?_⟩
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hrest
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hL χ hrest)
    · have h1 : MSProvable Λ
          ((MSFormula.conjList (Classical.arbitrary (P s)) (φ :: L)).imp φ) :=
        msProvable_conjList_mem Λ (by simp)
      have h2 : MSProvable Λ
          ((MSFormula.conjList (Classical.arbitrary (P s)) (φ :: L)).imp
            (MSFormula.conjList (Classical.arbitrary (P s)) L)) :=
        msProvable_conjList_intro Λ fun χ hχ ↦ msProvable_conjList_mem Λ (by simp [hχ])
      exact .mp (msProvable_imp_and h1 (msProvable_imp_trans h2 hp)) (.pl fun b hb ↦ by
        simp only [hb.imp, hb.and]
        cases b (MSFormula.conjList (Classical.arbitrary (P s)) (φ :: L)) <;>
          cases b φ <;> cases b ψ <;> rfl)

lemma msConsistent_insert_of_not_provable_neg {Λ : MSLogic sig P} {s : sig.S}
    {Φ : Set (MSFormula sig P s)} {φ : MSFormula sig P s}
    (hneg : ¬ MSSetProvable Λ Φ φ.neg) : MSConsistent Λ (insert φ Φ) := by
  intro hins
  have himp := msSetProvable_deduction.mp hins
  rcases himp with ⟨L, hL, hp⟩
  apply hneg
  refine ⟨L, hL, msProvable_imp_trans hp (.pl fun b hb ↦ ?_)⟩
  simp only [MSFormula.botOf_def, MSFormula.topOf_def, hb.imp, hb.neg, Bool.not_or_self]
  cases b φ <;> rfl

/-- A set $\Gamma \subseteq Fm_s$ is maximally $\mathbf{K}\Lambda$-consistent if it is
$\mathbf{K}\Lambda$-consistent and no proper superset in $Fm_s$ is $\mathbf{K}\Lambda$-consistent.
-/
structure MSMaxConsistent (Λ : MSLogic sig P) {s : sig.S}
    (Γ : Set (MSFormula sig P s)) : Prop where
  consistent : MSConsistent Λ Γ
  maximal : ∀ Δ : Set (MSFormula sig P s), Γ ⊆ Δ → MSConsistent Λ Δ → Δ = Γ

/-- Lindenbaum's lemma: every $\mathbf{K}\Lambda$-consistent set $\Phi \subseteq Fm_s$ extends to a
maximally $\mathbf{K}\Lambda$-consistent set $\Gamma \supseteq \Phi$. -/
theorem exists_msMaxConsistent_superset {Λ : MSLogic sig P} {s : sig.S}
    {Φ : Set (MSFormula sig P s)} (hΦ : MSConsistent Λ Φ) :
    ∃ Γ : Set (MSFormula sig P s), Φ ⊆ Γ ∧ MSMaxConsistent Λ Γ := by
  let S₀ : Set (Set (MSFormula sig P s)) := {Δ | Φ ⊆ Δ ∧ MSConsistent Λ Δ}
  obtain ⟨Γ, hΓmem, hΓmax⟩ := zorn_subset_nonempty S₀ (fun c hcS hchain hne ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun Δ hΔ ↦ Set.subset_sUnion_of_mem hΔ⟩
    · obtain ⟨Δ₀, hΔ₀⟩ := hne
      exact (hcS hΔ₀).1.trans (Set.subset_sUnion_of_mem hΔ₀)
    · rintro ⟨L, hL, hp⟩
      have hfin : ∀ L' : List (MSFormula sig P s),
          (∀ ψ ∈ L', ψ ∈ ⋃₀ c) → ∃ Δ ∈ c, ∀ ψ ∈ L', ψ ∈ Δ := by
        intro L'
        induction L' with
        | nil =>
          intro _
          obtain ⟨Δ₀, hΔ₀⟩ := hne
          exact ⟨Δ₀, hΔ₀, by simp⟩
        | cons a tl ih =>
          intro hL'
          obtain ⟨Δ₁, hΔ₁c, htl⟩ := ih (fun ψ hψ ↦ hL' ψ (by simp [hψ]))
          obtain ⟨Δ₂, hΔ₂c, ha⟩ := hL' a (by simp)
          rcases hchain.total hΔ₁c hΔ₂c with h12 | h21
          · refine ⟨Δ₂, hΔ₂c, fun ψ hψ ↦ ?_⟩
            rcases List.mem_cons.mp hψ with rfl | hrest
            · exact ha
            · exact h12 (htl ψ hrest)
          · refine ⟨Δ₁, hΔ₁c, fun ψ hψ ↦ ?_⟩
            rcases List.mem_cons.mp hψ with rfl | hrest
            · exact h21 ha
            · exact htl ψ hrest
      obtain ⟨Δ, hΔc, hLΔ⟩ := hfin L hL
      exact (hcS hΔc).2 ⟨L, hLΔ, hp⟩) Φ ⟨Set.Subset.rfl, hΦ⟩
  have hΦΓ : Φ ⊆ Γ := hΓmem
  have hΓcons : MSConsistent Λ Γ := hΓmax.prop.2
  refine ⟨Γ, hΦΓ, ⟨hΓcons, fun Δ hΓΔ hΔcons ↦ ?_⟩⟩
  exact (hΓmax.eq_of_le ⟨hΦΓ.trans hΓΔ, hΔcons⟩ hΓΔ).symm

lemma MSMaxConsistent.mem_of_setProvable {Λ : MSLogic sig P} {s : sig.S}
    {Γ : Set (MSFormula sig P s)} (hΓ : MSMaxConsistent Λ Γ) {φ : MSFormula sig P s}
    (hp : MSSetProvable Λ Γ φ) : φ ∈ Γ := by
  by_contra hnot
  have hcons : MSConsistent Λ (insert φ Γ) := by
    intro hins
    apply hΓ.consistent
    rcases hins with ⟨L, hL, hbot⟩
    have hded : MSSetProvable Λ Γ (φ.imp (MSFormula.botOf (Classical.arbitrary (P s)))) :=
      msSetProvable_deduction.mp ⟨L, hL, hbot⟩
    exact msSetProvable_mp hp hded
  have heq := hΓ.maximal (insert φ Γ) (Set.subset_insert _ _) hcons
  exact hnot (heq ▸ Set.mem_insert φ Γ)

lemma MSMaxConsistent.mem_of_provable {Λ : MSLogic sig P} {s : sig.S}
    {Γ : Set (MSFormula sig P s)} (hΓ : MSMaxConsistent Λ Γ) {φ : MSFormula sig P s}
    (hp : MSProvable Λ φ) : φ ∈ Γ :=
  hΓ.mem_of_setProvable (msSetProvable_of_msProvable Γ hp)

lemma MSMaxConsistent.neg_mem_iff {Λ : MSLogic sig P} {s : sig.S}
    {Γ : Set (MSFormula sig P s)} (hΓ : MSMaxConsistent Λ Γ) (φ : MSFormula sig P s) :
    φ.neg ∈ Γ ↔ φ ∉ Γ := by
  constructor
  · intro hneg hmem
    apply hΓ.consistent
    exact msSetProvable_mp (msSetProvable_mem Λ hmem)
      (msSetProvable_mp (msSetProvable_mem Λ hneg)
        (msSetProvable_of_msProvable Γ (.pl fun b hb ↦ by
          simp only [MSFormula.botOf_def, MSFormula.topOf_def, hb.imp, hb.neg, Bool.not_or_self]
          cases b φ <;> rfl)))
  · intro hnot
    by_contra hneg
    have hcons : MSConsistent Λ (insert φ Γ) :=
      msConsistent_insert_of_not_provable_neg fun hp ↦ hneg (hΓ.mem_of_setProvable hp)
    have heq := hΓ.maximal (insert φ Γ) (Set.subset_insert _ _) hcons
    exact hnot (heq ▸ Set.mem_insert φ Γ)

lemma MSMaxConsistent.and_mem_iff {Λ : MSLogic sig P} {s : sig.S}
    {Γ : Set (MSFormula sig P s)} (hΓ : MSMaxConsistent Λ Γ) (φ ψ : MSFormula sig P s) :
    (φ.and ψ) ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  constructor
  · intro hand
    refine ⟨hΓ.mem_of_setProvable (msSetProvable_mp (msSetProvable_mem Λ hand)
        (msSetProvable_of_msProvable Γ (.pl fun b hb ↦ by
          simp only [hb.imp, hb.and]; cases b φ <;> cases b ψ <;> rfl))),
      hΓ.mem_of_setProvable (msSetProvable_mp (msSetProvable_mem Λ hand)
        (msSetProvable_of_msProvable Γ (.pl fun b hb ↦ by
          simp only [hb.imp, hb.and]; cases b φ <;> cases b ψ <;> rfl)))⟩
  · rintro ⟨hφ, hψ⟩
    exact hΓ.mem_of_setProvable (msSetProvable_mp (msSetProvable_mem Λ hψ)
      (msSetProvable_mp (msSetProvable_mem Λ hφ)
        (msSetProvable_of_msProvable Γ (.pl fun b hb ↦ by
          simp only [hb.imp, hb.and]; cases b φ <;> cases b ψ <;> rfl))))

omit [∀ s, Nonempty (P s)] in
lemma msProvable_box_mono (Λ : MSLogic sig P) {m : sig.Mod} {i : Fin (sig.inArity m).length}
    {args : ∀ j : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[j])}
    {ψ : MSFormula sig P ((sig.inArity m)[i])}
    (h : MSProvable Λ ((args i).imp ψ)) :
    MSProvable Λ ((@MSFormula.box sig P m args).imp
      (@MSFormula.box sig P m (Function.update args i ψ))) := by
  have hug : MSProvable Λ
      (@MSFormula.box sig P m (Function.update args i ((args i).imp ψ))) := by
    have h1 := MSProvable.ug (Λ := Λ) m i (Function.update args i ((args i).imp ψ))
    rw [Function.update_self] at h1
    exact h1 h
  exact .mp hug (MSProvable.k_ax m i args ψ)

omit [∀ s, Nonempty (P s)] in
lemma msProvable_dia_mono (Λ : MSLogic sig P) {m : sig.Mod} {i : Fin (sig.inArity m).length}
    {args : ∀ j : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[j])}
    {ψ : MSFormula sig P ((sig.inArity m)[i])}
    (h : MSProvable Λ ((args i).imp ψ)) :
    MSProvable Λ ((@MSFormula.dia sig P m args).imp
      (@MSFormula.dia sig P m (Function.update args i ψ))) := by
  have hneg : MSProvable Λ ((ψ.neg).imp (args i).neg) :=
    .mp h (.pl fun b hb ↦ by
      simp only [hb.imp, hb.neg]
      cases b (args i) <;> cases b ψ <;> rfl)
  have hbox := msProvable_box_mono Λ (m := m) (i := i)
    (args := fun j ↦ (Function.update args i ψ j).neg) (ψ := (args i).neg)
    (by simpa [Function.update_self] using hneg)
  have hupd : Function.update (fun j ↦ (Function.update args i ψ j).neg) i (args i).neg =
      fun j ↦ (args j).neg := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hupd] at hbox
  have hd1 := MSProvable.dual_ax (Λ := Λ) m args
  have hd2 := MSProvable.dual_ax (Λ := Λ) m (Function.update args i ψ)
  have hd1' : MSProvable Λ
      ((@MSFormula.dia sig P m args).imp (@MSFormula.box sig P m (fun j ↦ (args j).neg)).neg) :=
    .mp hd1 (.pl fun b hb ↦ by
      simp only [MSFormula.iff_def, hb.imp, hb.and]
      cases b (@MSFormula.dia sig P m args) <;>
        cases b (@MSFormula.box sig P m (fun j ↦ (args j).neg)).neg <;> rfl)
  have hd2' : MSProvable Λ
      ((@MSFormula.box sig P m (fun j ↦ (Function.update args i ψ j).neg)).neg.imp
        (@MSFormula.dia sig P m (Function.update args i ψ))) :=
    .mp hd2 (.pl fun b hb ↦ by
      simp only [MSFormula.iff_def, hb.imp, hb.and]
      cases b (@MSFormula.dia sig P m (Function.update args i ψ)) <;>
        cases b (@MSFormula.box sig P m (fun j ↦ (Function.update args i ψ j).neg)).neg <;> rfl)
  refine msProvable_imp_trans hd1' (msProvable_imp_trans ?_ hd2')
  exact .mp hbox (.pl fun b hb ↦ by
    simp only [hb.imp, hb.neg]
    cases b (@MSFormula.box sig P m (fun j ↦ (Function.update args i ψ j).neg)) <;>
      cases b (@MSFormula.box sig P m (fun j ↦ (args j).neg)) <;> rfl)

omit [∀ s, Nonempty (P s)] in
lemma msProvable_dia_or (Λ : MSLogic sig P) {m : sig.Mod} {i : Fin (sig.inArity m).length}
    {args : ∀ j : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[j])}
    (φ₁ φ₂ : MSFormula sig P ((sig.inArity m)[i])) :
    MSProvable Λ ((@MSFormula.dia sig P m (Function.update args i (φ₁.or φ₂))).imp
      ((@MSFormula.dia sig P m (Function.update args i φ₁)).or
        (@MSFormula.dia sig P m (Function.update args i φ₂)))) := by
  let bArgs : ∀ j : Fin (sig.inArity m).length, MSFormula sig P ((sig.inArity m)[j]) :=
    fun j ↦ if hji : j = i then hji ▸ (φ₁.neg.and φ₂.neg) else (args j).neg
  have himp_prop : MSProvable Λ
      ((φ₁.neg).imp ((φ₂.neg).imp (φ₁.or φ₂).neg)) :=
    .pl fun b hb ↦ by
      simp only [MSFormula.or_def, hb.imp, hb.neg, hb.and]
      cases b φ₁ <;> cases b φ₂ <;> rfl
  have hstep1 : MSProvable Λ
      ((@MSFormula.box sig P m (Function.update bArgs i φ₁.neg)).imp
        (@MSFormula.box sig P m
          (Function.update bArgs i ((φ₂.neg).imp (φ₁.or φ₂).neg)))) := by
    have hmono := msProvable_box_mono Λ (m := m) (i := i)
      (args := Function.update bArgs i φ₁.neg)
      (ψ := (φ₂.neg).imp (φ₁.or φ₂).neg) (by simpa [Function.update_self] using himp_prop)
    have hupd : Function.update (Function.update bArgs i φ₁.neg) i ((φ₂.neg).imp (φ₁.or φ₂).neg) =
        Function.update bArgs i ((φ₂.neg).imp (φ₁.or φ₂).neg) := by
      ext j; by_cases hji : j = i <;> simp [hji]
    rwa [hupd] at hmono
  have hstep2 : MSProvable Λ
      ((@MSFormula.box sig P m
          (Function.update bArgs i ((φ₂.neg).imp (φ₁.or φ₂).neg))).imp
        ((@MSFormula.box sig P m (Function.update bArgs i φ₂.neg)).imp
          (@MSFormula.box sig P m (Function.update bArgs i (φ₁.or φ₂).neg)))) := by
    have hk := MSProvable.k_ax (Λ := Λ) m i
      (Function.update bArgs i φ₂.neg) (φ₁.or φ₂).neg
    have hupd : Function.update (Function.update bArgs i φ₂.neg) i
        ((Function.update bArgs i φ₂.neg i).imp (φ₁.or φ₂).neg) =
        Function.update bArgs i ((φ₂.neg).imp (φ₁.or φ₂).neg) := by
      ext j; by_cases hji : j = i <;> simp [hji]
    have hupd2 : Function.update (Function.update bArgs i φ₂.neg) i (φ₁.or φ₂).neg =
        Function.update bArgs i (φ₁.or φ₂).neg := by
      ext j; by_cases hji : j = i <;> simp [hji]
    rwa [hupd, hupd2] at hk
  have heq0 : Function.update bArgs i (φ₁.or φ₂).neg =
      fun j ↦ (Function.update args i (φ₁.or φ₂) j).neg := by
    ext j; by_cases hji : j = i
    · subst hji; simp [bArgs]
    · simp [bArgs, hji]
  have heq1 : Function.update bArgs i φ₁.neg =
      fun j ↦ (Function.update args i φ₁ j).neg := by
    ext j; by_cases hji : j = i
    · subst hji; simp [bArgs]
    · simp [bArgs, hji]
  have heq2 : Function.update bArgs i φ₂.neg =
      fun j ↦ (Function.update args i φ₂ j).neg := by
    ext j; by_cases hji : j = i
    · subst hji; simp [bArgs]
    · simp [bArgs, hji]
  have hcomb_raw := msProvable_imp_trans hstep1 hstep2
  rw [heq0, heq1, heq2] at hcomb_raw
  have hd0 := MSProvable.dual_ax (Λ := Λ) m (Function.update args i (φ₁.or φ₂))
  have hd1 := MSProvable.dual_ax (Λ := Λ) m (Function.update args i φ₁)
  have hd2 := MSProvable.dual_ax (Λ := Λ) m (Function.update args i φ₂)
  refine .mp hd2 (.mp hd1 (.mp hd0 (.mp hcomb_raw (.pl fun b hb ↦ ?_))))
  simp only [MSFormula.iff_def, MSFormula.or_def, hb.imp, hb.and, hb.neg]
  generalize b (@MSFormula.dia _ _ m (Function.update args i (φ₁.neg.and φ₂.neg).neg)) = d0
  generalize b (@MSFormula.box _ _ m _) = b0
  generalize b (@MSFormula.dia _ _ m (Function.update args i φ₁)) = d1
  generalize b (@MSFormula.box _ _ m _) = b1
  generalize b (@MSFormula.dia _ _ m (Function.update args i φ₂)) = d2
  generalize b (@MSFormula.box _ _ m _) = b2
  cases d0 <;> cases b0 <;> cases d1 <;> cases b1 <;> cases d2 <;> cases b2 <;> rfl


end CanonicalModel

end Papers.arxiv_2309_04115
