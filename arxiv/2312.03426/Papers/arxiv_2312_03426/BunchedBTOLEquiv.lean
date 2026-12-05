module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Agata Ciabattoni, Didier
   Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti,
   Revantha Ramanayake, "Internal and External Calculi: Ordering the Jungle without Being Lost
   in Translations", arXiv:2312.03426, https://arxiv.org/abs/2312.03426, DOI:
   https://doi.org/10.18778/0138-0680.2025.02. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03426.BunchedBTOLDefs
import Mathlib.Data.Set.Finite.Basic

/-!
# Bunched Implications Logic BI: `BTOL` Invariance Under Bunch Structural Equivalence

This module proves that the `BTOL` translation into repaired `GBI` (`BunchedBTOLDefs.lean`)
respects `LBI` structural bunch equivalence `BunchEquiv` (supporting the structural equivalence,
weakening, and contraction steps of Theorem `\label{thm:BI-TranslationThm-BTOL}` in
`BunchedTranslation.lean`):

- The hole-context well-formedness invariant `HoleCtx μ S` and its preservation under context
  extension (`holeCtx_btolCtx`, `holeCtx_child_op`) and subtree-fixing label substitutions
  (`subst_holeCtx_eq_of_root`, `holeCtx_step_child`).
- Invariance of repaired `GBI` provability under commutativity, unit laws, associativity, and
  congruence in any `HoleCtx` (`btolBunch_equiv_holeCtx`, `btol_equiv_iff`).

## Main declarations

- `Papers.arxiv_2312_03426.HoleCtx`, `Papers.arxiv_2312_03426.holeCtx_btolCtx`,
  `Papers.arxiv_2312_03426.subst_holeCtx_eq_of_root`,
  `Papers.arxiv_2312_03426.holeCtx_step_child`.
- `Papers.arxiv_2312_03426.btolBunch_equiv_holeCtx`,
  `Papers.arxiv_2312_03426.btol_equiv_iff`.

## Source correspondence

- `main.tex` (`\label{thm:BI-TranslationThm-BTOL}`, lines 3866–3876): `HoleCtx`,
  `btolBunch_equiv_holeCtx`, `btol_equiv_iff`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2312_03426

universe u v w

/-! ### Local Multiset and Label API Helpers -/

private lemma multiset_ac {α : Type*} :
    Std.Associative (α := Multiset α) (· + ·) ∧ Std.Commutative (α := Multiset α) (· + ·) :=
  ⟨⟨Multiset.add_assoc⟩, ⟨Multiset.add_comm⟩⟩

private def castSeq {P : Type u} {L : Type v} {S₁ S₂ : GBISeq P L}
    (d : GBIDeriv S₁) (hc : S₁.cons = S₂.cons) (ha : S₁.ant = S₂.ant)
    (hs : S₁.suc = S₂.suc) : GBIDeriv S₂ :=
  (GBISeq.ext hc ha hs) ▸ d

private lemma letters_letter {L : Type v} (l : L) :
    (BILabel.letter l).letters = {l} := rfl

private lemma subst_letter {L : Type v} {L' : Type w} (σ : L → BILabel L') (l : L) :
    (BILabel.letter l).subst σ = σ l := rfl

/-! ### Hole Context Invariant and Subtree Lifting -/

section HoleContexts

variable {P : Type u} {R : Type v}

/-- Well-formedness invariant of an external sequent context `S` relative to the hole path `μ`:
no antecedent formula mentions a letter prefixed by `μ`, every succedent formula either avoids
`μ`'s subtree or carries `.letter μ`, and every constraint avoids `μ`'s subtree on its right-hand
side while its left-hand side either avoids `μ`'s subtree or is a single
`opApp op (.letter μ) l` / `opApp op l (.letter μ)` with `l` avoiding `μ`'s subtree. -/
def HoleCtx (μ : PathLabel R) (S : GBISeq P (PathLabel R)) : Prop :=
  (∀ c ∈ S.cons,
    ((∀ x ∈ c.1.letters, ¬ μ.IsPrefix x) ∨
      ∃ op l, (c.1 = .opApp op (.letter μ) l ∨ c.1 = .opApp op l (.letter μ)) ∧
        (∀ x ∈ l.letters, ¬ μ.IsPrefix x)) ∧
    (∀ x ∈ c.2.letters, ¬ μ.IsPrefix x)) ∧
  (∀ f ∈ S.ant, ∀ x ∈ f.2.letters, ¬ μ.IsPrefix x) ∧
  (∀ f ∈ S.suc, (∀ x ∈ f.2.letters, ¬ μ.IsPrefix x) ∨ f.2 = .letter μ)

private lemma holeCtx_singleton_suc (μ : PathLabel R) (A : BIFormula P) :
    HoleCtx μ (⟨0, 0, {(A, .letter μ)}⟩ : GBISeq P (PathLabel R)) := by
  refine ⟨fun _ hc ↦ absurd hc (Multiset.notMem_zero _),
    fun _ hf ↦ absurd hf (Multiset.notMem_zero _), fun f hf ↦ ?_⟩
  rw [Multiset.mem_singleton.mp hf]; exact Or.inr rfl

/-- Any one-hole bunch context translation `C.btolCtx δ` together with singleton succedent
`{(A, .letter δ)}` satisfies `HoleCtx (C.pathOf δ)`. -/
theorem holeCtx_btolCtx (C : BunchCtx P) (δ : PathLabel R) (A : BIFormula P) :
    HoleCtx (C.pathOf δ) ⟨(C.btolCtx δ).1, (C.btolCtx δ).2, {(A, .letter δ)}⟩ := by
  refine ⟨fun c hc ↦ ⟨btolCtx_cons_hole_spec C δ hc, fun x hx ↦
      btolCtx_snd_and_ant_not_isPrefix C δ x (Or.inl ⟨c, hc, hx⟩)⟩,
    fun f hf x hx ↦ btolCtx_snd_and_ant_not_isPrefix C δ x (Or.inr ⟨f, hf, hx⟩),
    fun f hf ↦ ?_⟩
  rw [Multiset.mem_singleton.mp hf]
  by_cases hp : (C.pathOf δ).IsPrefix δ
  · have heq := PathLabel.eq_of_isPrefix_of_isPrefix_rev (C.isPrefix_pathOf δ) hp
    exact Or.inr (congrArg BILabel.letter heq.symm)
  · exact Or.inl fun x hx ↦ by
      rw [letters_letter, Set.mem_singleton_iff] at hx
      exact hx ▸ hp

private lemma holeCtx_child_op {μ : PathLabel R} (b : Bool) (op : BIOp) (Θ : Bunch P)
    {S : GBISeq P (PathLabel R)} (hS : HoleCtx μ S) :
    HoleCtx (μ.1, μ.2 ++ [b])
      ⟨(.opApp op (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
        ((btolBunch Θ (μ.1, μ.2 ++ [!b])).1 + S.cons),
       (btolBunch Θ (μ.1, μ.2 ++ [!b])).2 + S.ant, S.suc⟩ := by
  let μb : PathLabel R := (μ.1, μ.2 ++ [b])
  let μn : PathLabel R := (μ.1, μ.2 ++ [!b])
  have not_μb_self : ¬ μb.IsPrefix μ := by
    rintro ⟨_, ⟨s, hs⟩⟩; have hl := congrArg List.length hs; simp [μb] at hl
  have not_μb_other : ¬ μb.IsPrefix μn := by
    rintro ⟨_, ⟨s, hs⟩⟩
    have h1 := congrArg (List.drop μ.2.length) hs
    rw [List.append_assoc, List.drop_left] at h1
    cases b <;> simp [μn] at h1
  have noPref_μ_or_out : ∀ {x : PathLabel R}, (¬ μ.IsPrefix x ∨ x = μ) → ¬ μb.IsPrefix x := by
    rintro x (hx | rfl)
    · exact PathLabel.child_not_isPrefix_of_not_isPrefix b hx
    · exact not_μb_self
  have noPref_c : ∀ c ∈ S.cons, (∀ x ∈ c.1.letters, ¬ μb.IsPrefix x) ∧
      (∀ x ∈ c.2.letters, ¬ μb.IsPrefix x) := by
    intro c hc; obtain ⟨hc1, hc2⟩ := hS.1 c hc
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ noPref_μ_or_out (Or.inl (hc2 x hx))⟩
    rcases hc1 with hout | ⟨op', l, hc1, hl⟩
    · exact noPref_μ_or_out (Or.inl (hout x hx))
    · rcases hc1 with hc1 | hc1
      · rw [hc1, BILabel.letters_opApp, letters_letter] at hx
        rcases hx with h | h
        · rw [Set.mem_singleton_iff] at h; exact noPref_μ_or_out (Or.inr h)
        · exact noPref_μ_or_out (Or.inl (hl x h))
      · rw [hc1, BILabel.letters_opApp, letters_letter] at hx
        rcases hx with h | h
        · exact noPref_μ_or_out (Or.inl (hl x h))
        · rw [Set.mem_singleton_iff] at h; exact noPref_μ_or_out (Or.inr h)
  have noPref_sib : ∀ x, μn.IsPrefix x → ¬ μb.IsPrefix x := fun x hn hb ↦ by
    obtain ⟨_, s₁, hs₁⟩ := hb; obtain ⟨_, s₂, hs₂⟩ := hn
    have h1 := congrArg (List.drop μ.2.length) hs₁
    have h2 := congrArg (List.drop μ.2.length) hs₂
    rw [List.append_assoc, List.drop_left] at h1 h2
    have h3 : (b :: s₁) = ((!b) :: s₂) := by simpa [μb, μn] using h1.trans h2.symm
    cases b <;> cases h3
  refine ⟨fun c hc ↦ ?_, fun f hf x hx ↦ ?_, fun f hf ↦ ?_⟩
  · rcases Multiset.mem_cons.mp hc with rfl | hc'
    · refine ⟨Or.inr ?_, fun x hx ↦ by
        rw [letters_letter, Set.mem_singleton_iff] at hx; subst hx; exact not_μb_self⟩
      cases b
      · exact ⟨op, .letter μ.right, Or.inl rfl, fun x hx ↦ by
          rw [letters_letter, Set.mem_singleton_iff] at hx; subst hx; exact not_μb_other⟩
      · exact ⟨op, .letter μ.left, Or.inr rfl, fun x hx ↦ by
          rw [letters_letter, Set.mem_singleton_iff] at hx; subst hx; exact not_μb_other⟩
    · rcases Multiset.mem_add.mp hc' with hcΘ | hcS
      · refine ⟨Or.inl fun x hx ↦ noPref_sib x
            (btolBunch_letters_isPrefix Θ μn x (Or.inl ⟨c, hcΘ, Or.inl hx⟩)),
          fun x hx ↦ noPref_sib x
            (btolBunch_letters_isPrefix Θ μn x (Or.inl ⟨c, hcΘ, Or.inr hx⟩))⟩
      · exact ⟨Or.inl (noPref_c c hcS).1, (noPref_c c hcS).2⟩
  · rcases Multiset.mem_add.mp hf with hfΘ | hfS
    · exact noPref_sib x (btolBunch_letters_isPrefix Θ μn x (Or.inr ⟨f, hfΘ, hx⟩))
    · exact noPref_μ_or_out (Or.inl (hS.2.1 f hfS x hx))
  · rcases hS.2.2 f hf with hout | hmu
    · exact Or.inl fun x hx ↦ noPref_μ_or_out (Or.inl (hout x hx))
    · exact Or.inl fun x hx ↦ by
        rw [hmu, letters_letter, Set.mem_singleton_iff] at hx; exact noPref_μ_or_out (Or.inr hx)

/-- Any substitution fixing all letters outside `μ`'s subtree as well as `μ` itself leaves any
`HoleCtx μ S` sequent unchanged. -/
theorem subst_holeCtx_eq_of_root {μ : PathLabel R}
    {σ : PathLabel R → BILabel (PathLabel R)}
    (hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x) (hRoot : σ μ = .letter μ)
    {S : GBISeq P (PathLabel R)} (hS : HoleCtx μ S) : S.subst σ = S := by
  have hfix : ∀ x, (¬ μ.IsPrefix x ∨ x = μ) → σ x = .letter x := fun x h ↦
    h.elim (hOut x) (fun hx ↦ hx ▸ hRoot)
  refine GBISeq.ext ?_ ?_ ?_
  · rw [GBISeq.subst_cons, map_cons_congr (σ₂ := .letter) fun c hc x hx ↦ by
      obtain ⟨hc1, hc2⟩ := hS.1 c hc
      rcases hx with hx1 | hx2
      · rcases hc1 with hout | ⟨op, l, hc1, hl⟩
        · exact hOut x (hout x hx1)
        · rcases hc1 with hc1 | hc1
          · rw [hc1, BILabel.letters_opApp, letters_letter] at hx1
            rcases hx1 with h | h
            · rw [Set.mem_singleton_iff] at h; exact hfix x (Or.inr h)
            · exact hOut x (hl x h)
          · rw [hc1, BILabel.letters_opApp, letters_letter] at hx1
            rcases hx1 with h | h
            · exact hOut x (hl x h)
            · rw [Set.mem_singleton_iff] at h; exact hfix x (Or.inr h)
      · exact hOut x (hc2 x hx2)]
    simp
  · rw [GBISeq.subst_ant, map_form_congr (σ₂ := .letter) fun f hf x hx ↦
      hOut x (hS.2.1 f hf x hx)]
    simp
  · rw [GBISeq.subst_suc, map_form_congr (σ₂ := .letter) fun f hf x hx ↦ by
      rcases hS.2.2 f hf with hout | hmu
      · exact hOut x (hout x hx)
      · rw [hmu, letters_letter, Set.mem_singleton_iff] at hx; exact hfix x (Or.inr hx)]
    simp

private lemma holeCtx_ant_subst_eq {μ : PathLabel R}
    {σ : PathLabel R → BILabel (PathLabel R)}
    (hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x)
    {S : GBISeq P (PathLabel R)} (hS : HoleCtx μ S) : (S.subst σ).ant = S.ant := by
  rw [GBISeq.subst_ant, map_form_congr (σ₂ := .letter) fun f hf x hx ↦
    hOut x (hS.2.1 f hf x hx)]
  simp

private lemma holeCtx_suc_lift {μ ν : PathLabel R}
    {σ : PathLabel R → BILabel (PathLabel R)}
    (hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x) (hRoot : σ μ = .letter ν)
    {C : Multiset (BILabel (PathLabel R) × BILabel (PathLabel R))}
    {Γ Δ : Multiset (BIFormula P × BILabel (PathLabel R))}
    (hΔ : ∀ f ∈ Δ, (∀ x ∈ f.2.letters, ¬ μ.IsPrefix x) ∨ f.2 = .letter μ)
    (d : GBIDeriv ⟨(.letter ν, .letter μ) ::ₘ C, Γ,
      Δ.map (fun f ↦ (f.1, f.2.subst σ))⟩) :
    Nonempty (GBIDeriv ⟨(.letter ν, .letter μ) ::ₘ C, Γ, Δ⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  suffices h : ∀ (Δ₁ Δ₂ : Multiset (BIFormula P × BILabel (PathLabel R))),
      (∀ f ∈ Δ₂, (∀ x ∈ f.2.letters, ¬ μ.IsPrefix x) ∨ f.2 = .letter μ) →
      Nonempty (GBIDeriv ⟨(.letter ν, .letter μ) ::ₘ C, Γ,
        Δ₁ + Δ₂.map (fun f ↦ (f.1, f.2.subst σ))⟩) →
      Nonempty (GBIDeriv ⟨(.letter ν, .letter μ) ::ₘ C, Γ, Δ₁ + Δ₂⟩) by
    simpa using h 0 Δ hΔ ⟨by simpa using d⟩
  intro Δ₁ Δ₂ hΔ₂ ⟨d'⟩
  induction Δ₂ using Multiset.induction_on generalizing Δ₁ with
  | empty => exact ⟨by simpa using d'⟩
  | cons p Δ₂' ih =>
    have hp := hΔ₂ p (Multiset.mem_cons_self _ _)
    have hΔ₂' : ∀ f ∈ Δ₂', (∀ x ∈ f.2.letters, ¬ μ.IsPrefix x) ∨ f.2 = .letter μ :=
      fun f hf ↦ hΔ₂ f (Multiset.mem_cons_of_mem hf)
    rcases hp with hout | hmu
    · have hsub : p.2.subst σ = p.2 := by
        rw [BILabel.subst_congr (σ₂ := .letter) fun x hx ↦ hOut x (hout x hx), BILabel.subst_id]
      have d'' : GBIDeriv ⟨(.letter ν, .letter μ) ::ₘ C, Γ,
          (p ::ₘ Δ₁) + Δ₂'.map (fun f ↦ (f.1, f.2.subst σ))⟩ :=
        castSeq d' rfl rfl (by
          simp only [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton, hsub]
          ac_rfl)
      obtain ⟨dr⟩ := ih (p ::ₘ Δ₁) hΔ₂' d''
      exact ⟨castSeq dr rfl rfl (by simp only [← Multiset.singleton_add]; ac_rfl)⟩
    · have hsub : p.2.subst σ = .letter ν := by rw [hmu, subst_letter, hRoot]
      have d'' : GBIDeriv ⟨(.letter ν, .letter μ) ::ₘ C, Γ,
          (p.1, .letter ν) ::ₘ (Δ₁ + Δ₂'.map (fun f ↦ (f.1, f.2.subst σ)))⟩ :=
        castSeq d' rfl rfl (by
          simp only [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton, hsub]
          ac_rfl)
      have d''' : GBIDeriv ⟨(.letter ν, .letter μ) ::ₘ C, Γ,
          (p.1, .letter μ) ::ₘ (Δ₁ + Δ₂'.map (fun f ↦ (f.1, f.2.subst σ)))⟩ := .kR d''
      have d'''' : GBIDeriv ⟨(.letter ν, .letter μ) ::ₘ C, Γ,
          (p ::ₘ Δ₁) + Δ₂'.map (fun f ↦ (f.1, f.2.subst σ))⟩ :=
        castSeq d''' rfl rfl (by rw [← hmu]; simp only [← Multiset.singleton_add]; ac_rfl)
      obtain ⟨dr⟩ := ih (p ::ₘ Δ₁) hΔ₂' d''''
      exact ⟨castSeq dr rfl rfl (by simp only [← Multiset.singleton_add]; ac_rfl)⟩

/-- Lifting a derivation after replacing `μ` by a child `ν` (`σ μ = .letter ν`, fixing outside `μ`)
back to the original `HoleCtx μ S` extended with the monotonicity constraint `ν ⩽ μ`. -/
theorem holeCtx_step_child {μ ν : PathLabel R}
    {σ : PathLabel R → BILabel (PathLabel R)}
    (hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x) (hRoot : σ μ = .letter ν)
    {C_sub C_extra : Multiset (BILabel (PathLabel R) × BILabel (PathLabel R))}
    {Γ_sub Γ_extra : Multiset (BIFormula P × BILabel (PathLabel R))}
    {S : GBISeq P (PathLabel R)} (hS : HoleCtx μ S)
    (d : GBIDeriv ⟨C_sub + (S.subst σ).cons, Γ_sub + (S.subst σ).ant, (S.subst σ).suc⟩) :
    Nonempty (GBIDeriv ⟨(.letter ν, .letter μ) ::ₘ (C_sub + C_extra) + S.cons,
      Γ_sub + Γ_extra + S.ant, S.suc⟩) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  have dAnt : GBIDeriv ⟨C_sub + S.cons.map (fun c ↦ (c.1.subst σ, c.2.subst σ)),
      Γ_sub + S.ant, S.suc.map (fun f ↦ (f.1, f.2.subst σ))⟩ :=
    castSeq d rfl (by rw [holeCtx_ant_subst_eq hOut hS]) rfl
  suffices hCons : ∀ (C_todo C_acc C_ex : Multiset (BILabel (PathLabel R) × BILabel (PathLabel R))),
      (∀ c ∈ C_todo,
        ((∀ x ∈ c.1.letters, ¬ μ.IsPrefix x) ∨
          ∃ op l, (c.1 = .opApp op (.letter μ) l ∨ c.1 = .opApp op l (.letter μ)) ∧
            (∀ x ∈ l.letters, ¬ μ.IsPrefix x)) ∧
        (∀ x ∈ c.2.letters, ¬ μ.IsPrefix x)) →
      GBIDeriv ⟨C_sub + C_acc.map (fun c ↦ (c.1.subst σ, c.2.subst σ)) +
          C_todo.map (fun c ↦ (c.1.subst σ, c.2.subst σ)),
        Γ_sub + S.ant, S.suc.map (fun f ↦ (f.1, f.2.subst σ))⟩ →
      Nonempty (GBIDeriv ⟨(.letter ν, .letter μ) ::ₘ (C_sub + C_ex) +
          C_acc.map (fun c ↦ (c.1.subst σ, c.2.subst σ)) + C_todo,
        Γ_sub + Γ_extra + S.ant, S.suc.map (fun f ↦ (f.1, f.2.subst σ))⟩) by
    obtain ⟨dC⟩ := hCons S.cons 0 C_extra hS.1 (by simpa using dAnt)
    obtain ⟨dr⟩ := holeCtx_suc_lift (C := (C_sub + C_extra) + S.cons) hOut hRoot hS.2.2
      (castSeq dC (by
        simp only [← Multiset.singleton_add, Multiset.map_zero, Multiset.add_zero]
        ac_rfl) rfl rfl)
    exact ⟨castSeq dr (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl⟩
  intro C_todo
  induction C_todo using Multiset.induction_on with
  | empty =>
    intro C_acc C_ex _ d₀
    exact ⟨castSeq (d₀.wkL (C₁ := (.letter ν, .letter μ) ::ₘ C_ex) (Γ₁ := Γ_extra))
      (by
        simp only [← Multiset.singleton_add, Multiset.map_zero, Multiset.add_zero]
        ac_rfl)
      (by ac_rfl) rfl⟩
  | cons c C_todo' ih =>
    intro C_acc C_ex hc d₀
    have hc0 := hc c (Multiset.mem_cons_self _ _)
    have hc' : ∀ c' ∈ C_todo', _ := fun c' hc'' ↦ hc c' (Multiset.mem_cons_of_mem hc'')
    have hc2_eq : c.2.subst σ = c.2 := by
      rw [BILabel.subst_congr (σ₂ := .letter) fun x hx ↦ hOut x (hc0.2 x hx), BILabel.subst_id]
    have d₀' : GBIDeriv ⟨C_sub + (c ::ₘ C_acc).map (fun c ↦ (c.1.subst σ, c.2.subst σ)) +
        C_todo'.map (fun c ↦ (c.1.subst σ, c.2.subst σ)),
        Γ_sub + S.ant, S.suc.map (fun f ↦ (f.1, f.2.subst σ))⟩ :=
      castSeq d₀ (by
        simp only [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton]
        ac_rfl) rfl rfl
    rcases hc0.1 with hout | ⟨op, l, (hc1 | hc1), hl⟩
    · have hc1_eq : c.1.subst σ = c.1 := by
        rw [BILabel.subst_congr (σ₂ := .letter) fun x hx ↦ hOut x (hout x hx), BILabel.subst_id]
      obtain ⟨dr⟩ := ih (c ::ₘ C_acc) C_ex hc' d₀'
      exact ⟨castSeq dr (by
        simp only [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton, hc1_eq,
          hc2_eq, Prod.mk.eta]
        ac_rfl) rfl rfl⟩
    · have hl_eq : l.subst σ = l := by
        rw [BILabel.subst_congr (σ₂ := .letter) fun x hx ↦ hOut x (hl x hx), BILabel.subst_id]
      have hcs : (c.1.subst σ, c.2.subst σ) = (.opApp op (.letter ν) l, c.2) :=
        Prod.ext (by rw [hc1, BILabel.subst_opApp, subst_letter, hRoot, hl_eq]) hc2_eq
      obtain ⟨dr⟩ := ih (c ::ₘ C_acc) (c ::ₘ C_ex) hc' d₀'
      have hd' : GBIDeriv ⟨(.opApp op (.letter ν) l, c.2) ::ₘ (.letter ν, .letter μ) ::ₘ
          (.opApp op (.letter μ) l, c.2) ::ₘ
          ((C_sub + C_ex) + C_acc.map (fun c ↦ (c.1.subst σ, c.2.subst σ)) + C_todo'),
          Γ_sub + Γ_extra + S.ant, S.suc.map (fun f ↦ (f.1, f.2.subst σ))⟩ :=
        castSeq dr (by
          rw [show c = (c.1, c.2) from rfl, hc1]
          simp only [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton]
          rw [← hc1, hcs]
          ac_rfl) rfl rfl
      exact ⟨castSeq (GBIDerivGen.compat₁ op hd') (by
        rw [show c = (c.1, c.2) from rfl, hc1]
        simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl⟩
    · have hl_eq : l.subst σ = l := by
        rw [BILabel.subst_congr (σ₂ := .letter) fun x hx ↦ hOut x (hl x hx), BILabel.subst_id]
      have hcs : (c.1.subst σ, c.2.subst σ) = (.opApp op l (.letter ν), c.2) :=
        Prod.ext (by rw [hc1, BILabel.subst_opApp, subst_letter, hRoot, hl_eq]) hc2_eq
      obtain ⟨dr⟩ := ih (c ::ₘ C_acc) (c ::ₘ C_ex) hc' d₀'
      have hd' : GBIDeriv ⟨(.opApp op l (.letter ν), c.2) ::ₘ (.letter ν, .letter μ) ::ₘ
          (.opApp op l (.letter μ), c.2) ::ₘ
          ((C_sub + C_ex) + C_acc.map (fun c ↦ (c.1.subst σ, c.2.subst σ)) + C_todo'),
          Γ_sub + Γ_extra + S.ant, S.suc.map (fun f ↦ (f.1, f.2.subst σ))⟩ :=
        castSeq dr (by
          rw [show c = (c.1, c.2) from rfl, hc1]
          simp only [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton]
          rw [← hc1, hcs]
          ac_rfl) rfl rfl
      exact ⟨castSeq (GBIDerivGen.compat₂ op hd') (by
        rw [show c = (c.1, c.2) from rfl, hc1]
        simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl⟩

end HoleContexts

/-! ### Structural Equivalence Invariance of `BTOL` -/

section BTOLEquiv

variable {P : Type u} {R : Type v}

private lemma subst_holeCtx_parts {σ : PathLabel R → BILabel (PathLabel R)}
    {μ : PathLabel R} {S : GBISeq P (PathLabel R)}
    (hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x) (hRoot : σ μ = .letter μ)
    (hS : HoleCtx μ S) :
    S.cons.map (fun c ↦ (c.1.subst σ, c.2.subst σ)) = S.cons ∧
    S.ant.map (fun f ↦ (f.1, f.2.subst σ)) = S.ant ∧
    S.suc.map (fun f ↦ (f.1, f.2.subst σ)) = S.suc := by
  have hS_eq : S.subst σ = S := subst_holeCtx_eq_of_root hOut hRoot hS
  exact ⟨by simpa [GBISeq.subst_cons] using congrArg GBISeq.cons hS_eq,
    by simpa [GBISeq.subst_ant] using congrArg GBISeq.ant hS_eq,
    by simpa [GBISeq.subst_suc] using congrArg GBISeq.suc hS_eq⟩

private lemma btolBunch_equiv_comm (op : BIOp) (Γ Δ : Bunch P) (μ : PathLabel R)
    (S : GBISeq P (PathLabel R)) (hS : HoleCtx μ S) :
    Nonempty (GBIDeriv ⟨(btolBunch (btolComb op Γ Δ) μ).1 + S.cons,
      (btolBunch (btolComb op Γ Δ) μ).2 + S.ant, S.suc⟩) →
    Nonempty (GBIDeriv ⟨(btolBunch (btolComb op Δ Γ) μ).1 + S.cons,
      (btolBunch (btolComb op Δ Γ) μ).2 + S.ant, S.suc⟩) := by
  classical
  have : Infinite (PathLabel R) := pathLabel_infinite_of_elem μ.1
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  rintro ⟨d⟩
  let σ := substSwapChildren (R := R) μ
  have hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x := fun x hx ↦
    substSwapChildren_of_not_isPrefix hx
  have hRoot : σ μ = .letter μ := substSwapChildren_self μ
  obtain ⟨hSc, hSa, hSs⟩ := subst_holeCtx_parts hOut hRoot hS
  have hΓ := Prod.mk.inj (btolBunch_subst_prefix Γ μ.1 μ.1 (μ.2 ++ [false]) (μ.2 ++ [true]) σ
    fun s ↦ by simp [σ, List.append_assoc])
  have hΔ := Prod.mk.inj (btolBunch_subst_prefix Δ μ.1 μ.1 (μ.2 ++ [true]) (μ.2 ++ [false]) σ
    fun s ↦ by simp [σ, List.append_assoc])
  have hml : σ (μ.1, μ.2 ++ [false]) = .letter (μ.1, μ.2 ++ [true]) := by simp [σ]
  have hmr : σ (μ.1, μ.2 ++ [true]) = .letter (μ.1, μ.2 ++ [false]) := by simp [σ]
  obtain ⟨ds, _⟩ := d.subst_exists σ
  simp only [btolBunch_comb] at ds ⊢
  have ds' : GBIDeriv ⟨(.opApp op (.letter μ.right) (.letter μ.left), .letter μ) ::ₘ
      ((btolBunch Δ μ.left).1 + (btolBunch Γ μ.right).1 + S.cons),
      (btolBunch Δ μ.left).2 + (btolBunch Γ μ.right).2 + S.ant, S.suc⟩ :=
    castSeq ds
      (by simp only [GBISeq.subst_cons, ← Multiset.singleton_add, Multiset.map_add,
            Multiset.map_singleton, BILabel.subst_opApp, subst_letter, PathLabel.left_def,
            PathLabel.right_def, hml, hmr, hRoot, hΓ.1, hΔ.1, hSc]
          ac_rfl)
      (by simp only [GBISeq.subst_ant, Multiset.map_add, PathLabel.left_def, PathLabel.right_def,
            hΓ.2, hΔ.2, hSa]
          ac_rfl)
      (by simp only [GBISeq.subst_suc, hSs])
  exact ⟨castSeq (GBIDerivGen.exch op ds')
    (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl⟩

private lemma btolBunch_equiv_unitL_fwd (op : BIOp) (Γ : Bunch P) (μ : PathLabel R)
    (S : GBISeq P (PathLabel R)) (hS : HoleCtx μ S) :
    Nonempty (GBIDeriv ⟨(btolBunch (btolComb op (btolEmpty op) Γ) μ).1 + S.cons,
      (btolBunch (btolComb op (btolEmpty op) Γ) μ).2 + S.ant, S.suc⟩) →
    Nonempty (GBIDeriv ⟨(btolBunch Γ μ).1 + S.cons, (btolBunch Γ μ).2 + S.ant, S.suc⟩) := by
  classical
  have : Infinite (PathLabel R) := pathLabel_infinite_of_elem μ.1
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  rintro ⟨d⟩
  let σ := substUnitLeft (R := R) op μ
  have hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x := fun x hx ↦
    substUnitLeft_of_not_isPrefix op hx
  have hRoot : σ μ = .letter μ := substUnitLeft_self op μ
  obtain ⟨hSc, hSa, hSs⟩ := subst_holeCtx_parts hOut hRoot hS
  have hΓ := Prod.mk.inj (btolBunch_subst_prefix Γ μ.1 μ.1 (μ.2 ++ [true]) μ.2 σ fun s ↦ by
    simp [σ, List.append_assoc])
  have hml : σ (μ.1, μ.2 ++ [false]) = .opUnit op := by simp [σ, ← PathLabel.left_def]
  have hmr : σ (μ.1, μ.2 ++ [true]) = .letter μ := by simp [σ]
  obtain ⟨ds, _⟩ := d.subst_exists σ
  simp only [btolBunch_comb, btolBunch_empty, Multiset.zero_add] at ds
  have ds' : GBIDeriv ⟨(.opApp op (.opUnit op) (.letter μ), .letter μ) ::ₘ
      (.opUnit op, .opUnit op) ::ₘ
      ((btolBunch Γ μ).1 + S.cons), (btolBunch Γ μ).2 + S.ant, S.suc⟩ :=
    castSeq ds
      (by simp only [GBISeq.subst_cons, ← Multiset.singleton_add, Multiset.map_add,
            Multiset.map_singleton, BILabel.subst_opApp, BILabel.subst_opUnit, subst_letter,
            PathLabel.left_def, PathLabel.right_def, hml, hmr, hRoot, hΓ.1, hSc]
          ac_rfl)
      (by simp only [GBISeq.subst_ant, Multiset.map_add, PathLabel.right_def, hΓ.2, hSa])
      (by simp only [GBISeq.subst_suc, hSs])
  exact ⟨.unit₂ op (.letter μ) (GBIDerivGen.refl (.opUnit op)
    (castSeq ds' (Multiset.cons_swap (.opApp op (.opUnit op) (.letter μ), .letter μ)
      (.opUnit op, .opUnit op) ((btolBunch Γ μ).1 + S.cons)) rfl rfl))⟩

private lemma btolBunch_equiv_unitL_bwd (op : BIOp) (Γ : Bunch P) (μ : PathLabel R)
    (S : GBISeq P (PathLabel R)) (hS : HoleCtx μ S) :
    Nonempty (GBIDeriv ⟨(btolBunch Γ μ).1 + S.cons, (btolBunch Γ μ).2 + S.ant, S.suc⟩) →
    Nonempty (GBIDeriv ⟨(btolBunch (btolComb op (btolEmpty op) Γ) μ).1 + S.cons,
      (btolBunch (btolComb op (btolEmpty op) Γ) μ).2 + S.ant, S.suc⟩) := by
  classical
  have : Infinite (PathLabel R) := pathLabel_infinite_of_elem μ.1
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  rintro ⟨d⟩
  let σ := substPushChild (R := R) true μ
  have hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x := fun x hx ↦
    substPushChild_of_not_isPrefix true hx
  have hRoot : σ μ = .letter μ.right := by simp [σ, PathLabel.right_def]
  have hΓ := Prod.mk.inj (btolBunch_subst_prefix Γ μ.1 μ.1 μ.2 (μ.2 ++ [true]) σ fun s ↦ by
    simp [σ])
  obtain ⟨ds, _⟩ := d.subst_exists σ
  have ds' : GBIDeriv ⟨(btolBunch Γ μ.right).1 + (S.subst σ).cons,
      (btolBunch Γ μ.right).2 + (S.subst σ).ant, (S.subst σ).suc⟩ :=
    castSeq ds
      (by simp [GBISeq.subst_cons, PathLabel.right_def, hΓ.1])
      (by simp [GBISeq.subst_ant, PathLabel.right_def, hΓ.2]) rfl
  let Cex : Multiset (BILabel (PathLabel R) × BILabel (PathLabel R)) :=
    (.opApp op (.opUnit op) (.letter μ.right), .letter μ) ::ₘ
      (.opUnit op, .letter μ.left) ::ₘ
      {(.opApp op (.letter μ.left) (.letter μ.right), .letter μ)}
  obtain ⟨dlift⟩ := holeCtx_step_child (C_extra := Cex) (Γ_extra := 0) hOut hRoot hS ds'
  have dproj : GBIDeriv ⟨(.opApp op (.opUnit op) (.letter μ.right), .letter μ) ::ₘ
      (.opUnit op, .letter μ.left) ::ₘ
      (.opApp op (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
      ((btolBunch Γ μ.right).1 + S.cons), (btolBunch Γ μ.right).2 + S.ant, S.suc⟩ := by
    have dlift' : GBIDeriv ⟨(.letter μ.right, .letter μ) ::ₘ
        (.opApp op (.opUnit op) (.letter μ.right), .letter μ) ::ₘ
        ((.opUnit op, .letter μ.left) ::ₘ
          (.opApp op (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
          ((btolBunch Γ μ.right).1 + S.cons)),
        (btolBunch Γ μ.right).2 + S.ant, S.suc⟩ :=
      castSeq dlift (by simp only [Cex, ← Multiset.singleton_add]; ac_rfl) (by simp) rfl
    cases op
    · exact .projM₂ (Or.inl rfl) dlift'
    · exact .projA₂ dlift'
  have dcompat := GBIDerivGen.compat₁ op
    (castSeq dproj (by simp only [← Multiset.singleton_add]) rfl rfl)
  exact ⟨castSeq dcompat
    (by simp only [btolBunch_comb, btolBunch_empty, ← Multiset.singleton_add]; ac_rfl)
    (by simp [btolBunch_empty]) rfl⟩

private lemma btolBunch_equiv_assoc_fwd (op : BIOp) (Γ Δ Θ : Bunch P) (μ : PathLabel R)
    (S : GBISeq P (PathLabel R)) (hS : HoleCtx μ S) :
    Nonempty (GBIDeriv ⟨(btolBunch (btolComb op (btolComb op Γ Δ) Θ) μ).1 + S.cons,
      (btolBunch (btolComb op (btolComb op Γ Δ) Θ) μ).2 + S.ant, S.suc⟩) →
    Nonempty (GBIDeriv ⟨(btolBunch (btolComb op Γ (btolComb op Δ Θ)) μ).1 + S.cons,
      (btolBunch (btolComb op Γ (btolComb op Δ Θ)) μ).2 + S.ant, S.suc⟩) := by
  classical
  have : Infinite (PathLabel R) := pathLabel_infinite_of_elem μ.1
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  rintro ⟨d⟩
  let Stgt : GBISeq P (PathLabel R) :=
    ⟨(btolBunch (btolComb op Γ (btolComb op Δ Θ)) μ).1 + S.cons,
     (btolBunch (btolComb op Γ (btolComb op Δ Θ)) μ).2 + S.ant, S.suc⟩
  obtain ⟨l₀, hl₀⟩ := Stgt.letters_finite.exists_notMem
  let σ := substAssocToPremise₂ (R := R) μ l₀
  have hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x := fun x hx ↦
    substAssocToPremise₂_of_not_isPrefix hx
  have hRoot : σ μ = .letter μ := by
    simpa [σ] using substAssocToPremise₂_append μ l₀ []
  obtain ⟨hSc, hSa, hSs⟩ := subst_holeCtx_parts hOut hRoot hS
  have hΓ := Prod.mk.inj (btolBunch_subst_prefix Γ μ.1 μ.1
    (μ.2 ++ [false, false]) (μ.2 ++ [false]) σ fun s ↦ by
      simp [σ, List.append_assoc])
  have hΔ := Prod.mk.inj (btolBunch_subst_prefix Δ μ.1 μ.1
    (μ.2 ++ [false, true]) (μ.2 ++ [true, false]) σ fun s ↦ by
      simp [σ, List.append_assoc])
  have hΘ := Prod.mk.inj (btolBunch_subst_prefix Θ μ.1 μ.1
    (μ.2 ++ [true]) (μ.2 ++ [true, true]) σ fun s ↦ by
      simp [σ, List.append_assoc])
  have hml : σ (μ.1, μ.2 ++ [false]) = .letter l₀ := by simp [σ]
  have hmll : σ (μ.1, μ.2 ++ [false, false]) = .letter (μ.1, μ.2 ++ [false]) := by simp [σ]
  have hmlr : σ (μ.1, μ.2 ++ [false, true]) = .letter (μ.1, μ.2 ++ [true, false]) := by simp [σ]
  have hmr : σ (μ.1, μ.2 ++ [true]) = .letter (μ.1, μ.2 ++ [true, true]) := by simp [σ]
  obtain ⟨ds, _⟩ := d.subst_exists σ
  let C_mid := (btolBunch Γ μ.left).1 + (btolBunch Δ μ.right.left).1 +
    (btolBunch Θ μ.right.right).1 + S.cons
  let Γ_mid := (btolBunch Γ μ.left).2 + (btolBunch Δ μ.right.left).2 +
    (btolBunch Θ μ.right.right).2 + S.ant
  have ds' : GBIDeriv ⟨(.opApp op (.letter μ.left) (.letter μ.right.left), .letter l₀) ::ₘ
      (.opApp op (.letter l₀) (.letter μ.right.right), .letter μ) ::ₘ C_mid, Γ_mid, S.suc⟩ := by
    simp only [btolBunch_comb] at ds
    exact castSeq ds
      (by simp only [GBISeq.subst_cons, ← Multiset.singleton_add, Multiset.map_add,
            Multiset.map_singleton, BILabel.subst_opApp, subst_letter, C_mid, PathLabel.left_def,
            PathLabel.right_def, List.append_assoc, List.cons_append, List.nil_append, hRoot, hml,
            hmll, hmlr, hmr, hΓ.1, hΔ.1, hΘ.1, hSc]
          ac_rfl)
      (by simp only [GBISeq.subst_ant, Multiset.map_add, Γ_mid, PathLabel.left_def,
            PathLabel.right_def, List.append_assoc, List.cons_append, List.nil_append, hΓ.2,
            hΔ.2, hΘ.2, hSa])
      (by simp only [GBISeq.subst_suc, hSs])
  have hStgt : Stgt =
      ⟨(.opApp op (.letter μ.right.left) (.letter μ.right.right), .letter μ.right) ::ₘ
       (.opApp op (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ C_mid, Γ_mid, S.suc⟩ :=
    GBISeq.ext
      (by simp only [Stgt, btolBunch_comb, C_mid, ← Multiset.singleton_add]; ac_rfl)
      (by simp only [Stgt, btolBunch_comb, Γ_mid]; ac_rfl) rfl
  change Nonempty (GBIDeriv Stgt)
  exact ⟨hStgt.symm ▸ GBIDerivGen.assoc₂ op (hStgt ▸ hl₀) ds'⟩

private lemma btolBunch_equiv_assoc_bwd (op : BIOp) (Γ Δ Θ : Bunch P) (μ : PathLabel R)
    (S : GBISeq P (PathLabel R)) (hS : HoleCtx μ S) :
    Nonempty (GBIDeriv ⟨(btolBunch (btolComb op Γ (btolComb op Δ Θ)) μ).1 + S.cons,
      (btolBunch (btolComb op Γ (btolComb op Δ Θ)) μ).2 + S.ant, S.suc⟩) →
    Nonempty (GBIDeriv ⟨(btolBunch (btolComb op (btolComb op Γ Δ) Θ) μ).1 + S.cons,
      (btolBunch (btolComb op (btolComb op Γ Δ) Θ) μ).2 + S.ant, S.suc⟩) := by
  classical
  have : Infinite (PathLabel R) := pathLabel_infinite_of_elem μ.1
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  rintro ⟨d⟩
  let Stgt : GBISeq P (PathLabel R) :=
    ⟨(btolBunch (btolComb op (btolComb op Γ Δ) Θ) μ).1 + S.cons,
     (btolBunch (btolComb op (btolComb op Γ Δ) Θ) μ).2 + S.ant, S.suc⟩
  obtain ⟨l₀, hl₀⟩ := Stgt.letters_finite.exists_notMem
  let σ := substAssocToPremise₁ (R := R) μ l₀
  have hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x := fun x hx ↦
    substAssocToPremise₁_of_not_isPrefix hx
  have hRoot : σ μ = .letter μ := by
    simpa [σ] using substAssocToPremise₁_append μ l₀ []
  obtain ⟨hSc, hSa, hSs⟩ := subst_holeCtx_parts hOut hRoot hS
  have hΓ := Prod.mk.inj (btolBunch_subst_prefix Γ μ.1 μ.1
    (μ.2 ++ [false]) (μ.2 ++ [false, false]) σ fun s ↦ by
      simp [σ, List.append_assoc])
  have hΔ := Prod.mk.inj (btolBunch_subst_prefix Δ μ.1 μ.1
    (μ.2 ++ [true, false]) (μ.2 ++ [false, true]) σ fun s ↦ by
      simp [σ, List.append_assoc])
  have hΘ := Prod.mk.inj (btolBunch_subst_prefix Θ μ.1 μ.1
    (μ.2 ++ [true, true]) (μ.2 ++ [true]) σ fun s ↦ by
      simp [σ, List.append_assoc])
  have hml : σ (μ.1, μ.2 ++ [false]) = .letter (μ.1, μ.2 ++ [false, false]) := by simp [σ]
  have hmr : σ (μ.1, μ.2 ++ [true]) = .letter l₀ := by simp [σ]
  have hmrl : σ (μ.1, μ.2 ++ [true, false]) = .letter (μ.1, μ.2 ++ [false, true]) := by simp [σ]
  have hmrr : σ (μ.1, μ.2 ++ [true, true]) = .letter (μ.1, μ.2 ++ [true]) := by simp [σ]
  obtain ⟨ds, _⟩ := d.subst_exists σ
  let C_mid := (btolBunch Γ μ.left.left).1 + (btolBunch Δ μ.left.right).1 +
    (btolBunch Θ μ.right).1 + S.cons
  let Γ_mid := (btolBunch Γ μ.left.left).2 + (btolBunch Δ μ.left.right).2 +
    (btolBunch Θ μ.right).2 + S.ant
  have ds' : GBIDeriv ⟨(.opApp op (.letter μ.left.right) (.letter μ.right), .letter l₀) ::ₘ
      (.opApp op (.letter μ.left.left) (.letter l₀), .letter μ) ::ₘ C_mid, Γ_mid, S.suc⟩ := by
    simp only [btolBunch_comb] at ds
    exact castSeq ds
      (by simp only [GBISeq.subst_cons, ← Multiset.singleton_add, Multiset.map_add,
            Multiset.map_singleton, BILabel.subst_opApp, subst_letter, C_mid, PathLabel.left_def,
            PathLabel.right_def, List.append_assoc, List.cons_append, List.nil_append, hRoot, hml,
            hmr, hmrl, hmrr, hΓ.1, hΔ.1, hΘ.1, hSc]
          ac_rfl)
      (by simp only [GBISeq.subst_ant, Multiset.map_add, Γ_mid, PathLabel.left_def,
            PathLabel.right_def, List.append_assoc, List.cons_append, List.nil_append, hΓ.2,
            hΔ.2, hΘ.2, hSa]
          ac_rfl)
      (by simp only [GBISeq.subst_suc, hSs])
  have hStgt : Stgt = ⟨(.opApp op (.letter μ.left.left) (.letter μ.left.right), .letter μ.left) ::ₘ
      (.opApp op (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ C_mid, Γ_mid, S.suc⟩ :=
    GBISeq.ext
      (by simp only [Stgt, btolBunch_comb, C_mid, ← Multiset.singleton_add]; ac_rfl)
      (by simp only [Stgt, btolBunch_comb, Γ_mid]) rfl
  change Nonempty (GBIDeriv Stgt)
  exact ⟨hStgt.symm ▸ GBIDerivGen.assoc₁ op (hStgt ▸ hl₀) ds'⟩

/-- Generalized preservation of repaired `GBI` derivability under structural bunch equivalence
`BunchEquiv` inside any `HoleCtx μ S`. -/
theorem btolBunch_equiv_holeCtx {Γ Δ : Bunch P} (heq : BunchEquiv Γ Δ) :
    ∀ (μ : PathLabel R) (S : GBISeq P (PathLabel R)), HoleCtx μ S →
      (Nonempty (GBIDeriv ⟨(btolBunch Γ μ).1 + S.cons, (btolBunch Γ μ).2 + S.ant, S.suc⟩) ↔
       Nonempty (GBIDeriv ⟨(btolBunch Δ μ).1 + S.cons, (btolBunch Δ μ).2 + S.ant, S.suc⟩)) := by
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  induction heq with
  | refl => intro _ _ _; exact Iff.rfl
  | symm _ ih => intro μ S hS; exact (ih μ S hS).symm
  | trans _ _ ih₁ ih₂ => intro μ S hS; exact (ih₁ μ S hS).trans (ih₂ μ S hS)
  | aAssoc Γ Δ Θ =>
    intro μ S hS
    exact ⟨btolBunch_equiv_assoc_fwd .add Γ Δ Θ μ S hS,
      btolBunch_equiv_assoc_bwd .add Γ Δ Θ μ S hS⟩
  | mAssoc Γ Δ Θ =>
    intro μ S hS
    exact ⟨btolBunch_equiv_assoc_fwd .mul Γ Δ Θ μ S hS,
      btolBunch_equiv_assoc_bwd .mul Γ Δ Θ μ S hS⟩
  | aComm Γ Δ =>
    intro μ S hS
    exact ⟨btolBunch_equiv_comm .add Γ Δ μ S hS, btolBunch_equiv_comm .add Δ Γ μ S hS⟩
  | mComm Γ Δ =>
    intro μ S hS
    exact ⟨btolBunch_equiv_comm .mul Γ Δ μ S hS, btolBunch_equiv_comm .mul Δ Γ μ S hS⟩
  | aUnitL Γ =>
    intro μ S hS
    exact ⟨btolBunch_equiv_unitL_fwd .add Γ μ S hS, btolBunch_equiv_unitL_bwd .add Γ μ S hS⟩
  | mUnitL Γ =>
    intro μ S hS
    exact ⟨btolBunch_equiv_unitL_fwd .mul Γ μ S hS, btolBunch_equiv_unitL_bwd .mul Γ μ S hS⟩
  | @aCongr Γ₁ Γ₂ Δ₁ Δ₂ _ _ ih₁ ih₂ =>
    intro μ S hS
    have step1 := ih₁ μ.left
      ⟨(.aApp (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
          ((btolBunch Δ₁ μ.right).1 + S.cons),
       (btolBunch Δ₁ μ.right).2 + S.ant, S.suc⟩
      (holeCtx_child_op false .add Δ₁ hS)
    have step2 := ih₂ μ.right
      ⟨(.aApp (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
          ((btolBunch Γ₂ μ.left).1 + S.cons),
       (btolBunch Γ₂ μ.left).2 + S.ant, S.suc⟩
      (holeCtx_child_op true .add Γ₂ hS)
    have e1 : ∀ X,
        ((btolBunch (.aComb X Δ₁) μ).1 + S.cons, (btolBunch (.aComb X Δ₁) μ).2 + S.ant) =
        ((btolBunch X μ.left).1 + ((.aApp (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
          ((btolBunch Δ₁ μ.right).1 + S.cons)),
         (btolBunch X μ.left).2 + ((btolBunch Δ₁ μ.right).2 + S.ant)) := fun X ↦
      Prod.ext (by simp only [btolBunch_aComb, ← Multiset.singleton_add]; ac_rfl)
        (by simp only [btolBunch_aComb]; ac_rfl)
    have e2 : ∀ Y,
        ((btolBunch (.aComb Γ₂ Y) μ).1 + S.cons, (btolBunch (.aComb Γ₂ Y) μ).2 + S.ant) =
        ((btolBunch Y μ.right).1 + ((.aApp (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
          ((btolBunch Γ₂ μ.left).1 + S.cons)),
         (btolBunch Y μ.right).2 + ((btolBunch Γ₂ μ.left).2 + S.ant)) := fun Y ↦
      Prod.ext (by simp only [btolBunch_aComb, ← Multiset.singleton_add]; ac_rfl)
        (by simp only [btolBunch_aComb]; ac_rfl)
    simp only [← (Prod.mk.inj (e1 Γ₁)).1, ← (Prod.mk.inj (e1 Γ₁)).2,
      ← (Prod.mk.inj (e1 Γ₂)).1, ← (Prod.mk.inj (e1 Γ₂)).2] at step1
    simp only [← (Prod.mk.inj (e2 Δ₁)).1, ← (Prod.mk.inj (e2 Δ₁)).2,
      ← (Prod.mk.inj (e2 Δ₂)).1, ← (Prod.mk.inj (e2 Δ₂)).2] at step2
    exact step1.trans step2
  | @mCongr Γ₁ Γ₂ Δ₁ Δ₂ _ _ ih₁ ih₂ =>
    intro μ S hS
    have step1 := ih₁ μ.left
      ⟨(.mApp (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
          ((btolBunch Δ₁ μ.right).1 + S.cons),
       (btolBunch Δ₁ μ.right).2 + S.ant, S.suc⟩
      (holeCtx_child_op false .mul Δ₁ hS)
    have step2 := ih₂ μ.right
      ⟨(.mApp (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
          ((btolBunch Γ₂ μ.left).1 + S.cons),
       (btolBunch Γ₂ μ.left).2 + S.ant, S.suc⟩
      (holeCtx_child_op true .mul Γ₂ hS)
    have e1 : ∀ X,
        ((btolBunch (.mComb X Δ₁) μ).1 + S.cons, (btolBunch (.mComb X Δ₁) μ).2 + S.ant) =
        ((btolBunch X μ.left).1 + ((.mApp (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
          ((btolBunch Δ₁ μ.right).1 + S.cons)),
         (btolBunch X μ.left).2 + ((btolBunch Δ₁ μ.right).2 + S.ant)) := fun X ↦
      Prod.ext (by simp only [btolBunch_mComb, ← Multiset.singleton_add]; ac_rfl)
        (by simp only [btolBunch_mComb]; ac_rfl)
    have e2 : ∀ Y,
        ((btolBunch (.mComb Γ₂ Y) μ).1 + S.cons, (btolBunch (.mComb Γ₂ Y) μ).2 + S.ant) =
        ((btolBunch Y μ.right).1 + ((.mApp (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
          ((btolBunch Γ₂ μ.left).1 + S.cons)),
         (btolBunch Y μ.right).2 + ((btolBunch Γ₂ μ.left).2 + S.ant)) := fun Y ↦
      Prod.ext (by simp only [btolBunch_mComb, ← Multiset.singleton_add]; ac_rfl)
        (by simp only [btolBunch_mComb]; ac_rfl)
    simp only [← (Prod.mk.inj (e1 Γ₁)).1, ← (Prod.mk.inj (e1 Γ₁)).2,
      ← (Prod.mk.inj (e1 Γ₂)).1, ← (Prod.mk.inj (e1 Γ₂)).2] at step1
    simp only [← (Prod.mk.inj (e2 Δ₁)).1, ← (Prod.mk.inj (e2 Δ₁)).2,
      ← (Prod.mk.inj (e2 Δ₂)).1, ← (Prod.mk.inj (e2 Δ₂)).2] at step2
    exact step1.trans step2

/-- Structural equivalence $\Gamma \equiv \Delta$ preserves repaired `GBI` provability of
`btolSeq`. -/
theorem btol_equiv_iff {Γ Δ : Bunch P} (heq : BunchEquiv Γ Δ) (A : BIFormula P)
    (δ : PathLabel R) :
    Nonempty (GBIDeriv (btolSeq Γ A δ)) ↔ Nonempty (GBIDeriv (btolSeq Δ A δ)) := by
  have h := btolBunch_equiv_holeCtx heq δ ⟨0, 0, {(A, .letter δ)}⟩ (holeCtx_singleton_suc δ A)
  simpa [btolSeq_eq, Multiset.add_zero] using h

end BTOLEquiv

end Papers.arxiv_2312_03426
