module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.PsiInterp
import Mathlib.Tactic.FinCases

/-!
# Literal Formula Analysis for Lemma `lem:engelfrieteries`

This module formalizes the literal formula for `Ψ(I)_≤` printed in `main.tex:1092-1096` as
`psiInterpLiteral`, proves that it agrees with the sharp repair `psiInterp` on every reflexive
interpretation (`psiInterp_eval_eq_literal_of_refl`), and proves a `sorry`-free disproof
(`psiInterpLiteral_not_isDComplete`) showing that the literal formula fails `IsDComplete` when
`I.le` is non-reflexive (e.g., `I_bad := ⟨fun _ => ⊤, ⊥⟩`).
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language

/-- The literal formula for `Ψ(I)_≤` printed in `main.tex:1092-1096`, where `I_≤^relat` is only
conjoined on the off-diagonal disjunct `(x̂₁, x̂₂) ≠ (ŷ₁, ŷ₂)` and omitted on the diagonal
`(x̂₁, x̂₂) = (ŷ₁, ŷ₂)` branch. -/
noncomputable def psiInterpLiteral {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω) :
    TwoDimFOInterp (Option Γ) (Ω ⊕ PsiSep) where
  letter := psiLetter I
  le :=
    ∃' ∃' ∃' ∃' (
      psiAnchors ⊓
      ((psiAnchorLe I ⊓ ∼ (wfEq (wfBVar 0) (wfBVar 2) ⊓ wfEq (wfBVar 1) (wfBVar 3))) ⊔
        (wfEq (wfBVar 0) (wfBVar 2) ⊓ wfEq (wfBVar 1) (wfBVar 3) ⊓
          wfLex2 (wfVar (0, 1)) (wfVar (0, 0)) (wfVar (1, 1)) (wfVar (1, 0)))))

private theorem isClubBlock_self_of_ne {Γ : Type*} (w : List (Option Γ)) {x : Fin w.length}
    (hx : w[x] ≠ none) : IsClubBlock w x x :=
  (isClubBlock_iff w x x).2 ⟨le_rfl, hx, fun _ h1 h2 => absurd h1 (not_lt.2 h2)⟩

private theorem isClubBlock_uniq {Γ : Type*} {w : List (Option Γ)} {x₁ x₂ y : Fin w.length}
    (h1 : IsClubBlock w x₁ y) (h2 : IsClubBlock w x₂ y) : x₁ = x₂ := by
  rcases (isClubBlock_iff w x₁ y).1 h1 with ⟨hle1, hne1, hmid1⟩
  rcases (isClubBlock_iff w x₂ y).1 h2 with ⟨hle2, hne2, hmid2⟩
  rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
  · exact absurd (hmid1 x₂ hlt hle2) hne2
  · exact heq
  · exact absurd (hmid2 x₁ hgt hle1) hne1

private theorem psiRelLeLiteral_iff {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (w : List (Option Γ)) (p q : Fin w.length × Fin w.length) :
    (psiInterpLiteral I).relLe w p q ↔
      ∃ i₁ i₂ j₁ j₂ : Fin (stripClub w).length,
        IsClubBlock w (nonClubEmbed w i₁) p.1 ∧
        IsClubBlock w (nonClubEmbed w i₂) p.2 ∧
        IsClubBlock w (nonClubEmbed w j₁) q.1 ∧
        IsClubBlock w (nonClubEmbed w j₂) q.2 ∧
        ((I.relLe (stripClub w) (i₁, i₂) (j₁, j₂) ∧ (i₁, i₂) ≠ (j₁, j₂)) ∨
          ((i₁, i₂) = (j₁, j₂) ∧ (p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 ≤ q.1)))) := by
  have hs4 : ∀ a b c d : Fin w.length,
      let f : Fin 4 → Fin w.length :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d
      f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
    intro a b c d
    exact ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  rw [TwoDimFOInterp.relLe_iff]
  simp only [psiInterpLiteral, wfSat_iff_wfEval, wfEval_ex, wfEval_inf, wfEval_sup, wfEval_not,
    wfEval_wfEq, wfEval_wfLex2, wfEval_psiAnchors, wfEval_psiAnchorLe, wfTermEval_wfBVar,
    wfTermEval_wfVar, TwoDimFOInterp.pairPairAssign_zero, TwoDimFOInterp.pairPairAssign_one,
    TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one]
  constructor
  · rintro ⟨a, b, c, d, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hbody⟩
    have hf := hs4 a b c d
    simp only [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2] at h1 h2 h3 h4 hbody
    rcases (exists_nonClubEmbed_iff w a).1 ((isClubBlock_iff w a p.1).1 h1).2.1 with ⟨i₁, rfl⟩
    rcases (exists_nonClubEmbed_iff w b).1 ((isClubBlock_iff w b p.2).1 h2).2.1 with ⟨i₂, rfl⟩
    rcases (exists_nonClubEmbed_iff w c).1 ((isClubBlock_iff w c q.1).1 h3).2.1 with ⟨j₁, rfl⟩
    rcases (exists_nonClubEmbed_iff w d).1 ((isClubBlock_iff w d q.2).1 h4).2.1 with ⟨j₂, rfl⟩
    refine ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ?_⟩
    rcases hbody with ⟨hle, hne⟩ | ⟨⟨he1, he2⟩, hlex⟩
    · left
      have hpa : TwoDimFOInterp.pairPairAssign
            (nonClubEmbed w i₁, nonClubEmbed w i₂) (nonClubEmbed w j₁, nonClubEmbed w j₂) =
          nonClubEmbed w ∘ TwoDimFOInterp.pairPairAssign (i₁, i₂) (j₁, j₂) := by
        funext k; rcases k with ⟨r, s⟩
        fin_cases r <;> fin_cases s <;> simp
      rw [← wfSat_iff_wfEval, hpa, wfSat_wfRelativize] at hle
      refine ⟨(I.relLe_iff _ _ _).2 hle, fun heq => hne ?_⟩
      cases heq; exact ⟨rfl, rfl⟩
    · right
      exact ⟨Prod.ext (nonClubEmbed_injective w he1) (nonClubEmbed_injective w he2), hlex⟩
  · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, hbody⟩
    refine ⟨nonClubEmbed w i₁, nonClubEmbed w i₂, nonClubEmbed w j₁, nonClubEmbed w j₂, ?_⟩
    have hf := hs4 (nonClubEmbed w i₁) (nonClubEmbed w i₂) (nonClubEmbed w j₁) (nonClubEmbed w j₂)
    simp only [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
    rcases hbody with ⟨hle, hne⟩ | ⟨heq, hlex⟩
    · left
      have hpa : TwoDimFOInterp.pairPairAssign
            (nonClubEmbed w i₁, nonClubEmbed w i₂) (nonClubEmbed w j₁, nonClubEmbed w j₂) =
          nonClubEmbed w ∘ TwoDimFOInterp.pairPairAssign (i₁, i₂) (j₁, j₂) := by
        funext k; rcases k with ⟨r, s⟩
        fin_cases r <;> fin_cases s <;> simp
      rw [← wfSat_iff_wfEval, hpa, wfSat_wfRelativize]
      refine ⟨(I.relLe_iff _ _ _).1 hle, ?_⟩
      rintro ⟨he1, he2⟩
      exact hne (Prod.ext (nonClubEmbed_injective w he1) (nonClubEmbed_injective w he2))
    · right
      cases heq
      exact ⟨⟨rfl, rfl⟩, hlex⟩

/-- On any interpretation `I` whose `I.le` is reflexive on `I.dom u`, the sharp repair `psiInterp I`
and the literal formula `psiInterpLiteral I` produce the exact same output on every word. -/
theorem psiInterp_eval_eq_literal_of_refl {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (hrefl : ∀ u p, p ∈ I.dom u → I.relLe u p p) :
    (psiInterp I).eval = (psiInterpLiteral I).eval := by
  funext w
  have hlet_eq : ∀ s p, (psiInterp I).relLetter w s p ↔ (psiInterpLiteral I).relLetter w s p := by
    intro s p
    rw [psiInterp_relLetter_iff, TwoDimFOInterp.relLetter_iff]
    rfl
  have hdom_eq : (psiInterp I).dom w = (psiInterpLiteral I).dom w := by
    ext p
    simp only [TwoDimFOInterp.mem_dom_iff, hlet_eq]
  have hdom_anchor : ∀ {p : Fin w.length × Fin w.length} {i₁ i₂ : Fin (stripClub w).length},
      p ∈ (psiInterp I).dom w →
      IsClubBlock w (nonClubEmbed w i₁) p.1 →
      IsClubBlock w (nonClubEmbed w i₂) p.2 →
      (i₁, i₂) ∈ I.dom (stripClub w) := by
    intro p i₁ i₂ hp h1 h2
    rcases ((psiInterp I).mem_dom_iff w p).1 hp with ⟨s, hs⟩
    rw [psiInterp_relLetter_iff] at hs
    cases s with
    | inl c =>
      rcases (psiLetter_inl_iff I w c p).1 hs with ⟨i', j', hp', hc⟩
      have hbi : i₁ = i' := nonClubEmbed_injective w (isClubBlock_uniq h1
        (by rw [hp']; exact isClubBlock_self_of_ne w (nonClubEmbed_ne_none w i')))
      have hbj : i₂ = j' := nonClubEmbed_injective w (isClubBlock_uniq h2
        (by rw [hp']; exact isClubBlock_self_of_ne w (nonClubEmbed_ne_none w j')))
      subst hbi; subst hbj
      exact (I.mem_dom_iff _ _).2 ⟨c, hc⟩
    | inr t =>
      cases t with
      | square =>
        rcases (psiLetter_square_iff I w p).1 hs with ⟨_, i', j', hb', hj', hdom'⟩
        have hbi : i₁ = i' := nonClubEmbed_injective w (isClubBlock_uniq h1 hb')
        have hbj : i₂ = j' := nonClubEmbed_injective w (isClubBlock_uniq h2
          (by rw [hj']; exact isClubBlock_self_of_ne w (nonClubEmbed_ne_none w j')))
        subst hbi; subst hbj; exact hdom'
      | lozenge =>
        rcases (psiLetter_lozenge_iff I w p).1 hs with ⟨_, i', j', hi', hb', hdom'⟩
        have hbi : i₁ = i' := nonClubEmbed_injective w (isClubBlock_uniq h1
          (by rw [hi']; exact isClubBlock_self_of_ne w (nonClubEmbed_ne_none w i')))
        have hbj : i₂ = j' := nonClubEmbed_injective w (isClubBlock_uniq h2 hb')
        subst hbi; subst hbj; exact hdom'
  have hle_eq : ∀ p q : Fin w.length × Fin w.length, p ∈ (psiInterp I).dom w →
      ((psiInterp I).relLe w p q ↔ (psiInterpLiteral I).relLe w p q) := by
    intro p q hp
    rw [psiRelLe_iff, psiRelLeLiteral_iff]
    constructor
    · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, hI, hrest⟩
      refine ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ?_⟩
      by_cases heq : (i₁, i₂) = (j₁, j₂)
      · rcases hrest with hne | hlex
        · exact absurd heq hne
        · exact Or.inr ⟨heq, hlex⟩
      · exact Or.inl ⟨hI, heq⟩
    · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ⟨hI, hne⟩ | ⟨heq, hlex⟩⟩
      · exact ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, hI, Or.inl hne⟩
      · cases heq
        exact ⟨i₁, i₂, i₁, i₂, h1, h2, h3, h4,
          hrefl _ _ (hdom_anchor hp h1 h2), Or.inr hlex⟩
  have hrep_iff : ∀ v : List (Ω ⊕ PsiSep),
      (psiInterp I).Represents w v ↔ (psiInterpLiteral I).Represents w v := by
    intro v
    rw [(psiInterp I).represents_iff, (psiInterpLiteral I).represents_iff]
    constructor
    · rintro ⟨e, hlet, hle⟩
      refine ⟨⟨fun p => e ⟨p.1, hdom_eq.symm ▸ p.2⟩,
        fun r => ⟨(e.symm r).1, hdom_eq ▸ (e.symm r).2⟩,
        fun p => Subtype.ext (by simp), fun r => by simp⟩,
        fun p s => (hlet_eq s p.1).symm.trans (hlet ⟨p.1, hdom_eq.symm ▸ p.2⟩ s),
        fun p q => (hle_eq p.1 q.1 (hdom_eq.symm ▸ p.2)).symm.trans
          (hle ⟨p.1, hdom_eq.symm ▸ p.2⟩ ⟨q.1, hdom_eq.symm ▸ q.2⟩)⟩
    · rintro ⟨e, hlet, hle⟩
      refine ⟨⟨fun p => e ⟨p.1, hdom_eq ▸ p.2⟩,
        fun r => ⟨(e.symm r).1, hdom_eq.symm ▸ (e.symm r).2⟩,
        fun p => Subtype.ext (by simp), fun r => by simp⟩,
        fun p s => (hlet_eq s p.1).trans (hlet ⟨p.1, hdom_eq ▸ p.2⟩ s),
        fun p q => (hle_eq p.1 q.1 p.2).trans
          (hle ⟨p.1, hdom_eq ▸ p.2⟩ ⟨q.1, hdom_eq ▸ q.2⟩)⟩
  by_cases h : ∃ v, (psiInterp I).Represents w v
  · rcases h with ⟨v, hv⟩
    rw [(psiInterp I).eval_eq_of_represents hv,
      (psiInterpLiteral I).eval_eq_of_represents ((hrep_iff v).1 hv)]
  · have h' : ¬ ∃ v, (psiInterpLiteral I).Represents w v := by
      rintro ⟨v, hv⟩; exact h ⟨v, (hrep_iff v).2 hv⟩
    rw [(psiInterp I).eval_eq_nil_of_not_represents h,
      (psiInterpLiteral I).eval_eq_nil_of_not_represents h']

/-- Public counterexample to the literal formula of Lemma `lem:engelfrieteries`
(`main.tex:1092-1096`): on `I_bad` with `letter _ = ⊤` and `le = ⊥`, `I_bad.image = {[]}` (since
`I_bad.le` is irreflexive, every non-empty word fails reflexivity), whereas on `[some ()]` the
literal formula `psiInterpLiteral I_bad` satisfies reflexivity via the diagonal branch and outputs
`[.inl ()]`, whose right-erasure `[()]` does not lie in `I_bad.image`. -/
theorem psiInterpLiteral_not_isDComplete :
    ∃ I : TwoDimFOInterp Unit Unit, ¬ IsDComplete I.image (psiInterpLiteral I).image := by
  let I : TwoDimFOInterp Unit Unit := ⟨fun _ => ⊤, ⊥⟩
  refine ⟨I, fun hdc => ?_⟩
  rw [isDComplete_iff, isDeltaComplete_iff] at hdc
  let w : List (Option Unit) := [some ()]
  have hw0_ne : w[(0 : Fin w.length)] ≠ none := by simp [w]
  rcases (exists_nonClubEmbed_iff w (0 : Fin w.length)).1 hw0_ne with ⟨i0, hi0⟩
  have hfin1 : ∀ x : Fin w.length, x = 0 := fun x =>
    Fin.ext (by have hlen : w.length = 1 := rfl; have := x.2; omega)
  have hrep : (psiInterpLiteral I).Represents w [.inl ()] := by
    rw [(psiInterpLiteral I).represents_iff]
    have h0_dom : ((0 : Fin w.length), (0 : Fin w.length)) ∈ (psiInterpLiteral I).dom w := by
      refine ((psiInterpLiteral I).mem_dom_iff w _).2 ⟨.inl (), ?_⟩
      rw [TwoDimFOInterp.relLetter_iff]
      dsimp only [psiInterpLiteral]
      rw [psiLetter_inl_iff]
      refine ⟨i0, i0, Prod.ext hi0.symm hi0.symm, ?_⟩
      rw [I.relLetter_iff]; simp [I, wfSat_iff_wfEval]
    let e : { p : Fin w.length × Fin w.length // p ∈ (psiInterpLiteral I).dom w } ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨(0, 0), h0_dom⟩
        left_inv := fun p => Subtype.ext (Prod.ext (hfin1 p.1.1).symm (hfin1 p.1.2).symm)
        right_inv := fun r => Fin.ext (by have := r.2; omega) }
    refine ⟨e, fun p s => ?_, fun p q => ?_⟩
    · have hp : p.1 = (0, 0) := Prod.ext (hfin1 p.1.1) (hfin1 p.1.2)
      rw [hp, TwoDimFOInterp.relLetter_iff]
      dsimp only [psiInterpLiteral]
      cases s with
      | inl c =>
        cases c
        change wfSat w (psiLetter I (.inl ())) (TwoDimFOInterp.pairAssign (0, 0)) ↔
          (.inl () : Unit ⊕ PsiSep) = .inl ()
        refine ⟨fun _ => rfl, fun _ => ?_⟩
        rw [psiLetter_inl_iff]
        refine ⟨i0, i0, Prod.ext hi0.symm hi0.symm, ?_⟩
        rw [I.relLetter_iff]; simp [I, wfSat_iff_wfEval]
      | inr t =>
        cases t with
        | square =>
          change wfSat w (psiLetter I (.inr .square)) (TwoDimFOInterp.pairAssign (0, 0)) ↔
            (.inl () : Unit ⊕ PsiSep) = .inr .square
          refine ⟨fun hs => ?_, fun h => by cases h⟩
          rcases (psiLetter_square_iff I w (0, 0)).1 hs with ⟨hnone, _⟩
          exact absurd hnone hw0_ne
        | lozenge =>
          change wfSat w (psiLetter I (.inr .lozenge)) (TwoDimFOInterp.pairAssign (0, 0)) ↔
            (.inl () : Unit ⊕ PsiSep) = .inr .lozenge
          refine ⟨fun hs => ?_, fun h => by cases h⟩
          rcases (psiLetter_lozenge_iff I w (0, 0)).1 hs with ⟨hnone, _⟩
          exact absurd hnone hw0_ne
    · have hp : p.1 = (0, 0) := Prod.ext (hfin1 p.1.1) (hfin1 p.1.2)
      have hq : q.1 = (0, 0) := Prod.ext (hfin1 q.1.1) (hfin1 q.1.2)
      rw [hp, hq, psiRelLeLiteral_iff]
      have hle0 : e p ≤ e q := le_rfl
      rw [iff_true_right hle0]
      have hblk : IsClubBlock w (nonClubEmbed w i0) (0 : Fin w.length) := by
        rw [hi0]; exact isClubBlock_self_of_ne w hw0_ne
      exact ⟨i0, i0, i0, i0, hblk, hblk, hblk, hblk, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩
  have hmem : ([.inl ()] : List (Unit ⊕ PsiSep)) ∈ (psiInterpLiteral I).image :=
    ((psiInterpLiteral I).mem_image_iff _).2
      ⟨w, (psiInterpLiteral I).eval_eq_of_represents hrep⟩
  have herase : eraseRight ([.inl ()] : List (Unit ⊕ PsiSep)) ∈ I.image :=
    hdc.2 ▸ Set.mem_image_of_mem eraseRight hmem
  rcases (I.mem_image_iff _).1 herase with ⟨u, hu⟩
  have hnil : I.eval u = [] := by
    cases u with
    | nil =>
      refine I.eval_eq_of_represents ?_
      rw [I.represents_iff]
      refine ⟨{ toFun := fun p => Fin.elim0 p.1.1
                invFun := Fin.elim0
                left_inv := fun p => Fin.elim0 p.1.1
                right_inv := fun r => Fin.elim0 r },
        fun p => Fin.elim0 p.1.1, fun p => Fin.elim0 p.1.1⟩
    | cons a rest =>
      refine I.eval_eq_nil_of_not_represents ?_
      rintro ⟨v, hv⟩
      rcases (I.represents_iff _ _).1 hv with ⟨e, _, hle⟩
      have h0 : ((0 : Fin (a :: rest).length), (0 : Fin (a :: rest).length)) ∈ I.dom (a :: rest) :=
        (I.mem_dom_iff _ _).2 ⟨(), by rw [I.relLetter_iff]; simp [I, wfSat_iff_wfEval]⟩
      have hrefl := (hle ⟨(0, 0), h0⟩ ⟨(0, 0), h0⟩).2 le_rfl
      rw [I.relLe_iff] at hrefl
      simp [I, wfSat_iff_wfEval] at hrefl
  rw [hnil] at hu
  simp at hu

end Papers.arxiv_2301_09234

end
