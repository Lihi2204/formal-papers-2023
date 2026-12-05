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

public import Papers.arxiv_2312_03426.BunchedCutElim
public import Papers.arxiv_2312_03426.BunchedLTOB
public import Papers.arxiv_2312_03426.BunchedBTOLEquiv
import Mathlib.Data.Set.Finite.Basic

/-!
# Bunched Implications Logic BI: `BTOL` Theorem and `LTOB` Round-Trip Exactness

This module completes the bidirectional translation proof between the internal bunched sequent
calculus `LBI` and the repaired external labeled sequent calculus `GBI` from Section 3.6
(`\label{thm:BI-TranslationThm-BTOL}` and `\label{def:BI-TranslationThm-LTOB}`) of Lyon et al.
(`arXiv:2312.03426`), building on `BTOL` definitions (`BunchedBTOLDefs.lean`), structural
equivalence invariance (`BunchedBTOLEquiv.lean`), `GBI` cut admissibility (`BunchedCutElim.lean`),
and `LTOB` (`BunchedLTOB.lean`):

- Theorem `\label{thm:BI-TranslationThm-BTOL}` (`btol_deriv`, `lbiTheorem_to_gbiTheorem`) for
  the full `LBI` calculus (including structural equivalence, additive weakening, whole-bunch
  contraction, falsity left, and cut via `GBIDeriv.cut`), together with the contrast showing that
  `btolSeq (.mComb (.form .aBot) (.form (.atom q))) (.atom p) δ` is unprovable in
  `PrintedGBIDeriv` (`not_printedGBIDeriv_btol_bot_mComb`).
- Exact round-trip characterization of the reverse translation relation `LTOBRel` on `BTOL`-image
  sequents (`ltobRel_btolSeq_iff`, `ltobSeqRel_btolSeq_iff`).

## Main declarations

- `Papers.arxiv_2312_03426.btol_deriv`,
  `Papers.arxiv_2312_03426.lbiTheorem_to_gbiTheorem`,
  `Papers.arxiv_2312_03426.not_printedGBIDeriv_btol_bot_mComb`.
- `Papers.arxiv_2312_03426.ltobRel_btolSeq_iff`,
  `Papers.arxiv_2312_03426.ltobSeqRel_btolSeq_iff`.

## Source correspondence

- `main.tex` (`\label{thm:BI-TranslationThm-BTOL}`, lines 3866–3876): `btol_deriv`,
  `lbiTheorem_to_gbiTheorem`, `not_printedGBIDeriv_btol_bot_mComb`.
- `main.tex` (`\label{def:BI-TranslationThm-LTOB}`, lines 3878–3909): `ltobRel_btolSeq_iff`,
  `ltobSeqRel_btolSeq_iff`.

## Formalization Notes

- For distinct atoms `p ≠ q`, `not_printedGBIDeriv_btol_bot_mComb` witnesses that
  `btolSeq (.mComb (.form .aBot) (.form (.atom q))) (.atom p) δ` cannot be derived in the exact
  printed Figure 15 calculus `PrintedGBIDeriv`, whereas `btol_deriv` derives it in repaired `GBI`.
-/

public section

namespace Papers.arxiv_2312_03426

universe u v w

/-! ### Local Multiset and Label API Helpers -/

private lemma multiset_ac {α : Type*} :
    Std.Associative (α := Multiset α) (· + ·) ∧ Std.Commutative (α := Multiset α) (· + ·) :=
  ⟨⟨Multiset.add_assoc⟩, ⟨Multiset.add_comm⟩⟩

private lemma letters_letter {L : Type v} (l : L) :
    (BILabel.letter l).letters = {l} := rfl

private lemma subst_letter {L : Type v} {L' : Type w} (σ : L → BILabel L') (l : L) :
    (BILabel.letter l).subst σ = σ l := rfl
private lemma subst_mUnit {L : Type v} {L' : Type w} (σ : L → BILabel L') :
    (BILabel.mUnit : BILabel L).subst σ = .mUnit := rfl
private lemma subst_aApp {L : Type v} {L' : Type w} (σ : L → BILabel L') (ℓ₁ ℓ₂ : BILabel L) :
    (BILabel.aApp ℓ₁ ℓ₂).subst σ = .aApp (ℓ₁.subst σ) (ℓ₂.subst σ) := rfl

private def castSeq {P : Type u} {L : Type v} {S₁ S₂ : GBISeq P L}
    (d : GBIDeriv S₁) (hc : S₁.cons = S₂.cons) (ha : S₁.ant = S₂.ant)
    (hs : S₁.suc = S₂.suc) : GBIDeriv S₂ :=
  (GBISeq.ext hc ha hs) ▸ d

/-! ### `BTOL` Derivation Translation Theorem -/

section BTOLTranslation

variable {P : Type u} {R : Type v}

private lemma btol_impR_step (op : BIOp) {Γ : Bunch P} {A B : BIFormula P} (δ : PathLabel R)
    (d : GBIDeriv (btolSeq (btolComb op Γ (.form A)) B δ)) :
    Nonempty (GBIDeriv (btolSeq Γ (.opImp op A B) δ)) := by
  classical
  have : Infinite (PathLabel R) := pathLabel_infinite_of_elem δ.1
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  let Stgt : GBISeq P (PathLabel R) :=
    ⟨(btolBunch Γ δ).1, (btolBunch Γ δ).2, {(.opImp op A B, .letter δ)}⟩
  obtain ⟨l₁, l₂, hne, hl₁, hl₂⟩ := exists_fresh_two Stgt.letters Stgt.letters_finite
  let σ := substImpR (R := R) δ l₁ l₂
  have hΓ := Prod.mk.inj (btolBunch_subst_prefix Γ δ.1 δ.1 (δ.2 ++ [false]) δ.2 σ fun s ↦ by
    simp [σ, List.append_assoc])
  rw [← PathLabel.left_def] at hΓ
  have hd0 : σ δ = .letter l₂ := by simp [σ]
  have hdl : σ δ.left = .letter δ := by simp [σ, PathLabel.left_def]
  have hdr : σ δ.right = .letter l₁ := by simp [σ]
  simp only [btolSeq_eq, btolBunch_comb, btolBunch_form, Multiset.add_zero] at d
  obtain ⟨ds, _⟩ := d.subst_exists σ
  have ds' : GBIDeriv ⟨(.opApp op (.letter δ) (.letter l₁), .letter l₂) ::ₘ (btolBunch Γ δ).1,
      (A, .letter l₁) ::ₘ (btolBunch Γ δ).2, {(B, .letter l₂)}⟩ :=
    castSeq ds
      (by simp only [GBISeq.subst_cons, Multiset.map_cons, BILabel.subst_opApp, subst_letter,
            hd0, hdl, hdr, hΓ.1])
      (by simp only [GBISeq.subst_ant, Multiset.map_add, Multiset.map_singleton, subst_letter,
            hdr, hΓ.2, ← Multiset.singleton_add]
          ac_rfl)
      (by simp only [GBISeq.subst_suc, Multiset.map_singleton, subst_letter, hd0])
  rw [btolSeq_eq]
  exact ⟨GBIDerivGen.impR op hne hl₁ hl₂ ds'⟩

private lemma btol_andL_step (op : BIOp) (C : BunchCtx P) {A B D : BIFormula P} (δ : PathLabel R)
    (d : GBIDeriv (btolSeq (C.plug (btolComb op (.form B) (.form D))) A δ)) :
    Nonempty (GBIDeriv (btolSeq (C.plug (.form (.opAnd op B D))) A δ)) := by
  classical
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  let μ := C.pathOf δ
  have hne : μ.left ≠ μ.right := PathLabel.left_ne_right μ
  have not_child_in_ctx : ∀ (b : Bool),
      (μ.1, μ.2 ++ [b]) ∉ (⟨(C.btolCtx δ).1, (.opAnd op B D, .letter μ) ::ₘ (C.btolCtx δ).2,
        {(A, .letter δ)}⟩ : GBISeq P (PathLabel R)).letters := by
    intro b hm
    let μb : PathLabel R := (μ.1, μ.2 ++ [b])
    have hpμ : μ.IsPrefix μb := ⟨rfl, ⟨[b], rfl⟩⟩
    have hne_μb : μb ≠ μ := by
      intro h; have hl := congrArg (List.length ∘ Prod.snd) h; simp [μb] at hl
    rcases (GBISeq.mem_letters_iff _ _).mp hm with ⟨c, hc, hx⟩ | ⟨f, hf, hx⟩ | ⟨f, hf, hx⟩
    · exact btolCtx_not_strict_isPrefix C δ μb hpμ hne_μb (Or.inl ⟨c, hc, hx⟩)
    · rcases Multiset.mem_cons.mp hf with rfl | hf'
      · rw [letters_letter, Set.mem_singleton_iff] at hx
        exact hne_μb hx
      · exact btolCtx_not_strict_isPrefix C δ μb hpμ hne_μb (Or.inr ⟨f, hf', hx⟩)
    · rw [Multiset.mem_singleton.mp hf, letters_letter, Set.mem_singleton_iff] at hx
      by_cases hp : μ.IsPrefix δ
      · have heq := PathLabel.eq_of_isPrefix_of_isPrefix_rev (C.isPrefix_pathOf δ) hp
        exact hne_μb (hx.trans heq.symm)
      · exact hp (hx ▸ hpμ)
  have hl₁ : μ.left ∉ (⟨(C.btolCtx δ).1, (.opAnd op B D, .letter μ) ::ₘ (C.btolCtx δ).2,
      {(A, .letter δ)}⟩ : GBISeq P (PathLabel R)).letters := not_child_in_ctx false
  have hl₂ : μ.right ∉ (⟨(C.btolCtx δ).1, (.opAnd op B D, .letter μ) ::ₘ (C.btolCtx δ).2,
      {(A, .letter δ)}⟩ : GBISeq P (PathLabel R)).letters := not_child_in_ctx true
  simp only [btolSeq_eq, btolBunch_plug, btolBunch_comb, btolBunch_form, Multiset.add_zero,
    Multiset.cons_zero] at d
  have d' : GBIDeriv ⟨(.opApp op (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ (C.btolCtx δ).1,
      (B, .letter μ.left) ::ₘ (D, .letter μ.right) ::ₘ (C.btolCtx δ).2, {(A, .letter δ)}⟩ :=
    castSeq d
      (by simp only [μ, ← Multiset.singleton_add]; ac_rfl)
      (by simp only [μ, ← Multiset.singleton_add]; ac_rfl) rfl
  have hres := GBIDerivGen.andL op hne hl₁ hl₂ d'
  simp only [btolSeq_eq, btolBunch_plug, btolBunch_form, Multiset.add_zero]
  exact ⟨castSeq hres rfl (by simp only [μ, ← Multiset.singleton_add]; ac_rfl) rfl⟩

private lemma btol_impL_step (op : BIOp) (C : BunchCtx P) {Δ : Bunch P} {A B D : BIFormula P}
    (δ : PathLabel R)
    (d₁ : GBIDeriv (btolSeq Δ B (C.pathOf δ).right))
    (d₂ : GBIDeriv (btolSeq (C.plug (.form D)) A δ)) :
    Nonempty (GBIDeriv (btolSeq (C.plug (btolComb op (.form (.opImp op B D)) Δ)) A δ)) := by
  classical
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  let μ := C.pathOf δ
  let C_all := (.opApp op (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
    ((C.btolCtx δ).1 + (btolBunch Δ μ.right).1)
  let Γ_all := (.opImp op B D, .letter μ.left) ::ₘ ((C.btolCtx δ).2 + (btolBunch Δ μ.right).2)
  simp only [btolSeq_eq] at d₁
  simp only [btolSeq_eq, btolBunch_plug, btolBunch_form, Multiset.add_zero] at d₂
  have d₁' : GBIDeriv ⟨C_all, Γ_all, (B, .letter μ.right) ::ₘ {(A, .letter δ)}⟩ :=
    castSeq ((d₁.wkL (C₁ := (.opApp op (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
      (C.btolCtx δ).1) (Γ₁ := (.opImp op B D, .letter μ.left) ::ₘ (C.btolCtx δ).2)).wkR
      (Δ₁ := {(A, .letter δ)}))
      (by simp only [C_all, ← Multiset.singleton_add]; ac_rfl)
      (by simp only [Γ_all, ← Multiset.singleton_add]; ac_rfl)
      (by simp only [← Multiset.singleton_add]; ac_rfl)
  have d₂' : GBIDeriv ⟨C_all, (.opImp op B D, .letter μ.left) ::ₘ (D, .letter μ) ::ₘ
      ((C.btolCtx δ).2 + (btolBunch Δ μ.right).2), {(A, .letter δ)}⟩ :=
    castSeq (d₂.wkL (C₁ := (.opApp op (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
      (btolBunch Δ μ.right).1) (Γ₁ := (.opImp op B D, .letter μ.left) ::ₘ (btolBunch Δ μ.right).2))
      (by simp only [C_all, ← Multiset.singleton_add]; ac_rfl)
      (Multiset.ext.mpr fun p ↦ by
        simp only [μ, ← Multiset.singleton_add, Multiset.count_add]; omega)
      rfl
  have hres := GBIDerivGen.impL op d₁' d₂'
  simp only [btolSeq_eq, btolBunch_plug, btolBunch_comb, btolBunch_form, Multiset.zero_add]
  exact ⟨castSeq hres
    (by simp only [μ, ← Multiset.singleton_add]; ac_rfl)
    (by simp only [μ, ← Multiset.singleton_add]; ac_rfl) rfl⟩

/-- Translation Theorem `\label{thm:BI-TranslationThm-BTOL}` (`main.tex:3866-3876`):
every `LBI` derivation of a bunched sequent $\Gamma \Rightarrow A$ translates to a derivation in
repaired `GBI` of $\mathrm{BTOL}(\Gamma \Rightarrow A, \delta)$ for any path label `δ`. -/
theorem btol_deriv {Γ : Bunch P} {A : BIFormula P} (d : LBIDeriv Γ A) :
    ∀ δ : PathLabel R, Nonempty (GBIDeriv (btolSeq Γ A δ)) := by
  classical
  have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
  have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
  induction d with
  | id A =>
    intro δ; simp only [btolSeq_eq, btolBunch_form]
    exact ⟨GBIDerivGen.id⟩
  | mTopR =>
    intro δ; simp only [btolSeq_eq, btolBunch_mEmpty]
    exact ⟨GBIDerivGen.mTopR⟩
  | aTopR =>
    intro δ; simp only [btolSeq_eq, btolBunch_aEmpty]
    exact ⟨GBIDerivGen.aTopR⟩
  | aBotL C A =>
    intro δ
    have htop : GBIDeriv ⟨(.bot, .letter δ) ::ₘ (C.btolCtx δ).1 + 0,
        (C.btolCtx δ).2, {(A, .letter δ)}⟩ :=
      castSeq (GBIDerivGen.aBotR (C := (C.btolCtx δ).1) (Γ := (C.btolCtx δ).2) (Δ := 0) (A := A))
        (by simp) rfl rfl
    obtain ⟨hbot⟩ := btolCtx_bot C δ 0 (C.btolCtx δ).2 {(A, .letter δ)} htop
    have hbot' : GBIDeriv ⟨(.bot, .letter (C.pathOf δ)) ::ₘ (C.btolCtx δ).1,
        (C.btolCtx δ).2, {(A, .letter δ)}⟩ :=
      castSeq hbot (by simp) rfl rfl
    simp only [btolSeq_eq, btolBunch_plug, btolBunch_form, Multiset.add_zero]
    exact ⟨castSeq (GBIDerivGen.aBotL hbot')
      rfl (by simp only [← Multiset.singleton_add]; ac_rfl) rfl⟩
  | @mTopL C A _ ih =>
    intro δ; obtain ⟨d'⟩ := ih δ
    simp only [btolSeq_eq, btolBunch_plug, btolBunch_mEmpty, Multiset.add_zero] at d'
    have d'' : GBIDeriv ⟨(.mUnit, .letter (C.pathOf δ)) ::ₘ (C.btolCtx δ).1,
        (C.btolCtx δ).2, {(A, .letter δ)}⟩ :=
      castSeq d' (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl
    simp only [btolSeq_eq, btolBunch_plug, btolBunch_form, Multiset.add_zero]
    exact ⟨castSeq (GBIDerivGen.mTopL d'')
      rfl (by simp only [← Multiset.singleton_add]; ac_rfl) rfl⟩
  | @aTopL C A _ ih =>
    intro δ; obtain ⟨d'⟩ := ih δ
    simp only [btolSeq_eq, btolBunch_plug, btolBunch_aEmpty, Multiset.add_zero] at d'
    have d'' : GBIDeriv ⟨(.aUnit, .letter (C.pathOf δ)) ::ₘ (C.btolCtx δ).1,
        (C.btolCtx δ).2, {(A, .letter δ)}⟩ :=
      castSeq d' (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl
    simp only [btolSeq_eq, btolBunch_plug, btolBunch_form, Multiset.add_zero]
    exact ⟨castSeq (GBIDerivGen.aTopL d'')
      rfl (by simp only [← Multiset.singleton_add]; ac_rfl) rfl⟩
  | @aOrL C A B₁ B₂ _ _ ih₁ ih₂ =>
    intro δ; obtain ⟨d₁⟩ := ih₁ δ; obtain ⟨d₂⟩ := ih₂ δ
    simp only [btolSeq_eq, btolBunch_plug, btolBunch_form, Multiset.add_zero] at d₁ d₂
    have d₁' : GBIDeriv ⟨(C.btolCtx δ).1, (B₁, .letter (C.pathOf δ)) ::ₘ (C.btolCtx δ).2,
        {(A, .letter δ)}⟩ :=
      castSeq d₁ rfl (by simp only [← Multiset.singleton_add]; ac_rfl) rfl
    have d₂' : GBIDeriv ⟨(C.btolCtx δ).1, (B₂, .letter (C.pathOf δ)) ::ₘ (C.btolCtx δ).2,
        {(A, .letter δ)}⟩ :=
      castSeq d₂ rfl (by simp only [← Multiset.singleton_add]; ac_rfl) rfl
    simp only [btolSeq_eq, btolBunch_plug, btolBunch_form, Multiset.add_zero]
    exact ⟨castSeq (GBIDerivGen.aOrL d₁' d₂')
      rfl (by simp only [← Multiset.singleton_add]; ac_rfl) rfl⟩
  | aOrR₁ _ ih =>
    intro δ; obtain ⟨d'⟩ := ih δ; rw [btolSeq_eq] at d' ⊢
    exact ⟨GBIDerivGen.aOrR₁ d'⟩
  | aOrR₂ _ ih =>
    intro δ; obtain ⟨d'⟩ := ih δ; rw [btolSeq_eq] at d' ⊢
    exact ⟨GBIDerivGen.aOrR₂ d'⟩
  | mImpL C _ _ ih₁ ih₂ =>
    intro δ; obtain ⟨d₁⟩ := ih₁ (C.pathOf δ).right; obtain ⟨d₂⟩ := ih₂ δ
    exact btol_impL_step .mul C δ d₁ d₂
  | mImpR _ ih => intro δ; obtain ⟨d'⟩ := ih δ; exact btol_impR_step .mul δ d'
  | mAndL C _ ih => intro δ; obtain ⟨d'⟩ := ih δ; exact btol_andL_step .mul C δ d'
  | @mAndR Γ₀ Γ₁ A₀ B₀ _ _ ih₁ ih₂ =>
    intro δ; obtain ⟨d₁⟩ := ih₁ δ.left; obtain ⟨d₂⟩ := ih₂ δ.right
    rw [btolSeq_eq] at d₁ d₂
    let C_all := (.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
      ((btolBunch Γ₀ δ.left).1 + (btolBunch Γ₁ δ.right).1)
    let Γ_all := (btolBunch Γ₀ δ.left).2 + (btolBunch Γ₁ δ.right).2
    have d₁' : GBIDeriv ⟨C_all, Γ_all, (.mAnd A₀ B₀, .letter δ) ::ₘ {(A₀, .letter δ.left)}⟩ :=
      castSeq ((d₁.wkL (C₁ := (.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
          (btolBunch Γ₁ δ.right).1) (Γ₁ := (btolBunch Γ₁ δ.right).2)).wkR
          (Δ₁ := {(.mAnd A₀ B₀, .letter δ)}))
        (by simp only [C_all, ← Multiset.singleton_add]; ac_rfl)
        rfl (by dsimp only; rw [← Multiset.singleton_add, Multiset.add_comm])
    have d₂' : GBIDeriv ⟨C_all, Γ_all, (.mAnd A₀ B₀, .letter δ) ::ₘ {(B₀, .letter δ.right)}⟩ :=
      castSeq ((d₂.wkL (C₁ := (.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
          (btolBunch Γ₀ δ.left).1) (Γ₁ := (btolBunch Γ₀ δ.left).2)).wkR
          (Δ₁ := {(.mAnd A₀ B₀, .letter δ)}))
        (by simp only [C_all, ← Multiset.singleton_add]; ac_rfl)
        (by simp only [Γ_all]; ac_rfl)
        (by dsimp only; rw [← Multiset.singleton_add, Multiset.add_comm])
    rw [btolSeq_eq, btolBunch_mComb]
    exact ⟨GBIDerivGen.mAndR d₁' d₂'⟩
  | aImpL C _ _ ih₁ ih₂ =>
    intro δ; obtain ⟨d₁⟩ := ih₁ (C.pathOf δ).right; obtain ⟨d₂⟩ := ih₂ δ
    exact btol_impL_step .add C δ d₁ d₂
  | aImpR _ ih => intro δ; obtain ⟨d'⟩ := ih δ; exact btol_impR_step .add δ d'
  | aAndL C _ ih => intro δ; obtain ⟨d'⟩ := ih δ; exact btol_andL_step .add C δ d'
  | @aAndR Γ₀ Γ₁ A₀ B₀ _ _ ih₁ ih₂ =>
    intro δ; obtain ⟨d₁⟩ := ih₁ δ.left; obtain ⟨d₂⟩ := ih₂ δ.right
    rw [btolSeq_eq] at d₁ d₂
    let C_all := (.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
      ((btolBunch Γ₀ δ.left).1 + (btolBunch Γ₁ δ.right).1)
    let Γ_all := (btolBunch Γ₀ δ.left).2 + (btolBunch Γ₁ δ.right).2
    have d₁' : GBIDeriv ⟨C_all, Γ_all, {(A₀, .letter δ.left)}⟩ :=
      castSeq (d₁.wkL (C₁ := (.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
          (btolBunch Γ₁ δ.right).1) (Γ₁ := (btolBunch Γ₁ δ.right).2))
        (by simp only [C_all, ← Multiset.singleton_add]; ac_rfl) rfl rfl
    have d₂' : GBIDeriv ⟨C_all, Γ_all, {(B₀, .letter δ.right)}⟩ :=
      castSeq (d₂.wkL (C₁ := (.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
          (btolBunch Γ₀ δ.left).1) (Γ₁ := (btolBunch Γ₀ δ.left).2))
        (by simp only [C_all, ← Multiset.singleton_add]; ac_rfl) (by simp only [Γ_all]; ac_rfl) rfl
    rw [btolSeq_eq, btolBunch_aComb]
    exact ⟨GBIDerivGen.aAndR d₁' d₂'⟩
  | @wk C Δ₁ Δ₂ A _ ih =>
    intro δ; obtain ⟨d'⟩ := ih δ
    have : Infinite (PathLabel R) := pathLabel_infinite_of_elem δ.1
    let μ := C.pathOf δ
    let σ := substPushChild (R := R) false μ
    have hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x := fun x hx ↦
      substPushChild_of_not_isPrefix false hx
    have hRoot : σ μ = .letter μ.left := by simp [σ, PathLabel.left_def]
    have hΔ₁ := Prod.mk.inj (btolBunch_subst_prefix Δ₁ μ.1 μ.1 μ.2 (μ.2 ++ [false]) σ fun s ↦ by
      simp [σ])
    rw [← PathLabel.left_def] at hΔ₁
    let S : GBISeq P (PathLabel R) := ⟨(C.btolCtx δ).1, (C.btolCtx δ).2, {(A, .letter δ)}⟩
    rw [btolSeq_eq, btolBunch_plug] at d'
    change GBIDeriv ⟨(C.btolCtx δ).1 + (btolBunch Δ₁ μ).1,
        (C.btolCtx δ).2 + (btolBunch Δ₁ μ).2, {(A, .letter δ)}⟩ at d'
    obtain ⟨ds, _⟩ := d'.subst_exists σ
    have ds' : GBIDeriv ⟨(btolBunch Δ₁ μ.left).1 + (S.subst σ).cons,
        (btolBunch Δ₁ μ.left).2 + (S.subst σ).ant, (S.subst σ).suc⟩ :=
      castSeq ds
        (by simp only [S, GBISeq.subst_cons, Multiset.map_add, hΔ₁.1]; ac_rfl)
        (by simp only [S, GBISeq.subst_ant, Multiset.map_add, hΔ₁.2]; ac_rfl)
        rfl
    obtain ⟨dlift⟩ := holeCtx_step_child (C_extra := (.aApp (.letter μ.left) (.letter μ.right),
      .letter μ) ::ₘ (btolBunch Δ₂ μ.right).1) (Γ_extra := (btolBunch Δ₂ μ.right).2)
      hOut hRoot (holeCtx_btolCtx C δ A) ds'
    have dproj := GBIDerivGen.projA₁
      (C := (C.btolCtx δ).1 + (btolBunch Δ₁ μ.left).1 + (btolBunch Δ₂ μ.right).1)
      (ℓ₁ := .letter μ.left) (ℓ₂ := .letter μ.right) (ℓ := .letter μ)
      (castSeq dlift (by simp only [← Multiset.singleton_add]; ac_rfl) rfl rfl)
    rw [btolSeq_eq, btolBunch_plug, btolBunch_aComb]
    exact ⟨castSeq dproj
      (by simp only [μ, ← Multiset.singleton_add]; ac_rfl)
      (by simp only [μ]; ac_rfl) rfl⟩
  | @cr C Δ A _ ih =>
    intro δ; obtain ⟨d'⟩ := ih δ
    have : Infinite (PathLabel R) := pathLabel_infinite_of_elem δ.1
    let μ := C.pathOf δ
    let σ := substContract (R := R) μ
    have hOut : ∀ x, ¬ μ.IsPrefix x → σ x = .letter x := fun x hx ↦
      substContract_of_not_isPrefix hx
    have hRoot : σ μ = .letter μ := substContract_self μ
    let S : GBISeq P (PathLabel R) := ⟨(C.btolCtx δ).1, (C.btolCtx δ).2, {(A, .letter δ)}⟩
    have hS_eq : S.subst σ = S := subst_holeCtx_eq_of_root hOut hRoot (holeCtx_btolCtx C δ A)
    have hΔl := Prod.mk.inj (btolBunch_subst_prefix Δ μ.1 μ.1 (μ.2 ++ [false]) μ.2 σ fun s ↦ by
      simp [σ, List.append_assoc])
    rw [← PathLabel.left_def] at hΔl
    have hΔr := Prod.mk.inj (btolBunch_subst_prefix Δ μ.1 μ.1 (μ.2 ++ [true]) μ.2 σ fun s ↦ by
      simp [σ, List.append_assoc])
    rw [← PathLabel.right_def] at hΔr
    have hml : σ μ.left = .letter μ := by simp [σ, PathLabel.left_def]
    have hmr : σ μ.right = .letter μ := by simp [σ, PathLabel.right_def]
    rw [btolSeq_eq, btolBunch_plug, btolBunch_aComb] at d'
    change GBIDeriv ⟨(C.btolCtx δ).1 + ((.aApp (.letter μ.left) (.letter μ.right), .letter μ) ::ₘ
        ((btolBunch Δ μ.left).1 + (btolBunch Δ μ.right).1)),
        (C.btolCtx δ).2 + ((btolBunch Δ μ.left).2 + (btolBunch Δ μ.right).2),
        {(A, .letter δ)}⟩ at d'
    obtain ⟨ds, _⟩ := d'.subst_exists σ
    have hSc : S.cons.map (fun c ↦ (c.1.subst σ, c.2.subst σ)) = S.cons := by
      simpa [GBISeq.subst_cons] using congrArg GBISeq.cons hS_eq
    have hSa : S.ant.map (fun f ↦ (f.1, f.2.subst σ)) = S.ant := by
      simpa [GBISeq.subst_ant] using congrArg GBISeq.ant hS_eq
    have ds' : GBIDeriv ⟨(.aApp (.letter μ) (.letter μ), .letter μ) ::ₘ
        (S.cons + (btolBunch Δ μ).1 + (btolBunch Δ μ).1),
        S.ant + (btolBunch Δ μ).2 + (btolBunch Δ μ).2, S.suc⟩ :=
      castSeq ds
        (by simp only [GBISeq.subst_cons, Multiset.map_add, Multiset.map_cons, subst_aApp,
              subst_letter, hml, hmr, hRoot, hΔl.1, hΔr.1, show S.cons = (C.btolCtx δ).1 from rfl]
            simp only [S] at hSc
            rw [hSc]; simp only [← Multiset.singleton_add]; ac_rfl)
        (by simp only [GBISeq.subst_ant, Multiset.map_add, hΔl.2, hΔr.2,
              show S.ant = (C.btolCtx δ).2 from rfl]
            simp only [S] at hSa
            rw [hSa]; ac_rfl)
        (by simpa [S, GBISeq.subst_suc] using congrArg GBISeq.suc hS_eq)
    have didem := GBIDerivGen.idemA (.letter μ) ds'
    have dctr := GBIDerivGen.ctrL didem
    rw [btolSeq_eq, btolBunch_plug]
    exact ⟨castSeq dctr (by simp only [S, μ]) (by simp only [S, μ]) rfl⟩
  | equiv heq _ ih =>
    intro δ; exact (btol_equiv_iff heq _ δ).mp (ih δ)
  | @cut C Δ A B _ _ ih₁ ih₂ =>
    intro δ; obtain ⟨d₁⟩ := ih₁ (C.pathOf δ); obtain ⟨d₂⟩ := ih₂ δ
    have : Infinite (PathLabel R) := pathLabel_infinite_of_elem δ.1
    let μ := C.pathOf δ
    simp only [btolSeq_eq] at d₁
    simp only [btolSeq_eq, btolBunch_plug, btolBunch_form, Multiset.add_zero] at d₂
    have d₁' : GBIDeriv ⟨(C.btolCtx δ).1 + (btolBunch Δ μ).1,
        (C.btolCtx δ).2 + (btolBunch Δ μ).2, (B, .letter μ) ::ₘ {(A, .letter δ)}⟩ :=
      castSeq ((d₁.wkL (C₁ := (C.btolCtx δ).1) (Γ₁ := (C.btolCtx δ).2)).wkR
        (Δ₁ := {(A, .letter δ)}))
        (by ac_rfl) (by ac_rfl) rfl
    have d₂' : GBIDeriv ⟨(C.btolCtx δ).1 + (btolBunch Δ μ).1,
        (B, .letter μ) ::ₘ ((C.btolCtx δ).2 + (btolBunch Δ μ).2), {(A, .letter δ)}⟩ :=
      castSeq (d₂.wkL (C₁ := (btolBunch Δ μ).1) (Γ₁ := (btolBunch Δ μ).2))
        rfl (by simp only [μ, ← Multiset.singleton_add]; ac_rfl) rfl
    obtain ⟨dcut⟩ := GBIDeriv.cut d₁' d₂'
    rw [btolSeq_eq, btolBunch_plug]
    exact ⟨dcut⟩

/-- Every theorem of `LBI` translates to a theorem of repaired `GBI`. -/
theorem lbiTheorem_to_gbiTheorem {A : BIFormula P} (h : LBIProvable A) : GBIProvable A := by
  obtain ⟨d⟩ := h
  have ⟨dPath⟩ := btol_deriv d (0, ([] : List Bool))
  rw [btolSeq_eq, btolBunch_mEmpty] at dPath
  let σ : PathLabel ℕ → BILabel ℕ := fun _ ↦ .letter 0
  obtain ⟨dNat, _⟩ := dPath.subst_exists σ
  exact ⟨0, ⟨castSeq dNat
    (by simp [GBISeq.subst_cons, σ])
    (by simp [GBISeq.subst_ant])
    (by simp [GBISeq.subst_suc, σ])⟩⟩

/-- Contrast on the `BTOL` translation of $\bot , q \Rightarrow p$: `PrintedGBIDeriv` (lacking
absorbing projection for $\varpi$) cannot derive
`btolSeq (.mComb (.form .aBot) (.form (.atom q))) (.atom p) δ` when `p ≠ q`, whereas `btol_deriv`
derives it in repaired `GBI`. -/
theorem not_printedGBIDeriv_btol_bot_mComb {p q : P} (hpq : p ≠ q) (δ : PathLabel R) :
    ¬ Nonempty (PrintedGBIDeriv
        (btolSeq (.mComb (.form .aBot) (.form (.atom q))) (.atom p) δ)) := by
  have hSeq : btolSeq (.mComb (.form .aBot) (.form (.atom q))) (.atom p) δ =
      ⟨{(.mApp (.letter δ.left) (.letter δ.right), .letter δ)},
       {(.aBot, .letter δ.left), (.atom q, .letter δ.right)},
       {(.atom p, .letter δ)}⟩ := by
    simp only [btolSeq_eq, btolBunch_mComb, btolBunch_form, Multiset.zero_add,
      Multiset.cons_zero]
    rfl
  rw [hSeq]
  exact not_printedGBIDeriv_bot_mComb hpq (PathLabel.left_ne_right δ) (PathLabel.left_ne_self δ)

end BTOLTranslation

/-! ### Round-Trip Exactness of `LTOBRel` on `BTOL`-Translated Sequents -/

section LTOBRoundTrip

variable {P : Type u} {R : Type v}

private lemma formulasAt_eq_zero_of_forall {L : Type v}
    (C : Multiset (BILabel L × BILabel L)) (Γ Δ : Multiset (BIFormula P × BILabel L))
    {ℓ : BILabel L} (h : ∀ f ∈ Γ, f.2 ≠ ℓ) :
    (⟨C, Γ, Δ⟩ : GBISeq P L).formulasAt ℓ = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro A hA
  rw [GBISeq.mem_formulasAt_iff] at hA
  exact h (A, ℓ) hA rfl

private lemma ltobRel_btolBunch_iff (Γ : Bunch P) (δ : PathLabel R)
    (C : Multiset (BILabel (PathLabel R) × BILabel (PathLabel R)))
    (Γ_ant Δ_suc : Multiset (BIFormula P × BILabel (PathLabel R)))
    (hC : ∀ c ∈ C, ∀ x, c.2 = .letter x → ¬ δ.IsPrefix x)
    (hUnit : ∀ c ∈ C, c.2 ≠ .mUnit ∧ c.2 ≠ .aUnit)
    (hAnt : ∀ f ∈ Γ_ant, ∀ x, f.2 = .letter x → ¬ δ.IsPrefix x) (Γ' : Bunch P) :
    LTOBRel ⟨(btolBunch Γ δ).1 + C, (btolBunch Γ δ).2 + Γ_ant, Δ_suc⟩ (.letter δ) Γ' ↔
      Γ' = Γ := by
  induction Γ generalizing δ C Γ_ant Γ' with
  | form B =>
    have hno : (⟨(btolBunch (.form B) δ).1 + C, (btolBunch (.form B) δ).2 + Γ_ant, Δ_suc⟩ :
        GBISeq P (PathLabel R)).NoConstraintTo (.letter δ) := by
      rw [GBISeq.noConstraintTo_iff]
      intro c hc hEq
      rw [btolBunch_form, Multiset.zero_add] at hc
      exact hC c hc δ hEq (PathLabel.isPrefix_refl δ)
    have hf : (⟨(btolBunch (.form B) δ).1 + C, (btolBunch (.form B) δ).2 + Γ_ant, Δ_suc⟩ :
        GBISeq P (PathLabel R)).formulasAt (.letter δ) = {B} := by
      rw [btolBunch_form, Multiset.singleton_add, GBISeq.formulasAt_cons_ant_eq,
        formulasAt_eq_zero_of_forall _ _ _ fun f hf hEq ↦
          hAnt f hf δ hEq (PathLabel.isPrefix_refl δ)]
      rfl
    constructor
    · intro h
      cases h with
      | mApp hc _ _ | aApp hc _ _ | jump hc _ _ =>
        exact absurd rfl ((GBISeq.noConstraintTo_iff _ _).mp hno _ hc)
      | form _ _ _ hconj =>
        rw [hf, isConjOf_singleton_iff] at hconj; rw [hconj]
    · rintro rfl
      exact LTOBRel.form hno (by simp) (by simp) (hf ▸ IsConjOf.single B)
  | mEmpty =>
    have hnoM : (⟨(btolBunch (.mEmpty : Bunch P) δ).1 + C,
        (btolBunch (.mEmpty : Bunch P) δ).2 + Γ_ant, Δ_suc⟩ :
        GBISeq P (PathLabel R)).NoConstraintTo .mUnit := by
      rw [GBISeq.noConstraintTo_iff]
      intro c hc hEq
      rw [btolBunch_mEmpty, Multiset.singleton_add, Multiset.mem_cons] at hc
      rcases hc with rfl | hc'
      · cases hEq
      · exact (hUnit c hc').1 hEq
    constructor
    · intro h
      cases h with
      | mApp hc _ _ =>
        rw [btolBunch_mEmpty, Multiset.singleton_add, Multiset.mem_cons] at hc
        rcases hc with hEq | hc'
        · cases hEq
        · exact absurd (PathLabel.isPrefix_refl δ) (hC _ hc' δ rfl)
      | aApp hc _ _ =>
        rw [btolBunch_mEmpty, Multiset.singleton_add, Multiset.mem_cons] at hc
        rcases hc with hEq | hc'
        · cases hEq
        · exact absurd (PathLabel.isPrefix_refl δ) (hC _ hc' δ rfl)
      | @jump ℓ' _ _ hc hat h' =>
        rw [btolBunch_mEmpty, Multiset.singleton_add, Multiset.mem_cons] at hc
        rcases hc with hEq | hc'
        · cases hEq
          cases h' with
          | mApp hc _ _ | aApp hc _ _ | jump hc _ _ =>
            exact absurd rfl ((GBISeq.noConstraintTo_iff _ _).mp hnoM _ hc)
          | mUnit _ => rfl
          | form _ hne _ _ => exact absurd rfl hne
        · exact absurd (PathLabel.isPrefix_refl δ) (hC _ hc' δ rfl)
      | form hno _ _ _ =>
        exact absurd rfl
          ((GBISeq.noConstraintTo_iff _ _).mp hno (.mUnit, .letter δ) (by simp [btolBunch_mEmpty]))
    · rintro rfl
      exact LTOBRel.jump (by simp [btolBunch_mEmpty]) (by simp) (LTOBRel.mUnit hnoM)
  | aEmpty =>
    have hnoA : (⟨(btolBunch (.aEmpty : Bunch P) δ).1 + C,
        (btolBunch (.aEmpty : Bunch P) δ).2 + Γ_ant, Δ_suc⟩ :
        GBISeq P (PathLabel R)).NoConstraintTo .aUnit := by
      rw [GBISeq.noConstraintTo_iff]
      intro c hc hEq
      rw [btolBunch_aEmpty, Multiset.singleton_add, Multiset.mem_cons] at hc
      rcases hc with rfl | hc'
      · cases hEq
      · exact (hUnit c hc').2 hEq
    constructor
    · intro h
      cases h with
      | mApp hc _ _ =>
        rw [btolBunch_aEmpty, Multiset.singleton_add, Multiset.mem_cons] at hc
        rcases hc with hEq | hc'
        · cases hEq
        · exact absurd (PathLabel.isPrefix_refl δ) (hC _ hc' δ rfl)
      | aApp hc _ _ =>
        rw [btolBunch_aEmpty, Multiset.singleton_add, Multiset.mem_cons] at hc
        rcases hc with hEq | hc'
        · cases hEq
        · exact absurd (PathLabel.isPrefix_refl δ) (hC _ hc' δ rfl)
      | @jump ℓ' _ _ hc hat h' =>
        rw [btolBunch_aEmpty, Multiset.singleton_add, Multiset.mem_cons] at hc
        rcases hc with hEq | hc'
        · cases hEq
          cases h' with
          | mApp hc _ _ | aApp hc _ _ | jump hc _ _ =>
            exact absurd rfl ((GBISeq.noConstraintTo_iff _ _).mp hnoA _ hc)
          | aUnit _ => rfl
          | form _ _ hne _ => exact absurd rfl hne
        · exact absurd (PathLabel.isPrefix_refl δ) (hC _ hc' δ rfl)
      | form hno _ _ _ =>
        exact absurd rfl
          ((GBISeq.noConstraintTo_iff _ _).mp hno (.aUnit, .letter δ) (by simp [btolBunch_aEmpty]))
    · rintro rfl
      exact LTOBRel.jump (by simp [btolBunch_aEmpty]) (by simp) (LTOBRel.aUnit hnoA)
  | mComb Γ₀ Γ₁ ih₀ ih₁ =>
    have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
    have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
    let C₀ := (.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
      ((btolBunch Γ₁ δ.right).1 + C)
    let Γ₀a := (btolBunch Γ₁ δ.right).2 + Γ_ant
    let C₁ := (.mApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
      ((btolBunch Γ₀ δ.left).1 + C)
    let Γ₁a := (btolBunch Γ₀ δ.left).2 + Γ_ant
    have hC₀ : ∀ c ∈ C₀, ∀ x, c.2 = .letter x → ¬ δ.left.IsPrefix x := by
      intro c hc x hx
      rcases Multiset.mem_cons.mp hc with rfl | hc'
      · cases hx; exact PathLabel.not_isPrefix_left_self δ
      · rcases Multiset.mem_add.mp hc' with h1 | hC'
        · obtain ⟨y, hy, hpy⟩ := btolBunch_target_letter Γ₁ δ.right h1
          rw [hy, BILabel.letter.injEq] at hx; exact hx ▸ PathLabel.not_isPrefix_left_of_right hpy
        · exact fun hp ↦ hC c hC' x hx (PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) hp)
    have hU₀ : ∀ c ∈ C₀, c.2 ≠ .mUnit ∧ c.2 ≠ .aUnit := by
      intro c hc; rcases Multiset.mem_cons.mp hc with rfl | hc'
      · exact ⟨by simp, by simp⟩
      · rcases Multiset.mem_add.mp hc' with h1 | hC'
        · obtain ⟨y, hy, _⟩ := btolBunch_target_letter Γ₁ δ.right h1
          rw [hy]; exact ⟨by simp, by simp⟩
        · exact hUnit c hC'
    have hA₀ : ∀ f ∈ Γ₀a, ∀ x, f.2 = .letter x → ¬ δ.left.IsPrefix x := by
      intro f hf x hx
      rcases Multiset.mem_add.mp hf with h1 | hA'
      · obtain ⟨y, hy, hpy⟩ := btolBunch_ant_letter Γ₁ δ.right h1
        rw [hy, BILabel.letter.injEq] at hx; exact hx ▸ PathLabel.not_isPrefix_left_of_right hpy
      · exact fun hp ↦ hAnt f hA' x hx (PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) hp)
    have hC₁ : ∀ c ∈ C₁, ∀ x, c.2 = .letter x → ¬ δ.right.IsPrefix x := by
      intro c hc x hx
      rcases Multiset.mem_cons.mp hc with rfl | hc'
      · cases hx; exact PathLabel.not_isPrefix_right_self δ
      · rcases Multiset.mem_add.mp hc' with h0 | hC'
        · obtain ⟨y, hy, hpy⟩ := btolBunch_target_letter Γ₀ δ.left h0
          rw [hy, BILabel.letter.injEq] at hx; exact hx ▸ PathLabel.not_isPrefix_right_of_left hpy
        · exact fun hp ↦ hC c hC' x hx (PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) hp)
    have hU₁ : ∀ c ∈ C₁, c.2 ≠ .mUnit ∧ c.2 ≠ .aUnit := by
      intro c hc; rcases Multiset.mem_cons.mp hc with rfl | hc'
      · exact ⟨by simp, by simp⟩
      · rcases Multiset.mem_add.mp hc' with h0 | hC'
        · obtain ⟨y, hy, _⟩ := btolBunch_target_letter Γ₀ δ.left h0
          rw [hy]; exact ⟨by simp, by simp⟩
        · exact hUnit c hC'
    have hA₁ : ∀ f ∈ Γ₁a, ∀ x, f.2 = .letter x → ¬ δ.right.IsPrefix x := by
      intro f hf x hx
      rcases Multiset.mem_add.mp hf with h0 | hA'
      · obtain ⟨y, hy, hpy⟩ := btolBunch_ant_letter Γ₀ δ.left h0
        rw [hy, BILabel.letter.injEq] at hx; exact hx ▸ PathLabel.not_isPrefix_right_of_left hpy
      · exact fun hp ↦ hAnt f hA' x hx (PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) hp)
    have seq₀ : (⟨(btolBunch (.mComb Γ₀ Γ₁) δ).1 + C,
        (btolBunch (.mComb Γ₀ Γ₁) δ).2 + Γ_ant, Δ_suc⟩ : GBISeq P (PathLabel R)) =
        ⟨(btolBunch Γ₀ δ.left).1 + C₀, (btolBunch Γ₀ δ.left).2 + Γ₀a, Δ_suc⟩ :=
      GBISeq.ext (by simp only [btolBunch_mComb, C₀, ← Multiset.singleton_add]; ac_rfl)
        (by simp only [btolBunch_mComb, Γ₀a]; ac_rfl) rfl
    have seq₁ : (⟨(btolBunch (.mComb Γ₀ Γ₁) δ).1 + C,
        (btolBunch (.mComb Γ₀ Γ₁) δ).2 + Γ_ant, Δ_suc⟩ : GBISeq P (PathLabel R)) =
        ⟨(btolBunch Γ₁ δ.right).1 + C₁, (btolBunch Γ₁ δ.right).2 + Γ₁a, Δ_suc⟩ :=
      GBISeq.ext (by simp only [btolBunch_mComb, C₁, ← Multiset.singleton_add]; ac_rfl)
        (by simp only [btolBunch_mComb, Γ₁a]; ac_rfl) rfl
    have only_m : ∀ c ∈ (btolBunch (.mComb Γ₀ Γ₁) δ).1 + C,
        c.2 = .letter δ → c = (.mApp (.letter δ.left) (.letter δ.right), .letter δ) := by
      intro c hc hEq
      rw [btolBunch_mComb, Multiset.cons_add, Multiset.mem_cons] at hc
      rcases hc with rfl | hc'
      · rfl
      · rcases Multiset.mem_add.mp hc' with hc01 | hC'
        · rcases Multiset.mem_add.mp hc01 with h0 | h1
          · obtain ⟨x, hx, hpx⟩ := btolBunch_target_letter Γ₀ δ.left h0
            rw [hEq, BILabel.letter.injEq] at hx
            exact absurd (hx ▸ hpx) (PathLabel.not_isPrefix_left_self δ)
          · obtain ⟨x, hx, hpx⟩ := btolBunch_target_letter Γ₁ δ.right h1
            rw [hEq, BILabel.letter.injEq] at hx
            exact absurd (hx ▸ hpx) (PathLabel.not_isPrefix_right_self δ)
        · exact absurd (PathLabel.isPrefix_refl δ) (hC c hC' δ hEq)
    constructor
    · intro h
      cases h with
      | @mApp _ _ _ Γ₀' Γ₁' hc h₁ h₂ =>
        have hEq := Prod.mk.inj (only_m _ hc rfl)
        obtain ⟨rfl, rfl⟩ := BILabel.mApp.inj hEq.1
        have h0 := (ih₀ δ.left C₀ Γ₀a hC₀ hU₀ hA₀ Γ₀').mp (seq₀ ▸ h₁)
        have h1 := (ih₁ δ.right C₁ Γ₁a hC₁ hU₁ hA₁ Γ₁').mp (seq₁ ▸ h₂)
        rw [h0, h1]
      | aApp hc _ _ => have hEq := only_m _ hc rfl; cases Prod.mk.inj hEq |>.1
      | @jump ℓ' _ _ hc hat _ =>
        have hEq := only_m _ hc rfl; rw [Prod.mk.inj hEq |>.1] at hat
        exact False.elim (by simp [BILabel.isAtomic_iff_isAtomic] at hat)
      | form hno _ _ _ =>
        exact absurd rfl ((GBISeq.noConstraintTo_iff _ _).mp hno _ (Multiset.mem_add.mpr (Or.inl (by
          rw [btolBunch_mComb]; exact Multiset.mem_cons_self _ _))))
    · rintro rfl
      have h0 := (ih₀ δ.left C₀ Γ₀a hC₀ hU₀ hA₀ Γ₀).mpr rfl
      have h1 := (ih₁ δ.right C₁ Γ₁a hC₁ hU₁ hA₁ Γ₁).mpr rfl
      exact LTOBRel.mApp
        (Multiset.mem_add.mpr (Or.inl (by rw [btolBunch_mComb]; exact Multiset.mem_cons_self _ _)))
        (seq₀ ▸ h0) (seq₁ ▸ h1)
  | aComb Γ₀ Γ₁ ih₀ ih₁ =>
    have ⟨_, _⟩ := multiset_ac (α := BILabel (PathLabel R) × BILabel (PathLabel R))
    have ⟨_, _⟩ := multiset_ac (α := BIFormula P × BILabel (PathLabel R))
    let C₀ := (.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
      ((btolBunch Γ₁ δ.right).1 + C)
    let Γ₀a := (btolBunch Γ₁ δ.right).2 + Γ_ant
    let C₁ := (.aApp (.letter δ.left) (.letter δ.right), .letter δ) ::ₘ
      ((btolBunch Γ₀ δ.left).1 + C)
    let Γ₁a := (btolBunch Γ₀ δ.left).2 + Γ_ant
    have hC₀ : ∀ c ∈ C₀, ∀ x, c.2 = .letter x → ¬ δ.left.IsPrefix x := by
      intro c hc x hx
      rcases Multiset.mem_cons.mp hc with rfl | hc'
      · cases hx; exact PathLabel.not_isPrefix_left_self δ
      · rcases Multiset.mem_add.mp hc' with h1 | hC'
        · obtain ⟨y, hy, hpy⟩ := btolBunch_target_letter Γ₁ δ.right h1
          rw [hy, BILabel.letter.injEq] at hx; exact hx ▸ PathLabel.not_isPrefix_left_of_right hpy
        · exact fun hp ↦ hC c hC' x hx (PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) hp)
    have hU₀ : ∀ c ∈ C₀, c.2 ≠ .mUnit ∧ c.2 ≠ .aUnit := by
      intro c hc; rcases Multiset.mem_cons.mp hc with rfl | hc'
      · exact ⟨by simp, by simp⟩
      · rcases Multiset.mem_add.mp hc' with h1 | hC'
        · obtain ⟨y, hy, _⟩ := btolBunch_target_letter Γ₁ δ.right h1
          rw [hy]; exact ⟨by simp, by simp⟩
        · exact hUnit c hC'
    have hA₀ : ∀ f ∈ Γ₀a, ∀ x, f.2 = .letter x → ¬ δ.left.IsPrefix x := by
      intro f hf x hx
      rcases Multiset.mem_add.mp hf with h1 | hA'
      · obtain ⟨y, hy, hpy⟩ := btolBunch_ant_letter Γ₁ δ.right h1
        rw [hy, BILabel.letter.injEq] at hx; exact hx ▸ PathLabel.not_isPrefix_left_of_right hpy
      · exact fun hp ↦ hAnt f hA' x hx (PathLabel.isPrefix_trans (PathLabel.isPrefix_left δ) hp)
    have hC₁ : ∀ c ∈ C₁, ∀ x, c.2 = .letter x → ¬ δ.right.IsPrefix x := by
      intro c hc x hx
      rcases Multiset.mem_cons.mp hc with rfl | hc'
      · cases hx; exact PathLabel.not_isPrefix_right_self δ
      · rcases Multiset.mem_add.mp hc' with h0 | hC'
        · obtain ⟨y, hy, hpy⟩ := btolBunch_target_letter Γ₀ δ.left h0
          rw [hy, BILabel.letter.injEq] at hx; exact hx ▸ PathLabel.not_isPrefix_right_of_left hpy
        · exact fun hp ↦ hC c hC' x hx (PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) hp)
    have hU₁ : ∀ c ∈ C₁, c.2 ≠ .mUnit ∧ c.2 ≠ .aUnit := by
      intro c hc; rcases Multiset.mem_cons.mp hc with rfl | hc'
      · exact ⟨by simp, by simp⟩
      · rcases Multiset.mem_add.mp hc' with h0 | hC'
        · obtain ⟨y, hy, _⟩ := btolBunch_target_letter Γ₀ δ.left h0
          rw [hy]; exact ⟨by simp, by simp⟩
        · exact hUnit c hC'
    have hA₁ : ∀ f ∈ Γ₁a, ∀ x, f.2 = .letter x → ¬ δ.right.IsPrefix x := by
      intro f hf x hx
      rcases Multiset.mem_add.mp hf with h0 | hA'
      · obtain ⟨y, hy, hpy⟩ := btolBunch_ant_letter Γ₀ δ.left h0
        rw [hy, BILabel.letter.injEq] at hx; exact hx ▸ PathLabel.not_isPrefix_right_of_left hpy
      · exact fun hp ↦ hAnt f hA' x hx (PathLabel.isPrefix_trans (PathLabel.isPrefix_right δ) hp)
    have seq₀ : (⟨(btolBunch (.aComb Γ₀ Γ₁) δ).1 + C,
        (btolBunch (.aComb Γ₀ Γ₁) δ).2 + Γ_ant, Δ_suc⟩ : GBISeq P (PathLabel R)) =
        ⟨(btolBunch Γ₀ δ.left).1 + C₀, (btolBunch Γ₀ δ.left).2 + Γ₀a, Δ_suc⟩ :=
      GBISeq.ext (by simp only [btolBunch_aComb, C₀, ← Multiset.singleton_add]; ac_rfl)
        (by simp only [btolBunch_aComb, Γ₀a]; ac_rfl) rfl
    have seq₁ : (⟨(btolBunch (.aComb Γ₀ Γ₁) δ).1 + C,
        (btolBunch (.aComb Γ₀ Γ₁) δ).2 + Γ_ant, Δ_suc⟩ : GBISeq P (PathLabel R)) =
        ⟨(btolBunch Γ₁ δ.right).1 + C₁, (btolBunch Γ₁ δ.right).2 + Γ₁a, Δ_suc⟩ :=
      GBISeq.ext (by simp only [btolBunch_aComb, C₁, ← Multiset.singleton_add]; ac_rfl)
        (by simp only [btolBunch_aComb, Γ₁a]; ac_rfl) rfl
    have only_a : ∀ c ∈ (btolBunch (.aComb Γ₀ Γ₁) δ).1 + C,
        c.2 = .letter δ → c = (.aApp (.letter δ.left) (.letter δ.right), .letter δ) := by
      intro c hc hEq
      rw [btolBunch_aComb, Multiset.cons_add, Multiset.mem_cons] at hc
      rcases hc with rfl | hc'
      · rfl
      · rcases Multiset.mem_add.mp hc' with hc01 | hC'
        · rcases Multiset.mem_add.mp hc01 with h0 | h1
          · obtain ⟨x, hx, hpx⟩ := btolBunch_target_letter Γ₀ δ.left h0
            rw [hEq, BILabel.letter.injEq] at hx
            exact absurd (hx ▸ hpx) (PathLabel.not_isPrefix_left_self δ)
          · obtain ⟨x, hx, hpx⟩ := btolBunch_target_letter Γ₁ δ.right h1
            rw [hEq, BILabel.letter.injEq] at hx
            exact absurd (hx ▸ hpx) (PathLabel.not_isPrefix_right_self δ)
        · exact absurd (PathLabel.isPrefix_refl δ) (hC c hC' δ hEq)
    constructor
    · intro h
      cases h with
      | @aApp _ _ _ Γ₀' Γ₁' hc h₁ h₂ =>
        have hEq := Prod.mk.inj (only_a _ hc rfl)
        obtain ⟨rfl, rfl⟩ := BILabel.aApp.inj hEq.1
        have h0 := (ih₀ δ.left C₀ Γ₀a hC₀ hU₀ hA₀ Γ₀').mp (seq₀ ▸ h₁)
        have h1 := (ih₁ δ.right C₁ Γ₁a hC₁ hU₁ hA₁ Γ₁').mp (seq₁ ▸ h₂)
        rw [h0, h1]
      | mApp hc _ _ => have hEq := only_a _ hc rfl; cases Prod.mk.inj hEq |>.1
      | @jump ℓ' _ _ hc hat _ =>
        have hEq := only_a _ hc rfl; rw [Prod.mk.inj hEq |>.1] at hat
        exact False.elim (by simp [BILabel.isAtomic_iff_isAtomic] at hat)
      | form hno _ _ _ =>
        exact absurd rfl ((GBISeq.noConstraintTo_iff _ _).mp hno _ (Multiset.mem_add.mpr (Or.inl (by
          rw [btolBunch_aComb]; exact Multiset.mem_cons_self _ _))))
    · rintro rfl
      have h0 := (ih₀ δ.left C₀ Γ₀a hC₀ hU₀ hA₀ Γ₀).mpr rfl
      have h1 := (ih₁ δ.right C₁ Γ₁a hC₁ hU₁ hA₁ Γ₁).mpr rfl
      exact LTOBRel.aApp
        (Multiset.mem_add.mpr (Or.inl (by rw [btolBunch_aComb]; exact Multiset.mem_cons_self _ _)))
        (seq₀ ▸ h0) (seq₁ ▸ h1)

/-- Round-trip exactness of `LTOBRel` on `BTOL`-translated sequents:
`LTOBRel (btolSeq Γ A δ) (.letter δ) Γ'` holds iff `Γ' = Γ`. -/
theorem ltobRel_btolSeq_iff (Γ : Bunch P) (A : BIFormula P) (δ : PathLabel R) (Γ' : Bunch P) :
    LTOBRel (btolSeq Γ A δ) (.letter δ) Γ' ↔ Γ' = Γ := by
  have h := ltobRel_btolBunch_iff Γ δ 0 0 {(A, .letter δ)}
    (fun _ hc ↦ absurd hc (Multiset.notMem_zero _))
    (fun _ hc ↦ absurd hc (Multiset.notMem_zero _))
    (fun _ hf ↦ absurd hf (Multiset.notMem_zero _)) Γ'
  simpa [btolSeq_eq, Multiset.add_zero] using h

/-- Sequent-level round-trip exactness: `LTOBSeqRel (btolSeq Γ A δ) Γ' B` holds iff
`Γ' = Γ ∧ B = A`. -/
theorem ltobSeqRel_btolSeq_iff (Γ : Bunch P) (A B : BIFormula P) (δ : PathLabel R)
    (Γ' : Bunch P) :
    LTOBSeqRel (btolSeq Γ A δ) Γ' B ↔ Γ' = Γ ∧ B = A := by
  have hiff := ltobRel_btolSeq_iff Γ A δ Γ'
  rw [btolSeq_eq] at hiff
  simp only [ltobSeqRel_iff, btolSeq_eq, Multiset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨ℓ, ⟨hB, rfl⟩, hrel⟩
    exact ⟨hiff.mp hrel, hB⟩
  · rintro ⟨hΓ, hB⟩
    exact ⟨.letter δ, ⟨hB, rfl⟩, hiff.mpr hΓ⟩

end LTOBRoundTrip

end Papers.arxiv_2312_03426
