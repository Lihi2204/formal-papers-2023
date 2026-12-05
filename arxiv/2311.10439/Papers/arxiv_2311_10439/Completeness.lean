module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Schwartzentruber, Brigitte Pientka,
   "Semi-Automation of Meta-Theoretic Proofs in Beluga", arXiv:2311.10439,
   https://arxiv.org/abs/2311.10439, DOI: https://doi.org/10.4204/EPTCS.396.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10439.CompletenessLF
public import Papers.arxiv_2311_10439.MetaSubstCanon

/-!
# Completeness of the Computation-Level Focusing Calculus (Theorem 2d–f)

This module completes the proof of **Theorem 2** (`main.tex:826-833`) by establishing completeness
of the computation-level focusing calculus (Figure 4) with respect to the computation-level sequent
calculus (Figure 2):

- **Theorem 2(d)** (`completeness_comp_unifR`): `Δ; Γ ⟹ τ → Δ⁺; Γ⁻ ⟹_R τ`
- **Theorem 2(e)** (`completeness_comp_unifL`): `Δ; Γ ⟹ [Ψ ⊢ P] → Δ⁺; Γ⁻ ≫ · ⟹_L [Ψ ⊢ P]`
- **Theorem 2(f)** (`completeness_comp_focus`):
  `Δ; Γ ⟹ [Ψ ⊢ P] → (Δ⁺; Ψ ⟹ᵤ P) ∨ (∃ τ ∈ Γ⁻, Δ⁺; Γ⁻ > τ ⟹ [Ψ ⊢ P])`
- **Bundled Theorem 2** (`theorem_completeness`): combines parts (a)–(f).

It also proves a public counterexample (`counterexample_literal_completeness_comp`) showing that
omitting global signature constants from Figure 3 (`LFUnifLit`) breaks Theorem 2(d)–(f) as well.
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Computation-Type Size and Context Canonicality -/

/-- Structural size of a computation type (invariant under meta-renaming). -/
@[expose] def CompType.size : CompType → Nat
  | .box _ _ => 1
  | .arr τ₁ τ₂ => τ₁.size + τ₂.size + 1
  | .piBox _ τ => τ.size + 1

/-- Meta-renaming preserves `CompType.size`. -/
@[simp] theorem CompType.size_renMeta (μ : Nat → Nat) :
    ∀ τ : CompType, (renMetaCompType μ τ).size = τ.size
  | .box _ _ => rfl
  | .arr τ₁ τ₂ => by simp [renMetaCompType, CompType.size, CompType.size_renMeta]
  | .piBox _ τ => by simp [renMetaCompType, CompType.size, CompType.size_renMeta]

/-- Unboxing a canonical computation context into `Δ` preserves meta-context canonicality. -/
theorem CanonMetaCtx.of_negD {sig : Signature} :
    ∀ {Δ : MetaCtx} {Γ : CompCtx},
      CanonMetaCtx sig Δ → CanonCompCtx sig Δ Γ → CanonMetaCtx sig (negD Δ Γ)
  | _, [], hΔ, _ => by simpa [negD] using hΔ
  | Δ, .box Φ Q :: rest, hΔ, hΓ => by
      have hbox : CanonMetaType sig Δ (.ctxObj Φ Q) := hΓ (.box Φ Q) (by simp)
      have hrest : CanonCompCtx sig (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ rest) := by
        intro σ hσ
        simp only [mem_renMetaCompCtx] at hσ
        rcases hσ with ⟨σ₀, hσ₀, rfl⟩
        exact (hΓ σ₀ (by simp [hσ₀])).renMeta (MetaRen.weaken (.ctxObj Φ Q) Δ)
      rw [negD_cons_box]
      exact CanonMetaCtx.of_negD (Δ := .ctxObj Φ Q :: Δ) ⟨hΔ, hbox⟩ hrest
  | Δ, .arr _ _ :: rest, hΔ, hΓ => by
      rw [negD_cons_arr]
      exact CanonMetaCtx.of_negD (Δ := Δ) hΔ (fun σ hσ ↦ hΓ σ (by simp [hσ]))
  | Δ, .piBox _ _ :: rest, hΔ, hΓ => by
      rw [negD_cons_piBox]
      exact CanonMetaCtx.of_negD (Δ := Δ) hΔ (fun σ hσ ↦ hΓ σ (by simp [hσ]))
termination_by _ Γ => Γ.length
decreasing_by all_goals simp

/-- Every assumption remaining in `posG Γ` is canonical in `negD Δ Γ`. -/
theorem CanonCompCtx.posG {sig : Signature} {Δ : MetaCtx} {Γ : CompCtx}
    (hΓ : CanonCompCtx sig Δ Γ) : CanonCompCtx sig (negD Δ Γ) (posG Γ) := by
  intro σ hσ
  rcases (mem_posG_iff (Γ := Γ)).mp hσ with ⟨σ₀, hσ₀, _, rfl⟩
  exact (hΓ σ₀ hσ₀).renMeta (negD_embed Δ Γ)

/-! ## Unified Focus-Elimination Admissibility -/

/-- Embedding from a (possibly boxed) computation state `(Δ₁, Γ₁)` into an unboxed target state
`(Δ₂, Γ₂)` via meta-renaming `ν`. -/
private structure CompCtxEmbed (ν : Nat → Nat) (Δ₁ : MetaCtx) (Γ₁ : CompCtx)
    (Δ₂ : MetaCtx) (Γ₂ : CompCtx) : Prop where
  metaRen : MetaRen ν Δ₁ Δ₂
  nonbox : ∀ σ ∈ Γ₁, σ.isBox = false → renMetaCompType ν σ ∈ Γ₂
  box : ∀ Φ Q, .box Φ Q ∈ Γ₁ →
    ∃ k, MetaCtx.lookup Δ₂ k = some (.ctxObj (renMetaLFCtx ν Φ) (renMetaAtom ν Q))

private theorem CompCtxEmbed.id {Δ : MetaCtx} {Γ : CompCtx}
    (hnb : ∀ σ ∈ Γ, σ.isBox = false) : CompCtxEmbed _root_.id Δ Γ Δ Γ where
  metaRen := MetaRen.id Δ
  nonbox σ hσ _ := by simpa [renMetaCompType_id] using hσ
  box Φ Q hbox := by
    have h := hnb (.box Φ Q) hbox
    simp at h

private theorem CompCtxEmbed.comp {ν₁ ν₂ : Nat → Nat} {Δ₁ Δ₂ Δ₃ : MetaCtx}
    {Γ₁ Γ₂ Γ₃ : CompCtx}
    (e₂ : CompCtxEmbed ν₂ Δ₂ Γ₂ Δ₃ Γ₃) (e₁ : CompCtxEmbed ν₁ Δ₁ Γ₁ Δ₂ Γ₂) :
    CompCtxEmbed (ν₂ ∘ ν₁) Δ₁ Γ₁ Δ₃ Γ₃ where
  metaRen := e₂.metaRen.comp e₁.metaRen
  nonbox σ hσ hnb := by
    have h1 := e₁.nonbox σ hσ hnb
    have h2 := e₂.nonbox (renMetaCompType ν₁ σ) h1 (by simpa using hnb)
    simpa [renMetaCompType_comp] using h2
  box Φ Q hbox := by
    rcases e₁.box Φ Q hbox with ⟨k, hk⟩
    refine ⟨ν₂ k, ?_⟩
    simpa [renMetaLFCtx_comp, renMetaAtom_comp] using e₂.metaRen.map_lookup k _ hk

private theorem CompCtxEmbed.unbox (Δ : MetaCtx) (Γ : CompCtx) :
    CompCtxEmbed (· + boxCount Γ) Δ Γ (negD Δ Γ) (posG Γ) where
  metaRen := negD_embed Δ Γ
  nonbox σ hσ hnb := (mem_posG_iff (Γ := Γ)).mpr ⟨σ, hσ, hnb, rfl⟩
  box _ _ hbox := negD_lookup_of_box_mem hbox

private theorem CompCtxEmbed.tail {ν : Nat → Nat} {Δ₁ Δ₂ : MetaCtx} {Γ₁ Γ₂ : CompCtx}
    {τ₁ : CompType} (e : CompCtxEmbed ν Δ₁ (τ₁ :: Γ₁) Δ₂ Γ₂) :
    CompCtxEmbed ν Δ₁ Γ₁ Δ₂ Γ₂ where
  metaRen := e.metaRen
  nonbox σ hσ hnb := e.nonbox σ (by simp [hσ]) hnb
  box Φ Q hbox := e.box Φ Q (by simp [hbox])

private theorem CompCtxEmbed.weaken {ν : Nat → Nat} {Δ₁ Δ₂ : MetaCtx} {Γ₁ Γ₂ : CompCtx}
    (U : MetaType) (e : CompCtxEmbed ν (U :: Δ₁) (renMetaCompCtx Nat.succ Γ₁) Δ₂ Γ₂) :
    CompCtxEmbed (ν ∘ Nat.succ) Δ₁ Γ₁ Δ₂ Γ₂ where
  metaRen := e.metaRen.comp (MetaRen.weaken U Δ₁)
  nonbox σ hσ hnb := by
    have hmem : renMetaCompType Nat.succ σ ∈ renMetaCompCtx Nat.succ Γ₁ := by
      rw [mem_renMetaCompCtx]
      exact ⟨σ, hσ, rfl⟩
    simpa [renMetaCompType_comp] using e.nonbox _ hmem (by simpa using hnb)
  box Φ Q hbox := by
    have hmem : .box (renMetaLFCtx Nat.succ Φ) (renMetaAtom Nat.succ Q) ∈
        renMetaCompCtx Nat.succ Γ₁ := by
      rw [mem_renMetaCompCtx]
      exact ⟨.box Φ Q, hbox, rfl⟩
    rcases e.box _ _ hmem with ⟨k, hk⟩
    exact ⟨k, by simpa [renMetaLFCtx_comp, renMetaAtom_comp] using hk⟩

/-- Shift a box-free right zone `Γ'` into the left zone of `CompUnifL`. -/
private theorem compUnifL_of_no_box_right {sig : Signature} (hSig : ClosedSig sig) {Δ : MetaCtx} :
    ∀ {Γ' Γ : CompCtx} {Ψ : LFCtx} {P : Atom},
      (∀ σ ∈ Γ', σ.isBox = false) →
      CompUnifL sig Δ (Γ' ++ Γ) [] Ψ P →
      CompUnifL sig Δ Γ Γ' Ψ P
  | [], _, _, _, _, h => h
  | τ :: rest, Γ, Ψ, P, hnb, h => by
      apply CompUnifL.shift (hnb τ (by simp))
      apply compUnifL_of_no_box_right hSig (fun σ hσ ↦ hnb σ (by simp [hσ]))
      exact h.monoEmpty hSig (fun σ hσ ↦ by
        simp only [List.mem_append, List.mem_cons] at hσ ⊢
        rcases hσ with (rfl | hrest) | hΓ
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hrest
        · exact Or.inr (Or.inr hΓ))

/-- Polymorphic admissibility of focusing on assumption `τ` under `(Δ, Γ)`. -/
private structure FocusElim (sig : Signature) (Δ : MetaCtx) (Γ : CompCtx)
    (τ : CompType) : Prop where
  run : ∀ {Δ' : MetaCtx} {ν : Nat → Nat} {Γ' : CompCtx} {Ψ : LFCtx} {P : Atom},
    CompCtxEmbed ν Δ Γ Δ' Γ' →
    (∀ σ ∈ Γ', σ.isBox = false) →
    CompFocus sig Δ' Γ' (renMetaCompType ν τ) Ψ P →
    CompUnifL sig Δ' Γ' [] Ψ P

private theorem FocusElim.of_box_lookup {sig : Signature} (hSig : ClosedSig sig)
    {Δ' : MetaCtx} {Γ' : CompCtx} {Φ Ψ : LFCtx} {Q P : Atom} {k : Nat}
    (hk : MetaCtx.lookup Δ' k = some (.ctxObj Φ Q))
    (hnb' : ∀ σ ∈ Γ', σ.isBox = false)
    (hf : CompFocus sig Δ' Γ' (.box Φ Q) Ψ P) :
    CompUnifL sig Δ' Γ' [] Ψ P := by
  cases hf with
  | blur hL =>
    have hres := hL.renToEmpty hSig (MetaRen.id Δ') (fun _ h ↦ (List.not_mem_nil h).elim)
      (fun σ hσ hnb ↦ by
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · simp at hnb
        · simpa [renMetaCompType_id] using hσ')
      (fun Φ' Q' hbox ↦ by
        rcases List.mem_cons.mp hbox with hEq | hbox'
        · injection hEq with h1 h2; subst h1; subst h2
          exact ⟨k, by simpa [renMetaLFCtx_id, renMetaAtom_id] using hk⟩
        · have h := hnb' (.box Φ' Q') hbox'
          simp at h)
    simpa [renMetaLFCtx_id, renMetaAtom_id] using hres

private theorem FocusElim.of_mem {sig : Signature} (hSig : ClosedSig sig)
    {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType} (hmem : τ ∈ Γ) :
    FocusElim sig Δ Γ τ := ⟨by
  intro Δ' ν Γ' Ψ P e hnb' hf
  cases hτ : τ with
  | box Φ Q =>
    subst hτ
    rcases e.box Φ Q hmem with ⟨k, hk⟩
    exact FocusElim.of_box_lookup hSig hk hnb' hf
  | arr _ _ =>
    subst hτ
    exact .focusToUniform (e.nonbox _ hmem rfl) hf
  | piBox _ _ =>
    subst hτ
    exact .focusToUniform (e.nonbox _ hmem rfl) hf⟩

private theorem FocusElim.of_box_delta {sig : Signature} (hSig : ClosedSig sig)
    {Δ : MetaCtx} {Γ : CompCtx} {k : Nat} {Φ : LFCtx} {Q : Atom}
    (hk : MetaCtx.lookup Δ k = some (.ctxObj Φ Q)) :
    FocusElim sig Δ Γ (.box Φ Q) := ⟨by
  intro Δ' ν Γ' Ψ P e hnb' hf
  have hk' : MetaCtx.lookup Δ' (ν k) =
      some (.ctxObj (renMetaLFCtx ν Φ) (renMetaAtom ν Q)) := by
    simpa using e.metaRen.map_lookup k _ hk
  exact FocusElim.of_box_lookup hSig hk' hnb' hf⟩

private theorem FocusElim.of_embed {sig : Signature} (hSig : ClosedSig sig)
    {ν : Nat → Nat} {Δ₁ Δ₂ : MetaCtx} {Γ₁ Γ₂ : CompCtx}
    (e : CompCtxEmbed ν Δ₁ Γ₁ Δ₂ Γ₂) {σ : CompType} (hσ : σ ∈ Γ₁) :
    FocusElim sig Δ₂ Γ₂ (renMetaCompType ν σ) := ⟨by
  intro Δ' ν' Γ' Ψ P e' hnb' hf
  have he := e'.comp e
  rw [renMetaCompType_comp] at hf
  exact (FocusElim.of_mem hSig hσ).run he hnb' hf⟩

private theorem FocusElim.cons {sig : Signature} {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType}
    (τ₁ : CompType) (h : FocusElim sig Δ Γ τ) : FocusElim sig Δ (τ₁ :: Γ) τ :=
  ⟨fun e hnb' hf ↦ h.run e.tail hnb' hf⟩

private theorem FocusElim.weaken {sig : Signature} {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType}
    (U : MetaType) (h : FocusElim sig Δ Γ τ) :
    FocusElim sig (U :: Δ) (renMetaCompCtx Nat.succ Γ) (shiftMetaCompType 1 τ) := ⟨by
  intro Δ' ν Γ' Ψ P e hnb' hf
  rw [shiftMetaCompType_eq, renMetaCompType_comp] at hf
  exact h.run (e.weaken U) hnb' hf⟩

private theorem FocusElim.unbox {sig : Signature} {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType}
    (h : FocusElim sig Δ Γ τ) :
    FocusElim sig (negD Δ Γ) (posG Γ) (shiftMetaCompType (boxCount Γ) τ) := ⟨by
  intro Δ' ν Γ' Ψ P e hnb' hf
  rw [shiftMetaCompType_eq, renMetaCompType_comp] at hf
  exact h.run (e.comp (CompCtxEmbed.unbox Δ Γ)) hnb' hf⟩

mutual
  /-- Unified computation-level cut/elimination for `CompUnifR`: every assumption in `Γ₁` whose
  focusing derivations are admissible under `(Δ₂, Γ₂)` can be eliminated. -/
  private theorem CompUnifR.elim {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ₁ : MetaCtx} {Γ₁ : CompCtx} {τ : CompType},
        CompUnifR sig Δ₁ Γ₁ τ →
        ∀ {Δ₂ : MetaCtx} {μ : Nat → Nat} {Γ₂ : CompCtx},
          MetaRen μ Δ₁ Δ₂ →
          (∀ σ ∈ Γ₁, FocusElim sig Δ₂ Γ₂ (renMetaCompType μ σ)) →
          CompUnifR sig Δ₂ Γ₂ (renMetaCompType μ τ)
    | _, _, _, .impR (τ₁ := τ₁) h, _, μ, _, hμ, hΓ => by
        apply CompUnifR.impR
        refine h.elim hSig hμ ?_
        intro σ hσ
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · exact FocusElim.of_mem hSig (by simp)
        · exact FocusElim.cons (renMetaCompType μ τ₁) (hΓ σ hσ')
    | _, _, _, .piBoxR (U := U) h, _, μ, _, hμ, hΓ => by
        apply CompUnifR.piBoxR
        refine h.elim hSig (hμ.lift U) ?_
        intro σ hσ
        simp only [renMetaCompCtx, List.mem_map] at hσ
        rcases hσ with ⟨σ₀, hσ₀, rfl⟩
        have hcomp : renMetaCompType (liftRen μ) (renMetaCompType Nat.succ σ₀) =
            shiftMetaCompType 1 (renMetaCompType μ σ₀) := by
          simp only [shiftMetaCompType, renMetaCompType_comp]
          rfl
        rw [hcomp]
        exact FocusElim.weaken (renMetaType μ U) (hΓ σ₀ hσ₀)
    | _, _, _, .leftToRight h, Δ₂, μ, Γ₂, hμ, hΓ => by
        apply CompUnifR.leftToRight
        apply compUnifL_iff_unboxed.mpr
        have hres := h.elimToEmpty hSig ((negD_embed Δ₂ Γ₂).comp hμ)
          (posG_no_box (Γ := Γ₂))
          (fun _ h ↦ (List.not_mem_nil h).elim)
          (fun σ hσ ↦ by
            have hcomp : renMetaCompType ((· + boxCount Γ₂) ∘ μ) σ =
                shiftMetaCompType (boxCount Γ₂) (renMetaCompType μ σ) := by
              simp [shiftMetaCompType, renMetaCompType_comp]
            rw [hcomp]
            exact FocusElim.unbox (hΓ σ hσ))
        simpa [posG, shiftMetaLFCtx, shiftMetaAtom, renMetaLFCtx_comp, renMetaAtom_comp] using hres

  private theorem CompUnifL.elimToEmpty {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ₁ : MetaCtx} {Γ₁ Γ₁' : CompCtx} {Ψ : LFCtx} {P : Atom},
        CompUnifL sig Δ₁ Γ₁ Γ₁' Ψ P →
        ∀ {Δ₂ : MetaCtx} {μ : Nat → Nat} {Γ₂ : CompCtx},
          MetaRen μ Δ₁ Δ₂ →
          (∀ σ ∈ Γ₂, σ.isBox = false) →
          (∀ σ ∈ Γ₁, FocusElim sig Δ₂ Γ₂ (renMetaCompType μ σ)) →
          (∀ σ ∈ Γ₁', FocusElim sig Δ₂ Γ₂ (renMetaCompType μ σ)) →
          CompUnifL sig Δ₂ Γ₂ [] (renMetaLFCtx μ Ψ) (renMetaAtom μ P)
    | _, _, _, Ψ, P, .boxL (Φ := Φ) (Q := Q) h, Δ₂, μ, Γ₂, hμ, hnb₂, hL, hR => by
        have hnb₂' : ∀ σ ∈ renMetaCompCtx Nat.succ Γ₂, σ.isBox = false := by
          intro σ hσ
          simp only [renMetaCompCtx, List.mem_map] at hσ
          rcases hσ with ⟨σ₀, hσ₀, rfl⟩
          simpa using hnb₂ σ₀ hσ₀
        have hrec := h.elimToEmpty hSig (hμ.lift (.ctxObj Φ Q)) hnb₂'
          (fun σ hσ ↦ by
            simp only [renMetaCompCtx, List.mem_map] at hσ
            rcases hσ with ⟨σ₀, hσ₀, rfl⟩
            have hcomp : renMetaCompType (liftRen μ) (renMetaCompType Nat.succ σ₀) =
                shiftMetaCompType 1 (renMetaCompType μ σ₀) := by
              simp only [shiftMetaCompType, renMetaCompType_comp]; rfl
            rw [hcomp]
            exact FocusElim.weaken (.ctxObj (renMetaLFCtx μ Φ) (renMetaAtom μ Q)) (hL σ₀ hσ₀))
          (fun σ hσ ↦ by
            simp only [renMetaCompCtx, List.mem_map] at hσ
            rcases hσ with ⟨σ₀, hσ₀, rfl⟩
            have hcomp : renMetaCompType (liftRen μ) (renMetaCompType Nat.succ σ₀) =
                shiftMetaCompType 1 (renMetaCompType μ σ₀) := by
              simp only [shiftMetaCompType, renMetaCompType_comp]; rfl
            rw [hcomp]
            exact FocusElim.weaken (.ctxObj (renMetaLFCtx μ Φ) (renMetaAtom μ Q))
              (hR σ₀ (by simp [hσ₀])))
        have hΨ' : renMetaLFCtx (liftRen μ) (shiftMetaLFCtx 1 Ψ) =
            shiftMetaLFCtx 1 (renMetaLFCtx μ Ψ) := by
          simp only [shiftMetaLFCtx, renMetaLFCtx_comp]; rfl
        have hP' : renMetaAtom (liftRen μ) (shiftMetaAtom 1 P) =
            shiftMetaAtom 1 (renMetaAtom μ P) := by
          simp only [shiftMetaAtom, renMetaAtom_comp]; rfl
        rw [hΨ', hP'] at hrec
        have hright : CompUnifL sig (.ctxObj (renMetaLFCtx μ Φ) (renMetaAtom μ Q) :: Δ₂)
            [] (renMetaCompCtx Nat.succ Γ₂)
            (shiftMetaLFCtx 1 (renMetaLFCtx μ Ψ)) (shiftMetaAtom 1 (renMetaAtom μ P)) :=
          compUnifL_of_no_box_right hSig hnb₂' (by simpa [renMetaType] using hrec)
        have hfoc : CompFocus sig Δ₂ Γ₂
            (.box (renMetaLFCtx μ Φ) (renMetaAtom μ Q)) (renMetaLFCtx μ Ψ) (renMetaAtom μ P) :=
          .blur (.boxL hright)
        exact (hR (.box Φ Q) (by simp)).run (CompCtxEmbed.id hnb₂) hnb₂
          (by simpa [renMetaCompType, renMetaCompType_id] using hfoc)
    | _, _, _, _, _, .shift _ h, _, _, _, hμ, hnb₂, hL, hR =>
        h.elimToEmpty hSig hμ hnb₂
          (fun σ hσ ↦ by
            rcases List.mem_cons.mp hσ with rfl | hσ'
            · exact hR σ (by simp)
            · exact hL σ hσ')
          (fun σ hσ ↦ hR σ (by simp [hσ]))
    | _, _, _, _, _, .level hlf, _, _, _, hμ, _, _, _ => .level (hlf.renMeta hSig hμ)
    | _, _, _, _, _, .focusToUniform hmem hf, _, _, _, hμ, hnb₂, hL, _ => by
        have hf' := hf.elim hSig hμ hnb₂ hL
        exact (hL _ hmem).run (CompCtxEmbed.id hnb₂) hnb₂ (by simpa [renMetaCompType_id] using hf')

  private theorem CompFocus.elim {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ₁ : MetaCtx} {Γ₁ : CompCtx} {τ : CompType} {Ψ : LFCtx} {P : Atom},
        CompFocus sig Δ₁ Γ₁ τ Ψ P →
        ∀ {Δ₂ : MetaCtx} {μ : Nat → Nat} {Γ₂ : CompCtx},
          MetaRen μ Δ₁ Δ₂ →
          (∀ σ ∈ Γ₂, σ.isBox = false) →
          (∀ σ ∈ Γ₁, FocusElim sig Δ₂ Γ₂ (renMetaCompType μ σ)) →
          CompFocus sig Δ₂ Γ₂ (renMetaCompType μ τ) (renMetaLFCtx μ Ψ) (renMetaAtom μ P)
    | _, _, _, _, _, .piBoxL (U := U) (τ := τ) (C := C) hC hf, _, μ, _, hμ, hnb₂, hΓ => by
        refine .piBoxL (hC.renMeta hSig hμ) ?_
        rw [← renMetaCompType_applyMetaSubst μ C U τ]
        exact hf.elim hSig hμ hnb₂ hΓ
    | _, _, _, _, _, .impL hR hf, _, _, _, hμ, hnb₂, hΓ =>
        .impL (hR.elim hSig hμ hΓ) (hf.elim hSig hμ hnb₂ hΓ)
    | _, _, _, Ψ, P, .blur (Φ := Φ) (Q := Q) h, Δ₂, μ, Γ₂, hμ, hnb₂, hΓ => by
        apply CompFocus.blur
        apply CompUnifL.boxL
        have hnb₂' : ∀ σ ∈ renMetaCompCtx Nat.succ Γ₂, σ.isBox = false := by
          intro σ hσ
          simp only [renMetaCompCtx, List.mem_map] at hσ
          rcases hσ with ⟨σ₀, hσ₀, rfl⟩
          simpa using hnb₂ σ₀ hσ₀
        apply compUnifL_of_no_box_right hSig hnb₂'
        let U₀ : MetaType := .ctxObj (renMetaLFCtx μ Φ) (renMetaAtom μ Q)
        have hμ' : MetaRen (Nat.succ ∘ μ) _ (U₀ :: Δ₂) := (MetaRen.weaken U₀ Δ₂).comp hμ
        have hres := h.elimToEmpty hSig hμ' hnb₂' (fun _ h ↦ (List.not_mem_nil h).elim)
          (fun σ hσ ↦ by
            rcases List.mem_cons.mp hσ with rfl | hσ'
            · have hk0 : MetaCtx.lookup (U₀ :: Δ₂) 0 =
                  some (.ctxObj (renMetaLFCtx (Nat.succ ∘ μ) Φ)
                    (renMetaAtom (Nat.succ ∘ μ) Q)) := by
                simp only [MetaCtx.lookup_cons_zero, U₀, shiftMetaType, renMetaType,
                  renMetaLFCtx_comp, renMetaAtom_comp]
              exact FocusElim.of_box_delta hSig hk0
            · have hcomp : renMetaCompType (Nat.succ ∘ μ) σ =
                  shiftMetaCompType 1 (renMetaCompType μ σ) := by
                simp [shiftMetaCompType, renMetaCompType_comp]
              rw [hcomp]
              exact FocusElim.weaken U₀ (hΓ σ hσ'))
        have hnil : renMetaCompCtx Nat.succ ([] : CompCtx) = [] := rfl
        have hΨ' : shiftMetaLFCtx 1 (renMetaLFCtx μ Ψ) = renMetaLFCtx (Nat.succ ∘ μ) Ψ := by
          simp only [shiftMetaLFCtx, renMetaLFCtx_comp]
        have hP' : shiftMetaAtom 1 (renMetaAtom μ P) = renMetaAtom (Nat.succ ∘ μ) P := by
          simp only [shiftMetaAtom, renMetaAtom_comp]
        rw [hnil, List.append_nil, hΨ', hP']
        exact hres
end

/-! ## Computation Identity Admissibility and Head-Box Unboxing -/

/-- Generalized identity admissibility for `CompUnifR`: any canonical type `τ` whose focusing
derivations are admissible under `(Δ, Γ)` is uniformly provable. -/
private theorem compUnifR_of_focus {sig : Signature} (hSig : CanonSig sig) :
    ∀ {τ : CompType} {Δ : MetaCtx} {Γ : CompCtx},
      CanonCompType sig Δ τ →
      FocusElim sig Δ Γ τ →
      CompUnifR sig Δ Γ τ
  | .box Ψ P, Δ, Γ, ⟨hΨ, hP⟩, hElim => by
      apply CompUnifR.leftToRight
      apply compUnifL_iff_unboxed.mpr
      let Δ' := negD Δ Γ
      let Γ' := posG Γ
      let Ψ' := shiftMetaLFCtx (boxCount Γ) Ψ
      let P' := shiftMetaAtom (boxCount Γ) P
      have hΨ' : CanonLFCtx sig Δ' Ψ' := hΨ.renMeta (negD_embed Δ Γ)
      have hP' : CanonAtom sig Δ' Ψ'.base Ψ'.skels P' := by
        dsimp only [Ψ']
        rw [shiftMetaLFCtx_eq, renMetaLFCtx_skels]
        exact hP.renMeta (negD_embed Δ Γ)
      let U₀ : MetaType := .ctxObj Ψ' P'
      have hΨ'' : CanonLFCtx sig (U₀ :: Δ') (shiftMetaLFCtx 1 Ψ') :=
        hΨ'.renMeta (MetaRen.weaken U₀ Δ')
      have hP'' : CanonAtom sig (U₀ :: Δ') (shiftMetaLFCtx 1 Ψ').base
          (shiftMetaLFCtx 1 Ψ').skels (shiftMetaAtom 1 P') := by
        rw [shiftMetaLFCtx_eq, renMetaLFCtx_skels]
        exact hP'.renMeta (MetaRen.weaken U₀ Δ')
      have hlf : LFUnif sig (U₀ :: Δ') (shiftMetaLFCtx 1 Ψ')
          (.neut (.mvar 0 (idSubst (shiftMetaLFCtx 1 Ψ')))) (.atom (shiftMetaAtom 1 P')) :=
        .transitionDelta (u := 0) rfl
          (.ctxObj (lfUnifSub_of_idSubst hSig.toClosedSig hΨ'') (applySubstAtom_idSubst hP''))
      have hnb' : ∀ σ ∈ renMetaCompCtx Nat.succ Γ', σ.isBox = false := by
        intro σ hσ
        simp only [mem_renMetaCompCtx] at hσ
        rcases hσ with ⟨σ₀, hσ₀, rfl⟩
        simpa using posG_no_box (Γ := Γ) σ₀ hσ₀
      have hright : CompUnifL sig (U₀ :: Δ') [] (renMetaCompCtx Nat.succ Γ')
          (shiftMetaLFCtx 1 Ψ') (shiftMetaAtom 1 P') :=
        compUnifL_of_no_box_right hSig.toClosedSig hnb' (by simpa using CompUnifL.level hlf)
      exact hElim.run (CompCtxEmbed.unbox Δ Γ) (posG_no_box (Γ := Γ)) (.blur (.boxL hright))
  | .arr τ₁ τ₂, Δ, Γ, ⟨hτ₁, hτ₂⟩, hElim => by
      apply CompUnifR.impR
      apply compUnifR_of_focus hSig hτ₂
      refine ⟨fun e hnb' hf ↦ ?_⟩
      have hR₁ : CompUnifR sig _ _ (renMetaCompType _ τ₁) :=
        compUnifR_of_focus hSig (hτ₁.renMeta e.metaRen)
          (FocusElim.of_embed hSig.toClosedSig e (by simp))
      exact hElim.run e.tail hnb' (.impL hR₁ hf)
  | .piBox U τ', Δ, Γ, ⟨hU, hτ'⟩, hElim => by
      apply CompUnifR.piBoxR
      apply compUnifR_of_focus hSig hτ'
      refine ⟨fun {Δ'} {ν} {Γ'} {Ψ} {P} e hnb' hf ↦ ?_⟩
      have e0 := e.weaken U
      have hk0 : MetaCtx.lookup Δ' (ν 0) = some (renMetaType (ν ∘ Nat.succ) U) := by
        simpa [shiftMetaType_eq, renMetaType_comp] using
          e.metaRen.map_lookup 0 (shiftMetaType 1 U) rfl
      have hC : MetaCheck sig Δ' (idMetaTerm (ν 0) (renMetaType (ν ∘ Nat.succ) U))
          (renMetaType (ν ∘ Nat.succ) U) :=
        MetaCheck.of_idMetaTerm hSig.toClosedSig hk0 (hU.renMeta e0.metaRen)
      have hid := applyMetaSubst_idMetaTerm_zero hτ'
      have hEq : applyMetaSubst (idMetaTerm (ν 0) (renMetaType (ν ∘ Nat.succ) U))
          (renMetaType (ν ∘ Nat.succ) U) (renMetaCompType (liftRen (ν ∘ Nat.succ)) τ') =
          renMetaCompType ν τ' := by
        have hstep := congrArg (renMetaCompType ν) hid
        rw [renMetaCompType_applyMetaSubst] at hstep
        have hUeq : renMetaType ν (shiftMetaType 1 U) = renMetaType (ν ∘ Nat.succ) U :=
          renMetaType_comp ν Nat.succ U
        have hCeq : renMetaTerm ν (idMetaTerm 0 (shiftMetaType 1 U)) =
            idMetaTerm (ν 0) (renMetaType (ν ∘ Nat.succ) U) := by
          rw [renMetaTerm_idMetaTerm, hUeq]
        have hτeq : renMetaCompType (liftRen ν) (renMetaCompType (liftRen Nat.succ) τ') =
            renMetaCompType (liftRen (ν ∘ Nat.succ)) τ' := by
          rw [renMetaCompType_comp]
          congr 1; funext i; cases i <;> rfl
        simpa [hUeq, hCeq, hτeq] using hstep
      exact hElim.run e0 hnb' (.piBoxL hC (hEq.symm ▸ hf))
termination_by τ => τ.size
decreasing_by all_goals simp [CompType.size]; try omega

/-- Move a top meta-context box assumption `X : (Φ ⊢ Q) ∈ Δ` back into the computation context `Γ`
as `⌈Φ ⊢ Q⌉`. -/
private theorem compUnifR_unbox_head {sig : Signature} (hSig : ClosedSig sig) :
    ∀ {τ : CompType} {Δ : MetaCtx} {Γ : CompCtx} {Φ : LFCtx} {Q : Atom},
      CompUnifR sig (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ Γ) (shiftMetaCompType 1 τ) →
      CompUnifR sig Δ (.box Φ Q :: Γ) τ
  | .box _ _, _, _, _, _, h => by
      cases h with
      | leftToRight hL => exact .leftToRight (.boxL hL)
  | .arr τ₁ _, Δ, Γ, Φ, Q, h => by
      cases h with
      | impR h' =>
        have hstep := compUnifR_unbox_head hSig (Γ := τ₁ :: Γ) h'
        exact .impR (hstep.mono hSig (fun σ hσ ↦ by
          simp only [List.mem_cons] at hσ ⊢
          rcases hσ with rfl | rfl | hrest
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hrest)))
  | .piBox U τ', Δ, Γ, Φ, Q, h => by
      cases h with
      | piBoxR h' =>
        let sw : Nat → Nat := fun | 0 => 1 | 1 => 0 | k + 2 => k + 2
        have hswap : MetaRen sw (shiftMetaType 1 U :: .ctxObj Φ Q :: Δ)
            (.ctxObj (shiftMetaLFCtx 1 Φ) (shiftMetaAtom 1 Q) :: U :: Δ) :=
          MetaRen.swap01 (.ctxObj Φ Q) U Δ
        have hsw := h'.ren hSig hswap (Γ₂ := renMetaCompCtx Nat.succ (renMetaCompCtx Nat.succ Γ))
          (fun σ hσ ↦ by
            simp only [mem_renMetaCompCtx] at hσ ⊢
            rcases hσ with ⟨σ₁, ⟨σ₀, hσ₀, rfl⟩, rfl⟩
            refine ⟨renMetaCompType Nat.succ σ₀, ⟨σ₀, hσ₀, rfl⟩, ?_⟩
            rw [renMetaCompType_comp, renMetaCompType_comp]
            congr 1)
        have hτeq : renMetaCompType sw (renMetaCompType (liftRen Nat.succ) τ') =
            shiftMetaCompType 1 τ' := by
          rw [renMetaCompType_comp]
          congr 1; funext i; cases i <;> rfl
        rw [hτeq] at hsw
        exact .piBoxR (compUnifR_unbox_head hSig hsw)

/-- Factor an extended unboxed context `(negD Δ (τ₀ :: Γ), posG (τ₀ :: Γ))` back to
`(negD Δ Γ, shiftMetaCompType (boxCount Γ) τ₀ :: posG Γ)` regardless of whether `τ₀` is boxed. -/
private theorem compUnifR_cons_unboxed {sig : Signature} (hSig : ClosedSig sig)
    {Δ : MetaCtx} {Γ : CompCtx} {τ₀ τ : CompType}
    (h : CompUnifR sig (negD Δ (τ₀ :: Γ)) (posG (τ₀ :: Γ))
      (shiftMetaCompType (boxCount (τ₀ :: Γ)) τ)) :
    CompUnifR sig (negD Δ Γ) (shiftMetaCompType (boxCount Γ) τ₀ :: posG Γ)
      (shiftMetaCompType (boxCount Γ) τ) := by
  cases τ₀ with
  | box Φ Q =>
    have hnd : negD Δ (.box Φ Q :: Γ) = negD (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ Γ) := by
      rw [negD_cons_box]
    have hpg : posG (.box Φ Q :: Γ) = posG (renMetaCompCtx Nat.succ Γ) :=
      posG_cons_box Φ Q Γ
    have hbc : boxCount (.box Φ Q :: Γ) = boxCount Γ + 1 := rfl
    rw [hnd, hpg, hbc] at h
    have hrot := h.ren hSig (negD_rotToFront (.ctxObj Φ Q) Δ Γ)
      (Γ₂ := renMetaCompCtx Nat.succ (posG Γ)) (fun σ hσ ↦ by
        rw [posG_renMeta, liftRenN_succ] at hσ
        simp only [mem_renMetaCompCtx] at hσ ⊢
        rcases hσ with ⟨σ₀, hσ₀, rfl⟩
        refine ⟨σ₀, hσ₀, ?_⟩
        rw [renMetaCompType_comp, rotToFront_comp_shiftAt])
    have hτeq : renMetaCompType (rotToFront (boxCount Γ))
          (shiftMetaCompType (boxCount Γ + 1) τ) =
        shiftMetaCompType 1 (shiftMetaCompType (boxCount Γ) τ) := by
      simp only [shiftMetaCompType_eq, renMetaCompType_comp]
      congr 1; funext i
      simp only [Function.comp_apply]
      rw [rotToFront_of_gt (by omega)]
      omega
    rw [hτeq] at hrot
    exact compUnifR_unbox_head hSig hrot
  | arr τ₁ τ₂ =>
    have hnd : negD Δ (.arr τ₁ τ₂ :: Γ) = negD Δ Γ := by rw [negD_cons_arr]
    have hbc : boxCount (.arr τ₁ τ₂ :: Γ) = boxCount Γ := boxCount_cons_arr τ₁ τ₂ Γ
    rw [hnd, hbc] at h
    exact h.mono hSig (fun σ hσ ↦ by
      rcases (mem_posG_iff (Γ := .arr τ₁ τ₂ :: Γ)).mp hσ with ⟨σ₀, hσ₀, hnb, rfl⟩
      rw [hbc]
      rcases List.mem_cons.mp hσ₀ with rfl | hσ'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((mem_posG_iff (Γ := Γ)).mpr ⟨σ₀, hσ', hnb, rfl⟩))
  | piBox U τ' =>
    have hnd : negD Δ (.piBox U τ' :: Γ) = negD Δ Γ := by rw [negD_cons_piBox]
    have hbc : boxCount (.piBox U τ' :: Γ) = boxCount Γ := boxCount_cons_piBox U τ' Γ
    rw [hnd, hbc] at h
    exact h.mono hSig (fun σ hσ ↦ by
      rcases (mem_posG_iff (Γ := .piBox U τ' :: Γ)).mp hσ with ⟨σ₀, hσ₀, hnb, rfl⟩
      rw [hbc]
      rcases List.mem_cons.mp hσ₀ with rfl | hσ'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((mem_posG_iff (Γ := Γ)).mpr ⟨σ₀, hσ', hnb, rfl⟩))

/-! ## Theorem 2(d)–(f): Completeness of Computation-Level Focusing -/

/-- **Theorem 2(d)** (`main.tex:830`): Completeness of computation-level uniform right proof search
(`Δ; Γ ⟹ τ → Δ⁺; Γ⁻ ⟹_R τ`). -/
theorem completeness_comp_unifR {sig : Signature} (hSig : CanonSig sig) :
    ∀ {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType},
      CompSeq sig Δ Γ τ →
      CanonMetaCtx sig Δ →
      CanonCompCtx sig Δ Γ →
      CanonCompType sig Δ τ →
      CompUnifR sig (negD Δ Γ) (posG Γ) (shiftMetaCompType (boxCount Γ) τ)
  | Δ, Γ, τ, .init hmem, _, _, hτ => by
      apply compUnifR_of_focus hSig (hτ.renMeta (negD_embed Δ Γ))
      exact FocusElim.of_embed hSig.toClosedSig (CompCtxEmbed.unbox Δ Γ) hmem
  | Δ, Γ, _, .piBoxR (U := U) (τ := τ') h, hΔ, hΓ, ⟨hU, hτ'⟩ => by
      have hΓ' : CanonCompCtx sig (U :: Δ) (renMetaCompCtx Nat.succ Γ) := by
        intro σ hσ
        simp only [mem_renMetaCompCtx] at hσ
        rcases hσ with ⟨σ₀, hσ₀, rfl⟩
        exact (hΓ σ₀ hσ₀).renMeta (MetaRen.weaken U Δ)
      have hih := completeness_comp_unifR hSig h ⟨hΔ, hU⟩ hΓ' hτ'
      simp only [boxCount_renMeta] at hih
      have hrot := hih.ren hSig.toClosedSig (negD_rotToFront U Δ Γ)
        (Γ₂ := renMetaCompCtx Nat.succ (posG Γ)) (fun σ hσ ↦ by
          rw [posG_renMeta, liftRenN_succ] at hσ
          simp only [mem_renMetaCompCtx] at hσ ⊢
          rcases hσ with ⟨σ₀, hσ₀, rfl⟩
          refine ⟨σ₀, hσ₀, ?_⟩
          rw [renMetaCompType_comp, rotToFront_comp_shiftAt])
      have hτeq : renMetaCompType (rotToFront (boxCount Γ)) (shiftMetaCompType (boxCount Γ) τ') =
          renMetaCompType (liftRen (· + boxCount Γ)) τ' := by
        simp only [shiftMetaCompType_eq, renMetaCompType_comp, rotToFront_comp_add]
      rw [hτeq] at hrot
      exact .piBoxR hrot
  | Δ, Γ, _, .impR (τ₁ := τ₁) (τ₂ := τ₂) h, hΔ, hΓ, ⟨hτ₁, hτ₂⟩ => by
      have hΓ' : CanonCompCtx sig Δ (τ₁ :: Γ) := fun σ hσ ↦ by
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · exact hτ₁
        · exact hΓ σ hσ'
      exact .impR (compUnifR_cons_unboxed hSig.toClosedSig
        (completeness_comp_unifR hSig h hΔ hΓ' hτ₂))
  | Δ, Γ, τ, .impL (τ₁ := τ₁) (τ₂ := τ₂) hmem h₁ h₂, hΔ, hΓ, hτ => by
      have ⟨hτ₁, hτ₂⟩ : CanonCompType sig Δ τ₁ ∧ CanonCompType sig Δ τ₂ := hΓ (.arr τ₁ τ₂) hmem
      have h₁u := completeness_comp_unifR hSig h₁ hΔ hΓ hτ₁
      have hΓ' : CanonCompCtx sig Δ (τ₂ :: Γ) := fun σ hσ ↦ by
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · exact hτ₂
        · exact hΓ σ hσ'
      have h₂head := compUnifR_cons_unboxed hSig.toClosedSig
        (completeness_comp_unifR hSig h₂ hΔ hΓ' hτ)
      have hres := h₂head.elim hSig.toClosedSig (MetaRen.id (negD Δ Γ)) (Γ₂ :=
        posG Γ) (fun σ hσ ↦ by
        rw [renMetaCompType_id]
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · refine ⟨fun e _ hf ↦ ?_⟩
          have h₁' := h₁u.elim hSig.toClosedSig e.metaRen (Γ₂ := _)
            (fun ρ hρ ↦ FocusElim.of_embed hSig.toClosedSig e hρ)
          have hmem' : shiftMetaCompType (boxCount Γ) (.arr τ₁ τ₂) ∈ posG Γ :=
            (mem_posG_iff (Γ := Γ)).mpr ⟨.arr τ₁ τ₂, hmem, rfl, rfl⟩
          exact .focusToUniform (e.nonbox _ hmem' rfl) (.impL h₁' hf)
        · exact FocusElim.of_mem hSig.toClosedSig hσ')
      simpa [renMetaCompType_id] using hres
  | Δ, Γ, τ, .piBoxL (U := U) (τ' := τ') (C := C) hmem hC hBody, hΔ, hΓ, hτ => by
      have ⟨hU, hτ'⟩ : CanonMetaType sig Δ U ∧ CanonCompType sig (U :: Δ) τ' :=
        hΓ (.piBox U τ') hmem
      have hsub : CanonCompType sig Δ (applyMetaSubst C U τ') := hτ'.applyMetaSubst hU hC
      have hΓ' : CanonCompCtx sig Δ (applyMetaSubst C U τ' :: Γ) := fun σ hσ ↦ by
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · exact hsub
        · exact hΓ σ hσ'
      have h₂head := compUnifR_cons_unboxed hSig.toClosedSig
        (completeness_comp_unifR hSig hBody hΔ hΓ' hτ)
      have hres := h₂head.elim hSig.toClosedSig (MetaRen.id (negD Δ Γ)) (Γ₂ :=
        posG Γ) (fun σ hσ ↦ by
        rw [renMetaCompType_id]
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · refine ⟨fun {Δ'} {ν} {Γ'} {Ψ} {P} e _ hf ↦ ?_⟩
          have hC' : MetaCheck sig Δ' (renMetaTerm (ν ∘ (· + boxCount Γ)) C)
              (renMetaType (ν ∘ (· + boxCount Γ)) U) :=
            hC.renMeta hSig.toClosedSig (e.metaRen.comp (negD_embed Δ Γ))
          have hEq : renMetaCompType ν (shiftMetaCompType (boxCount Γ) (applyMetaSubst C U τ')) =
              applyMetaSubst (renMetaTerm (ν ∘ (· + boxCount Γ)) C)
                (renMetaType (ν ∘ (· + boxCount Γ)) U)
                (renMetaCompType (liftRen (ν ∘ (· + boxCount Γ))) τ') := by
            rw [shiftMetaCompType_eq, renMetaCompType_comp, renMetaCompType_applyMetaSubst]
          have hmem' : shiftMetaCompType (boxCount Γ) (.piBox U τ') ∈ posG Γ :=
            (mem_posG_iff (Γ := Γ)).mpr ⟨.piBox U τ', hmem, rfl, rfl⟩
          have hpiEq : renMetaCompType ν (shiftMetaCompType (boxCount Γ) (.piBox U τ')) =
              .piBox (renMetaType (ν ∘ (· + boxCount Γ)) U)
                (renMetaCompType (liftRen (ν ∘ (· + boxCount Γ))) τ') := by
            rw [shiftMetaCompType_eq, renMetaCompType_comp]; rfl
          have hmem'' : .piBox (renMetaType (ν ∘ (· + boxCount Γ)) U)
              (renMetaCompType (liftRen (ν ∘ (· + boxCount Γ))) τ') ∈ Γ' := by
            rw [← hpiEq]
            exact e.nonbox _ hmem' rfl
          exact .focusToUniform hmem'' (.piBoxL hC' (hEq ▸ hf))
        · exact FocusElim.of_mem hSig.toClosedSig hσ')
      simpa [renMetaCompType_id] using hres
  | Δ, Γ, _, .boxR (Ψ := Ψ) (P := P) hLF, hΔ, _, ⟨hΨ, hP⟩ => by
      have hlf := completeness_lf_unif hSig hΔ hLF hΨ hP
      have hlf' := hlf.renMeta hSig.toClosedSig (negD_embed Δ Γ)
      have hlevel : CompUnifL sig (negD Δ Γ) (posG Γ ++ []) []
          (renMetaLFCtx (· + boxCount Γ) Ψ) (renMetaAtom (· + boxCount Γ) P) :=
        CompUnifL.level hlf'
      exact .leftToRight
        (compUnifL_of_no_box_right hSig.toClosedSig (posG_no_box (Γ := Γ)) hlevel)
  | Δ, Γ, τ, .boxL (Φ := Φ) (Q := Q) hmem h, hΔ, hΓ, hτ => by
      have hbox : CanonMetaType sig Δ (.ctxObj Φ Q) := hΓ (.box Φ Q) hmem
      have hΓ' : CanonCompCtx sig (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ Γ) := by
        intro σ hσ
        simp only [mem_renMetaCompCtx] at hσ
        rcases hσ with ⟨σ₀, hσ₀, rfl⟩
        exact (hΓ σ₀ hσ₀).renMeta (MetaRen.weaken (.ctxObj Φ Q) Δ)
      have hih := completeness_comp_unifR hSig h ⟨hΔ, hbox⟩ hΓ'
        (hτ.renMeta (MetaRen.weaken (.ctxObj Φ Q) Δ))
      simp only [boxCount_renMeta] at hih
      have hrot := hih.ren hSig.toClosedSig (negD_rotToFront (.ctxObj Φ Q) Δ Γ)
        (Γ₂ := renMetaCompCtx Nat.succ (posG Γ)) (fun σ hσ ↦ by
          rw [posG_renMeta, liftRenN_succ] at hσ
          simp only [mem_renMetaCompCtx] at hσ ⊢
          rcases hσ with ⟨σ₀, hσ₀, rfl⟩
          refine ⟨σ₀, hσ₀, ?_⟩
          rw [renMetaCompType_comp, rotToFront_comp_shiftAt])
      rcases negD_lookup_of_box_mem (Δ := Δ) hmem with ⟨k, hk⟩
      let cf : Nat → Nat := fun | 0 => k | i + 1 => i
      have hct : MetaRen cf (shiftMetaType (boxCount Γ) (.ctxObj Φ Q) :: negD Δ Γ) (negD Δ Γ) :=
        MetaRen.contract hk
      have hcon := hrot.ren hSig.toClosedSig hct (Γ₂ := posG Γ) (fun σ hσ ↦ by
        simp only [mem_renMetaCompCtx] at hσ
        rcases hσ with ⟨σ₀, hσ₀, rfl⟩
        rw [renMetaCompType_comp]
        have hid : cf ∘ Nat.succ = _root_.id := funext fun _ ↦ rfl
        rw [hid, renMetaCompType_id]
        exact hσ₀)
      have hτeq : renMetaCompType cf
            (renMetaCompType (rotToFront (boxCount Γ))
              (shiftMetaCompType (boxCount Γ) (renMetaCompType Nat.succ τ))) =
          shiftMetaCompType (boxCount Γ) τ := by
        simp only [shiftMetaCompType_eq, renMetaCompType_comp]
        congr 1; funext i
        simp only [Function.comp_apply, cf]
        rw [rotToFront_of_gt (by omega)]
        have h3 : i + 1 + boxCount Γ = (i + boxCount Γ) + 1 := by omega
        rw [h3]
      rw [hτeq] at hcon
      exact hcon

/-- **Theorem 2(e)** (`main.tex:831`): Completeness of computation-level uniform left proof search
(`Δ; Γ ⟹ [Ψ ⊢ P] → Δ⁺; Γ⁻ ≫ · ⟹_L [Ψ ⊢ P]`). -/
theorem completeness_comp_unifL {sig : Signature} {Δ : MetaCtx} {Γ : CompCtx}
    {Ψ : LFCtx} {P : Atom}
    (hSig : CanonSig sig) (hΔ : CanonMetaCtx sig Δ) (hΓ : CanonCompCtx sig Δ Γ)
    (hΨ : CanonLFCtx sig Δ Ψ) (hP : CanonAtom sig Δ Ψ.base Ψ.skels P)
    (h : CompSeq sig Δ Γ (.box Ψ P)) :
    CompUnifL sig (negD Δ Γ) (posG Γ) []
      (shiftMetaLFCtx (boxCount Γ) Ψ) (shiftMetaAtom (boxCount Γ) P) := by
  have hr := completeness_comp_unifR hSig h hΔ hΓ ⟨hΨ, hP⟩
  cases hr with
  | leftToRight hL =>
    have hun := (compUnifL_iff_unboxed (Δ := negD Δ Γ) (Γ := []) (Γ' := posG Γ)).mp hL
    have ⟨hbc, hneg, hmem⟩ := posG_of_no_box (posG_no_box (Γ := Γ))
    rw [hneg (negD Δ Γ), hbc, shiftMetaLFCtx_zero, shiftMetaAtom_zero] at hun
    exact hun.monoEmpty hSig.toClosedSig (fun σ hσ ↦ (hmem σ).mp hσ)

/-- **Theorem 2(f)** (`main.tex:832`): Completeness of focused computation-level proof search
(`Δ; Γ ⟹ [Ψ ⊢ P] → (Δ⁺; Ψ ⟹ᵤ M : P) ∨ (∃ τ ∈ Γ⁻, Δ⁺; Γ⁻ > τ ⟹ [Ψ ⊢ P])`). -/
theorem completeness_comp_focus {sig : Signature} {Δ : MetaCtx} {Γ : CompCtx}
    {Ψ : LFCtx} {P : Atom}
    (hSig : CanonSig sig) (hΔ : CanonMetaCtx sig Δ) (hΓ : CanonCompCtx sig Δ Γ)
    (hΨ : CanonLFCtx sig Δ Ψ) (hP : CanonAtom sig Δ Ψ.base Ψ.skels P)
    (h : CompSeq sig Δ Γ (.box Ψ P)) :
    (∃ M, LFUnif sig (negD Δ Γ) (shiftMetaLFCtx (boxCount Γ) Ψ) M
      (.atom (shiftMetaAtom (boxCount Γ) P))) ∨
    (∃ τ, τ ∈ posG Γ ∧ CompFocus sig (negD Δ Γ) (posG Γ) τ
      (shiftMetaLFCtx (boxCount Γ) Ψ) (shiftMetaAtom (boxCount Γ) P)) := by
  have hL := completeness_comp_unifL hSig hΔ hΓ hΨ hP h
  cases hL with
  | level hlf => exact Or.inl ⟨_, hlf⟩
  | focusToUniform hmem hf => exact Or.inr ⟨_, hmem, hf⟩

/-- **Theorem 2 (Bundled Completeness, `main.tex:826-833`)**: combines parts (a)–(f) of completeness
for the contextual LF and computation-level focusing calculi under canonical signatures, contexts,
and goals. -/
theorem theorem_completeness {sig : Signature} (hSig : CanonSig sig) :
    (∀ {Δ Ψ M A}, CanonMetaCtx sig Δ → CanonLFCtx sig Δ Ψ →
        CanonType sig Δ Ψ.base Ψ.skels A →
        LFSeq sig Δ Ψ M A → LFUnif sig Δ Ψ M A) ∧
    (∀ {Δ Ψ Φ σ}, CanonMetaCtx sig Δ → CanonLFCtx sig Δ Ψ → CanonLFCtx sig Δ Φ →
        LFSeqSub sig Δ Ψ σ Φ → LFUnifSub sig Δ Ψ σ Φ) ∧
    (∀ {Δ Ψ M P}, CanonMetaCtx sig Δ → CanonLFCtx sig Δ Ψ →
        CanonAtom sig Δ Ψ.base Ψ.skels P →
        LFSeq sig Δ Ψ M (.atom P) →
        (∃ x A r_out, Ψ.lookup x = some ⟨.proof, A⟩ ∧ M = .neut r_out ∧
          LFFocPsi sig Δ Ψ x A r_out P) ∨
        (∃ u U σ, MetaCtx.lookup Δ u = some U ∧ M = .neut (.mvar u σ) ∧
          LFFocDelta sig Δ U Ψ σ P) ∨
        (∃ c A r_out, sig.constTy c = some A ∧ M = .neut r_out ∧
          LFFocSpine sig Δ Ψ (.const c) A r_out P)) ∧
    (∀ {Δ Γ τ}, CanonMetaCtx sig Δ → CanonCompCtx sig Δ Γ → CanonCompType sig Δ τ →
        CompSeq sig Δ Γ τ →
        CompUnifR sig (negD Δ Γ) (posG Γ) (shiftMetaCompType (boxCount Γ) τ)) ∧
    (∀ {Δ Γ Ψ P}, CanonMetaCtx sig Δ → CanonCompCtx sig Δ Γ →
        CanonLFCtx sig Δ Ψ → CanonAtom sig Δ Ψ.base Ψ.skels P →
        CompSeq sig Δ Γ (.box Ψ P) →
        CompUnifL sig (negD Δ Γ) (posG Γ) []
          (shiftMetaLFCtx (boxCount Γ) Ψ) (shiftMetaAtom (boxCount Γ) P)) ∧
    (∀ {Δ Γ Ψ P}, CanonMetaCtx sig Δ → CanonCompCtx sig Δ Γ →
        CanonLFCtx sig Δ Ψ → CanonAtom sig Δ Ψ.base Ψ.skels P →
        CompSeq sig Δ Γ (.box Ψ P) →
        (∃ M, LFUnif sig (negD Δ Γ) (shiftMetaLFCtx (boxCount Γ) Ψ) M
          (.atom (shiftMetaAtom (boxCount Γ) P))) ∨
        (∃ τ, τ ∈ posG Γ ∧ CompFocus sig (negD Δ Γ) (posG Γ) τ
          (shiftMetaLFCtx (boxCount Γ) Ψ) (shiftMetaAtom (boxCount Γ) P))) :=
  ⟨fun hΔ hΨ hA h ↦ completeness_lf_unif hSig hΔ h hΨ hA,
   fun hΔ hΨ hΦ h ↦ completeness_lf_sub hSig hΔ h hΨ hΦ,
   fun hΔ hΨ hP h ↦ completeness_lf_foc hSig hΔ hΨ hP h,
   fun hΔ hΓ hτ h ↦ completeness_comp_unifR hSig h hΔ hΓ hτ,
   fun hΔ hΓ hΨ hP h ↦ completeness_comp_unifL hSig hΔ hΓ hΨ hP h,
   fun hΔ hΓ hΨ hP h ↦ completeness_comp_focus hSig hΔ hΓ hΨ hP h⟩

/-! ## Public Counterexample to Literal Figure 4 + Figure 3 Completeness (Theorem 2d–f) -/

mutual
  /-- Literal Figure 4 right-uniform calculus invoking literal Figure 3 (`LFUnifLit`). -/
  inductive CompUnifRLit (sig : Signature) : MetaCtx → CompCtx → CompType → Prop where
    | impR {Δ : MetaCtx} {Γ : CompCtx} {τ₁ τ₂ : CompType} :
        CompUnifRLit sig Δ (τ₁ :: Γ) τ₂ →
        CompUnifRLit sig Δ Γ (.arr τ₁ τ₂)
    | piBoxR {Δ : MetaCtx} {Γ : CompCtx} {U : MetaType} {τ : CompType} :
        CompUnifRLit sig (U :: Δ) (renMetaCompCtx Nat.succ Γ) τ →
        CompUnifRLit sig Δ Γ (.piBox U τ)
    | leftToRight {Δ : MetaCtx} {Γ : CompCtx} {Ψ : LFCtx} {P : Atom} :
        CompUnifLLit sig Δ [] Γ Ψ P →
        CompUnifRLit sig Δ Γ (.box Ψ P)

  /-- Literal Figure 4 left-uniform calculus invoking literal Figure 3 (`LFUnifLit`). -/
  inductive CompUnifLLit (sig : Signature) :
      MetaCtx → CompCtx → CompCtx → LFCtx → Atom → Prop where
    | boxL {Δ : MetaCtx} {Γ Γ' : CompCtx} {Φ Ψ : LFCtx} {Q P : Atom} :
        CompUnifLLit sig (.ctxObj Φ Q :: Δ)
          (renMetaCompCtx Nat.succ Γ) (renMetaCompCtx Nat.succ Γ')
          (shiftMetaLFCtx 1 Ψ) (shiftMetaAtom 1 P) →
        CompUnifLLit sig Δ Γ (.box Φ Q :: Γ') Ψ P
    | shift {Δ : MetaCtx} {Γ Γ' : CompCtx} {τ : CompType} {Ψ : LFCtx} {P : Atom} :
        τ.isBox = false →
        CompUnifLLit sig Δ (τ :: Γ) Γ' Ψ P →
        CompUnifLLit sig Δ Γ (τ :: Γ') Ψ P
    | level {Δ : MetaCtx} {Γ : CompCtx} {Ψ : LFCtx} {M : Normal} {P : Atom} :
        LFUnifLit sig Δ Ψ M (.atom P) →
        CompUnifLLit sig Δ Γ [] Ψ P
    | focusToUniform {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType} {Ψ : LFCtx} {P : Atom} :
        τ ∈ Γ →
        CompFocusLit sig Δ Γ τ Ψ P →
        CompUnifLLit sig Δ Γ [] Ψ P

  /-- Literal Figure 4 focused computation-level calculus invoking `LFUnifLit`. -/
  inductive CompFocusLit (sig : Signature) :
      MetaCtx → CompCtx → CompType → LFCtx → Atom → Prop where
    | piBoxL {Δ : MetaCtx} {Γ : CompCtx} {U : MetaType} {τ : CompType}
        {C : MetaTerm} {Ψ : LFCtx} {P : Atom} :
        MetaCheck sig Δ C U →
        CompFocusLit sig Δ Γ (applyMetaSubst C U τ) Ψ P →
        CompFocusLit sig Δ Γ (.piBox U τ) Ψ P
    | impL {Δ : MetaCtx} {Γ : CompCtx} {τ₁ τ₂ : CompType} {Ψ : LFCtx} {P : Atom} :
        CompUnifRLit sig Δ Γ τ₁ →
        CompFocusLit sig Δ Γ τ₂ Ψ P →
        CompFocusLit sig Δ Γ (.arr τ₁ τ₂) Ψ P
    | blur {Δ : MetaCtx} {Γ : CompCtx} {Φ Ψ : LFCtx} {Q P : Atom} :
        CompUnifLLit sig Δ [] (.box Φ Q :: Γ) Ψ P →
        CompFocusLit sig Δ Γ (.box Φ Q) Ψ P
end

/-- **Public counterexample to literal Theorem 2(d)–(f)** (`main.tex:625, 738-745, 780-805`):
under the canonical signature `sigAtomConst` (`c₀ : a₀ ∈ Σ`), `CompSeq` proves `·; · ⟹ [· ⊢ a₀]`,
yet literal Figure 4 combined with literal Figure 3 (`LFUnifLit`, omitting `transitionSig`) fails
all three computation-level completeness claims (2d, 2e, 2f, `main.tex:830-832`). -/
theorem counterexample_literal_completeness_comp :
    CanonSig sigAtomConst ∧
    CompSeq sigAtomConst [] [] (.box LFCtx.empty ⟨0, []⟩) ∧
    ¬ CompUnifRLit sigAtomConst [] [] (.box LFCtx.empty ⟨0, []⟩) ∧
    ¬ CompUnifLLit sigAtomConst [] [] [] LFCtx.empty ⟨0, []⟩ ∧
    ¬ ((∃ M, LFUnifLit sigAtomConst [] LFCtx.empty M (.atom ⟨0, []⟩)) ∨
        (∃ τ, τ ∈ ([] : CompCtx) ∧
          CompFocusLit sigAtomConst [] [] τ LFCtx.empty ⟨0, []⟩)) := by
  have hnoLF : ¬ ∃ M, LFUnifLit sigAtomConst [] LFCtx.empty M (.atom ⟨0, []⟩) :=
    counterexample_literal_completeness_lf.2.2.2
  have hnoL : ¬ CompUnifLLit sigAtomConst [] [] [] LFCtx.empty ⟨0, []⟩ := by
    intro h
    cases h with
    | level hlf => exact hnoLF ⟨_, hlf⟩
    | focusToUniform hmem _ => exact List.not_mem_nil hmem
  refine ⟨canonSig_sigAtomConst, .boxR (LFSeq.initSig (c := 0) (A := .atom ⟨0, []⟩) rfl),
    fun h ↦ by cases h with | leftToRight hL => exact hnoL hL, hnoL, ?_⟩
  rintro (h1 | ⟨_, hmem, _⟩)
  · exact hnoLF h1
  · exact List.not_mem_nil hmem

end Papers.arxiv_2311_10439
