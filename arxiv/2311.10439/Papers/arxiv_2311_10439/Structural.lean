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

public import Papers.arxiv_2311_10439.Calculi

/-!
# Structural Renaming, Monotonicity, and Typing Soundness for the Calculi

This module proves LF-context renaming, meta-context renaming, and computation-context monotonicity
for the sequent and focusing calculi (`LFSeq`, `LFSeqSub`, `CompSeq`, `LFUnif`, `LFUnifSub`,
`LFFocSpine`, `LFFocDelta`, `CompUnifR`, `CompUnifL`, `CompFocus`), together with typing soundness
of the contextual LF focusing judgments (`LFUnif.toCheck`, `LFUnifSub.toCheck`,
`LFFocSpine.toInfer`).
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## LF and Meta Renaming for Contextual LF Sequent Calculus -/

mutual
  /-- LF context renaming preserves contextual LF sequent proofs. -/
  theorem LFSeq.renLF {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ : LFCtx} {ρ : Nat → Nat} {M : Normal} {A : LFType},
        LFRen ρ Ψ₁ Ψ₂ → LFSeq sig Δ Ψ₁ M A →
        LFSeq sig Δ Ψ₂ (renLFNorm ρ M) (renLFType ρ A)
    | _, _, ρ, _, _, hρ, .initPsi (A := A) hl => by
        rw [renLFNorm_etaExpand, ← renLFType_erase ρ A]
        exact .initPsi (hρ.map_lookup _ _ hl)
    | _, _, ρ, _, _, _, .initSig (A := A) hc => by
        rw [renLFNorm_etaExpand, renLFNeut, (hSig _ _ hc).1 ρ]
        exact .initSig hc
    | _, _, _, _, _, hρ, .piR (A := A) h =>
        .piR (by simpa [renLFEntry] using h.renLF hSig (hρ.lift ⟨.param, A⟩))
    | _, _, ρ, _, _, hρ, .piL (x := x) (A := A) (B := B) (M := M) (N := N) (A' := A') hl hM hN => by
        have hl' := hρ.map_lookup _ _ hl
        have hM' := hM.renLF hSig hρ
        have hN' := hN.renLF hSig (hρ.lift ⟨.proof, hsubstType A.erase 0 M B⟩)
        have hc0 : RenCompat ρ (liftRen ρ) 0 0 :=
          ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
        have hsub : renLFType ρ (hsubstType A.erase 0 M B) =
            hsubstType (renLFType ρ A).erase 0 (renLFNorm ρ M) (renLFType (liftRen ρ) B) := by
          rw [renLFType_erase]
          exact renLFType_hsubstType_compat hc0 A.erase M B
        have hsh : renLFType (liftRen ρ) (shiftLFType 1 A') = shiftLFType 1 (renLFType ρ A') := by
          simp only [shiftLFType, renLFType_comp]; congr 1
        have hns : renLFNorm ρ (nsubstNorm 0 (.app (.var x) M) N) =
            nsubstNorm 0 (.app (.var (ρ x)) (renLFNorm ρ M)) (renLFNorm (liftRen ρ) N) :=
          renLFNorm_nsubstNorm_compat hc0 (.app (.var x) M) N
        rw [hns]
        exact .piL hl' hM' (by simpa [renLFEntry, hsub, hsh] using hN')
    | _, _, ρ, _, _, hρ, .piLSig (c := c) (A := A) (B := B) (M := M) (N := N) (A' := A')
        hc hM hN => by
        have hcl := (hSig c (.pi A B) hc).1 ρ
        simp only [renLFType] at hcl
        have hAeq : renLFType ρ A = A := by injection hcl
        have hBeq : renLFType (liftRen ρ) B = B := by injection hcl
        have hM' : LFCheck sig Δ _ (renLFNorm ρ M) A := hAeq ▸ hM.renLF hSig hρ
        have hN' := hN.renLF hSig (hρ.lift ⟨.proof, hsubstType A.erase 0 M B⟩)
        have hc0 : RenCompat ρ (liftRen ρ) 0 0 :=
          ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
        have hsub : renLFType ρ (hsubstType A.erase 0 M B) =
            hsubstType A.erase 0 (renLFNorm ρ M) B := by
          have := renLFType_hsubstType_compat hc0 A.erase M B
          rwa [hBeq] at this
        have hsh : renLFType (liftRen ρ) (shiftLFType 1 A') = shiftLFType 1 (renLFType ρ A') := by
          simp only [shiftLFType, renLFType_comp]; congr 1
        have hns : renLFNorm ρ (nsubstNorm 0 (.app (.const c) M) N) =
            nsubstNorm 0 (.app (.const c) (renLFNorm ρ M)) (renLFNorm (liftRen ρ) N) :=
          renLFNorm_nsubstNorm_compat hc0 (.app (.const c) M) N
        rw [hns]
        exact .piLSig hc hM' (by simpa [renLFEntry, hsub, hsh] using hN')
    | _, _, ρ, _, _, hρ, .impR (A := A) (B := B) h => by
        apply LFSeq.impR
        have hstep := h.renLF hSig (hρ.lift ⟨.proof, A⟩)
        have hsh : renLFType (liftRen ρ) (shiftLFType 1 B) = shiftLFType 1 (renLFType ρ B) := by
          simp only [shiftLFType, renLFType_comp]; congr 1
        simpa [renLFEntry, hsh] using hstep
    | _, _, ρ, _, _, hρ, .impL (x := x) (A := A) (B := B) (M := M) (N := N) (A' :=
      A') hl hM hN => by
        have hl' := hρ.map_lookup _ _ hl
        have hM' := hM.renLF hSig hρ
        have hN' := hN.renLF hSig (hρ.lift ⟨.proof, B⟩)
        have hc0 : RenCompat ρ (liftRen ρ) 0 0 :=
          ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
        have hsh : renLFType (liftRen ρ) (shiftLFType 1 A') = shiftLFType 1 (renLFType ρ A') := by
          simp only [shiftLFType, renLFType_comp]; congr 1
        have hns : renLFNorm ρ (nsubstNorm 0 (.app (.var x) M) N) =
            nsubstNorm 0 (.app (.var (ρ x)) (renLFNorm ρ M)) (renLFNorm (liftRen ρ) N) :=
          renLFNorm_nsubstNorm_compat hc0 (.app (.var x) M) N
        rw [hns]
        exact .impL hl' hM' (by simpa [renLFEntry, hsh] using hN')
    | _, _, ρ, _, _, hρ, .impLSig (c := c) (A := A) (B := B) (M := M) (N := N) (A' := A')
        hc hM hN => by
        have hcl := (hSig c (.imp A B) hc).1 ρ
        simp only [renLFType] at hcl
        have hAeq : renLFType ρ A = A := by injection hcl
        have hBeq : renLFType ρ B = B := by injection hcl
        have hM' : LFSeq sig Δ _ (renLFNorm ρ M) A := hAeq ▸ hM.renLF hSig hρ
        have hN' := hN.renLF hSig (hρ.lift ⟨.proof, B⟩)
        have hc0 : RenCompat ρ (liftRen ρ) 0 0 :=
          ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
        have hsh : renLFType (liftRen ρ) (shiftLFType 1 A') = shiftLFType 1 (renLFType ρ A') := by
          simp only [shiftLFType, renLFType_comp]; congr 1
        have hns : renLFNorm ρ (nsubstNorm 0 (.app (.const c) M) N) =
            nsubstNorm 0 (.app (.const c) (renLFNorm ρ M)) (renLFNorm (liftRen ρ) N) :=
          renLFNorm_nsubstNorm_compat hc0 (.app (.const c) M) N
        rw [hns]
        exact .impLSig hc hM' (by simpa [renLFEntry, hBeq, hsh] using hN')
    | _, _, ρ, _, _, hρ, .reflect (Φ := Φ) (u := u) (σ := σ) (M := M) (P := P) (A := A)
        hu hσ hM => by
        have hσ' := hσ.renLF hSig hρ
        have hM' := hM.renLF hSig (hρ.lift ⟨.proof, .atom (applySubstAtom Φ σ P)⟩)
        have hc0 : RenCompat ρ (liftRen ρ) 0 0 :=
          ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
        have hsh : renLFType (liftRen ρ) (shiftLFType 1 A) = shiftLFType 1 (renLFType ρ A) := by
          simp only [shiftLFType, renLFType_comp]; congr 1
        have hns : renLFNorm ρ (nsubstNorm 0 (.mvar u σ) M) =
            nsubstNorm 0 (.mvar u (renLFSubst ρ σ)) (renLFNorm (liftRen ρ) M) :=
          renLFNorm_nsubstNorm_compat hc0 (.mvar u σ) M
        rw [hns]
        exact .reflect hu hσ'
          (by simpa [renLFEntry, renLFType, renLFAtom_applySubstAtom, hsh] using hM')

  /-- LF context renaming preserves contextual LF substitution sequent proofs. -/
  theorem LFSeqSub.renLF {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ Φ : LFCtx} {ρ : Nat → Nat} {σ : LFSubst},
        LFRen ρ Ψ₁ Ψ₂ → LFSeqSub sig Δ Ψ₁ σ Φ →
        LFSeqSub sig Δ Ψ₂ (renLFSubst ρ σ) Φ
    | _, _, _, _, _, _, .empty => .empty
    | _, _, _, _, _, hρ, .wk hb hG => .wk (hρ.map_base _ hb) hG
    | _, _, _, ρ, _, hρ, .sub_p (Φ := Φ) (σ := σ) (B := B) hσ hN => by
        refine .sub_p (hσ.renLF hSig hρ) ?_
        have hN' := hN.renLF hSig hρ
        rwa [renLFType_applySubstType] at hN'
    | _, _, _, ρ, _, hρ, .sub_u (Φ := Φ) (σ := σ) (B := B) hσ hM => by
        refine .sub_u (hσ.renLF hSig hρ) ?_
        have hM' := hM.renLF hSig hρ
        rwa [renLFType_applySubstType] at hM'
end

mutual
  /-- Meta-context renaming preserves contextual LF sequent proofs. -/
  theorem LFSeq.renMeta {sig : Signature} (hSig : ClosedSig sig)
      {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) :
      ∀ {Ψ : LFCtx} {M : Normal} {A : LFType},
        LFSeq sig Δ₁ Ψ M A →
        LFSeq sig Δ₂ (renMetaLFCtx μ Ψ) (renMetaNorm μ M) (renMetaLFType μ A)
    | Ψ, _, _, .initPsi (x := x) (A := A) hl => by
        rw [renMetaNorm_etaExpand, renMetaNeut, ← renMetaLFType_erase μ A]
        exact .initPsi (by rw [LFCtx.lookup_renMeta μ Ψ x, hl]; rfl)
    | _, _, _, .initSig (A := A) hc => by
        rw [renMetaNorm_etaExpand, renMetaNeut, (hSig _ _ hc).2 μ]
        exact .initSig hc
    | _, _, _, .piR h =>
        .piR (by simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons] using h.renMeta hSig hμ)
    | Ψ, _, _, .piL (x := x) (A := A) (B := B) (M := M) (N := N) (A' := A') hl hM hN => by
        have hl' : (renMetaLFCtx μ Ψ).lookup x =
            some ⟨.proof, .pi (renMetaLFType μ A) (renMetaLFType μ B)⟩ := by
          rw [LFCtx.lookup_renMeta μ Ψ x, hl]; rfl
        have hM' := hM.renMeta hSig hμ
        have hN' := hN.renMeta hSig hμ
        have hsub : renMetaLFType μ (hsubstType A.erase 0 M B) =
            hsubstType (renMetaLFType μ A).erase 0 (renMetaNorm μ M) (renMetaLFType μ B) := by
          rw [renMetaLFType_erase]
          exact renMetaLFType_hsubstType μ A.erase 0 M B
        have hsh : renMetaLFType μ (shiftLFType 1 A') = shiftLFType 1 (renMetaLFType μ A') :=
          (renLFType_renMetaLFType Nat.succ μ A').symm
        rw [renMetaNorm_nsubstNorm]
        exact .piL hl' hM'
          (by simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons, hsub, hsh] using hN')
    | _, _, _, .piLSig (c := c) (A := A) (B := B) (M := M) (N := N) (A' := A') hc hM hN => by
        have hcl := (hSig c (.pi A B) hc).2 μ
        simp only [renMetaLFType] at hcl
        have hAeq : renMetaLFType μ A = A := by injection hcl
        have hBeq : renMetaLFType μ B = B := by injection hcl
        have hM' : LFCheck sig Δ₂ _ (renMetaNorm μ M) A := hAeq ▸ hM.renMeta hSig hμ
        have hN' := hN.renMeta hSig hμ
        have hsub : renMetaLFType μ (hsubstType A.erase 0 M B) =
            hsubstType A.erase 0 (renMetaNorm μ M) B := by
          have := renMetaLFType_hsubstType μ A.erase 0 M B
          rwa [hBeq] at this
        have hsh : renMetaLFType μ (shiftLFType 1 A') = shiftLFType 1 (renMetaLFType μ A') :=
          (renLFType_renMetaLFType Nat.succ μ A').symm
        rw [renMetaNorm_nsubstNorm]
        exact .piLSig hc hM'
          (by simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons, hsub, hsh] using hN')
    | _, _, _, .impR (B := B) h => by
        apply LFSeq.impR
        have hsh : renMetaLFType μ (shiftLFType 1 B) = shiftLFType 1 (renMetaLFType μ B) :=
          (renLFType_renMetaLFType Nat.succ μ B).symm
        simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons, hsh] using h.renMeta hSig hμ
    | Ψ, _, _, .impL (x := x) (A := A) (B := B) (M := M) (N := N) (A' := A') hl hM hN => by
        have hl' : (renMetaLFCtx μ Ψ).lookup x =
            some ⟨.proof, .imp (renMetaLFType μ A) (renMetaLFType μ B)⟩ := by
          rw [LFCtx.lookup_renMeta μ Ψ x, hl]; rfl
        have hM' := hM.renMeta hSig hμ
        have hN' := hN.renMeta hSig hμ
        have hsh : renMetaLFType μ (shiftLFType 1 A') = shiftLFType 1 (renMetaLFType μ A') :=
          (renLFType_renMetaLFType Nat.succ μ A').symm
        rw [renMetaNorm_nsubstNorm]
        exact .impL hl' hM' (by simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons, hsh] using hN')
    | _, _, _, .impLSig (c := c) (A := A) (B := B) (M := M) (N := N) (A' := A') hc hM hN => by
        have hcl := (hSig c (.imp A B) hc).2 μ
        simp only [renMetaLFType] at hcl
        have hAeq : renMetaLFType μ A = A := by injection hcl
        have hBeq : renMetaLFType μ B = B := by injection hcl
        have hM' : LFSeq sig Δ₂ _ (renMetaNorm μ M) A := hAeq ▸ hM.renMeta hSig hμ
        have hN' := hN.renMeta hSig hμ
        have hsh : renMetaLFType μ (shiftLFType 1 A') = shiftLFType 1 (renMetaLFType μ A') :=
          (renLFType_renMetaLFType Nat.succ μ A').symm
        rw [renMetaNorm_nsubstNorm]
        exact .impLSig hc hM'
          (by simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons, hBeq, hsh] using hN')
    | _, _, _, .reflect (Φ := Φ) (u := u) (σ := σ) (M := M) (P := P) (A := A) hu hσ hM => by
        have hu' : MetaCtx.lookup Δ₂ (μ u) =
            some (.ctxObj (renMetaLFCtx μ Φ) (renMetaAtom μ P)) := by
          simpa [renMetaType] using hμ.map_lookup _ _ hu
        have hσ' := hσ.renMeta hSig hμ
        have hM' := hM.renMeta hSig hμ
        have hsh : renMetaLFType μ (shiftLFType 1 A) = shiftLFType 1 (renMetaLFType μ A) :=
          (renLFType_renMetaLFType Nat.succ μ A).symm
        rw [renMetaNorm_nsubstNorm]
        exact .reflect hu' hσ' (by
          simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons, renMetaLFType,
            renMetaAtom_applySubstAtom, hsh] using hM')

  /-- Meta-context renaming preserves contextual LF substitution sequent proofs. -/
  theorem LFSeqSub.renMeta {sig : Signature} (hSig : ClosedSig sig)
      {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) :
      ∀ {Ψ Φ : LFCtx} {σ : LFSubst},
        LFSeqSub sig Δ₁ Ψ σ Φ →
        LFSeqSub sig Δ₂ (renMetaLFCtx μ Ψ) (renMetaSubst μ σ) (renMetaLFCtx μ Φ)
    | _, _, _, .empty => .empty
    | Ψ, _, _, .wk (ψ := ψ) (G := G) hb hG => by
        have hb' : (renMetaLFCtx μ Ψ).base = .cvar (μ ψ) := by
          simp [renMetaLFCtx, hb, renMetaLFBase]
        have hG' : MetaCtx.lookup Δ₂ (μ ψ) = some (.schema (renMetaSchema μ G)) := by
          simpa [renMetaType] using hμ.map_lookup _ _ hG
        simpa [renMetaSubst, renMetaLFCtx, LFCtx.ofCVar, renMetaLFBase] using
          LFSeqSub.wk hb' hG'
    | _, _, _, .sub_p (Φ := Φ) (σ := σ) (B := B) hσ hN => by
        refine .sub_p (hσ.renMeta hSig hμ) ?_
        have hN' := hN.renMeta hSig hμ
        rwa [renMetaLFType_applySubstType] at hN'
    | _, _, _, .sub_u (Φ := Φ) (σ := σ) (B := B) hσ hM => by
        refine .sub_u (hσ.renMeta hSig hμ) ?_
        have hM' := hM.renMeta hSig hμ
        rwa [renMetaLFType_applySubstType] at hM'
end

/-! ## Renaming and Monotonicity for Computation Sequent Calculus -/

/-- Meta-context renaming and computation-context weakening/exchange/contraction preserve
`CompSeq`. -/
theorem CompSeq.ren {sig : Signature} (hSig : ClosedSig sig) :
    ∀ {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} {Γ₁ Γ₂ : CompCtx} {τ : CompType},
      MetaRen μ Δ₁ Δ₂ →
      (∀ σ ∈ Γ₁, renMetaCompType μ σ ∈ Γ₂) →
      CompSeq sig Δ₁ Γ₁ τ →
      CompSeq sig Δ₂ Γ₂ (renMetaCompType μ τ)
  | _, _, _, _, _, _, _, hΓ, .init hmem => .init (hΓ _ hmem)
  | _, _, μ, _, _, _, hμ, hΓ, .piBoxR (U := U) h => by
      apply CompSeq.piBoxR
      refine h.ren hSig (hμ.lift U) ?_
      intro σ hmem
      simp only [renMetaCompCtx, List.mem_map] at hmem ⊢
      rcases hmem with ⟨σ₀, hmem₀, rfl⟩
      refine ⟨renMetaCompType μ σ₀, hΓ σ₀ hmem₀, ?_⟩
      rw [renMetaCompType_comp, renMetaCompType_comp]
      rfl
  | _, _, μ, _, _, _, hμ, hΓ, .piBoxL (U := U) (τ' := τ') (C := C) hmem hC h => by
      refine .piBoxL (hΓ _ hmem) (hC.renMeta hSig hμ) ?_
      have hsub := renMetaCompType_applyMetaSubst μ C U τ'
      refine h.ren hSig hμ ?_
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ'
      · rw [hsub]; simp
      · exact List.mem_cons_of_mem _ (hΓ σ hσ')
  | _, _, _, _, _, _, hμ, hΓ, .impR h => by
      apply CompSeq.impR
      refine h.ren hSig hμ ?_
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ'
      · simp
      · exact List.mem_cons_of_mem _ (hΓ σ hσ')
  | _, _, _, _, _, _, hμ, hΓ, .impL hmem h₁ h₂ => by
      refine .impL (hΓ _ hmem) (h₁.ren hSig hμ hΓ) ?_
      refine h₂.ren hSig hμ ?_
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ'
      · simp
      · exact List.mem_cons_of_mem _ (hΓ σ hσ')
  | _, _, _, _, _, _, hμ, _, .boxR hlf => .boxR (hlf.renMeta hSig hμ)
  | _, _, μ, _, _, _, hμ, hΓ, .boxL (Φ := Φ) (Q := Q) (τ := τ) hmem h => by
      refine .boxL (hΓ _ hmem) ?_
      have hcomm : renMetaCompType (liftRen μ) (renMetaCompType Nat.succ τ) =
          renMetaCompType Nat.succ (renMetaCompType μ τ) := by
        rw [renMetaCompType_comp, renMetaCompType_comp]; rfl
      rw [← hcomm]
      refine h.ren hSig (hμ.lift (.ctxObj Φ Q)) ?_
      intro σ hσ
      simp only [mem_renMetaCompCtx] at hσ ⊢
      rcases hσ with ⟨σ₀, hσ₀, rfl⟩
      refine ⟨renMetaCompType μ σ₀, hΓ σ₀ hσ₀, ?_⟩
      rw [renMetaCompType_comp, renMetaCompType_comp]; rfl

/-- Computation-context inclusion preserves `CompSeq`. -/
theorem CompSeq.mono {sig : Signature} (hSig : ClosedSig sig) {Δ : MetaCtx}
    {Γ₁ Γ₂ : CompCtx} {τ : CompType} (hsub : ∀ σ ∈ Γ₁, σ ∈ Γ₂)
    (h : CompSeq sig Δ Γ₁ τ) : CompSeq sig Δ Γ₂ τ := by
  simpa [renMetaCompType_id] using
    h.ren hSig (MetaRen.id Δ) (fun σ hσ ↦ by simpa [renMetaCompType_id] using hsub σ hσ)

/-! ## LF and Meta Renaming for Contextual LF Focusing Calculus -/

mutual
  /-- LF context renaming preserves `LFUnif`. -/
  theorem LFUnif.renLF {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ : LFCtx} {ρ : Nat → Nat} {M : Normal} {A : LFType},
        LFRen ρ Ψ₁ Ψ₂ → LFUnif sig Δ Ψ₁ M A →
        LFUnif sig Δ Ψ₂ (renLFNorm ρ M) (renLFType ρ A)
    | _, _, _, _, _, hρ, .piR (A := A) h =>
        .piR (by simpa [renLFEntry] using h.renLF hSig (hρ.lift ⟨.param, A⟩))
    | _, _, ρ, _, _, hρ, .impR (A := A) (B := B) h => by
        apply LFUnif.impR
        have hsh : renLFType (liftRen ρ) (shiftLFType 1 B) = shiftLFType 1 (renLFType ρ B) := by
          simp only [shiftLFType, renLFType_comp]; congr 1
        simpa [renLFEntry, hsh] using h.renLF hSig (hρ.lift ⟨.proof, A⟩)
    | _, _, _, _, _, hρ, .transitionDelta hu hd =>
        .transitionDelta hu (hd.renLF hSig hρ)
    | _, _, _, _, _, hρ, .transitionPsi hl hsp =>
        .transitionPsi (hρ.map_lookup _ _ hl) (hsp.renLF hSig hρ)
    | _, _, ρ, _, _, hρ, .transitionSig hc hsp => by
        have hsp' := hsp.renLF hSig hρ
        rw [(hSig _ _ hc).1 ρ] at hsp'
        exact .transitionSig hc hsp'

  /-- LF context renaming preserves `LFUnifSub`. -/
  theorem LFUnifSub.renLF {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ Φ : LFCtx} {ρ : Nat → Nat} {σ : LFSubst},
        LFRen ρ Ψ₁ Ψ₂ → LFUnifSub sig Δ Ψ₁ σ Φ →
        LFUnifSub sig Δ Ψ₂ (renLFSubst ρ σ) Φ
    | _, _, _, _, _, _, .empty => .empty
    | _, _, _, _, _, hρ, .wk hb hG => .wk (hρ.map_base _ hb) hG
    | _, _, _, ρ, _, hρ, .sub_p (Φ := Φ) (σ := σ) (B := B) hσ hN => by
        refine .sub_p (hσ.renLF hSig hρ) ?_
        have hN' := hN.renLF hSig hρ
        rwa [renLFType_applySubstType] at hN'
    | _, _, _, ρ, _, hρ, .sub_u (Φ := Φ) (σ := σ) (B := B) hσ hM => by
        refine .sub_u (hσ.renLF hSig hρ) ?_
        have hM' := hM.renLF hSig hρ
        rwa [renLFType_applySubstType] at hM'

  /-- LF context renaming preserves `LFFocSpine`. -/
  theorem LFFocSpine.renLF {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ : LFCtx} {ρ : Nat → Nat} {r r_out : Neutral} {A : LFType} {P : Atom},
        LFRen ρ Ψ₁ Ψ₂ → LFFocSpine sig Δ Ψ₁ r A r_out P →
        LFFocSpine sig Δ Ψ₂ (renLFNeut ρ r) (renLFType ρ A) (renLFNeut ρ r_out) (renLFAtom ρ P)
    | _, _, _, _, _, _, _, _, .init => .init
    | _, _, _, _, _, _, _, hρ, .impL hM hB => .impL (hM.renLF hSig hρ) (hB.renLF hSig hρ)
    | _, _, ρ, _, _, _, _, hρ, .piL (A := A) (B := B) (M := M) hM hB => by
        have hM' := hM.renLF hSig hρ
        have hB' := hB.renLF hSig hρ
        have hc0 : RenCompat ρ (liftRen ρ) 0 0 :=
          ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
        have hsub : renLFType ρ (hsubstType A.erase 0 M B) =
            hsubstType (renLFType ρ A).erase 0 (renLFNorm ρ M) (renLFType (liftRen ρ) B) := by
          rw [renLFType_erase]
          exact renLFType_hsubstType_compat hc0 A.erase M B
        rw [hsub] at hB'
        exact .piL hM' hB'

  /-- LF context renaming preserves `LFFocDelta`. -/
  theorem LFFocDelta.renLF {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {U : MetaType} {Ψ₁ Ψ₂ : LFCtx} {ρ : Nat → Nat} {σ : LFSubst} {P : Atom},
        LFRen ρ Ψ₁ Ψ₂ → LFFocDelta sig Δ U Ψ₁ σ P →
        LFFocDelta sig Δ U Ψ₂ (renLFSubst ρ σ) (renLFAtom ρ P)
    | _, _, _, ρ, _, _, hρ, .ctxObj (Φ := Φ) (σ := σ) (Q := Q) hσ hEq => by
        refine .ctxObj (hσ.renLF hSig hρ) ?_
        rw [← renLFAtom_applySubstAtom, hEq]
end

mutual
  /-- Meta-context renaming preserves `LFUnif`. -/
  theorem LFUnif.renMeta {sig : Signature} (hSig : ClosedSig sig)
      {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) :
      ∀ {Ψ : LFCtx} {M : Normal} {A : LFType},
        LFUnif sig Δ₁ Ψ M A →
        LFUnif sig Δ₂ (renMetaLFCtx μ Ψ) (renMetaNorm μ M) (renMetaLFType μ A)
    | _, _, _, .piR h =>
        .piR (by simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons] using h.renMeta hSig hμ)
    | _, _, _, .impR (B := B) h => by
        apply LFUnif.impR
        have hsh : renMetaLFType μ (shiftLFType 1 B) = shiftLFType 1 (renMetaLFType μ B) :=
          (renLFType_renMetaLFType Nat.succ μ B).symm
        simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons, hsh] using h.renMeta hSig hμ
    | _, _, _, .transitionDelta hu hd =>
        .transitionDelta (hμ.map_lookup _ _ hu) (hd.renMeta hSig hμ)
    | Ψ, _, _, .transitionPsi (x := x) hl hsp =>
        .transitionPsi (by rw [LFCtx.lookup_renMeta μ Ψ x, hl]; rfl) (hsp.renMeta hSig hμ)
    | _, _, _, .transitionSig hc hsp => by
        have hsp' := hsp.renMeta hSig hμ
        rw [(hSig _ _ hc).2 μ] at hsp'
        exact .transitionSig hc hsp'

  /-- Meta-context renaming preserves `LFUnifSub`. -/
  theorem LFUnifSub.renMeta {sig : Signature} (hSig : ClosedSig sig)
      {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) :
      ∀ {Ψ Φ : LFCtx} {σ : LFSubst},
        LFUnifSub sig Δ₁ Ψ σ Φ →
        LFUnifSub sig Δ₂ (renMetaLFCtx μ Ψ) (renMetaSubst μ σ) (renMetaLFCtx μ Φ)
    | _, _, _, .empty => .empty
    | Ψ, _, _, .wk (ψ := ψ) (G := G) hb hG => by
        have hb' : (renMetaLFCtx μ Ψ).base = .cvar (μ ψ) := by
          simp [renMetaLFCtx, hb, renMetaLFBase]
        have hG' : MetaCtx.lookup Δ₂ (μ ψ) = some (.schema (renMetaSchema μ G)) := by
          simpa [renMetaType] using hμ.map_lookup _ _ hG
        simpa [renMetaSubst, renMetaLFCtx, LFCtx.ofCVar, renMetaLFBase] using
          LFUnifSub.wk hb' hG'
    | _, _, _, .sub_p (Φ := Φ) (σ := σ) (B := B) hσ hN => by
        refine .sub_p (hσ.renMeta hSig hμ) ?_
        have hN' := hN.renMeta hSig hμ
        rwa [renMetaLFType_applySubstType] at hN'
    | _, _, _, .sub_u (Φ := Φ) (σ := σ) (B := B) hσ hM => by
        refine .sub_u (hσ.renMeta hSig hμ) ?_
        have hM' := hM.renMeta hSig hμ
        rwa [renMetaLFType_applySubstType] at hM'

  /-- Meta-context renaming preserves `LFFocSpine`. -/
  theorem LFFocSpine.renMeta {sig : Signature} (hSig : ClosedSig sig)
      {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) :
      ∀ {Ψ : LFCtx} {r r_out : Neutral} {A : LFType} {P : Atom},
        LFFocSpine sig Δ₁ Ψ r A r_out P →
        LFFocSpine sig Δ₂ (renMetaLFCtx μ Ψ) (renMetaNeut μ r) (renMetaLFType μ A)
          (renMetaNeut μ r_out) (renMetaAtom μ P)
    | _, _, _, _, _, .init => .init
    | _, _, _, _, _, .impL hM hB => .impL (hM.renMeta hSig hμ) (hB.renMeta hSig hμ)
    | _, _, _, _, _, .piL (A := A) (B := B) (M := M) hM hB => by
        have hM' := hM.renMeta hSig hμ
        have hB' := hB.renMeta hSig hμ
        have hsub : renMetaLFType μ (hsubstType A.erase 0 M B) =
            hsubstType (renMetaLFType μ A).erase 0 (renMetaNorm μ M) (renMetaLFType μ B) := by
          rw [renMetaLFType_erase]
          exact renMetaLFType_hsubstType μ A.erase 0 M B
        rw [hsub] at hB'
        exact .piL hM' hB'

  /-- Meta-context renaming preserves `LFFocDelta`. -/
  theorem LFFocDelta.renMeta {sig : Signature} (hSig : ClosedSig sig)
      {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) :
      ∀ {U : MetaType} {Ψ : LFCtx} {σ : LFSubst} {P : Atom},
        LFFocDelta sig Δ₁ U Ψ σ P →
        LFFocDelta sig Δ₂ (renMetaType μ U) (renMetaLFCtx μ Ψ) (renMetaSubst μ σ) (renMetaAtom μ P)
    | _, _, _, _, .ctxObj (Φ := Φ) (σ := σ) (Q := Q) hσ hEq => by
        refine .ctxObj (hσ.renMeta hSig hμ) ?_
        rw [← renMetaAtom_applySubstAtom, hEq]
end

/-! ## Renaming and Monotonicity for Computation Focusing Calculus -/

mutual
  /-- Meta-context renaming and computation-context inclusion preserve `CompUnifR`. -/
  theorem CompUnifR.ren {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ₁ : MetaCtx} {Γ₁ : CompCtx} {τ : CompType},
        CompUnifR sig Δ₁ Γ₁ τ →
        ∀ {Δ₂ : MetaCtx} {μ : Nat → Nat} {Γ₂ : CompCtx},
          MetaRen μ Δ₁ Δ₂ →
          (∀ σ ∈ Γ₁, renMetaCompType μ σ ∈ Γ₂) →
          CompUnifR sig Δ₂ Γ₂ (renMetaCompType μ τ)
    | _, _, _, .impR h, _, _, _, hμ, hΓ => by
        apply CompUnifR.impR
        refine h.ren hSig hμ ?_
        intro σ hσ
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · simp
        · exact List.mem_cons_of_mem _ (hΓ σ hσ')
    | _, _, _, .piBoxR (U := U) h, _, μ, _, hμ, hΓ => by
        apply CompUnifR.piBoxR
        refine h.ren hSig (hμ.lift U) ?_
        intro σ hσ
        simp only [renMetaCompCtx, List.mem_map] at hσ ⊢
        rcases hσ with ⟨σ₀, hσ₀, rfl⟩
        refine ⟨renMetaCompType μ σ₀, hΓ σ₀ hσ₀, ?_⟩
        rw [renMetaCompType_comp, renMetaCompType_comp]; rfl
    | _, _, _, .leftToRight (Ψ := Ψ) (P := P) h, Δ₂, μ, Γ₂, hμ, hΓ => by
        apply CompUnifR.leftToRight
        apply compUnifL_iff_unboxed.mpr
        have hμ' : MetaRen ((· + boxCount Γ₂) ∘ μ) _ (negD Δ₂ Γ₂) :=
          (negD_embed Δ₂ Γ₂).comp hμ
        have hres := h.renToEmpty hSig hμ' (fun _ h ↦ (List.not_mem_nil h).elim)
          (fun σ hσ hnb ↦ by
            apply (mem_posG_iff (Γ := Γ₂)).mpr
            refine ⟨renMetaCompType μ σ, hΓ σ hσ, by simpa using hnb, ?_⟩
            simp [shiftMetaCompType, renMetaCompType_comp])
          (fun Φ Q hbox ↦ by
            rcases negD_lookup_of_box_mem (Δ := Δ₂) (hΓ _ hbox) with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            simpa [shiftMetaLFCtx, shiftMetaAtom, renMetaLFCtx_comp, renMetaAtom_comp] using hk)
        simpa [posG, shiftMetaLFCtx, shiftMetaAtom, renMetaLFCtx_comp, renMetaAtom_comp] using hres

  /-- General structural renaming for `CompUnifL` targeting an already-unboxed context
  `Δ₂; Γ₂ ≫ ·`. -/
  theorem CompUnifL.renToEmpty {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ₁ : MetaCtx} {Γ₁ Γ₁' : CompCtx} {Ψ : LFCtx} {P : Atom},
        CompUnifL sig Δ₁ Γ₁ Γ₁' Ψ P →
        ∀ {Δ₂ : MetaCtx} {μ : Nat → Nat} {Γ₂ : CompCtx},
          MetaRen μ Δ₁ Δ₂ →
          (∀ σ ∈ Γ₁, renMetaCompType μ σ ∈ Γ₂) →
          (∀ σ ∈ Γ₁', σ.isBox = false → renMetaCompType μ σ ∈ Γ₂) →
          (∀ Φ Q, .box Φ Q ∈ Γ₁' →
            ∃ k, MetaCtx.lookup Δ₂ k = some (.ctxObj (renMetaLFCtx μ Φ) (renMetaAtom μ Q))) →
          CompUnifL sig Δ₂ Γ₂ [] (renMetaLFCtx μ Ψ) (renMetaAtom μ P)
    | _, _, _, _, _, .boxL (Φ := Φ) (Q := Q) h, Δ₂, μ, _, hμ, hL, hRnb, hRbox => by
        rcases hRbox Φ Q (by simp) with ⟨k, hk⟩
        have hμ' : MetaRen ((fun | 0 => k | i + 1 => i) ∘ liftRen μ) (.ctxObj Φ Q :: _) Δ₂ :=
          (MetaRen.contract hk).comp (hμ.lift (.ctxObj Φ Q))
        have hcomp : ((fun | 0 => k | i + 1 => i) ∘ liftRen μ) ∘ Nat.succ = μ := by
          funext i; rfl
        have hres := h.renToEmpty hSig hμ'
          (fun σ hσ ↦ by
            simp only [renMetaCompCtx, List.mem_map] at hσ
            rcases hσ with ⟨σ₀, hσ₀, rfl⟩
            rw [renMetaCompType_comp, hcomp]
            exact hL σ₀ hσ₀)
          (fun σ hσ hnb ↦ by
            simp only [renMetaCompCtx, List.mem_map] at hσ
            rcases hσ with ⟨σ₀, hσ₀, rfl⟩
            rw [renMetaCompType_comp, hcomp]
            exact hRnb σ₀ (by simp [hσ₀]) (by simpa using hnb))
          (fun Φ' Q' hbox ↦ by
            simp only [renMetaCompCtx, List.mem_map] at hbox
            rcases hbox with ⟨σ₀, hσ₀, hEq⟩
            cases σ₀ with
            | box Φ₀ Q₀ =>
              injection hEq with hΦ hQ
              subst hΦ; subst hQ
              rcases hRbox Φ₀ Q₀ (by simp [hσ₀]) with ⟨k', hk'⟩
              refine ⟨k', ?_⟩
              simpa [renMetaLFCtx_comp, renMetaAtom_comp, hcomp] using hk'
            | arr _ _ => exact nomatch hEq
            | piBox _ _ => exact nomatch hEq)
        simpa [shiftMetaLFCtx, shiftMetaAtom, renMetaLFCtx_comp, renMetaAtom_comp, hcomp] using hres
    | _, _, _, _, _, .shift (τ := τ) hnb h, _, _, _, hμ, hL, hRnb, hRbox =>
        h.renToEmpty hSig hμ
          (fun σ hσ ↦ by
            rcases List.mem_cons.mp hσ with rfl | hσ'
            · exact hRnb σ (by simp) hnb
            · exact hL σ hσ')
          (fun σ hσ hnb' ↦ hRnb σ (by simp [hσ]) hnb')
          (fun Φ Q hbox ↦ hRbox Φ Q (by simp [hbox]))
    | _, _, _, _, _, .level hlf, _, _, _, hμ, _, _, _ => .level (hlf.renMeta hSig hμ)
    | _, _, _, _, _, .focusToUniform hmem hf, _, _, _, hμ, hL, _, _ =>
        .focusToUniform (hL _ hmem) (hf.ren hSig hμ hL)

  /-- Meta-context renaming and computation-context inclusion preserve `CompFocus`. -/
  theorem CompFocus.ren {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ₁ : MetaCtx} {Γ₁ : CompCtx} {τ : CompType} {Ψ : LFCtx} {P : Atom},
        CompFocus sig Δ₁ Γ₁ τ Ψ P →
        ∀ {Δ₂ : MetaCtx} {μ : Nat → Nat} {Γ₂ : CompCtx},
          MetaRen μ Δ₁ Δ₂ →
          (∀ σ ∈ Γ₁, renMetaCompType μ σ ∈ Γ₂) →
          CompFocus sig Δ₂ Γ₂ (renMetaCompType μ τ) (renMetaLFCtx μ Ψ) (renMetaAtom μ P)
    | _, _, _, _, _, .piBoxL (U := U) (τ := τ) (C := C) hC hf, _, μ, _, hμ, hΓ => by
        refine .piBoxL (hC.renMeta hSig hμ) ?_
        have hsub := renMetaCompType_applyMetaSubst μ C U τ
        rw [← hsub]
        exact hf.ren hSig hμ hΓ
    | _, _, _, _, _, .impL hR hf, _, _, _, hμ, hΓ =>
        .impL (hR.ren hSig hμ hΓ) (hf.ren hSig hμ hΓ)
    | _, _, _, _, _, .blur (Φ := Φ) (Q := Q) h, Δ₂, μ, Γ₂, hμ, hΓ => by
        apply CompFocus.blur
        apply compUnifL_iff_unboxed.mpr
        let Γ₂' : CompCtx := .box (renMetaLFCtx μ Φ) (renMetaAtom μ Q) :: Γ₂
        have hμ' : MetaRen ((· + boxCount Γ₂') ∘ μ) _ (negD Δ₂ Γ₂') :=
          (negD_embed Δ₂ Γ₂').comp hμ
        have hres := h.renToEmpty hSig hμ' (fun _ h ↦ (List.not_mem_nil h).elim)
          (fun σ hσ hnb ↦ by
            rcases List.mem_cons.mp hσ with rfl | hσ'
            · simp [CompType.isBox] at hnb
            · apply (mem_posG_iff (Γ := Γ₂')).mpr
              refine ⟨renMetaCompType μ σ, by simp [Γ₂', hΓ σ hσ'], by simpa using hnb, ?_⟩
              simp [shiftMetaCompType, renMetaCompType_comp])
          (fun Φ' Q' hbox ↦ by
            have hmem₂ : .box (renMetaLFCtx μ Φ') (renMetaAtom μ Q') ∈ Γ₂' := by
              rcases List.mem_cons.mp hbox with hEq | hbox'
              · injection hEq with h1 h2; subst h1; subst h2; simp [Γ₂']
              · exact List.mem_cons_of_mem _ (hΓ _ hbox')
            rcases negD_lookup_of_box_mem (Δ := Δ₂) hmem₂ with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            simpa [shiftMetaLFCtx, shiftMetaAtom, renMetaLFCtx_comp, renMetaAtom_comp] using hk)
        simpa [posG, Γ₂', shiftMetaLFCtx, shiftMetaAtom, renMetaLFCtx_comp, renMetaAtom_comp]
          using hres
end

/-- Computation-context inclusion preserves `CompUnifR`. -/
theorem CompUnifR.mono {sig : Signature} (hSig : ClosedSig sig) {Δ : MetaCtx}
    {Γ₁ Γ₂ : CompCtx} {τ : CompType} (hsub : ∀ σ ∈ Γ₁, σ ∈ Γ₂)
    (h : CompUnifR sig Δ Γ₁ τ) : CompUnifR sig Δ Γ₂ τ := by
  simpa [renMetaCompType_id] using
    h.ren hSig (MetaRen.id Δ) (fun σ hσ ↦ by simpa [renMetaCompType_id] using hsub σ hσ)

/-- Computation-context inclusion preserves `CompUnifL` at empty right zone `Γ' = []`. -/
theorem CompUnifL.monoEmpty {sig : Signature} (hSig : ClosedSig sig) {Δ : MetaCtx}
    {Γ₁ Γ₂ : CompCtx} {Ψ : LFCtx} {P : Atom} (hsub : ∀ σ ∈ Γ₁, σ ∈ Γ₂)
    (h : CompUnifL sig Δ Γ₁ [] Ψ P) : CompUnifL sig Δ Γ₂ [] Ψ P := by
  simpa [renMetaLFCtx_id, renMetaAtom_id] using
    h.renToEmpty hSig (MetaRen.id Δ)
      (fun σ hσ ↦ by simpa [renMetaCompType_id] using hsub σ hσ)
      (fun _ h _ ↦ (List.not_mem_nil h).elim) (fun _ _ h ↦ (List.not_mem_nil h).elim)

/-- Computation-context inclusion preserves `CompFocus`. -/
theorem CompFocus.mono {sig : Signature} (hSig : ClosedSig sig) {Δ : MetaCtx}
    {Γ₁ Γ₂ : CompCtx} {τ : CompType} {Ψ : LFCtx} {P : Atom}
    (hsub : ∀ σ ∈ Γ₁, σ ∈ Γ₂) (h : CompFocus sig Δ Γ₁ τ Ψ P) :
    CompFocus sig Δ Γ₂ τ Ψ P := by
  simpa [renMetaCompType_id, renMetaLFCtx_id, renMetaAtom_id] using
    h.ren hSig (MetaRen.id Δ) (fun σ hσ ↦ by simpa [renMetaCompType_id] using hsub σ hσ)

/-! ## Typing Soundness of Contextual LF Focusing -/

mutual
  /-- Every uniform LF proof checks in the bidirectional LF typing calculus. -/
  theorem LFUnif.toCheck {sig : Signature} {Δ : MetaCtx} :
      ∀ {Ψ : LFCtx} {M : Normal} {A : LFType},
        LFUnif sig Δ Ψ M A → LFCheck sig Δ Ψ M A
    | _, _, _, .piR h => .lam_pi h.toCheck
    | _, _, _, .impR h => .lam_imp h.toCheck
    | _, _, _, .transitionDelta hu hd => .neut (hd.toInfer hu)
    | _, _, _, .transitionPsi hl hsp => .neut (hsp.toInfer (.var hl))
    | _, _, _, .transitionSig hc hsp => .neut (hsp.toInfer (.const hc))

  /-- Every uniform LF substitution proof checks in `LFSubstCheck`. -/
  theorem LFUnifSub.toCheck {sig : Signature} {Δ : MetaCtx} :
      ∀ {Ψ Φ : LFCtx} {σ : LFSubst},
        LFUnifSub sig Δ Ψ σ Φ → LFSubstCheck sig Δ Ψ σ Φ
    | _, _, _, .empty => .empty
    | _, _, _, .wk hb hG => .wk hb hG
    | _, _, _, .sub_p hσ hN => .cons hσ.toCheck hN.toCheck
    | _, _, _, .sub_u hσ hM => .cons hσ.toCheck hM

  /-- Every focused LF spine proof yields a neutral inference from an inferred head. -/
  theorem LFFocSpine.toInfer {sig : Signature} {Δ : MetaCtx} :
      ∀ {Ψ : LFCtx} {r r_out : Neutral} {A : LFType} {P : Atom},
        LFFocSpine sig Δ Ψ r A r_out P → LFInfer sig Δ Ψ r A →
        LFInfer sig Δ Ψ r_out (.atom P)
    | _, _, _, _, _, .init, hr => hr
    | _, _, _, _, _, .impL hM hB, hr => hB.toInfer (.app_imp hr hM.toCheck)
    | _, _, _, _, _, .piL hM hB, hr => hB.toInfer (.app_pi hr hM)

  /-- Every focused meta-assumption proof yields a neutral inference for `u[σ]`. -/
  theorem LFFocDelta.toInfer {sig : Signature} {Δ : MetaCtx} :
      ∀ {U : MetaType} {Ψ : LFCtx} {σ : LFSubst} {P : Atom} {u : Nat},
        LFFocDelta sig Δ U Ψ σ P → MetaCtx.lookup Δ u = some U →
        LFInfer sig Δ Ψ (.mvar u σ) (.atom P)
    | _, _, _, _, _, .ctxObj hσ hEq, hu => by
        subst hEq
        exact .mvar hu hσ.toCheck
end

end Papers.arxiv_2311_10439
