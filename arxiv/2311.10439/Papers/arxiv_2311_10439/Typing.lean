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

public import Papers.arxiv_2311_10439.MetaSubst

/-!
# Bidirectional Contextual LF and Meta-Object Typing

This module defines the bidirectional canonical LF typing judgments (`LFInfer`, `LFCheck`,
`LFSubstCheck`), context-schema checking (`CtxSchemaCheck`), and meta-object checking
(`MetaCheck`, written `Δ ⊩ C ⇐ U` in `main.tex:690, 799`), together with signature closedness
(`ClosedSig`), LF/meta renaming preservation, neutral substitution preservation, canonicality
extraction, and typing of `etaExpand`, `idSubst`, and `idMetaTerm`.
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Closed LF Signatures -/

/-- A global LF signature `Σ` is closed if every declared constant type has no free LF variables
and no free meta-variables (reflecting `·; · ⊢ A type` in LF). -/
@[expose] def ClosedSig (sig : Signature) : Prop :=
  ∀ c A, sig.constTy c = some A →
    (∀ ρ, renLFType ρ A = A) ∧ (∀ μ, renMetaLFType μ A = A)

/-- The empty global signature is closed. -/
theorem closedSig_empty : ClosedSig Signature.empty :=
  fun _ _ h ↦ nomatch h

/-- Closed signature types are invariant under neutral substitution. -/
theorem ClosedSig.nsubst_eq {sig : Signature} (hSig : ClosedSig sig) {c : Nat} {A : LFType}
    (hc : sig.constTy c = some A) (k : Nat) (r₀ : Neutral) :
    nsubstType k r₀ A = A := by
  have hsh := (hSig c A hc).1 (shiftAt k)
  calc
    nsubstType k r₀ A = nsubstType k r₀ (renLFType (shiftAt k) A) := by rw [hsh]
    _ = A := nsubstType_shiftAt k r₀ A

mutual
  private theorem canonNeut_closed {sig : Signature} :
      ∀ {Γs : List SimpleTy} {r : Neutral} {β : SimpleTy},
        CanonNeut sig [] .empty Γs r β →
        (∀ ρ, renLFNeut (liftRenN Γs.length ρ) r = r) ∧ (∀ μ, renMetaNeut μ r = r)
    | Γs, _, _, .var (i := i) hi => by
        have hlt : i < Γs.length := (List.getElem?_eq_some_iff.mp hi).1
        exact ⟨fun ρ ↦ by simp [renLFNeut, liftRenN_lt ρ hlt], fun _ ↦ rfl⟩
    | _, _, _, .const _ => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | _, _, _, .app hr hn => by
        have ⟨h1, h2⟩ := canonNeut_closed hr
        have ⟨h3, h4⟩ := canonNorm_closed hn
        exact ⟨fun ρ ↦ by simp [renLFNeut, h1 ρ, h3 ρ], fun μ ↦ by simp [renMetaNeut, h2 μ, h4 μ]⟩
    | _, _, _, .mvar hl _ => by simp [MetaCtx.lookup] at hl

  private theorem canonNorm_closed {sig : Signature} :
      ∀ {Γs : List SimpleTy} {m : Normal} {β : SimpleTy},
        CanonNorm sig [] .empty Γs m β →
        (∀ ρ, renLFNorm (liftRenN Γs.length ρ) m = m) ∧ (∀ μ, renMetaNorm μ m = m)
    | _, _, _, .neut hr => by
        have ⟨h1, h2⟩ := canonNeut_closed hr
        exact ⟨fun ρ ↦ by simp [renLFNorm, h1 ρ], fun μ ↦ by simp [renMetaNorm, h2 μ]⟩
    | Γs, _, _, .lam hm => by
        have ⟨h1, h2⟩ := canonNorm_closed hm
        exact ⟨fun ρ ↦ by simpa [renLFNorm, liftRenN] using h1 ρ,
          fun μ ↦ by simp [renMetaNorm, h2 μ]⟩
end

private theorem canonArgs_closed {sig : Signature} :
    ∀ {Γs : List SimpleTy} {ms : List Normal} {sks : List SimpleTy},
      CanonArgs sig [] .empty Γs ms sks →
      (∀ ρ, ms.map (renLFNorm (liftRenN Γs.length ρ)) = ms) ∧
        (∀ μ, ms.map (renMetaNorm μ) = ms)
  | _, [], [], _ => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | _, _ :: _, _ :: _, ⟨hm, hms⟩ => by
      have ⟨h1, h2⟩ := canonNorm_closed hm
      have ⟨h3, h4⟩ := canonArgs_closed hms
      exact ⟨fun ρ ↦ by simp [h1 ρ, h3 ρ], fun μ ↦ by simp [h2 μ, h4 μ]⟩

private theorem canonType_closed {sig : Signature} :
    ∀ {A : LFType} {Γs : List SimpleTy},
      CanonType sig [] .empty Γs A →
      (∀ ρ, renLFType (liftRenN Γs.length ρ) A = A) ∧ (∀ μ, renMetaLFType μ A = A)
  | .atom ⟨_, _⟩, _, h => by
      have ⟨h1, h2⟩ := canonArgs_closed h
      exact ⟨fun ρ ↦ by simp [h1 ρ], fun μ ↦ by simp [h2 μ]⟩
  | .imp _ _, _, ⟨ha, hc⟩ => by
      have ⟨h1, h2⟩ := canonType_closed ha
      have ⟨h3, h4⟩ := canonType_closed hc
      exact ⟨fun ρ ↦ by simp [h1 ρ, h3 ρ], fun μ ↦ by simp [h2 μ, h4 μ]⟩
  | .pi _ _, _, ⟨ha, hc⟩ => by
      have ⟨h1, h2⟩ := canonType_closed ha
      have ⟨h3, h4⟩ := canonType_closed hc
      exact ⟨fun ρ ↦ by simpa [liftRenN_succ_eq] using And.intro (h1 ρ) (h3 ρ),
        fun μ ↦ by simp [h2 μ, h4 μ]⟩

/-- Every canonical LF signature is closed. -/
theorem CanonSig.toClosedSig {sig : Signature} (hSig : CanonSig sig) : ClosedSig sig := by
  intro c A hc
  have ⟨h1, h2⟩ := canonType_closed (hSig c A hc)
  exact ⟨fun ρ ↦ by simpa using h1 ρ, h2⟩

/-! ## Bidirectional Canonical LF Typing (`LFInfer`, `LFCheck`, `LFSubstCheck`) -/

mutual
  /-- Neutral LF typing inference `Δ; Ψ ⊢ R ⇒ A`. -/
  inductive LFInfer (sig : Signature) (Δ : MetaCtx) :
      LFCtx → Neutral → LFType → Prop where
    | var {Ψ : LFCtx} {x : Nat} {k : EntryKind} {A : LFType} :
        Ψ.lookup x = some ⟨k, A⟩ →
        LFInfer sig Δ Ψ (.var x) A
    | const {Ψ : LFCtx} {c : Nat} {A : LFType} :
        sig.constTy c = some A →
        LFInfer sig Δ Ψ (.const c) A
    | app_imp {Ψ : LFCtx} {r : Neutral} {m : Normal} {A B : LFType} :
        LFInfer sig Δ Ψ r (.imp A B) →
        LFCheck sig Δ Ψ m A →
        LFInfer sig Δ Ψ (.app r m) B
    | app_pi {Ψ : LFCtx} {r : Neutral} {m : Normal} {A B : LFType} :
        LFInfer sig Δ Ψ r (.pi A B) →
        LFCheck sig Δ Ψ m A →
        LFInfer sig Δ Ψ (.app r m) (hsubstType A.erase 0 m B)
    | mvar {Ψ Φ : LFCtx} {u : Nat} {σ : LFSubst} {P : Atom} :
        MetaCtx.lookup Δ u = some (.ctxObj Φ P) →
        LFSubstCheck sig Δ Ψ σ Φ →
        LFInfer sig Δ Ψ (.mvar u σ) (.atom (applySubstAtom Φ σ P))

  /-- Normal LF typing check `Δ; Ψ ⊢ M ⇐ A` (`main.tex:632, 653, 756, 764`). -/
  inductive LFCheck (sig : Signature) (Δ : MetaCtx) :
      LFCtx → Normal → LFType → Prop where
    | neut {Ψ : LFCtx} {r : Neutral} {P : Atom} :
        LFInfer sig Δ Ψ r (.atom P) →
        LFCheck sig Δ Ψ (.neut r) (.atom P)
    | lam_imp {Ψ : LFCtx} {m : Normal} {A B : LFType} :
        LFCheck sig Δ (Ψ.cons ⟨.proof, A⟩) m (shiftLFType 1 B) →
        LFCheck sig Δ Ψ (.lam m) (.imp A B)
    | lam_pi {Ψ : LFCtx} {m : Normal} {A B : LFType} :
        LFCheck sig Δ (Ψ.cons ⟨.param, A⟩) m B →
        LFCheck sig Δ Ψ (.lam m) (.pi A B)

  /-- Simultaneous LF substitution typing check `Δ; Ψ ⊢ σ ⇐ Φ`. -/
  inductive LFSubstCheck (sig : Signature) (Δ : MetaCtx) :
      LFCtx → LFSubst → LFCtx → Prop where
    | empty {Ψ : LFCtx} :
        LFSubstCheck sig Δ Ψ .empty LFCtx.empty
    | wk {Ψ : LFCtx} {ψ : Nat} {G : ContextSchema} :
        Ψ.base = .cvar ψ →
        MetaCtx.lookup Δ ψ = some (.schema G) →
        LFSubstCheck sig Δ Ψ (.wk ψ) (LFCtx.ofCVar ψ)
    | cons {Ψ Φ : LFCtx} {σ : LFSubst} {m : Normal} {k : EntryKind} {B : LFType} :
        LFSubstCheck sig Δ Ψ σ Φ →
        LFCheck sig Δ Ψ m (applySubstType Φ σ B) →
        LFSubstCheck sig Δ Ψ (.snoc σ m) (Φ.cons ⟨k, B⟩)
end

/-! ## Context Schema and Meta-Object Checking (`Δ ⊩ C ⇐ U`) -/

/-- Hereditary substitution into the remaining existential types of a schema element,
shifting `m` by `1` under each newly traversed existential binder. -/
@[expose] def hsubstSchemaExts (α : SimpleTy) (k : Nat) (m : Normal) :
    List LFType → List LFType
  | [] => []
  | a :: rest =>
      hsubstType α k m a :: hsubstSchemaExts α (k + 1) (renLFNorm Nat.succ m) rest

/-- Meta renaming commutes with `hsubstSchemaExts`. -/
theorem renMetaSchemaExts_hsubstSchemaExts (μ : Nat → Nat) (α : SimpleTy) :
    ∀ (k : Nat) (m : Normal) (rest : List LFType),
      (hsubstSchemaExts α k m rest).map (renMetaLFType μ) =
        hsubstSchemaExts α k (renMetaNorm μ m) (rest.map (renMetaLFType μ))
  | _, _, [] => rfl
  | k, m, a :: rest => by
      simp [hsubstSchemaExts, renMetaLFType_hsubstType,
        renMetaSchemaExts_hsubstSchemaExts μ α (k + 1) (renLFNorm Nat.succ m) rest,
        renLFNorm_renMetaNorm]

/-- Witness that LF type `B` is a well-typed instance of schema element `∃ (x⃗:Aₒ). body`
in context `Δ; Ψ`. -/
inductive SchemaElemInst (sig : Signature) (Δ : MetaCtx) (Ψ : LFCtx) :
    List LFType → LFType → LFType → Prop where
  | nil {body : LFType} :
      SchemaElemInst sig Δ Ψ [] body body
  | cons {a : LFType} {rest : List LFType} {body B : LFType} {m : Normal} :
      LFCheck sig Δ Ψ m a →
      SchemaElemInst sig Δ Ψ
        (hsubstSchemaExts a.erase 0 m rest)
        (hsubstType a.erase rest.length (renLFNorm (· + rest.length) m) body) B →
      SchemaElemInst sig Δ Ψ (a :: rest) body B

/-- Context schema checking judgment `Δ ⊩ Ψ ⇐ G` (`main.tex:484-497`). -/
inductive CtxSchemaCheck (sig : Signature) (Δ : MetaCtx) :
    LFCtx → ContextSchema → Prop where
  | empty {G : ContextSchema} :
      CtxSchemaCheck sig Δ LFCtx.empty G
  | cvar {ψ : Nat} {G : ContextSchema} :
      MetaCtx.lookup Δ ψ = some (.schema G) →
      CtxSchemaCheck sig Δ (LFCtx.ofCVar ψ) G
  | cons {Ψ : LFCtx} {G : ContextSchema} {se : SchemaElem} {k : EntryKind} {B : LFType} :
      CtxSchemaCheck sig Δ Ψ G →
      se ∈ G →
      SchemaElemInst sig Δ Ψ se.existentials se.body B →
      CtxSchemaCheck sig Δ (Ψ.cons ⟨k, B⟩) G

/-- Meta-object typing check `Δ ⊩ C ⇐ U` (`main.tex:690, 799`). -/
inductive MetaCheck (sig : Signature) (Δ : MetaCtx) : MetaTerm → MetaType → Prop where
  | ctxObj {Φ : LFCtx} {Ψhat : ErasedCtx} {r : Neutral} {P : Atom} :
      Ψhat = Φ.eraseCtx →
      LFInfer sig Δ Φ r (.atom P) →
      MetaCheck sig Δ (.ctxObj Ψhat r) (.ctxObj Φ P)
  | schema {Ψ : LFCtx} {G : ContextSchema} :
      CtxSchemaCheck sig Δ Ψ G →
      MetaCheck sig Δ (.ctx Ψ) (.schema G)

/-! ## LF and Meta Renaming Preservation for Typing -/

mutual
  /-- LF context renaming preserves neutral LF typing inference. -/
  theorem LFInfer.renLF {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ : LFCtx} {ρ : Nat → Nat} {r : Neutral} {A : LFType},
        LFRen ρ Ψ₁ Ψ₂ → LFInfer sig Δ Ψ₁ r A →
        LFInfer sig Δ Ψ₂ (renLFNeut ρ r) (renLFType ρ A)
    | _, _, _, _, _, hρ, .var hl => .var (hρ.map_lookup _ _ hl)
    | _, _, ρ, _, _, _, .const hc => by
        rw [(hSig _ _ hc).1 ρ]
        exact .const hc
    | _, _, _, _, _, hρ, .app_imp hr hm => .app_imp (hr.renLF hSig hρ) (hm.renLF hSig hρ)
    | _, _, ρ, _, _, hρ, .app_pi (A := A) (B := B) (m := m) hr hm => by
        have hr' := hr.renLF hSig hρ
        have hm' := hm.renLF hSig hρ
        have hc0 : RenCompat ρ (liftRen ρ) 0 0 :=
          ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun i hi ↦ by
              cases i with
              | zero => omega
              | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
        have hsub : renLFType ρ (hsubstType A.erase 0 m B) =
            hsubstType (renLFType ρ A).erase 0 (renLFNorm ρ m) (renLFType (liftRen ρ) B) := by
          rw [renLFType_erase]
          exact renLFType_hsubstType_compat hc0 A.erase m B
        rw [hsub]
        exact .app_pi hr' hm'
    | _, _, ρ, _, _, hρ, .mvar (Φ := Φ) (σ := σ) (P := P) hu hσ => by
        have hσ' := hσ.renLF hSig hρ
        have heq : renLFType ρ (.atom (applySubstAtom Φ σ P)) =
            .atom (applySubstAtom Φ (renLFSubst ρ σ) P) := by
          simp [renLFType, renLFAtom_applySubstAtom]
        rw [heq]
        exact .mvar hu hσ'

  /-- LF context renaming preserves normal LF typing checks. -/
  theorem LFCheck.renLF {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ : LFCtx} {ρ : Nat → Nat} {m : Normal} {A : LFType},
        LFRen ρ Ψ₁ Ψ₂ → LFCheck sig Δ Ψ₁ m A →
        LFCheck sig Δ Ψ₂ (renLFNorm ρ m) (renLFType ρ A)
    | _, _, _, _, _, hρ, .neut hr => .neut (hr.renLF hSig hρ)
    | _, _, ρ, _, _, hρ, .lam_imp (A := A) (B := B) hm => by
        apply LFCheck.lam_imp
        have hstep := hm.renLF hSig (hρ.lift ⟨.proof, A⟩)
        have hsh : renLFType (liftRen ρ) (shiftLFType 1 B) = shiftLFType 1 (renLFType ρ B) := by
          simp only [shiftLFType, renLFType_comp]
          congr 1
        simpa [renLFEntry, hsh] using hstep
    | _, _, _, _, _, hρ, .lam_pi (A := A) hm =>
        .lam_pi (by simpa [renLFEntry] using hm.renLF hSig (hρ.lift ⟨.param, A⟩))

  /-- LF context renaming preserves LF substitution typing checks. -/
  theorem LFSubstCheck.renLF {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ Φ : LFCtx} {ρ : Nat → Nat} {σ : LFSubst},
        LFRen ρ Ψ₁ Ψ₂ → LFSubstCheck sig Δ Ψ₁ σ Φ →
        LFSubstCheck sig Δ Ψ₂ (renLFSubst ρ σ) Φ
    | _, _, _, _, _, _, .empty => .empty
    | _, _, _, _, _, hρ, .wk hb hG => .wk (hρ.map_base _ hb) hG
    | _, _, _, ρ, _, hρ, .cons (Φ := Φ) (σ := σ) (B := B) hσ hm => by
        refine .cons (hσ.renLF hSig hρ) ?_
        have hm' := hm.renLF hSig hρ
        rwa [renLFType_applySubstType] at hm'
end

mutual
  /-- Meta-context renaming preserves neutral LF typing inference. -/
  theorem LFInfer.renMeta {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} {Ψ : LFCtx} {r : Neutral} {A : LFType},
        MetaRen μ Δ₁ Δ₂ → LFInfer sig Δ₁ Ψ r A →
        LFInfer sig Δ₂ (renMetaLFCtx μ Ψ) (renMetaNeut μ r) (renMetaLFType μ A)
    | _, _, μ, Ψ, _, _, _, .var (x := x) hl => .var (by
        rw [LFCtx.lookup_renMeta μ Ψ x, hl]
        rfl)
    | _, _, μ, _, _, _, _, .const hc => by
        rw [(hSig _ _ hc).2 μ]
        exact .const hc
    | _, _, _, _, _, _, hμ, .app_imp hr hm => .app_imp (hr.renMeta hSig hμ) (hm.renMeta hSig hμ)
    | _, _, μ, _, _, _, hμ, .app_pi (A := A) (B := B) (m := m) hr hm => by
        have hr' := hr.renMeta hSig hμ
        have hm' := hm.renMeta hSig hμ
        have hsub : renMetaLFType μ (hsubstType A.erase 0 m B) =
            hsubstType (renMetaLFType μ A).erase 0 (renMetaNorm μ m) (renMetaLFType μ B) := by
          rw [renMetaLFType_erase]
          exact renMetaLFType_hsubstType μ A.erase 0 m B
        rw [hsub]
        exact .app_pi hr' hm'
    | _, _, μ, _, _, _, hμ, .mvar (Φ := Φ) (σ := σ) (P := P) hu hσ => by
        have hu' := hμ.map_lookup _ _ hu
        have hσ' := hσ.renMeta hSig hμ
        have heq : renMetaLFType μ (.atom (applySubstAtom Φ σ P)) =
            .atom (applySubstAtom (renMetaLFCtx μ Φ) (renMetaSubst μ σ) (renMetaAtom μ P)) := by
          simp [renMetaLFType, renMetaAtom_applySubstAtom]
        rw [heq]
        exact .mvar (by simpa [renMetaType] using hu') hσ'

  /-- Meta-context renaming preserves normal LF typing checks. -/
  theorem LFCheck.renMeta {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} {Ψ : LFCtx} {m : Normal} {A : LFType},
        MetaRen μ Δ₁ Δ₂ → LFCheck sig Δ₁ Ψ m A →
        LFCheck sig Δ₂ (renMetaLFCtx μ Ψ) (renMetaNorm μ m) (renMetaLFType μ A)
    | _, _, _, _, _, _, hμ, .neut hr => .neut (hr.renMeta hSig hμ)
    | _, _, μ, _, _, _, hμ, .lam_imp (B := B) hm => by
        apply LFCheck.lam_imp
        have hstep := hm.renMeta hSig hμ
        have hsh : renMetaLFType μ (shiftLFType 1 B) = shiftLFType 1 (renMetaLFType μ B) :=
          (renLFType_renMetaLFType Nat.succ μ B).symm
        simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons, hsh] using hstep
    | _, _, _, _, _, _, hμ, .lam_pi hm =>
        .lam_pi (by simpa [renMetaLFCtx, renMetaLFEntry, LFCtx.cons] using hm.renMeta hSig hμ)

  /-- Meta-context renaming preserves LF substitution typing checks. -/
  theorem LFSubstCheck.renMeta {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} {Ψ Φ : LFCtx} {σ : LFSubst},
        MetaRen μ Δ₁ Δ₂ → LFSubstCheck sig Δ₁ Ψ σ Φ →
        LFSubstCheck sig Δ₂ (renMetaLFCtx μ Ψ) (renMetaSubst μ σ) (renMetaLFCtx μ Φ)
    | _, _, _, _, _, _, _, .empty => .empty
    | _, Δ₂, μ, Ψ, _, _, hμ, .wk (ψ := ψ) (G := G) hb hG => by
        have hb' : (renMetaLFCtx μ Ψ).base = .cvar (μ ψ) := by
          simp [renMetaLFCtx, hb, renMetaLFBase]
        have hG' : MetaCtx.lookup Δ₂ (μ ψ) = some (.schema (renMetaSchema μ G)) := by
          simpa [renMetaType] using hμ.map_lookup _ _ hG
        simpa [renMetaSubst, renMetaLFCtx, LFCtx.ofCVar, renMetaLFBase] using
          LFSubstCheck.wk hb' hG'
    | _, _, μ, _, _, _, hμ, .cons (Φ := Φ) (σ := σ) (B := B) hσ hm => by
        refine .cons (hσ.renMeta hSig hμ) ?_
        have hm' := hm.renMeta hSig hμ
        rwa [renMetaLFType_applySubstType] at hm'
end

/-- Meta-context renaming preserves schema-element instantiation. -/
theorem SchemaElemInst.renMeta {sig : Signature} (hSig : ClosedSig sig)
    {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) {Ψ : LFCtx} :
    ∀ {exts : List LFType} {body B : LFType},
      SchemaElemInst sig Δ₁ Ψ exts body B →
      SchemaElemInst sig Δ₂ (renMetaLFCtx μ Ψ) (exts.map (renMetaLFType μ))
        (renMetaLFType μ body) (renMetaLFType μ B)
  | _, _, _, .nil => .nil
  | _, _, _, .cons (a := a) (rest := rest) (body := body) (m := m) hm hrest => by
      refine .cons (hm.renMeta hSig hμ) ?_
      have hstep := hrest.renMeta hSig hμ
      have h1 : (hsubstSchemaExts a.erase 0 m rest).map (renMetaLFType μ) =
          hsubstSchemaExts (renMetaLFType μ a).erase 0 (renMetaNorm μ m)
            (rest.map (renMetaLFType μ)) := by
        rw [renMetaLFType_erase]
        exact renMetaSchemaExts_hsubstSchemaExts μ a.erase 0 m rest
      have h2 : renMetaLFType μ
            (hsubstType a.erase rest.length (renLFNorm (· + rest.length) m) body) =
          hsubstType (renMetaLFType μ a).erase (rest.map (renMetaLFType μ)).length
            (renLFNorm (· + (rest.map (renMetaLFType μ)).length) (renMetaNorm μ m))
            (renMetaLFType μ body) := by
        rw [renMetaLFType_erase, List.length_map,
          renMetaLFType_hsubstType μ a.erase rest.length _ body, ← renLFNorm_renMetaNorm]
      simpa [h1, h2] using hstep

/-- Meta-context renaming preserves context schema checking. -/
theorem CtxSchemaCheck.renMeta {sig : Signature} (hSig : ClosedSig sig)
    {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) :
    ∀ {Ψ : LFCtx} {G : ContextSchema},
      CtxSchemaCheck sig Δ₁ Ψ G →
      CtxSchemaCheck sig Δ₂ (renMetaLFCtx μ Ψ) (renMetaSchema μ G)
  | _, _, .empty => .empty
  | _, _, .cvar h => .cvar (by simpa [renMetaType] using hμ.map_lookup _ _ h)
  | _, _, .cons hΨ hmem hinst =>
      .cons (hΨ.renMeta hSig hμ) (List.mem_map_of_mem hmem) (hinst.renMeta hSig hμ)

/-- Meta-context renaming preserves meta-object checking `Δ ⊩ C ⇐ U`. -/
theorem MetaCheck.renMeta {sig : Signature} (hSig : ClosedSig sig)
    {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂)
    {C : MetaTerm} {U : MetaType} (h : MetaCheck sig Δ₁ C U) :
    MetaCheck sig Δ₂ (renMetaTerm μ C) (renMetaType μ U) := by
  cases h with
  | ctxObj hEq hr =>
    rename_i Φ _ _ _
    subst hEq
    refine .ctxObj ?_ (hr.renMeta hSig hμ)
    change ErasedCtx.mk (renMetaLFBase μ Φ.base) Φ.entries.length =
      ErasedCtx.mk (renMetaLFBase μ Φ.base) (Φ.entries.map (renMetaLFEntry μ)).length
    simp
  | schema hΨ =>
    exact .schema (hΨ.renMeta hSig hμ)

/-! ## Canonicality Extraction from LF Typing -/

mutual
  /-- Every neutral term inferred by `LFInfer` is simply-typed canonical. -/
  theorem LFInfer.canon {sig : Signature} {Δ : MetaCtx} :
      ∀ {Ψ : LFCtx} {r : Neutral} {A : LFType},
        LFInfer sig Δ Ψ r A → CanonNeut sig Δ Ψ.base Ψ.skels r A.erase
    | _, _, _, .var hl => .var (LFCtx.skels_getElem?_of_lookup hl)
    | _, _, _, .const hc => .const hc
    | _, _, _, .app_imp hr hm => .app hr.canon hm.canon
    | _, _, _, .app_pi hr hm => by
        rw [hsubstType_erase]
        exact .app hr.canon hm.canon
    | _, _, _, .mvar hu hσ => .mvar hu hσ.canon

  /-- Every normal term checked by `LFCheck` is canonical η-long. -/
  theorem LFCheck.canon {sig : Signature} {Δ : MetaCtx} :
      ∀ {Ψ : LFCtx} {m : Normal} {A : LFType},
        LFCheck sig Δ Ψ m A → CanonNorm sig Δ Ψ.base Ψ.skels m A.erase
    | _, _, _, .neut hr => .neut hr.canon
    | _, _, _, .lam_imp hm => .lam (by simpa [LFCtx.skels, LFCtx.cons] using hm.canon)
    | _, _, _, .lam_pi hm => .lam (by simpa [LFCtx.skels, LFCtx.cons] using hm.canon)

  /-- Every substitution checked by `LFSubstCheck` is simply-typed canonical. -/
  theorem LFSubstCheck.canon {sig : Signature} {Δ : MetaCtx} :
      ∀ {Ψ Φ : LFCtx} {σ : LFSubst},
        LFSubstCheck sig Δ Ψ σ Φ → CanonSubst sig Δ Ψ.base Ψ.skels σ Φ.base Φ.skels
    | _, _, _, .empty => .empty
    | _, _, _, .wk hb hG => .wk hb hG
    | _, _, _, .cons hσ hm => by
        refine .snoc hσ.canon ?_
        have hmc := hm.canon
        rwa [applySubstType_erase] at hmc
end

private def CanonSchemaRest (sig : Signature) (Δ : MetaCtx) (b : LFBase) (body : LFType) :
    List SimpleTy → List LFType → Prop
  | Γs, [] => CanonType sig Δ b Γs body
  | Γs, a :: rest => CanonType sig Δ b Γs a ∧ CanonSchemaRest sig Δ b body (a.erase :: Γs) rest

private theorem skelRen_append_left (Γs Ψs : List SimpleTy) :
    SkelRen _root_.id Γs (Γs ++ Ψs) := by
  intro i α hi
  have hlt : i < Γs.length :=
    match Nat.lt_or_ge i Γs.length with
    | .inl h => h
    | .inr h => by rw [List.getElem?_eq_none h] at hi; exact nomatch hi
  simpa [List.getElem?_append_left hlt] using hi

private theorem canonSchemaElemGo_toRest {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Ψs : List SimpleTy} {body : LFType} :
    ∀ {Γs : List SimpleTy} {exts : List LFType},
      CanonSchemaElem.go sig Δ body Γs exts →
      CanonSchemaRest sig Δ b body (Γs ++ Ψs) exts
  | Γs, [], h => by
      simpa [CanonSchemaRest, renLFType_id] using
        CanonType.renLF (b₁ := .empty) (b₂ := b) (fun _ h ↦ nomatch h) (skelRen_append_left Γs Ψs) h
  | Γs, a :: rest, ⟨ha, hrest⟩ => by
      refine ⟨?_, canonSchemaElemGo_toRest (Γs := a.erase :: Γs) hrest⟩
      simpa [renLFType_id] using
        CanonType.renLF (b₁ := .empty) (b₂ := b) (fun _ h ↦ nomatch h)
          (skelRen_append_left Γs Ψs) ha

private theorem canonSchemaRest_hsubst {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {α : SimpleTy} :
    ∀ (rest : List LFType) {body : LFType} {Γs : List SimpleTy} {k : Nat} {m : Normal},
      k ≤ Γs.length →
      CanonNorm sig Δ b Γs m α →
      CanonSchemaRest sig Δ b body (insertAt k α Γs) rest →
      CanonSchemaRest sig Δ b
        (hsubstType α (k + rest.length) (renLFNorm (· + rest.length) m) body)
        Γs (hsubstSchemaExts α k m rest)
  | [], body, Γs, k, m, hk, hm, hbody => by
      have hid : renLFNorm (fun x ↦ x) m = m := renLFNorm_id m
      simpa [CanonSchemaRest, hsubstSchemaExts, hid] using CanonType.hsubst hk hm hbody
  | a :: rest, body, Γs, k, m, hk, hm, ⟨ha, hrest⟩ => by
      have ha' := CanonType.hsubst hk hm ha
      have hm' : CanonNorm sig Δ b (a.erase :: Γs) (renLFNorm Nat.succ m) α :=
        hm.renLF (fun _ h ↦ h) (fun _ _ h ↦ h)
      have hstep := canonSchemaRest_hsubst rest (body := body) (Γs := a.erase :: Γs) (k := k + 1)
        (m := renLFNorm Nat.succ m) (by simp; omega) hm' hrest
      have hlen : k + 1 + rest.length = k + (a :: rest).length := by simp; omega
      have hshift : renLFNorm (· + rest.length) (renLFNorm Nat.succ m) =
          renLFNorm (· + (a :: rest).length) m := by
        rw [renLFNorm_comp]
        congr 1; funext i; simp only [Function.comp_apply, List.length_cons]; omega
      refine ⟨ha', ?_⟩
      simpa [hsubstType_erase, hlen, hshift] using hstep

private theorem SchemaElemInst.canon {sig : Signature} {Δ : MetaCtx} {Ψ : LFCtx} :
    ∀ {exts : List LFType} {body B : LFType},
      SchemaElemInst sig Δ Ψ exts body B →
      CanonSchemaRest sig Δ Ψ.base body Ψ.skels exts →
      CanonType sig Δ Ψ.base Ψ.skels B
  | _, _, _, .nil, h => h
  | _, _, _, .cons (rest := rest) hm hrest, ⟨_, hgo⟩ => by
      apply hrest.canon
      simpa [insertAt] using canonSchemaRest_hsubst rest (Nat.zero_le _) hm.canon hgo

/-- Every LF context checked against a canonical schema is canonical. -/
theorem CtxSchemaCheck.canon {sig : Signature} {Δ : MetaCtx} :
    ∀ {Ψ : LFCtx} {G : ContextSchema},
      CtxSchemaCheck sig Δ Ψ G →
      CanonMetaType sig Δ (.schema G) →
      CanonLFCtx sig Δ Ψ
  | _, _, .empty, _ => ⟨trivial, trivial⟩
  | _, _, .cvar hG, _ => ⟨⟨_, hG⟩, trivial⟩
  | _, _, .cons hΨ hse hinst, hG => by
      have hΨc := hΨ.canon hG
      exact ⟨hΨc.1, ⟨hΨc.2, hinst.canon (canonSchemaElemGo_toRest (Γs := []) (hG _ hse))⟩⟩

/-! ## Typing of `etaExpand`, `idSubst`, and `idMetaTerm` -/

/-- Canonical η-expansion of a well-typed neutral term checks against its canonical LF type. -/
theorem LFCheck.of_etaExpand {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
    ∀ {A : LFType} {Ψ : LFCtx} {r : Neutral},
      CanonType sig Δ Ψ.base Ψ.skels A →
      LFInfer sig Δ Ψ r A →
      LFCheck sig Δ Ψ (etaExpand A.erase r) A
  | .atom _, _, _, _, hr => .neut hr
  | .imp A₁ A₂, Ψ, r, ⟨hA₁, hA₂⟩, hr => by
      apply LFCheck.lam_imp
      have hwk := LFRen.weaken ⟨.proof, A₁⟩ Ψ
      have hr' : LFInfer sig Δ (Ψ.cons ⟨.proof, A₁⟩) (renLFNeut Nat.succ r)
          (.imp (shiftLFType 1 A₁) (shiftLFType 1 A₂)) := hr.renLF hSig hwk
      have hA₁' : CanonType sig Δ (Ψ.cons ⟨.proof, A₁⟩).base (Ψ.cons ⟨.proof, A₁⟩).skels
          (shiftLFType 1 A₁) :=
        hA₁.renLF (fun _ h ↦ h) hwk.toSkelRen
      have hA₂' : CanonType sig Δ (Ψ.cons ⟨.proof, A₁⟩).base (Ψ.cons ⟨.proof, A₁⟩).skels
          (shiftLFType 1 A₂) :=
        hA₂.renLF (fun _ h ↦ h) hwk.toSkelRen
      have harg : LFCheck sig Δ (Ψ.cons ⟨.proof, A₁⟩) (etaExpand A₁.erase (.var 0))
          (shiftLFType 1 A₁) := by
        simpa [shiftLFType_eq, renLFType_erase] using
          LFCheck.of_etaExpand hSig hA₁' (.var (LFCtx.lookup_cons_zero ⟨.proof, A₁⟩ Ψ))
      have happ : LFInfer sig Δ (Ψ.cons ⟨.proof, A₁⟩)
          (.app (renLFNeut Nat.succ r) (etaExpand A₁.erase (.var 0))) (shiftLFType 1 A₂) :=
        .app_imp hr' harg
      simpa [shiftLFType_eq, renLFType_erase] using LFCheck.of_etaExpand hSig hA₂' happ
  | .pi A₁ A₂, Ψ, r, ⟨hA₁, hA₂⟩, hr => by
      apply LFCheck.lam_pi
      have hwk := LFRen.weaken ⟨.param, A₁⟩ Ψ
      have hr' : LFInfer sig Δ (Ψ.cons ⟨.param, A₁⟩) (renLFNeut Nat.succ r)
          (.pi (shiftLFType 1 A₁) (renLFType (liftRen Nat.succ) A₂)) := hr.renLF hSig hwk
      have hA₁' : CanonType sig Δ (Ψ.cons ⟨.param, A₁⟩).base (Ψ.cons ⟨.param, A₁⟩).skels
          (shiftLFType 1 A₁) :=
        hA₁.renLF (fun _ h ↦ h) hwk.toSkelRen
      have harg : LFCheck sig Δ (Ψ.cons ⟨.param, A₁⟩) (etaExpand A₁.erase (.var 0))
          (shiftLFType 1 A₁) := by
        simpa [shiftLFType_eq, renLFType_erase] using
          LFCheck.of_etaExpand hSig hA₁' (.var (LFCtx.lookup_cons_zero ⟨.param, A₁⟩ Ψ))
      have happ := LFInfer.app_pi hr' harg
      have hsub : hsubstType (shiftLFType 1 A₁).erase 0 (etaExpand A₁.erase (.var 0))
          (renLFType (liftRen Nat.succ) A₂) = A₂ := by
        rw [shiftLFType_eq, renLFType_erase]
        exact hsubstType_etaExpand_zero hA₂
      rw [hsub] at happ
      exact LFCheck.of_etaExpand hSig hA₂ happ
termination_by A => A.erase.size
decreasing_by
  all_goals simp [shiftLFType_eq, renLFType_erase]; omega

/-- The canonical identity substitution `idSubst Φ` checks against `Φ` in `Φ`. -/
theorem LFSubstCheck.of_idSubst {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {Φ : LFCtx} (hΦ : CanonLFCtx sig Δ Φ) :
    LFSubstCheck sig Δ Φ (idSubst Φ) Φ := by
  cases Φ with
  | mk b es =>
    rcases hΦ with ⟨hb, hes⟩
    dsimp only at hb hes
    induction es with
    | nil =>
      cases b with
      | empty => exact .empty
      | cvar ψ =>
        rcases hb with ⟨G, hG⟩
        exact .wk rfl hG
    | cons e rest ih =>
      rcases hes with ⟨hrest, he⟩
      have hΦ' : LFSubstCheck sig Δ ⟨b, rest⟩ (idSubst ⟨b, rest⟩) ⟨b, rest⟩ := ih hrest
      have hwk := LFRen.weaken e ⟨b, rest⟩
      have hsub := hΦ'.renLF hSig hwk
      have hEq : applySubstType ⟨b, rest⟩ (renLFSubst Nat.succ (idSubst ⟨b, rest⟩)) e.ty =
          shiftLFType 1 e.ty := by
        rw [← renLFType_applySubstType, applySubstType_idSubst he]
        rfl
      have he' : CanonType sig Δ (LFCtx.cons e ⟨b, rest⟩).base (LFCtx.cons e ⟨b, rest⟩).skels
          (shiftLFType 1 e.ty) := he.renLF (fun _ h ↦ h) hwk.toSkelRen
      have harg : LFCheck sig Δ (LFCtx.cons e ⟨b, rest⟩) (etaExpand e.ty.erase (.var 0))
          (applySubstType ⟨b, rest⟩ (renLFSubst Nat.succ (idSubst ⟨b, rest⟩)) e.ty) := by
        rw [hEq]
        simpa [shiftLFType_eq, renLFType_erase] using
          LFCheck.of_etaExpand hSig he' (.var (LFCtx.lookup_cons_zero e ⟨b, rest⟩))
      change LFSubstCheck sig Δ (LFCtx.cons e ⟨b, rest⟩)
        (idSubst (LFCtx.cons e ⟨b, rest⟩)) (LFCtx.cons e ⟨b, rest⟩)
      rw [idSubst_cons]
      exact .cons hsub harg

/-- The canonical identity meta-term `idMetaTerm k U` checks against `U` when `Δ(k) = U`. -/
theorem MetaCheck.of_idMetaTerm {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {k : Nat} {U : MetaType} (hk : MetaCtx.lookup Δ k = some U)
    (hU : CanonMetaType sig Δ U) :
    MetaCheck sig Δ (idMetaTerm k U) U := by
  cases U with
  | ctxObj Φ P =>
    rcases hU with ⟨hΦ, hP⟩
    refine .ctxObj rfl ?_
    have hsub := LFSubstCheck.of_idSubst hSig hΦ
    have hm := LFInfer.mvar hk hsub
    rwa [applySubstAtom_idSubst hP] at hm
  | schema G =>
    exact .schema (.cvar hk)

/-! ## Neutral Substitution Preservation for LF Typing -/

/-- Context relation for eliminating LF variable `k` via neutral term `r₀`. -/
structure LFNSubstRel (sig : Signature) (Δ : MetaCtx) (k : Nat) (r₀ : Neutral)
    (Ψ₁ Ψ₂ : LFCtx) : Prop where
  /-- Context base variable is preserved. -/
  map_base : ∀ ψ, Ψ₁.base = .cvar ψ → Ψ₂.base = .cvar ψ
  /-- Index `k` is replaced by `r₀` inferring its `[r₀ / k]`-substituted type. -/
  map_eq : ∀ e, Ψ₁.lookup k = some e → LFInfer sig Δ Ψ₂ r₀ (nsubstType k r₀ e.ty)
  /-- Indices `< k` map to themselves with `[r₀ / k]`-substituted types. -/
  map_lt : ∀ i e, i < k → Ψ₁.lookup i = some e →
      Ψ₂.lookup i = some ⟨e.kind, nsubstType k r₀ e.ty⟩
  /-- Indices `> k` shift down by `1` with `[r₀ / k]`-substituted types. -/
  map_gt : ∀ i e, i > k → Ψ₁.lookup i = some e →
      Ψ₂.lookup (i - 1) = some ⟨e.kind, nsubstType k r₀ e.ty⟩

/-- Base `LFNSubstRel` eliminating index `0` from `Ψ.cons ⟨k₀, B⟩` using `r₀ : B`. -/
theorem LFNSubstRel.zero {sig : Signature} {Δ : MetaCtx} {Ψ : LFCtx} {k₀ : EntryKind}
    {B : LFType} {r₀ : Neutral} (hr₀ : LFInfer sig Δ Ψ r₀ B) :
    LFNSubstRel sig Δ 0 r₀ (Ψ.cons ⟨k₀, B⟩) Ψ where
  map_base _ h := h
  map_eq e hl := by
    rw [LFCtx.lookup_cons_zero] at hl
    injection hl with hl; subst hl
    simpa [nsubstType_shift1] using hr₀
  map_lt _ _ h _ := absurd h (Nat.not_lt_zero _)
  map_gt i e hgt hl := by
    cases i with
    | zero => omega
    | succ j =>
      rw [LFCtx.lookup_cons_succ] at hl
      cases hlj : Ψ.lookup j with
      | none => simp [hlj] at hl
      | some e' =>
        simp only [hlj, Option.map_some, Option.some.injEq] at hl; subst hl
        cases e'
        simpa [nsubstType_shift1] using hlj

/-- Lifting `LFNSubstRel` under one new LF binding `e₀`. -/
theorem LFNSubstRel.lift {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {k : Nat} {r₀ : Neutral} {Ψ₁ Ψ₂ : LFCtx} (h : LFNSubstRel sig Δ k r₀ Ψ₁ Ψ₂)
    (e₀ : LFEntry) :
    LFNSubstRel sig Δ (k + 1) (renLFNeut Nat.succ r₀)
      (Ψ₁.cons e₀) (Ψ₂.cons (nsubstEntry k r₀ e₀)) where
  map_base ψ hb := h.map_base ψ hb
  map_eq e hl := by
    rw [LFCtx.lookup_cons_succ] at hl
    cases hlk : Ψ₁.lookup k with
    | none => simp [hlk] at hl
    | some e' =>
      simp only [hlk, Option.map_some, Option.some.injEq] at hl; subst hl
      have hcomm : nsubstType (k + 1) (renLFNeut Nat.succ r₀) (shiftLFType 1 e'.ty) =
          shiftLFType 1 (nsubstType k r₀ e'.ty) :=
        (renLFType_nsubstType_compat (RenCompat.succ k) r₀ e'.ty).symm
      change LFInfer sig Δ (Ψ₂.cons (nsubstEntry k r₀ e₀)) (renLFNeut Nat.succ r₀)
        (nsubstType (k + 1) (renLFNeut Nat.succ r₀) (shiftLFType 1 e'.ty))
      rw [hcomm]
      exact (h.map_eq e' hlk).renLF hSig (LFRen.weaken (nsubstEntry k r₀ e₀) Ψ₂)
  map_lt i e hlt hl := by
    cases i with
    | zero =>
      rw [LFCtx.lookup_cons_zero] at hl
      injection hl with hl; subst hl
      rw [LFCtx.lookup_cons_zero]
      have hcomm : nsubstType (k + 1) (renLFNeut Nat.succ r₀) (shiftLFType 1 e₀.ty) =
          shiftLFType 1 (nsubstType k r₀ e₀.ty) :=
        (renLFType_nsubstType_compat (RenCompat.succ k) r₀ e₀.ty).symm
      cases e₀
      simp [hcomm]
    | succ j =>
      rw [LFCtx.lookup_cons_succ] at hl
      cases hlj : Ψ₁.lookup j with
      | none => simp [hlj] at hl
      | some e' =>
        simp only [hlj, Option.map_some, Option.some.injEq] at hl; subst hl
        rw [LFCtx.lookup_cons_succ, h.map_lt j e' (by omega) hlj]
        have hcomm : nsubstType (k + 1) (renLFNeut Nat.succ r₀) (shiftLFType 1 e'.ty) =
            shiftLFType 1 (nsubstType k r₀ e'.ty) :=
          (renLFType_nsubstType_compat (RenCompat.succ k) r₀ e'.ty).symm
        simp only [Option.map_some, Option.some.injEq]
        congr 1
        exact hcomm.symm
  map_gt i e hgt hl := by
    cases i with
    | zero => omega
    | succ j =>
      rw [LFCtx.lookup_cons_succ] at hl
      cases hlj : Ψ₁.lookup j with
      | none => simp [hlj] at hl
      | some e' =>
        simp only [hlj, Option.map_some, Option.some.injEq] at hl; subst hl
        have hjgt : j > k := by omega
        have hsub : (j + 1) - 1 = (j - 1) + 1 := by omega
        rw [hsub, LFCtx.lookup_cons_succ, h.map_gt j e' hjgt hlj]
        have hcomm : nsubstType (k + 1) (renLFNeut Nat.succ r₀) (shiftLFType 1 e'.ty) =
            shiftLFType 1 (nsubstType k r₀ e'.ty) :=
          (renLFType_nsubstType_compat (RenCompat.succ k) r₀ e'.ty).symm
        simp only [Option.map_some, Option.some.injEq]
        congr 1
        exact hcomm.symm

mutual
  /-- Neutral substitution preserves neutral LF typing inference. -/
  theorem LFInfer.nsubst {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ : LFCtx} {k : Nat} {r₀ r : Neutral} {A : LFType},
        LFNSubstRel sig Δ k r₀ Ψ₁ Ψ₂ → LFInfer sig Δ Ψ₁ r A →
        LFInfer sig Δ Ψ₂ (nsubstNeut k r₀ r) (nsubstType k r₀ A)
    | _, _, k, r₀, _, _, hrel, .var (x := x) hl => by
        simp only [nsubstNeut]
        by_cases heq : x = k
        · subst heq
          simp only [ite_true]
          exact hrel.map_eq _ hl
        · by_cases hgt : x > k
          · simp only [heq, hgt, ite_false, ite_true]
            exact .var (hrel.map_gt x _ hgt hl)
          · have hlt : x < k := by omega
            simp only [heq, hgt, ite_false]
            exact .var (hrel.map_lt x _ hlt hl)
    | _, _, k, r₀, _, _, _, .const hc => by
        rw [hSig.nsubst_eq hc k r₀]
        exact .const hc
    | _, _, _, _, _, _, hrel, .app_imp hr hm => .app_imp (hr.nsubst hSig hrel) (hm.nsubst hSig hrel)
    | _, _, k, r₀, _, _, hrel, .app_pi (A := A) (B := B) (m := m) hr hm => by
        have hr' := hr.nsubst hSig hrel
        have hm' := hm.nsubst hSig hrel
        have hsub : nsubstType k r₀ (hsubstType A.erase 0 m B) =
            hsubstType (nsubstType k r₀ A).erase 0 (nsubstNorm k r₀ m)
              (nsubstType (k + 1) (renLFNeut Nat.succ r₀) B) := by
          rw [nsubstType_erase]
          simpa [shiftAt_zero] using nsubstType_hsubstType (Nat.zero_le k) A.erase r₀ m B
        rw [hsub]
        exact .app_pi hr' hm'
    | _, _, k, r₀, _, _, hrel, .mvar (Φ := Φ) (σ := σ) (P := P) hu hσ => by
        have hσ' := hσ.nsubst hSig hrel
        have heq : nsubstType k r₀ (.atom (applySubstAtom Φ σ P)) =
            .atom (applySubstAtom Φ (nsubstSubst k r₀ σ) P) := by
          simp [nsubstType, nsubstAtom_applySubstAtom]
        rw [heq]
        exact .mvar hu hσ'

  /-- Neutral substitution preserves normal LF typing checks. -/
  theorem LFCheck.nsubst {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ : LFCtx} {k : Nat} {r₀ : Neutral} {m : Normal} {A : LFType},
        LFNSubstRel sig Δ k r₀ Ψ₁ Ψ₂ → LFCheck sig Δ Ψ₁ m A →
        LFCheck sig Δ Ψ₂ (nsubstNorm k r₀ m) (nsubstType k r₀ A)
    | _, _, _, _, _, _, hrel, .neut hr => .neut (hr.nsubst hSig hrel)
    | _, _, k, r₀, _, _, hrel, .lam_imp (A := A) (B := B) hm => by
        apply LFCheck.lam_imp
        have hstep := hm.nsubst hSig (hrel.lift hSig ⟨.proof, A⟩)
        have hsh : nsubstType (k + 1) (renLFNeut Nat.succ r₀) (shiftLFType 1 B) =
            shiftLFType 1 (nsubstType k r₀ B) :=
          (renLFType_nsubstType_compat (RenCompat.succ k) r₀ B).symm
        simpa [nsubstEntry, hsh] using hstep
    | _, _, _, _, _, _, hrel, .lam_pi (A := A) hm =>
        .lam_pi (by simpa [nsubstEntry] using hm.nsubst hSig (hrel.lift hSig ⟨.param, A⟩))

  /-- Neutral substitution preserves LF substitution typing checks. -/
  theorem LFSubstCheck.nsubst {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ Φ : LFCtx} {k : Nat} {r₀ : Neutral} {σ : LFSubst},
        LFNSubstRel sig Δ k r₀ Ψ₁ Ψ₂ → LFSubstCheck sig Δ Ψ₁ σ Φ →
        LFSubstCheck sig Δ Ψ₂ (nsubstSubst k r₀ σ) Φ
    | _, _, _, _, _, _, _, .empty => .empty
    | _, _, _, _, _, _, hrel, .wk hb hG => .wk (hrel.map_base _ hb) hG
    | _, _, _, k, r₀, _, hrel, .cons (Φ := Φ) (σ := σ) (B := B) hσ hm => by
        refine .cons (hσ.nsubst hSig hrel) ?_
        have hm' := hm.nsubst hSig hrel
        rwa [nsubstType_applySubstType] at hm'
end

end Papers.arxiv_2311_10439
