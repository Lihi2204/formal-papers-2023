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

public import Papers.arxiv_2311_10439.Syntax

/-!
# Canonical η-Long Well-Formedness for Contextual LF and Computation Types

This module formalizes the simple-type canonical η-longness predicates (`Canon*`) corresponding to
the paper's canonical-object convention (`main.tex:442-444`), together with LF/meta renaming
preservation, context lookup canonicality, and canonicality of `etaExpand` and `idSubst`.
-/

public section

namespace Papers.arxiv_2311_10439

/-- Context base `b` is valid in meta-context `Δ`: either empty or a declared context variable
`ψ : G ∈ Δ`. -/
@[expose] def CanonBase (Δ : MetaCtx) : LFBase → Prop
  | .empty => True
  | .cvar ψ => ∃ G, MetaCtx.lookup Δ ψ = some (.schema G)

/-- Meta renaming preserves context-base validity. -/
theorem CanonBase.renMeta {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) :
    ∀ {b : LFBase}, CanonBase Δ₁ b → CanonBase Δ₂ (renMetaLFBase μ b)
  | .empty, _ => trivial
  | .cvar _, ⟨G, hG⟩ => ⟨renMetaSchema μ G, by simpa [renMetaType] using hμ.map_lookup _ _ hG⟩

mutual
  /-- Simple-type canonicality of a neutral term `r` at skeleton `β` in signature `sig`,
  meta-context `Δ`, LF base `b`, and LF simple-type context `Γs`. -/
  inductive CanonNeut (sig : Signature) (Δ : MetaCtx) (b : LFBase) :
      List SimpleTy → Neutral → SimpleTy → Prop where
    | var {Γs : List SimpleTy} {i : Nat} {β : SimpleTy} :
        Γs[i]? = some β → CanonNeut sig Δ b Γs (.var i) β
    | const {Γs : List SimpleTy} {c : Nat} {A : LFType} :
        sig.constTy c = some A → CanonNeut sig Δ b Γs (.const c) A.erase
    | app {Γs : List SimpleTy} {r : Neutral} {n : Normal} {α β : SimpleTy} :
        CanonNeut sig Δ b Γs r (.arr α β) →
        CanonNorm sig Δ b Γs n α →
        CanonNeut sig Δ b Γs (.app r n) β
    | mvar {Γs : List SimpleTy} {u : Nat} {σ : LFSubst} {Φ : LFCtx} {P : Atom} :
        MetaCtx.lookup Δ u = some (.ctxObj Φ P) →
        CanonSubst sig Δ b Γs σ Φ.base Φ.skels →
        CanonNeut sig Δ b Γs (.mvar u σ) .base

  /-- Simple-type canonical η-longness of a normal term `m` at skeleton `β`: neutral terms
  are restricted to `.base`, enforcing full η-expansion at arrow types (`main.tex:442-444`). -/
  inductive CanonNorm (sig : Signature) (Δ : MetaCtx) (b : LFBase) :
      List SimpleTy → Normal → SimpleTy → Prop where
    | neut {Γs : List SimpleTy} {r : Neutral} :
        CanonNeut sig Δ b Γs r .base → CanonNorm sig Δ b Γs (.neut r) .base
    | lam {Γs : List SimpleTy} {m : Normal} {α β : SimpleTy} :
        CanonNorm sig Δ b (α :: Γs) m β → CanonNorm sig Δ b Γs (.lam m) (.arr α β)

  /-- Simple-type canonicality of an LF substitution `σ` targeting domain `(Φb, skels)`. -/
  inductive CanonSubst (sig : Signature) (Δ : MetaCtx) (b : LFBase) :
      List SimpleTy → LFSubst → LFBase → List SimpleTy → Prop where
    | empty {Γs : List SimpleTy} : CanonSubst sig Δ b Γs .empty .empty []
    | wk {Γs : List SimpleTy} {ψ : Nat} {G : ContextSchema} :
        b = .cvar ψ → MetaCtx.lookup Δ ψ = some (.schema G) →
        CanonSubst sig Δ b Γs (.wk ψ) (.cvar ψ) []
    | snoc {Γs : List SimpleTy} {σ : LFSubst} {m : Normal} {Φb : LFBase}
        {α : SimpleTy} {skels : List SimpleTy} :
        CanonSubst sig Δ b Γs σ Φb skels →
        CanonNorm sig Δ b Γs m α →
        CanonSubst sig Δ b Γs (.snoc σ m) Φb (α :: skels)
end

/-- Pointwise canonicality of a list of normal arguments against a list of simple skeletons. -/
@[expose] def CanonArgs (sig : Signature) (Δ : MetaCtx) (b : LFBase) (Γs : List SimpleTy) :
    List Normal → List SimpleTy → Prop
  | [], [] => True
  | m :: ms, α :: sks => CanonNorm sig Δ b Γs m α ∧ CanonArgs sig Δ b Γs ms sks
  | _, _ => False

/-- Canonical η-longness of an atomic LF type `P = a M₁ ... Mₙ`. -/
@[expose] def CanonAtom (sig : Signature) (Δ : MetaCtx) (b : LFBase) (Γs : List SimpleTy)
    (P : Atom) : Prop :=
  CanonArgs sig Δ b Γs P.args (sig.atomArity P.head)

/-- Canonical η-longness of an LF type `A`. -/
@[expose] def CanonType (sig : Signature) (Δ : MetaCtx) (b : LFBase) :
    List SimpleTy → LFType → Prop
  | Γs, .atom P => CanonAtom sig Δ b Γs P
  | Γs, .imp a c => CanonType sig Δ b Γs a ∧ CanonType sig Δ b Γs c
  | Γs, .pi a c => CanonType sig Δ b Γs a ∧ CanonType sig Δ b (a.erase :: Γs) c

/-- Canonical η-longness of a list of LF context entries over base `b`. -/
@[expose] def CanonLFEntries (sig : Signature) (Δ : MetaCtx) (b : LFBase) : List LFEntry → Prop
  | [] => True
  | e :: es =>
      CanonLFEntries sig Δ b es ∧ CanonType sig Δ b (es.map fun x ↦ x.ty.erase) e.ty

/-- Canonical η-longness of every entry in an LF context `Ψ` together with base validity. -/
@[expose] def CanonLFCtx (sig : Signature) (Δ : MetaCtx) (Ψ : LFCtx) : Prop :=
  CanonBase Δ Ψ.base ∧ CanonLFEntries sig Δ Ψ.base Ψ.entries

/-- Recursive helper for `CanonSchemaElem`. -/
@[expose] def CanonSchemaElem.go (sig : Signature) (Δ : MetaCtx) (body : LFType) :
    List SimpleTy → List LFType → Prop
  | Γs, [] => CanonType sig Δ .empty Γs body
  | Γs, a :: rest => CanonType sig Δ .empty Γs a ∧ go sig Δ body (a.erase :: Γs) rest

/-- Canonical η-longness of a schema element `∃ (x⃗:Aₒ). A`. -/
@[expose] def CanonSchemaElem (sig : Signature) (Δ : MetaCtx) (se : SchemaElem) : Prop :=
  CanonSchemaElem.go sig Δ se.body [] se.existentials

/-- Canonical η-longness of a meta-type `U`. -/
@[expose] def CanonMetaType (sig : Signature) (Δ : MetaCtx) : MetaType → Prop
  | .ctxObj Φ P => CanonLFCtx sig Δ Φ ∧ CanonAtom sig Δ Φ.base Φ.skels P
  | .schema G => ∀ se ∈ G, CanonSchemaElem sig Δ se

/-- Canonical η-longness of every declaration in a meta-context `Δ`. -/
@[expose] def CanonMetaCtx (sig : Signature) : MetaCtx → Prop
  | [] => True
  | U :: Δ => CanonMetaCtx sig Δ ∧ CanonMetaType sig Δ U

/-- Canonical η-longness of a computation type `τ`. -/
@[expose] def CanonCompType (sig : Signature) : MetaCtx → CompType → Prop
  | Δ, .box Ψ P => CanonLFCtx sig Δ Ψ ∧ CanonAtom sig Δ Ψ.base Ψ.skels P
  | Δ, .arr τ₁ τ₂ => CanonCompType sig Δ τ₁ ∧ CanonCompType sig Δ τ₂
  | Δ, .piBox U τ => CanonMetaType sig Δ U ∧ CanonCompType sig (U :: Δ) τ

/-- Canonical η-longness of every assumption in a computation context `Γ`. -/
@[expose] def CanonCompCtx (sig : Signature) (Δ : MetaCtx) (Γ : CompCtx) : Prop :=
  ∀ τ ∈ Γ, CanonCompType sig Δ τ

/-- Canonical η-longness of every global term constant in signature `sig`. -/
@[expose] def CanonSig (sig : Signature) : Prop :=
  ∀ c A, sig.constTy c = some A → CanonType sig [] .empty [] A

/-- Simple-type context renaming predicate for `Canon*`. -/
@[expose] def SkelRen (ρ : Nat → Nat) (Γ₁ Γ₂ : List SimpleTy) : Prop :=
  ∀ i α, Γ₁[i]? = some α → Γ₂[ρ i]? = some α

/-- Lifting a skeleton renaming under one bound simple type. -/
theorem SkelRen.lift {ρ : Nat → Nat} {Γ₁ Γ₂ : List SimpleTy} (h : SkelRen ρ Γ₁ Γ₂)
    (α : SimpleTy) : SkelRen (liftRen ρ) (α :: Γ₁) (α :: Γ₂) := by
  intro i β hi
  cases i with
  | zero => simpa using hi
  | succ i => exact h i β hi

/-- Every LF context renaming induces a skeleton renaming on erased contexts. -/
theorem LFRen.toSkelRen {ρ : Nat → Nat} {Ψ₁ Ψ₂ : LFCtx} (h : LFRen ρ Ψ₁ Ψ₂) :
    SkelRen ρ Ψ₁.skels Ψ₂.skels := by
  intro i α hi
  simp only [LFCtx.skels_eq_map, List.getElem?_map] at hi
  cases hget : Ψ₁.entries[i]? with
  | none => simp [hget] at hi
  | some e =>
    simp only [hget, Option.map_some, Option.some.injEq] at hi
    subst hi
    have hl : Ψ₁.lookup i = some ⟨e.kind, shiftLFType (i + 1) e.ty⟩ := by
      simp [LFCtx.lookup_eq, hget]
    have h₂ := h.map_lookup i _ hl
    have hs := LFCtx.skels_getElem?_of_lookup h₂
    simpa using hs

mutual
  /-- LF renaming preserves neutral canonicality. -/
  theorem CanonNeut.renLF {sig : Signature} {Δ : MetaCtx} {b₁ b₂ : LFBase}
      {Γ₁ Γ₂ : List SimpleTy} {ρ : Nat → Nat} {r : Neutral} {β : SimpleTy}
      (hb : ∀ ψ, b₁ = .cvar ψ → b₂ = .cvar ψ) (hρ : SkelRen ρ Γ₁ Γ₂) :
      CanonNeut sig Δ b₁ Γ₁ r β → CanonNeut sig Δ b₂ Γ₂ (renLFNeut ρ r) β
    | .var hi => .var (hρ _ _ hi)
    | .const hc => .const hc
    | .app hr hn => .app (hr.renLF hb hρ) (hn.renLF hb hρ)
    | .mvar hu hσ => .mvar hu (hσ.renLF hb hρ)

  /-- LF renaming preserves normal canonicality. -/
  theorem CanonNorm.renLF {sig : Signature} {Δ : MetaCtx} {b₁ b₂ : LFBase}
      {Γ₁ Γ₂ : List SimpleTy} {ρ : Nat → Nat} {m : Normal} {β : SimpleTy}
      (hb : ∀ ψ, b₁ = .cvar ψ → b₂ = .cvar ψ) (hρ : SkelRen ρ Γ₁ Γ₂) :
      CanonNorm sig Δ b₁ Γ₁ m β → CanonNorm sig Δ b₂ Γ₂ (renLFNorm ρ m) β
    | .neut hr => .neut (hr.renLF hb hρ)
    | .lam hm => .lam (hm.renLF hb (hρ.lift _))

  /-- LF renaming preserves substitution canonicality. -/
  theorem CanonSubst.renLF {sig : Signature} {Δ : MetaCtx} {b₁ b₂ : LFBase}
      {Γ₁ Γ₂ : List SimpleTy} {ρ : Nat → Nat} {σ : LFSubst} {Φb : LFBase}
      {skels : List SimpleTy}
      (hb : ∀ ψ, b₁ = .cvar ψ → b₂ = .cvar ψ) (hρ : SkelRen ρ Γ₁ Γ₂) :
      CanonSubst sig Δ b₁ Γ₁ σ Φb skels → CanonSubst sig Δ b₂ Γ₂ (renLFSubst ρ σ) Φb skels
    | .empty => .empty
    | .wk h hG => .wk (hb _ h) hG
    | .snoc hσ hm => .snoc (hσ.renLF hb hρ) (hm.renLF hb hρ)
end

/-- LF renaming preserves canonicality of argument lists. -/
theorem CanonArgs.renLF {sig : Signature} {Δ : MetaCtx} {b₁ b₂ : LFBase}
    {Γ₁ Γ₂ : List SimpleTy} {ρ : Nat → Nat}
    (hb : ∀ ψ, b₁ = .cvar ψ → b₂ = .cvar ψ) (hρ : SkelRen ρ Γ₁ Γ₂) :
    ∀ {ms : List Normal} {sks : List SimpleTy},
      CanonArgs sig Δ b₁ Γ₁ ms sks → CanonArgs sig Δ b₂ Γ₂ (ms.map (renLFNorm ρ)) sks
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hm, hms⟩ => ⟨hm.renLF hb hρ, CanonArgs.renLF hb hρ hms⟩

/-- LF renaming preserves atomic type canonicality. -/
theorem CanonAtom.renLF {sig : Signature} {Δ : MetaCtx} {b₁ b₂ : LFBase}
    {Γ₁ Γ₂ : List SimpleTy} {ρ : Nat → Nat} {P : Atom}
    (hb : ∀ ψ, b₁ = .cvar ψ → b₂ = .cvar ψ) (hρ : SkelRen ρ Γ₁ Γ₂)
    (hP : CanonAtom sig Δ b₁ Γ₁ P) : CanonAtom sig Δ b₂ Γ₂ (renLFAtom ρ P) :=
  CanonArgs.renLF hb hρ hP

/-- LF renaming preserves LF type canonicality. -/
theorem CanonType.renLF {sig : Signature} {Δ : MetaCtx} {b₁ b₂ : LFBase} :
    ∀ {A : LFType} {Γ₁ Γ₂ : List SimpleTy} {ρ : Nat → Nat},
      (∀ ψ, b₁ = .cvar ψ → b₂ = .cvar ψ) → SkelRen ρ Γ₁ Γ₂ →
      CanonType sig Δ b₁ Γ₁ A → CanonType sig Δ b₂ Γ₂ (renLFType ρ A)
  | .atom _, _, _, _, hb, hρ, h => CanonAtom.renLF hb hρ h
  | .imp _ _, _, _, _, hb, hρ, ⟨ha, hc⟩ => ⟨ha.renLF hb hρ, hc.renLF hb hρ⟩
  | .pi _ _, _, _, _, hb, hρ, ⟨ha, hc⟩ =>
      ⟨ha.renLF hb hρ, by simpa [CanonType, renLFType_erase] using hc.renLF hb (hρ.lift _)⟩

mutual
  /-- Meta renaming preserves neutral canonicality. -/
  theorem CanonNeut.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {b : LFBase}
      {Γs : List SimpleTy} {μ : Nat → Nat} {r : Neutral} {β : SimpleTy}
      (hμ : MetaRen μ Δ₁ Δ₂) :
      CanonNeut sig Δ₁ b Γs r β → CanonNeut sig Δ₂ (renMetaLFBase μ b) Γs (renMetaNeut μ r) β
    | .var hi => .var hi
    | .const hc => .const hc
    | .app hr hn => .app (hr.renMeta hμ) (hn.renMeta hμ)
    | .mvar hu hσ =>
        have hu' := hμ.map_lookup _ _ hu
        have hσ' := hσ.renMeta hμ
        .mvar (by simpa [renMetaType] using hu')
          (by rw [renMetaLFCtx_skels]; exact hσ')

  /-- Meta renaming preserves normal canonicality. -/
  theorem CanonNorm.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {b : LFBase}
      {Γs : List SimpleTy} {μ : Nat → Nat} {m : Normal} {β : SimpleTy}
      (hμ : MetaRen μ Δ₁ Δ₂) :
      CanonNorm sig Δ₁ b Γs m β → CanonNorm sig Δ₂ (renMetaLFBase μ b) Γs (renMetaNorm μ m) β
    | .neut hr => .neut (hr.renMeta hμ)
    | .lam hm => .lam (hm.renMeta hμ)

  /-- Meta renaming preserves substitution canonicality. -/
  theorem CanonSubst.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {b : LFBase}
      {Γs : List SimpleTy} {μ : Nat → Nat} {σ : LFSubst} {Φb : LFBase} {skels : List SimpleTy}
      (hμ : MetaRen μ Δ₁ Δ₂) :
      CanonSubst sig Δ₁ b Γs σ Φb skels →
      CanonSubst sig Δ₂ (renMetaLFBase μ b) Γs (renMetaSubst μ σ) (renMetaLFBase μ Φb) skels
    | .empty => .empty
    | .wk h hG => .wk (by rw [h]; rfl) (by simpa [renMetaType] using hμ.map_lookup _ _ hG)
    | .snoc hσ hm => .snoc (hσ.renMeta hμ) (hm.renMeta hμ)
end

/-- Meta renaming preserves canonicality of argument lists. -/
theorem CanonArgs.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) :
    ∀ {ms : List Normal} {sks : List SimpleTy},
      CanonArgs sig Δ₁ b Γs ms sks →
      CanonArgs sig Δ₂ (renMetaLFBase μ b) Γs (ms.map (renMetaNorm μ)) sks
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hm, hms⟩ => ⟨hm.renMeta hμ, CanonArgs.renMeta hμ hms⟩

/-- Meta renaming preserves atomic type canonicality. -/
theorem CanonAtom.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {μ : Nat → Nat} {P : Atom}
    (hμ : MetaRen μ Δ₁ Δ₂) (hP : CanonAtom sig Δ₁ b Γs P) :
    CanonAtom sig Δ₂ (renMetaLFBase μ b) Γs (renMetaAtom μ P) :=
  CanonArgs.renMeta hμ hP

/-- Meta renaming preserves LF type canonicality. -/
theorem CanonType.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {b : LFBase} :
    ∀ {A : LFType} {Γs : List SimpleTy} {μ : Nat → Nat},
      MetaRen μ Δ₁ Δ₂ → CanonType sig Δ₁ b Γs A →
      CanonType sig Δ₂ (renMetaLFBase μ b) Γs (renMetaLFType μ A)
  | .atom _, _, _, hμ, h => CanonAtom.renMeta hμ h
  | .imp _ _, _, _, hμ, ⟨ha, hc⟩ => ⟨ha.renMeta hμ, hc.renMeta hμ⟩
  | .pi _ _, _, _, hμ, ⟨ha, hc⟩ =>
      ⟨ha.renMeta hμ, by simpa [CanonType, renMetaLFType_erase] using hc.renMeta hμ⟩

/-- Meta renaming preserves LF context canonicality. -/
theorem CanonLFCtx.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat}
    (hμ : MetaRen μ Δ₁ Δ₂) {Ψ : LFCtx} (hΨ : CanonLFCtx sig Δ₁ Ψ) :
    CanonLFCtx sig Δ₂ (renMetaLFCtx μ Ψ) := by
  cases Ψ with
  | mk b es =>
    rcases hΨ with ⟨hb, hes⟩
    dsimp only at hb hes
    refine ⟨hb.renMeta hμ, ?_⟩
    induction es with
    | nil => trivial
    | cons e es ih =>
      rcases hes with ⟨hctx, hty⟩
      refine ⟨ih hctx, ?_⟩
      have hsk : (es.map (renMetaLFEntry μ)).map (fun x ↦ x.ty.erase) =
          es.map (fun x ↦ x.ty.erase) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro x _
        cases x
        simp
      cases e
      simpa [CanonLFEntries, renMetaLFCtx_mk, hsk] using hty.renMeta hμ

/-- Meta renaming preserves schema-element canonicality. -/
theorem CanonSchemaElem.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat}
    (hμ : MetaRen μ Δ₁ Δ₂) {se : SchemaElem} (h : CanonSchemaElem sig Δ₁ se) :
    CanonSchemaElem sig Δ₂ (renMetaSchemaElem μ se) := by
  unfold CanonSchemaElem at h ⊢
  suffices ∀ (Γs : List SimpleTy) (exts : List LFType),
      CanonSchemaElem.go sig Δ₁ se.body Γs exts →
      CanonSchemaElem.go sig Δ₂ (renMetaLFType μ se.body) Γs (exts.map (renMetaLFType μ)) from
    this [] se.existentials h
  intro Γs exts hexts
  induction exts generalizing Γs with
  | nil => simpa [CanonSchemaElem.go] using hexts.renMeta hμ
  | cons a rest ih =>
    rcases hexts with ⟨ha, hrest⟩
    exact ⟨by simpa using ha.renMeta hμ,
      by simpa [renMetaLFType_erase] using ih (a.erase :: Γs) hrest⟩

/-- Meta renaming preserves meta-type canonicality. -/
theorem CanonMetaType.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat}
    (hμ : MetaRen μ Δ₁ Δ₂) :
    ∀ {U : MetaType}, CanonMetaType sig Δ₁ U → CanonMetaType sig Δ₂ (renMetaType μ U)
  | .ctxObj Φ P, ⟨hΦ, hP⟩ =>
      ⟨hΦ.renMeta hμ, by
        have hP' := CanonAtom.renMeta hμ hP
        change CanonAtom sig Δ₂ (renMetaLFCtx μ Φ).base (renMetaLFCtx μ Φ).skels (renMetaAtom μ P)
        rw [renMetaLFCtx_skels]
        exact hP'⟩
  | .schema G, hG => by
      intro se hse
      simp only [renMetaSchema_eq_map, List.mem_map] at hse
      rcases hse with ⟨se₀, hmem, rfl⟩
      exact (hG se₀ hmem).renMeta hμ

/-- Meta renaming preserves computation-type canonicality. -/
theorem CanonCompType.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat}
    (hμ : MetaRen μ Δ₁ Δ₂) :
    ∀ {τ : CompType}, CanonCompType sig Δ₁ τ → CanonCompType sig Δ₂ (renMetaCompType μ τ)
  | .box Ψ P, ⟨hΨ, hP⟩ =>
      ⟨hΨ.renMeta hμ, by
        have hP' := CanonAtom.renMeta hμ hP
        change CanonAtom sig Δ₂ (renMetaLFCtx μ Ψ).base (renMetaLFCtx μ Ψ).skels (renMetaAtom μ P)
        rw [renMetaLFCtx_skels]
        exact hP'⟩
  | .arr _ _, ⟨h₁, h₂⟩ => ⟨h₁.renMeta hμ, h₂.renMeta hμ⟩
  | .piBox U _, ⟨hU, hτ⟩ => ⟨hU.renMeta hμ, hτ.renMeta (hμ.lift U)⟩

/-- Lookup in a canonical LF context yields a canonical LF type. -/
theorem CanonLFCtx.lookup_canon {sig : Signature} {Δ : MetaCtx} {Ψ : LFCtx}
    (hΨ : CanonLFCtx sig Δ Ψ) {i : Nat} {e : LFEntry} (hl : Ψ.lookup i = some e) :
    CanonType sig Δ Ψ.base Ψ.skels e.ty := by
  cases Ψ with
  | mk b es =>
    rcases hΨ with ⟨hb, hes⟩
    clear hb
    dsimp only at hes
    induction es generalizing i e with
    | nil => simp [LFCtx.lookup_eq] at hl
    | cons e₀ rest ih =>
      rcases hes with ⟨hrest, he₀⟩
      cases i with
      | zero =>
        change some ⟨e₀.kind, shiftLFType 1 e₀.ty⟩ = some e at hl
        injection hl with hl
        subst hl
        have hρ : SkelRen (· + 1) (rest.map fun x ↦ x.ty.erase)
            (e₀.ty.erase :: rest.map fun x ↦ x.ty.erase) := fun _ _ h ↦ h
        exact he₀.renLF (fun _ h ↦ h) hρ
      | succ i =>
        have hstep := LFCtx.lookup_cons_succ e₀ ⟨b, rest⟩ i
        change (LFCtx.mk b (e₀ :: rest)).lookup (i + 1) = _ at hstep
        rw [hstep] at hl
        cases hli : (LFCtx.mk b rest).lookup i with
        | none => simp [hli] at hl
        | some e' =>
          simp only [hli, Option.map_some, Option.some.injEq] at hl
          subst hl
          have hc := ih hli hrest
          have hρ : SkelRen (· + 1) (LFCtx.mk b rest).skels
              (LFCtx.mk b (e₀ :: rest)).skels := fun _ _ h ↦ h
          exact hc.renLF (fun _ h ↦ h) hρ

/-- Lookup in a canonical meta-context yields a canonical meta-type. -/
theorem CanonMetaCtx.lookup_canon {sig : Signature} {Δ : MetaCtx}
    (hΔ : CanonMetaCtx sig Δ) {k : Nat} {U : MetaType} (hl : MetaCtx.lookup Δ k = some U) :
    CanonMetaType sig Δ U := by
  induction Δ generalizing k U with
  | nil => simp at hl
  | cons U₀ rest ih =>
    rcases hΔ with ⟨hrest, hU₀⟩
    cases k with
    | zero =>
      rw [MetaCtx.lookup_cons_zero] at hl
      injection hl with hl
      subst hl
      exact hU₀.renMeta (MetaRen.weaken U₀ rest)
    | succ k =>
      rw [MetaCtx.lookup_cons_succ] at hl
      cases hlk : MetaCtx.lookup rest k with
      | none => simp [hlk] at hl
      | some U' =>
        simp only [hlk, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact (ih hrest hlk).renMeta (MetaRen.weaken U₀ rest)

/-- Canonical η-expansion of a canonical neutral term is canonical. -/
theorem CanonNorm.etaExpand {sig : Signature} {Δ : MetaCtx} {b : LFBase} :
    ∀ {α : SimpleTy} {Γs : List SimpleTy} {r : Neutral},
      CanonNeut sig Δ b Γs r α → CanonNorm sig Δ b Γs (etaExpand α r) α
  | .base, _, _, hr => .neut hr
  | .arr α₁ α₂, Γs, r, hr => by
      apply CanonNorm.lam
      apply CanonNorm.etaExpand
      refine .app (hr.renLF (fun _ h ↦ h) (fun _ _ h ↦ h)) ?_
      exact CanonNorm.etaExpand (.var rfl)

/-- Canonical identity substitution `idSubst Φ` is canonical in `Φ`. -/
theorem CanonSubst.idSubst {sig : Signature} {Δ : MetaCtx} {Φ : LFCtx}
    (hb : CanonBase Δ Φ.base) :
    CanonSubst sig Δ Φ.base Φ.skels (idSubst Φ) Φ.base Φ.skels := by
  rw [idSubst_eq_go]
  suffices ∀ (pre suf : List SimpleTy),
      CanonSubst sig Δ Φ.base (pre ++ suf) (idSubstGo Φ.base pre.length suf) Φ.base suf from
    this [] Φ.skels
  intro pre suf
  induction suf generalizing pre with
  | nil =>
    cases hbase : Φ.base with
    | empty => exact .empty
    | cvar ψ =>
      rw [hbase] at hb
      rcases hb with ⟨G, hG⟩
      exact .wk rfl hG
  | cons α rest ih =>
    have hrest := ih (pre ++ [α])
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at hrest
    refine .snoc hrest ?_
    apply CanonNorm.etaExpand
    refine .var ?_
    simp

/-! ## Public Semantic API Lemmas -/

/-- Characterization of `CanonAtom` via `CanonArgs`. -/
theorem canonAtom_iff {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {P : Atom} :
    CanonAtom sig Δ b Γs P ↔ CanonArgs sig Δ b Γs P.args (sig.atomArity P.head) :=
  Iff.rfl

/-- Characterization of `CanonType` on `.atom`. -/
theorem canonType_atom {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {P : Atom} :
    CanonType sig Δ b Γs (.atom P) ↔ CanonAtom sig Δ b Γs P :=
  Iff.rfl

/-- Characterization of `CanonType` on `.imp`. -/
theorem canonType_imp {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {A B : LFType} :
    CanonType sig Δ b Γs (.imp A B) ↔
      CanonType sig Δ b Γs A ∧ CanonType sig Δ b Γs B :=
  Iff.rfl

/-- Characterization of `CanonType` on `.pi`. -/
theorem canonType_pi {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {A B : LFType} :
    CanonType sig Δ b Γs (.pi A B) ↔
      CanonType sig Δ b Γs A ∧ CanonType sig Δ b (A.erase :: Γs) B :=
  Iff.rfl

/-- Characterization of `CanonSchemaElem` via `CanonSchemaElem.go`. -/
theorem canonSchemaElem_iff {sig : Signature} {Δ : MetaCtx} {se : SchemaElem} :
    CanonSchemaElem sig Δ se ↔ CanonSchemaElem.go sig Δ se.body [] se.existentials :=
  Iff.rfl

/-- Base case of `CanonSchemaElem.go`. -/
theorem canonSchemaElemGo_nil {sig : Signature} {Δ : MetaCtx} {body : LFType}
    {Γs : List SimpleTy} :
    CanonSchemaElem.go sig Δ body Γs [] ↔ CanonType sig Δ .empty Γs body :=
  Iff.rfl

/-- Cons case of `CanonSchemaElem.go`. -/
theorem canonSchemaElemGo_cons {sig : Signature} {Δ : MetaCtx} {body a : LFType}
    {Γs : List SimpleTy} {rest : List LFType} :
    CanonSchemaElem.go sig Δ body Γs (a :: rest) ↔
      CanonType sig Δ .empty Γs a ∧ CanonSchemaElem.go sig Δ body (a.erase :: Γs) rest :=
  Iff.rfl

end Papers.arxiv_2311_10439
