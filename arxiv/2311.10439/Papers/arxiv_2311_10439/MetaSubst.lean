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

public import Papers.arxiv_2311_10439.SimulSubst

/-!
# Meta-Substitution and Computation-Expression Substitution

This module defines:

1. **Meta-substitution** `metaSubst*` (`[\![ C / X ]\!]`, `main.tex:501-507, 690, 799`) for both
   contextual LF objects `(Φ̂ ⊢ R)` and first-class contexts `Ψ`, together with meta-renaming
   commutation (`RenCompat`) and the canonical identity theorem `metaSubstCompType_idMetaTerm_zero`.
2. **Computation-expression renamings and substitution** (`renCompExpr`, `renMetaCompExpr`,
   `compSubst`) used for proof-term construction in Figure 2 (`main.tex:682-706`).
-/

public section

namespace Papers.arxiv_2311_10439

/-- Domain simple-type skeletons of a meta-type (`Φ.skels` for `(Φ ⊢ P)`, `[]` for schemas). -/
@[expose] def MetaType.domSkels : MetaType → List SimpleTy
  | .ctxObj Φ _ => Φ.skels
  | .schema _ => []

/-- Meta renaming preserves `MetaType.domSkels`. -/
@[simp] theorem MetaType.domSkels_renMeta (μ : Nat → Nat) :
    ∀ U : MetaType, (renMetaType μ U).domSkels = U.domSkels
  | .ctxObj Φ _ => renMetaLFCtx_skels μ Φ
  | .schema _ => rfl

/-- Meta renaming commutes with `idMetaTerm`. -/
theorem renMetaTerm_idMetaTerm (μ : Nat → Nat) (k : Nat) :
    ∀ U : MetaType, renMetaTerm μ (idMetaTerm k U) = idMetaTerm (μ k) (renMetaType μ U)
  | .ctxObj Φ _ => by
      simp [idMetaTerm, renMetaTerm, renMetaType, renMetaNeut, renMetaSubst_idSubst,
        renMetaLFCtx_eraseCtx]
  | .schema _ => rfl

/-! ## Meta-Substitution (`metaSubst*`) -/

mutual
  /-- Meta-substitution `[\![ C / k ]\!] ` on neutral terms under `d` explicit LF bindings. -/
  @[expose] def metaSubstNeut (k : Nat) (C : MetaTerm) (skels : List SimpleTy) (d : Nat) :
      Neutral → Neutral
    | .var i => .var i
    | .const c => .const c
    | .app r n => .app (metaSubstNeut k C skels d r) (metaSubstNorm k C skels d n)
    | .mvar u σ =>
        let σ' := metaSubstSubst k C skels d σ
        if u = k then
          match C with
          | .ctxObj _ r₀ =>
              match simulSubstNorm 0 skels σ' (.neut r₀) with
              | .neut r' => r'
              | .lam _ => .const 0
          | .ctx _ => .const 0
        else if u > k then .mvar (u - 1) σ'
        else .mvar u σ'

  /-- Meta-substitution `[\![ C / k ]\!] ` on normal terms under `d` explicit LF bindings. -/
  @[expose] def metaSubstNorm (k : Nat) (C : MetaTerm) (skels : List SimpleTy) (d : Nat) :
      Normal → Normal
    | .neut r => .neut (metaSubstNeut k C skels d r)
    | .lam body => .lam (metaSubstNorm k C skels (d + 1) body)

  /-- Meta-substitution `[\![ C / k ]\!] ` on LF substitutions under `d` explicit LF bindings. -/
  @[expose] def metaSubstSubst (k : Nat) (C : MetaTerm) (skels : List SimpleTy) (d : Nat) :
      LFSubst → LFSubst
    | .empty => .empty
    | .wk ψ =>
        if ψ = k then
          match C with
          | .ctx Ψ₀ => idSubstGo Ψ₀.base d Ψ₀.skels
          | .ctxObj _ _ => .empty
        else if ψ > k then .wk (ψ - 1)
        else .wk ψ
    | .snoc σ m => .snoc (metaSubstSubst k C skels d σ) (metaSubstNorm k C skels d m)
end

/-- Meta-substitution on atomic LF types under `d` explicit LF bindings. -/
@[expose] def metaSubstAtom (k : Nat) (C : MetaTerm) (skels : List SimpleTy) (d : Nat)
    (P : Atom) : Atom :=
  ⟨P.head, P.args.map (metaSubstNorm k C skels d)⟩

/-- Meta-substitution on LF types under `d` explicit LF bindings. -/
@[expose] def metaSubstLFType (k : Nat) (C : MetaTerm) (skels : List SimpleTy) (d : Nat) :
    LFType → LFType
  | .atom P => .atom (metaSubstAtom k C skels d P)
  | .imp a b => .imp (metaSubstLFType k C skels d a) (metaSubstLFType k C skels d b)
  | .pi a b => .pi (metaSubstLFType k C skels d a) (metaSubstLFType k C skels (d + 1) b)

/-- Meta-substitution on a list of LF context entries (newest-first). -/
@[expose] def metaSubstLFEntries (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    List LFEntry → List LFEntry
  | [] => []
  | e :: es =>
      ⟨e.kind, metaSubstLFType k C skels es.length e.ty⟩ :: metaSubstLFEntries k C skels es

/-- Meta-substitution on an LF context `Ψ`. -/
@[expose] def metaSubstLFCtx (k : Nat) (C : MetaTerm) (skels : List SimpleTy) (Ψ : LFCtx) :
    LFCtx :=
  let es' := metaSubstLFEntries k C skels Ψ.entries
  match Ψ.base with
  | .empty => ⟨.empty, es'⟩
  | .cvar ψ =>
      if ψ = k then
        match C with
        | .ctx Ψ₀ => ⟨Ψ₀.base, es' ++ Ψ₀.entries⟩
        | .ctxObj _ _ => ⟨.empty, es'⟩
      else if ψ > k then ⟨.cvar (ψ - 1), es'⟩
      else ⟨.cvar ψ, es'⟩

/-- Meta-substitution on a list of existential schema types starting at LF depth `d`. -/
@[expose] def metaSubstSchemaExts (k : Nat) (C : MetaTerm) (skels : List SimpleTy) (d : Nat) :
    List LFType → List LFType
  | [] => []
  | a :: rest =>
      metaSubstLFType k C skels d a :: metaSubstSchemaExts k C skels (d + 1) rest

/-- Meta-substitution on a schema element. -/
@[expose] def metaSubstSchemaElem (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (se : SchemaElem) : SchemaElem :=
  ⟨metaSubstSchemaExts k C skels 0 se.existentials,
    metaSubstLFType k C skels se.existentials.length se.body⟩

/-- Meta-substitution on a context schema. -/
@[expose] def metaSubstSchema (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (G : ContextSchema) : ContextSchema :=
  G.map (metaSubstSchemaElem k C skels)

/-- Meta-substitution on a meta-type. -/
@[expose] def metaSubstMetaType (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    MetaType → MetaType
  | .ctxObj Φ P =>
      .ctxObj (metaSubstLFCtx k C skels Φ) (metaSubstAtom k C skels Φ.entries.length P)
  | .schema G => .schema (metaSubstSchema k C skels G)

/-- Meta-substitution `[\![ C / k ]\!] τ` on a computation type `τ` (`main.tex:690, 799`). -/
@[expose] def metaSubstCompType (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    CompType → CompType
  | .box Ψ P =>
      .box (metaSubstLFCtx k C skels Ψ) (metaSubstAtom k C skels Ψ.entries.length P)
  | .arr τ₁ τ₂ => .arr (metaSubstCompType k C skels τ₁) (metaSubstCompType k C skels τ₂)
  | .piBox U τ =>
      .piBox (metaSubstMetaType k C skels U)
        (metaSubstCompType (k + 1) (renMetaTerm Nat.succ C) skels τ)

/-- Top-level meta-substitution `[\![ C / 0 ]\!] τ` at meta-type `U`. -/
@[expose] def applyMetaSubst (C : MetaTerm) (U : MetaType) (τ : CompType) : CompType :=
  metaSubstCompType 0 C U.domSkels τ

/-- Meta-substitution preserves the `isBox` predicate on computation types. -/
@[simp] theorem metaSubstCompType_isBox (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    ∀ τ : CompType, (metaSubstCompType k C skels τ).isBox = τ.isBox
  | .box _ _ => rfl
  | .arr _ _ => rfl
  | .piBox _ _ => rfl

/-! ## Meta-Renaming Commutation with Meta-Substitution -/

mutual
  /-- General meta-renaming commutation with meta-substitution on neutral terms. -/
  theorem renMetaNeut_metaSubstNeut_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
      (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) :
      ∀ (d : Nat) (r : Neutral),
        renMetaNeut μ₁ (metaSubstNeut k C skels d r) =
          metaSubstNeut k' (renMetaTerm μ₁ C) skels d (renMetaNeut μ₂ r)
    | _, .var _ => rfl
    | _, .const _ => rfl
    | d, .app r n => by
        simp [metaSubstNeut, renMetaNeut, renMetaNeut_metaSubstNeut_compat hc C skels d r,
          renMetaNorm_metaSubstNorm_compat hc C skels d n]
    | d, .mvar u σ => by
        simp only [metaSubstNeut, renMetaNeut]
        have hσ := renMetaSubst_metaSubstSubst_compat hc C skels d σ
        by_cases heq : u = k
        · subst heq
          simp only [ite_true, hc.map_eq]
          cases C with
          | ctx Ψ₀ => rfl
          | ctxObj Ψhat r₀ =>
            rw [← hσ]
            simp only [renMetaTerm]
            have hr := renMetaNorm_simulSubstNorm μ₁ 0 skels
              (metaSubstSubst u (.ctxObj Ψhat r₀) skels d σ) (.neut r₀)
            change renMetaNeut μ₁
              (match simulSubstNorm 0 skels (metaSubstSubst u (.ctxObj Ψhat r₀) skels d σ)
                (.neut r₀) with
               | .neut r' => r' | .lam _ => .const 0) =
              match simulSubstNorm 0 skels
                (renMetaSubst μ₁ (metaSubstSubst u (.ctxObj Ψhat r₀) skels d σ))
                (renMetaNorm μ₁ (.neut r₀)) with
              | .neut r' => r' | .lam _ => .const 0
            rw [← hr]
            cases simulSubstNorm 0 skels (metaSubstSubst u (.ctxObj Ψhat r₀) skels d σ)
              (.neut r₀) <;>
              rfl
        · by_cases hgt : u > k
          · have ⟨hgt', hsub⟩ := hc.map_gt u hgt
            have hne' : ¬ (μ₂ u = k') := by omega
            simp [heq, hgt, hne', hgt', renMetaNeut, hσ, hsub]
          · have hlt : u < k := by omega
            have ⟨hlt', heq'⟩ := hc.map_lt u hlt
            have hne' : ¬ (μ₂ u = k') := by omega
            have hng' : ¬ (μ₂ u > k') := by omega
            simp only [heq, hgt, hne', hng', ite_false, renMetaNeut]
            rw [heq', hσ]

  /-- General meta-renaming commutation with meta-substitution on normal terms. -/
  theorem renMetaNorm_metaSubstNorm_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
      (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) :
      ∀ (d : Nat) (m : Normal),
        renMetaNorm μ₁ (metaSubstNorm k C skels d m) =
          metaSubstNorm k' (renMetaTerm μ₁ C) skels d (renMetaNorm μ₂ m)
    | d, .neut r => by
        simp [metaSubstNorm, renMetaNorm, renMetaNeut_metaSubstNeut_compat hc C skels d r]
    | d, .lam body => by
        simp [metaSubstNorm, renMetaNorm, renMetaNorm_metaSubstNorm_compat hc C skels (d + 1) body]

  /-- General meta-renaming commutation with meta-substitution on LF substitutions. -/
  theorem renMetaSubst_metaSubstSubst_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
      (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) :
      ∀ (d : Nat) (σ : LFSubst),
        renMetaSubst μ₁ (metaSubstSubst k C skels d σ) =
          metaSubstSubst k' (renMetaTerm μ₁ C) skels d (renMetaSubst μ₂ σ)
    | _, .empty => rfl
    | d, .wk ψ => by
        simp only [metaSubstSubst, renMetaSubst]
        by_cases heq : ψ = k
        · subst heq
          simp only [ite_true, hc.map_eq]
          cases C with
          | ctx Ψ₀ =>
            simp only [renMetaTerm, renMetaSubst_idSubstGo, renMetaLFCtx_skels]
            rfl
          | ctxObj _ _ => rfl
        · by_cases hgt : ψ > k
          · have ⟨hgt', hsub⟩ := hc.map_gt ψ hgt
            have hne' : ¬ (μ₂ ψ = k') := by omega
            simp [heq, hgt, hne', hgt', renMetaSubst, hsub]
          · have hlt : ψ < k := by omega
            have ⟨hlt', heq'⟩ := hc.map_lt ψ hlt
            have hne' : ¬ (μ₂ ψ = k') := by omega
            have hng' : ¬ (μ₂ ψ > k') := by omega
            simp only [heq, hgt, hne', hng', ite_false, renMetaSubst]
            rw [heq']
    | d, .snoc σ m => by
        simp [metaSubstSubst, renMetaSubst, renMetaSubst_metaSubstSubst_compat hc C skels d σ,
          renMetaNorm_metaSubstNorm_compat hc C skels d m]
end

/-- General meta-renaming commutation with meta-substitution on atomic types. -/
theorem renMetaAtom_metaSubstAtom_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) (d : Nat) (P : Atom) :
    renMetaAtom μ₁ (metaSubstAtom k C skels d P) =
      metaSubstAtom k' (renMetaTerm μ₁ C) skels d (renMetaAtom μ₂ P) := by
  cases P with
  | mk h args =>
    simp only [renMetaAtom_mk, metaSubstAtom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact renMetaNorm_metaSubstNorm_compat hc C skels d m

/-- General meta-renaming commutation with meta-substitution on LF types. -/
theorem renMetaLFType_metaSubstLFType_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) :
    ∀ (d : Nat) (A : LFType),
      renMetaLFType μ₁ (metaSubstLFType k C skels d A) =
        metaSubstLFType k' (renMetaTerm μ₁ C) skels d (renMetaLFType μ₂ A)
  | d, .atom P => by simp [metaSubstLFType, renMetaLFType, renMetaAtom_metaSubstAtom_compat hc]
  | d, .imp a b => by
      simp [metaSubstLFType, renMetaLFType,
        renMetaLFType_metaSubstLFType_compat hc C skels d a,
        renMetaLFType_metaSubstLFType_compat hc C skels d b]
  | d, .pi a b => by
      simp [metaSubstLFType, renMetaLFType,
        renMetaLFType_metaSubstLFType_compat hc C skels d a,
        renMetaLFType_metaSubstLFType_compat hc C skels (d + 1) b]

/-- General meta-renaming commutation with meta-substitution on LF context entries. -/
theorem renMetaLFEntries_metaSubstLFEntries_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) :
    ∀ es : List LFEntry,
      (metaSubstLFEntries k C skels es).map (renMetaLFEntry μ₁) =
        metaSubstLFEntries k' (renMetaTerm μ₁ C) skels (es.map (renMetaLFEntry μ₂))
  | [] => rfl
  | e :: es => by
      simp only [metaSubstLFEntries, List.map_cons, renMetaLFEntry, List.length_map]
      rw [renMetaLFType_metaSubstLFType_compat hc C skels es.length e.ty,
        renMetaLFEntries_metaSubstLFEntries_compat hc C skels es]

/-- General meta-renaming commutation with meta-substitution on LF contexts. -/
theorem renMetaLFCtx_metaSubstLFCtx_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) (Ψ : LFCtx) :
    renMetaLFCtx μ₁ (metaSubstLFCtx k C skels Ψ) =
      metaSubstLFCtx k' (renMetaTerm μ₁ C) skels (renMetaLFCtx μ₂ Ψ) := by
  cases Ψ with
  | mk b es =>
    have hes := renMetaLFEntries_metaSubstLFEntries_compat hc C skels es
    cases b with
    | empty =>
      simp [metaSubstLFCtx, renMetaLFCtx_mk, hes]
    | cvar ψ =>
      simp only [metaSubstLFCtx, renMetaLFCtx_mk, renMetaLFBase_cvar]
      by_cases heq : ψ = k
      · subst heq
        simp only [ite_true, hc.map_eq]
        cases C with
        | ctx Ψ₀ =>
          simp only [renMetaTerm_ctx, renMetaLFCtx_mk, renMetaLFCtx_base, renMetaLFCtx_entries,
            List.map_append, hes]
        | ctxObj _ _ =>
          simp [renMetaLFCtx_mk, hes]
      · by_cases hgt : ψ > k
        · have ⟨hgt', hsub⟩ := hc.map_gt ψ hgt
          have hne' : ¬ (μ₂ ψ = k') := by omega
          simp [renMetaLFCtx_mk, heq, hgt, hne', hgt', hes, hsub]
        · have hlt : ψ < k := by omega
          have ⟨hlt', heq'⟩ := hc.map_lt ψ hlt
          have hne' : ¬ (μ₂ ψ = k') := by omega
          have hng' : ¬ (μ₂ ψ > k') := by omega
          simp only [renMetaLFCtx_mk, renMetaLFBase_cvar, heq, hgt, hne', hng', ite_false]
          rw [heq', hes]

/-- General meta-renaming commutation with meta-substitution on schema existential lists. -/
theorem renMetaSchemaExts_metaSubstSchemaExts_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) :
    ∀ (d : Nat) (exts : List LFType),
      (metaSubstSchemaExts k C skels d exts).map (renMetaLFType μ₁) =
        metaSubstSchemaExts k' (renMetaTerm μ₁ C) skels d (exts.map (renMetaLFType μ₂))
  | _, [] => rfl
  | d, a :: rest => by
      simp [metaSubstSchemaExts, renMetaLFType_metaSubstLFType_compat hc C skels d a,
        renMetaSchemaExts_metaSubstSchemaExts_compat hc C skels (d + 1) rest]

/-- General meta-renaming commutation with meta-substitution on context schemas. -/
theorem renMetaSchema_metaSubstSchema_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) (G : ContextSchema) :
    renMetaSchema μ₁ (metaSubstSchema k C skels G) =
      metaSubstSchema k' (renMetaTerm μ₁ C) skels (renMetaSchema μ₂ G) := by
  simp only [renMetaSchema_eq_map, metaSubstSchema, List.map_map]
  apply List.map_congr_left
  intro se _
  cases se with
  | mk exts body =>
    simp only [Function.comp_apply, renMetaSchemaElem_mk, metaSubstSchemaElem, List.length_map]
    rw [renMetaSchemaExts_metaSubstSchemaExts_compat hc C skels 0 exts,
      renMetaLFType_metaSubstLFType_compat hc C skels exts.length body]

/-- General meta-renaming commutation with meta-substitution on meta-types. -/
theorem renMetaType_metaSubstMetaType_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) :
    ∀ U : MetaType,
      renMetaType μ₁ (metaSubstMetaType k C skels U) =
        metaSubstMetaType k' (renMetaTerm μ₁ C) skels (renMetaType μ₂ U)
  | .ctxObj Φ P => by
      simp only [metaSubstMetaType, renMetaType, renMetaLFCtx_metaSubstLFCtx_compat hc,
        renMetaAtom_metaSubstAtom_compat hc]
      simp [renMetaLFCtx]
  | .schema G => by
      simp [metaSubstMetaType, renMetaType, renMetaSchema_metaSubstSchema_compat hc]

/-- Meta renaming commutes with `metaSubstCompType` under `RenCompat`. -/
theorem renMetaCompType_metaSubstCompType_compat {μ₁ μ₂ : Nat → Nat} {k k' : Nat}
    (hc : RenCompat μ₁ μ₂ k k') (C : MetaTerm) (skels : List SimpleTy) :
    ∀ τ : CompType,
      renMetaCompType μ₁ (metaSubstCompType k C skels τ) =
        metaSubstCompType k' (renMetaTerm μ₁ C) skels (renMetaCompType μ₂ τ)
  | .box Ψ P => by
      simp only [metaSubstCompType, renMetaCompType, renMetaLFCtx_metaSubstLFCtx_compat hc,
        renMetaAtom_metaSubstAtom_compat hc]
      simp [renMetaLFCtx]
  | .arr τ₁ τ₂ => by
      simp [metaSubstCompType, renMetaCompType,
        renMetaCompType_metaSubstCompType_compat hc C skels τ₁,
        renMetaCompType_metaSubstCompType_compat hc C skels τ₂]
  | .piBox U τ => by
      simp only [metaSubstCompType, renMetaCompType, renMetaType_metaSubstMetaType_compat hc]
      have hstep :=
        renMetaCompType_metaSubstCompType_compat hc.lift (renMetaTerm Nat.succ C) skels τ
      have hC : renMetaTerm (liftRen μ₁) (renMetaTerm Nat.succ C) =
          renMetaTerm Nat.succ (renMetaTerm μ₁ C) := by
        cases C with
        | ctxObj Ψhat r =>
          cases Ψhat with
          | mk b len =>
            simp only [renMetaTerm_ctxObj, renMetaErasedCtx_mk, renMetaLFBase_comp,
              renMetaNeut_comp, liftRen_succ_comp]
        | ctx Ψ =>
          simp only [renMetaTerm_ctx, renMetaLFCtx_comp, liftRen_succ_comp]
      simpa [hC] using hstep

/-- Meta renaming commutes with `applyMetaSubst`. -/
theorem renMetaCompType_applyMetaSubst (μ : Nat → Nat) (C : MetaTerm) (U : MetaType)
    (τ : CompType) :
    renMetaCompType μ (applyMetaSubst C U τ) =
      applyMetaSubst (renMetaTerm μ C) (renMetaType μ U) (renMetaCompType (liftRen μ) τ) := by
  have hc0 : RenCompat μ (liftRen μ) 0 0 := RenCompat.liftN μ 0
  simpa [applyMetaSubst, MetaType.domSkels_renMeta] using
    renMetaCompType_metaSubstCompType_compat hc0 C U.domSkels τ

/-! ## Canonical Identity Theorem for Meta-Substitution -/

mutual
  private theorem metaSubstNeut_idMetaTerm_dupAt {sig : Signature} {Δ : MetaCtx} {b : LFBase}
      {k : Nat} {U : MetaType} (hk : MetaCtx.lookup Δ k = some U) :
      ∀ {Γs : List SimpleTy} {d : Nat} {r : Neutral} {β : SimpleTy},
        CanonNeut sig Δ b Γs r β →
        metaSubstNeut k (idMetaTerm k U) U.domSkels d (renMetaNeut (dupAt k) r) = r
    | _, _, _, _, .var _ => rfl
    | _, _, _, _, .const _ => rfl
    | _, d, _, _, .app hr hn => by
        simp [renMetaNeut, metaSubstNeut, metaSubstNeut_idMetaTerm_dupAt hk (d := d) hr,
          metaSubstNorm_idMetaTerm_dupAt hk (d := d) hn]
    | _, d, _, _, .mvar (u := u) (σ := σ) (Φ := Φ) (P := P) hu hσ => by
        simp only [renMetaNeut, metaSubstNeut, metaSubstSubst_idMetaTerm_dupAt hk (d := d) hσ]
        simp only [dupAt]
        by_cases hlt : u < k
        · have hne : ¬ (u = k) := by omega
          have hng : ¬ (u > k) := by omega
          simp [hlt, hne, hng]
        · by_cases heq : u = k
          · subst heq
            simp only [hlt, ite_false, ite_true]
            rw [hk] at hu
            injection hu with hU
            subst hU
            simp only [idMetaTerm, MetaType.domSkels, simulSubstNorm, simulSubstNeut, SRes.toNorm]
            rw [simulSubstSubst_idSubst_of_canonSubst hσ]
          · have hne' : ¬ (u + 1 = k) := by omega
            have hgt' : u + 1 > k := by omega
            simp [hlt, heq, hne', hgt']

  private theorem metaSubstNorm_idMetaTerm_dupAt {sig : Signature} {Δ : MetaCtx} {b : LFBase}
      {k : Nat} {U : MetaType} (hk : MetaCtx.lookup Δ k = some U) :
      ∀ {Γs : List SimpleTy} {d : Nat} {m : Normal} {β : SimpleTy},
        CanonNorm sig Δ b Γs m β →
        metaSubstNorm k (idMetaTerm k U) U.domSkels d (renMetaNorm (dupAt k) m) = m
    | _, d, _, _, .neut hr => by
        simp [renMetaNorm, metaSubstNorm, metaSubstNeut_idMetaTerm_dupAt hk (d := d) hr]
    | _, d, _, _, .lam hbody => by
        simp [renMetaNorm, metaSubstNorm, metaSubstNorm_idMetaTerm_dupAt hk (d := d + 1) hbody]

  private theorem metaSubstSubst_idMetaTerm_dupAt {sig : Signature} {Δ : MetaCtx} {b : LFBase}
      {k : Nat} {U : MetaType} (hk : MetaCtx.lookup Δ k = some U) :
      ∀ {Γs : List SimpleTy} {d : Nat} {σ : LFSubst} {Φb : LFBase} {skels : List SimpleTy},
        CanonSubst sig Δ b Γs σ Φb skels →
        metaSubstSubst k (idMetaTerm k U) U.domSkels d (renMetaSubst (dupAt k) σ) = σ
    | _, _, _, _, _, .empty => rfl
    | _, d, _, _, _, .wk (ψ := ψ) (G := G) _ hG => by
        simp only [renMetaSubst, metaSubstSubst, dupAt]
        by_cases hlt : ψ < k
        · have hne : ¬ (ψ = k) := by omega
          have hng : ¬ (ψ > k) := by omega
          simp [hlt, hne, hng]
        · by_cases heq : ψ = k
          · subst heq
            simp only [hlt, ite_false, ite_true]
            rw [hk] at hG
            injection hG with hU
            subst hU
            rfl
          · have hne' : ¬ (ψ + 1 = k) := by omega
            have hgt' : ψ + 1 > k := by omega
            simp [hlt, heq, hne', hgt']
    | _, d, _, _, _, .snoc hσ hm => by
        simp [renMetaSubst, metaSubstSubst, metaSubstSubst_idMetaTerm_dupAt hk (d := d) hσ,
          metaSubstNorm_idMetaTerm_dupAt hk (d := d) hm]
end

private theorem metaSubstAtom_idMetaTerm_dupAt {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {k d : Nat} {U : MetaType} {P : Atom}
    (hk : MetaCtx.lookup Δ k = some U) (hP : CanonAtom sig Δ b Γs P) :
    metaSubstAtom k (idMetaTerm k U) U.domSkels d (renMetaAtom (dupAt k) P) = P := by
  cases P with
  | mk h args =>
    rw [canonAtom_iff] at hP
    simp only [metaSubstAtom, renMetaAtom_mk, List.map_map]
    congr 1
    suffices ∀ {ms : List Normal} {sks : List SimpleTy},
        CanonArgs sig Δ b Γs ms sks →
        ms.map (metaSubstNorm k (idMetaTerm k U) U.domSkels d ∘ renMetaNorm (dupAt k)) = ms from
      this hP
    intro ms sks h
    induction ms generalizing sks with
    | nil => rfl
    | cons m ms ih =>
      cases sks with
      | nil => exact False.elim h
      | cons β sks =>
        simp only [List.map_cons, Function.comp_apply,
          metaSubstNorm_idMetaTerm_dupAt hk (d := d) h.1, ih h.2]

private theorem metaSubstLFType_idMetaTerm_dupAt {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {k : Nat} {U : MetaType} (hk : MetaCtx.lookup Δ k = some U) :
    ∀ {A : LFType} {Γs : List SimpleTy} {d : Nat},
      CanonType sig Δ b Γs A →
      metaSubstLFType k (idMetaTerm k U) U.domSkels d (renMetaLFType (dupAt k) A) = A
  | .atom _, _, d, h => by
      simp [renMetaLFType, metaSubstLFType, metaSubstAtom_idMetaTerm_dupAt hk (d := d) h]
  | .imp _ _, _, d, ⟨ha, hc⟩ => by
      simp [renMetaLFType, metaSubstLFType, metaSubstLFType_idMetaTerm_dupAt hk (d := d) ha,
        metaSubstLFType_idMetaTerm_dupAt hk (d := d) hc]
  | .pi _ _, _, d, ⟨ha, hc⟩ => by
      simp [renMetaLFType, metaSubstLFType, metaSubstLFType_idMetaTerm_dupAt hk (d := d) ha,
        metaSubstLFType_idMetaTerm_dupAt hk (d := d + 1) hc]

private theorem metaSubstLFCtx_idMetaTerm_dupAt {sig : Signature} {Δ : MetaCtx}
    {k : Nat} {U : MetaType} (hk : MetaCtx.lookup Δ k = some U) {Ψ : LFCtx}
    (hΨ : CanonLFCtx sig Δ Ψ) :
    metaSubstLFCtx k (idMetaTerm k U) U.domSkels (renMetaLFCtx (dupAt k) Ψ) = Ψ := by
  cases Ψ with
  | mk b es =>
    rcases hΨ with ⟨hb, hes⟩
    dsimp only at hb hes
    have hesEq : metaSubstLFEntries k (idMetaTerm k U) U.domSkels
        (es.map (renMetaLFEntry (dupAt k))) = es := by
      induction es with
      | nil => rfl
      | cons e rest ih =>
        rcases hes with ⟨hrest, he⟩
        cases e
        simp only [List.map_cons, metaSubstLFEntries, renMetaLFEntry_mk, List.length_map]
        rw [metaSubstLFType_idMetaTerm_dupAt hk (d := rest.length) he, ih hrest]
    cases b with
    | empty => simp [renMetaLFCtx_mk, metaSubstLFCtx, hesEq]
    | cvar ψ =>
      rcases hb with ⟨G, hG⟩
      simp only [renMetaLFCtx_mk, renMetaLFBase_cvar, metaSubstLFCtx, hesEq]
      by_cases hlt : ψ < k
      · rw [dupAt_of_lt hlt]
        have hne : ¬ (ψ = k) := by omega
        have hng : ¬ (ψ > k) := by omega
        simp [hne, hng]
      · by_cases heq : ψ = k
        · subst heq
          rw [dupAt_of_eq]
          simp only [ite_true]
          rw [hk] at hG
          injection hG with hU
          subst hU
          simp
        · rw [dupAt_of_gt (by omega)]
          have hne' : ¬ (ψ + 1 = k) := by omega
          have hgt' : ψ + 1 > k := by omega
          simp [hne', hgt']

private theorem metaSubstSchemaElem_idMetaTerm_dupAt {sig : Signature} {Δ : MetaCtx}
    {k : Nat} {U : MetaType} (hk : MetaCtx.lookup Δ k = some U) {se : SchemaElem}
    (hse : CanonSchemaElem sig Δ se) :
    metaSubstSchemaElem k (idMetaTerm k U) U.domSkels (renMetaSchemaElem (dupAt k) se) = se := by
  cases se with
  | mk exts body =>
    rw [canonSchemaElem_iff] at hse
    simp only [renMetaSchemaElem_mk, metaSubstSchemaElem, List.length_map]
    suffices ∀ (Γs : List SimpleTy) (es : List LFType),
        CanonSchemaElem.go sig Δ body Γs es →
        metaSubstSchemaExts k (idMetaTerm k U) U.domSkels Γs.length
          (es.map (renMetaLFType (dupAt k))) = es ∧
        metaSubstLFType k (idMetaTerm k U) U.domSkels (Γs.length + es.length)
          (renMetaLFType (dupAt k) body) = body by
      have ⟨h1, h2⟩ := this [] exts hse
      simp only [List.length_nil, Nat.zero_add] at h1 h2
      rw [h1, h2]
    intro Γs es hgo
    induction es generalizing Γs with
    | nil =>
      refine ⟨rfl, ?_⟩
      simpa using metaSubstLFType_idMetaTerm_dupAt hk (d := Γs.length) hgo
    | cons a rest ih =>
      rcases hgo with ⟨ha, hrest⟩
      have ⟨h1, h2⟩ := ih (a.erase :: Γs) hrest
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, metaSubstSchemaExts]
        rw [metaSubstLFType_idMetaTerm_dupAt hk (d := Γs.length) ha]
        simpa using h1
      · have hlen : Γs.length + (a :: rest).length = (a.erase :: Γs).length + rest.length := by
          simp; omega
        rw [hlen]
        exact h2

private theorem metaSubstMetaType_idMetaTerm_dupAt {sig : Signature} {Δ : MetaCtx}
    {k : Nat} {U : MetaType} (hk : MetaCtx.lookup Δ k = some U) :
    ∀ {V : MetaType}, CanonMetaType sig Δ V →
      metaSubstMetaType k (idMetaTerm k U) U.domSkels (renMetaType (dupAt k) V) = V
  | .ctxObj Φ P, ⟨hΦ, hP⟩ => by
      simp only [renMetaType_ctxObj, metaSubstMetaType, metaSubstLFCtx_idMetaTerm_dupAt hk hΦ]
      have hlen : (renMetaLFCtx (dupAt k) Φ).entries.length = Φ.entries.length := by
        simp
      rw [hlen, metaSubstAtom_idMetaTerm_dupAt hk hP]
  | .schema G, hG => by
      simp only [renMetaType_schema, metaSubstMetaType, renMetaSchema_eq_map, metaSubstSchema,
        List.map_map]
      congr 1
      induction G with
      | nil => rfl
      | cons se rest ih =>
        simp only [List.map_cons, Function.comp_apply]
        rw [metaSubstSchemaElem_idMetaTerm_dupAt hk (hG se (by simp)),
          ih (fun s hs ↦ hG s (by simp [hs]))]

private theorem metaSubstCompType_idMetaTerm_dupAt {sig : Signature} :
    ∀ {τ : CompType} {Δ : MetaCtx} {k : Nat} {U : MetaType},
      MetaCtx.lookup Δ k = some U → CanonCompType sig Δ τ →
      metaSubstCompType k (idMetaTerm k U) U.domSkels (renMetaCompType (dupAt k) τ) = τ
  | .box Ψ P, _, k, _, hk, ⟨hΨ, hP⟩ => by
      simp only [renMetaCompType_box, metaSubstCompType, metaSubstLFCtx_idMetaTerm_dupAt hk hΨ]
      have hlen : (renMetaLFCtx (dupAt k) Ψ).entries.length = Ψ.entries.length := by
        simp
      rw [hlen, metaSubstAtom_idMetaTerm_dupAt hk hP]
  | .arr _ _, _, _, _, hk, ⟨h₁, h₂⟩ => by
      simp [metaSubstCompType, metaSubstCompType_idMetaTerm_dupAt hk h₁,
        metaSubstCompType_idMetaTerm_dupAt hk h₂]
  | .piBox V _, Δ, k, U, hk, ⟨hV, hτ⟩ => by
      simp only [renMetaCompType_piBox, metaSubstCompType, metaSubstMetaType_idMetaTerm_dupAt hk hV,
        liftRen_dupAt]
      have hk' : MetaCtx.lookup (V :: Δ) (k + 1) = some (shiftMetaType 1 U) := by
        rw [MetaCtx.lookup_cons_succ, hk]; rfl
      have hstep := metaSubstCompType_idMetaTerm_dupAt hk' hτ
      have hC : renMetaTerm Nat.succ (idMetaTerm k U) = idMetaTerm (k + 1) (shiftMetaType 1 U) :=
        renMetaTerm_idMetaTerm Nat.succ k U
      have hsk : (shiftMetaType 1 U).domSkels = U.domSkels := MetaType.domSkels_renMeta _ U
      simpa [hC, hsk] using hstep

/-- Canonical identity theorem for meta-substitution at index `0` (`[\![ X / X ]\!] τ = τ`),
used in `Π^□ R` invertibility (Lemma 1c) and `Π^□` identity admissibility (Theorem 2d). -/
theorem applyMetaSubst_idMetaTerm_zero {sig : Signature} {Δ : MetaCtx} {U : MetaType}
    {τ : CompType} (hτ : CanonCompType sig (U :: Δ) τ) :
    applyMetaSubst (idMetaTerm 0 (shiftMetaType 1 U)) (shiftMetaType 1 U)
      (renMetaCompType (liftRen Nat.succ) τ) = τ := by
  have hk : MetaCtx.lookup (U :: Δ) 0 = some (shiftMetaType 1 U) := rfl
  simpa [applyMetaSubst, dupAt_zero] using metaSubstCompType_idMetaTerm_dupAt hk hτ

/-! ## Computation-Expression Renaming and Substitution -/

/-- Rename computation variables (`y ∈ Γ`) in a computation expression `E`. -/
@[expose] def renCompExpr (ρ : Nat → Nat) : CompExpr → CompExpr
  | .var y => .var (ρ y)
  | .box Ψhat r => .box Ψhat r
  | .letBox e₁ e₂ => .letBox (renCompExpr ρ e₁) (renCompExpr ρ e₂)
  | .fn body => .fn (renCompExpr (liftRen ρ) body)
  | .app e₁ e₂ => .app (renCompExpr ρ e₁) (renCompExpr ρ e₂)
  | .mlam body => .mlam (renCompExpr ρ body)
  | .mapp e C => .mapp (renCompExpr ρ e) C

/-- Rename meta/context variables (`X ∈ Δ`) in a computation expression `E`. -/
@[expose] def renMetaCompExpr (μ : Nat → Nat) : CompExpr → CompExpr
  | .var y => .var y
  | .box Ψhat r => .box (renMetaErasedCtx μ Ψhat) (renMetaNeut μ r)
  | .letBox e₁ e₂ => .letBox (renMetaCompExpr μ e₁) (renMetaCompExpr (liftRen μ) e₂)
  | .fn body => .fn (renMetaCompExpr μ body)
  | .app e₁ e₂ => .app (renMetaCompExpr μ e₁) (renMetaCompExpr μ e₂)
  | .mlam body => .mlam (renMetaCompExpr (liftRen μ) body)
  | .mapp e C => .mapp (renMetaCompExpr μ e) (renMetaTerm μ C)

/-- Substitute computation expression `e₀` for computation variable `k` in `E` (`[e₀ / y] E`,
`main.tex:690, 692`). -/
@[expose] def compSubst (k : Nat) (e₀ : CompExpr) : CompExpr → CompExpr
  | .var y =>
      if y = k then e₀
      else if y > k then .var (y - 1)
      else .var y
  | .box Ψhat r => .box Ψhat r
  | .letBox e₁ e₂ =>
      .letBox (compSubst k e₀ e₁) (compSubst k (renMetaCompExpr Nat.succ e₀) e₂)
  | .fn body => .fn (compSubst (k + 1) (renCompExpr Nat.succ e₀) body)
  | .app e₁ e₂ => .app (compSubst k e₀ e₁) (compSubst k e₀ e₂)
  | .mlam body => .mlam (compSubst k (renMetaCompExpr Nat.succ e₀) body)
  | .mapp e C => .mapp (compSubst k e₀ e) C

/-! ## Public Semantic API Lemmas -/

/-- `MetaType.domSkels` on `.ctxObj`. -/
@[simp] theorem MetaType.domSkels_ctxObj (Φ : LFCtx) (P : Atom) :
    (MetaType.ctxObj Φ P).domSkels = Φ.skels := rfl

/-- `MetaType.domSkels` on `.schema`. -/
@[simp] theorem MetaType.domSkels_schema (G : ContextSchema) :
    (MetaType.schema G).domSkels = [] := rfl

/-- Meta-substitution on an atomic type `⟨h, args⟩`. -/
@[simp] theorem metaSubstAtom_mk (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (d h : Nat) (args : List Normal) :
    metaSubstAtom k C skels d ⟨h, args⟩ = ⟨h, args.map (metaSubstNorm k C skels d)⟩ := rfl

/-- Meta-substitution on `[]` LF entries. -/
@[simp] theorem metaSubstLFEntries_nil (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    metaSubstLFEntries k C skels [] = [] := rfl

/-- Meta-substitution on `e :: es` LF entries. -/
@[simp] theorem metaSubstLFEntries_cons (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (e : LFEntry) (es : List LFEntry) :
    metaSubstLFEntries k C skels (e :: es) =
      ⟨e.kind, metaSubstLFType k C skels es.length e.ty⟩ ::
        metaSubstLFEntries k C skels es := rfl

/-- Meta-substitution on an empty-base LF context. -/
@[simp] theorem metaSubstLFCtx_empty_base (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (es : List LFEntry) :
    metaSubstLFCtx k C skels ⟨.empty, es⟩ = ⟨.empty, metaSubstLFEntries k C skels es⟩ := rfl

/-- Meta-substitution on the empty LF context. -/
@[simp] theorem metaSubstLFCtx_empty (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    metaSubstLFCtx k C skels LFCtx.empty = LFCtx.empty := rfl

/-- Meta-substitution on a context-variable-based LF context `⟨.cvar ψ, es⟩`. -/
theorem metaSubstLFCtx_cvar (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (ψ : Nat) (es : List LFEntry) :
    metaSubstLFCtx k C skels ⟨.cvar ψ, es⟩ =
      if ψ = k then
        match C with
        | .ctx Ψ₀ => ⟨Ψ₀.base, metaSubstLFEntries k C skels es ++ Ψ₀.entries⟩
        | .ctxObj _ _ => ⟨.empty, metaSubstLFEntries k C skels es⟩
      else if ψ > k then ⟨.cvar (ψ - 1), metaSubstLFEntries k C skels es⟩
      else ⟨.cvar ψ, metaSubstLFEntries k C skels es⟩ := rfl

/-- Meta-substitution on `[]` schema existentials. -/
@[simp] theorem metaSubstSchemaExts_nil (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (d : Nat) : metaSubstSchemaExts k C skels d [] = [] := rfl

/-- Meta-substitution on `a :: rest` schema existentials. -/
@[simp] theorem metaSubstSchemaExts_cons (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (d : Nat) (a : LFType) (rest : List LFType) :
    metaSubstSchemaExts k C skels d (a :: rest) =
      metaSubstLFType k C skels d a :: metaSubstSchemaExts k C skels (d + 1) rest := rfl

/-- Meta-substitution on a schema element `⟨exts, body⟩`. -/
@[simp] theorem metaSubstSchemaElem_mk (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (exts : List LFType) (body : LFType) :
    metaSubstSchemaElem k C skels ⟨exts, body⟩ =
      ⟨metaSubstSchemaExts k C skels 0 exts,
        metaSubstLFType k C skels exts.length body⟩ := rfl

/-- Meta-substitution on `[]` context schema. -/
@[simp] theorem metaSubstSchema_nil (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    metaSubstSchema k C skels [] = [] := rfl

/-- Meta-substitution on `se :: G` context schema. -/
@[simp] theorem metaSubstSchema_cons (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (se : SchemaElem) (G : ContextSchema) :
    metaSubstSchema k C skels (se :: G) =
      metaSubstSchemaElem k C skels se :: metaSubstSchema k C skels G := rfl

/-- Membership in `metaSubstSchema k C skels G`. -/
theorem mem_metaSubstSchema {k : Nat} {C : MetaTerm} {skels : List SimpleTy}
    {G : ContextSchema} {se : SchemaElem} :
    se ∈ metaSubstSchema k C skels G ↔
      ∃ se₀ ∈ G, metaSubstSchemaElem k C skels se₀ = se :=
  List.mem_map

/-- Meta-substitution on `.ctxObj` meta-type. -/
@[simp] theorem metaSubstMetaType_ctxObj (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (Φ : LFCtx) (P : Atom) :
    metaSubstMetaType k C skels (.ctxObj Φ P) =
      .ctxObj (metaSubstLFCtx k C skels Φ)
        (metaSubstAtom k C skels Φ.entries.length P) := rfl

/-- Meta-substitution on `.schema` meta-type. -/
@[simp] theorem metaSubstMetaType_schema (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (G : ContextSchema) :
    metaSubstMetaType k C skels (.schema G) = .schema (metaSubstSchema k C skels G) := rfl

/-- Meta-substitution on `.box` computation type. -/
@[simp] theorem metaSubstCompType_box (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (Ψ : LFCtx) (P : Atom) :
    metaSubstCompType k C skels (.box Ψ P) =
      .box (metaSubstLFCtx k C skels Ψ)
        (metaSubstAtom k C skels Ψ.entries.length P) := rfl

/-- Meta-substitution on `.arr` computation type. -/
@[simp] theorem metaSubstCompType_arr (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (τ₁ τ₂ : CompType) :
    metaSubstCompType k C skels (.arr τ₁ τ₂) =
      .arr (metaSubstCompType k C skels τ₁) (metaSubstCompType k C skels τ₂) := rfl

/-- Meta-substitution on `.piBox` computation type. -/
@[simp] theorem metaSubstCompType_piBox (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (U : MetaType) (τ : CompType) :
    metaSubstCompType k C skels (.piBox U τ) =
      .piBox (metaSubstMetaType k C skels U)
        (metaSubstCompType (k + 1) (renMetaTerm Nat.succ C) skels τ) := rfl

/-- Characterization of `applyMetaSubst` via `metaSubstCompType`. -/
theorem applyMetaSubst_eq (C : MetaTerm) (U : MetaType) (τ : CompType) :
    applyMetaSubst C U τ = metaSubstCompType 0 C U.domSkels τ := rfl

end Papers.arxiv_2311_10439
