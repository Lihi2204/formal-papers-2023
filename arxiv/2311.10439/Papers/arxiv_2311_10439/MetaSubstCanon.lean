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

public import Papers.arxiv_2311_10439.Typing

/-!
# Canonicality Preservation Under Meta-Substitution

This module proves that meta-substitution `applyMetaSubst C U τ` (`[\![ C / X ]\!] τ`) preserves
simple-type canonical η-longness (`CanonCompType.applyMetaSubst`) whenever `Δ ⊩ C ⇐ U` holds for a
canonical meta-type `U`. This supports the `Π^□ L` case of computation-level completeness
(Theorem 2d).
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Meta-Substitution on Shifted Terms -/

mutual
  private theorem metaSubstNeut_shiftAt (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
      ∀ (d : Nat) (r : Neutral), metaSubstNeut k C skels d (renMetaNeut (shiftAt k) r) = r
    | _, .var _ => rfl
    | _, .const _ => rfl
    | d, .app r n => by
        simp [renMetaNeut, metaSubstNeut, metaSubstNeut_shiftAt k C skels d r,
          metaSubstNorm_shiftAt k C skels d n]
    | d, .mvar u σ => by
        simp only [renMetaNeut, metaSubstNeut, metaSubstSubst_shiftAt k C skels d σ, shiftAt]
        by_cases hlt : u < k
        · have hne : ¬ (u = k) := by omega
          have hng : ¬ (u > k) := by omega
          simp [hlt, hne, hng]
        · have hne : ¬ (u + 1 = k) := by omega
          have hgt : u + 1 > k := by omega
          simp [hlt, hne, hgt]

  private theorem metaSubstNorm_shiftAt (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
      ∀ (d : Nat) (m : Normal), metaSubstNorm k C skels d (renMetaNorm (shiftAt k) m) = m
    | d, .neut r => by
        simp [renMetaNorm, metaSubstNorm, metaSubstNeut_shiftAt k C skels d r]
    | d, .lam body => by
        simp [renMetaNorm, metaSubstNorm, metaSubstNorm_shiftAt k C skels (d + 1) body]

  private theorem metaSubstSubst_shiftAt (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
      ∀ (d : Nat) (σ : LFSubst), metaSubstSubst k C skels d (renMetaSubst (shiftAt k) σ) = σ
    | _, .empty => rfl
    | d, .wk ψ => by
        simp only [renMetaSubst, metaSubstSubst, shiftAt]
        by_cases hlt : ψ < k
        · have hne : ¬ (ψ = k) := by omega
          have hng : ¬ (ψ > k) := by omega
          simp [hlt, hne, hng]
        · have hne : ¬ (ψ + 1 = k) := by omega
          have hgt : ψ + 1 > k := by omega
          simp [hlt, hne, hgt]
    | d, .snoc σ m => by
        simp [renMetaSubst, metaSubstSubst, metaSubstSubst_shiftAt k C skels d σ,
          metaSubstNorm_shiftAt k C skels d m]
end

private theorem metaSubstAtom_shiftAt (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (d : Nat) (P : Atom) :
    metaSubstAtom k C skels d (renMetaAtom (shiftAt k) P) = P := by
  cases P with
  | mk h args =>
    simp only [renMetaAtom_mk, metaSubstAtom_mk, List.map_map]
    congr 1
    induction args with
    | nil => rfl
    | cons m rest ih =>
      simp [Function.comp_apply, metaSubstNorm_shiftAt, ih]

private theorem metaSubstLFType_shiftAt (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    ∀ (d : Nat) (A : LFType), metaSubstLFType k C skels d (renMetaLFType (shiftAt k) A) = A
  | d, .atom P => by simp [renMetaLFType, metaSubstLFType, metaSubstAtom_shiftAt]
  | d, .imp a b => by
      simp [renMetaLFType, metaSubstLFType, metaSubstLFType_shiftAt k C skels d a,
        metaSubstLFType_shiftAt k C skels d b]
  | d, .pi a b => by
      simp [renMetaLFType, metaSubstLFType, metaSubstLFType_shiftAt k C skels d a,
        metaSubstLFType_shiftAt k C skels (d + 1) b]

private theorem metaSubstLFEntries_shiftAt (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    ∀ es : List LFEntry,
      metaSubstLFEntries k C skels (es.map (renMetaLFEntry (shiftAt k))) = es
  | [] => rfl
  | e :: rest => by
      simp only [List.map_cons, metaSubstLFEntries, renMetaLFEntry, List.length_map]
      rw [metaSubstLFType_shiftAt, metaSubstLFEntries_shiftAt]

private theorem metaSubstLFCtx_shiftAt (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (Ψ : LFCtx) : metaSubstLFCtx k C skels (renMetaLFCtx (shiftAt k) Ψ) = Ψ := by
  cases Ψ with
  | mk b es =>
    cases b with
    | empty =>
      simp [renMetaLFCtx_mk, metaSubstLFCtx_empty_base, metaSubstLFEntries_shiftAt]
    | cvar ψ =>
      simp only [renMetaLFCtx_mk, renMetaLFBase_cvar, metaSubstLFCtx_cvar,
        metaSubstLFEntries_shiftAt]
      by_cases hlt : ψ < k
      · rw [shiftAt_of_lt hlt]
        have hne : ¬ (ψ = k) := by omega
        have hng : ¬ (ψ > k) := by omega
        simp [hne, hng]
      · have hge : k ≤ ψ := Nat.le_of_not_lt hlt
        rw [shiftAt_of_ge hge]
        have hne : ¬ (ψ + 1 = k) := by omega
        have hgt : ψ + 1 > k := by omega
        simp [hne, hgt]

private theorem metaSubstSchemaExts_shiftAt (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    ∀ (d : Nat) (exts : List LFType),
      metaSubstSchemaExts k C skels d (exts.map (renMetaLFType (shiftAt k))) = exts
  | _, [] => rfl
  | d, a :: rest => by
      simp [metaSubstLFType_shiftAt,
        metaSubstSchemaExts_shiftAt k C skels (d + 1) rest]

private theorem metaSubstSchema_shiftAt (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (G : ContextSchema) : metaSubstSchema k C skels (renMetaSchema (shiftAt k) G) = G := by
  induction G with
  | nil => rfl
  | cons se rest ih =>
    cases se with
    | mk exts body =>
      simp only [renMetaSchema_cons, metaSubstSchema_cons, renMetaSchemaElem_mk,
        metaSubstSchemaElem_mk, List.length_map]
      rw [metaSubstSchemaExts_shiftAt, metaSubstLFType_shiftAt, ih]

private theorem metaSubstMetaType_shiftAt (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    ∀ U : MetaType, metaSubstMetaType k C skels (renMetaType (shiftAt k) U) = U
  | .ctxObj Φ P => by
      simp only [renMetaType_ctxObj, metaSubstMetaType_ctxObj, metaSubstLFCtx_shiftAt]
      have hlen : (renMetaLFCtx (shiftAt k) Φ).entries.length = Φ.entries.length := by
        simp
      rw [hlen, metaSubstAtom_shiftAt]
  | .schema G => by simp [metaSubstSchema_shiftAt]

/-! ## Erasure and Context-Base Tracking Under Meta-Substitution -/

private theorem metaSubstLFType_erase (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    ∀ (d : Nat) (A : LFType), (metaSubstLFType k C skels d A).erase = A.erase
  | _, .atom _ => rfl
  | d, .imp a b => by
      simp [metaSubstLFType, LFType.erase, metaSubstLFType_erase k C skels d a,
        metaSubstLFType_erase k C skels d b]
  | d, .pi a b => by
      simp [metaSubstLFType, LFType.erase, metaSubstLFType_erase k C skels d a,
        metaSubstLFType_erase k C skels (d + 1) b]

private theorem metaSubstLFEntries_skels (k : Nat) (C : MetaTerm) (skels : List SimpleTy) :
    ∀ es : List LFEntry,
      (metaSubstLFEntries k C skels es).map (fun e ↦ e.ty.erase) =
        es.map (fun e ↦ e.ty.erase)
  | [] => rfl
  | e :: rest => by
      simp [metaSubstLFEntries, metaSubstLFType_erase, metaSubstLFEntries_skels k C skels rest]

private def substBase (k : Nat) (C : MetaTerm) : LFBase → LFBase
  | .empty => .empty
  | .cvar ψ =>
      if ψ = k then
        match C with
        | .ctx Ψ₀ => Ψ₀.base
        | .ctxObj _ _ => .empty
      else if ψ > k then .cvar (ψ - 1)
      else .cvar ψ

private def substSkels (k : Nat) (C : MetaTerm) (b : LFBase) (Γs : List SimpleTy) :
    List SimpleTy :=
  match b with
  | .empty => Γs
  | .cvar ψ =>
      if ψ = k then
        match C with
        | .ctx Ψ₀ => Γs ++ Ψ₀.skels
        | .ctxObj _ _ => Γs
      else Γs

private theorem metaSubstLFCtx_base (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (Ψ : LFCtx) : (metaSubstLFCtx k C skels Ψ).base = substBase k C Ψ.base := by
  cases Ψ with
  | mk b es =>
    cases b with
    | empty => rfl
    | cvar ψ =>
      simp only [metaSubstLFCtx_cvar, substBase]
      split
      · cases C <;> rfl
      · split <;> rfl

private theorem metaSubstLFCtx_skels (k : Nat) (C : MetaTerm) (skels : List SimpleTy)
    (Ψ : LFCtx) : (metaSubstLFCtx k C skels Ψ).skels = substSkels k C Ψ.base Ψ.skels := by
  cases Ψ with
  | mk b es =>
    cases b with
    | empty =>
      simp [metaSubstLFCtx_empty_base, LFCtx.skels_mk, substSkels, metaSubstLFEntries_skels]
    | cvar ψ =>
      simp only [metaSubstLFCtx_cvar, substSkels]
      split
      · cases C with
        | ctx Ψ₀ =>
          simp [LFCtx.skels_eq_map, List.map_append, metaSubstLFEntries_skels]
        | ctxObj _ _ =>
          simp [LFCtx.skels_mk, metaSubstLFEntries_skels]
      · split <;> simp [LFCtx.skels_mk, metaSubstLFEntries_skels]

private theorem substSkels_cons (k : Nat) (C : MetaTerm) (b : LFBase) (α : SimpleTy)
    (Γs : List SimpleTy) : substSkels k C b (α :: Γs) = α :: substSkels k C b Γs := by
  cases b with
  | empty => rfl
  | cvar ψ =>
    simp only [substSkels]
    split
    · cases C <;> rfl
    · rfl

private theorem substSkels_getElem?_of_some (k : Nat) (C : MetaTerm) (b : LFBase)
    {Γs : List SimpleTy} {i : Nat} {β : SimpleTy} (hi : Γs[i]? = some β) :
    (substSkels k C b Γs)[i]? = some β := by
  cases b with
  | empty => exact hi
  | cvar ψ =>
    simp only [substSkels]
    split
    · cases C with
      | ctx Ψ₀ =>
        have hlt : i < Γs.length :=
          match Nat.lt_or_ge i Γs.length with
          | .inl h => h
          | .inr h => by rw [List.getElem?_eq_none h] at hi; exact nomatch hi
        simpa [List.getElem?_append_left hlt] using hi
      | ctxObj _ _ => exact hi
    · exact hi

private theorem renMetaLFBase_substBase (k : Nat) (C : MetaTerm) (b : LFBase) :
    renMetaLFBase Nat.succ (substBase k C b) =
      substBase (k + 1) (renMetaTerm Nat.succ C) (renMetaLFBase Nat.succ b) := by
  cases b with
  | empty => rfl
  | cvar ψ =>
    simp only [substBase, renMetaLFBase_cvar]
    by_cases heq : ψ = k
    · subst heq
      simp only [ite_true]
      cases C with
      | ctx Ψ₀ => cases Ψ₀.base <;> rfl
      | ctxObj _ _ => rfl
    · by_cases hgt : ψ > k
      · have hne' : ¬ (ψ + 1 = k + 1) := by omega
        have hgt' : ψ + 1 > k + 1 := by omega
        simp only [heq, hgt, hne', hgt', ite_false, ite_true, renMetaLFBase_cvar]
        congr 1; omega
      · have hng' : ¬ (ψ + 1 > k + 1) := by omega
        simp [heq, hgt, hng']

private theorem substBase_shiftAt (k : Nat) (C : MetaTerm) (b : LFBase) :
    substBase k C (renMetaLFBase (shiftAt k) b) = b := by
  cases b with
  | empty => rfl
  | cvar ψ =>
    simp only [renMetaLFBase_cvar, substBase]
    by_cases hlt : ψ < k
    · rw [shiftAt_of_lt hlt]
      have hne : ¬ (ψ = k) := by omega
      have hng : ¬ (ψ > k) := by omega
      simp [hne, hng]
    · have hge : k ≤ ψ := Nat.le_of_not_lt hlt
      rw [shiftAt_of_ge hge]
      have hne : ¬ (ψ + 1 = k) := by omega
      have hgt : ψ + 1 > k := by omega
      simp [hne, hgt]

private theorem canonSubst_idSubstGo {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    (hb : CanonBase Δ b) :
    ∀ (pre suf : List SimpleTy),
      CanonSubst sig Δ b (pre ++ suf) (idSubstGo b pre.length suf) b suf
  | _, [] => by
      cases hbase : b with
      | empty => exact .empty
      | cvar ψ =>
        rw [hbase] at hb
        rcases hb with ⟨G, hG⟩
        exact .wk rfl hG
  | pre, α :: rest => by
      have hrest := canonSubst_idSubstGo (sig := sig) hb (pre ++ [α]) rest
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at hrest
      refine .snoc hrest ?_
      apply CanonNorm.etaExpand
      refine .var ?_
      simp

/-! ## Meta-Substitution Relation and Canonicality Preservation -/

private structure CanonMetaSubstRel (sig : Signature) (k : Nat) (C : MetaTerm)
    (skels : List SimpleTy) (Δ₁ Δ₂ : MetaCtx) : Prop where
  map_lt : ∀ u U, u < k → MetaCtx.lookup Δ₁ u = some U →
      MetaCtx.lookup Δ₂ u = some (metaSubstMetaType k C skels U)
  map_gt : ∀ u U, u > k → MetaCtx.lookup Δ₁ u = some U →
      MetaCtx.lookup Δ₂ (u - 1) = some (metaSubstMetaType k C skels U)
  map_eq_ctxObj : ∀ Φ P, MetaCtx.lookup Δ₁ k = some (.ctxObj Φ P) →
      ∃ Ψhat r₀, C = .ctxObj Ψhat r₀ ∧ skels = Φ.skels ∧
        CanonNeut sig Δ₂ (substBase k C Φ.base) Φ.skels r₀ .base
  map_eq_schema : ∀ G, MetaCtx.lookup Δ₁ k = some (.schema G) →
      ∃ Ψ₀, C = .ctx Ψ₀ ∧ CanonLFCtx sig Δ₂ Ψ₀

private theorem CanonMetaSubstRel.zero {sig : Signature} {Δ : MetaCtx} {C : MetaTerm}
    {U : MetaType} (hU : CanonMetaType sig Δ U) (hC : MetaCheck sig Δ C U) :
    CanonMetaSubstRel sig 0 C U.domSkels (U :: Δ) Δ where
  map_lt u _ hu _ := absurd hu (Nat.not_lt_zero u)
  map_gt u W hu hl := by
    cases u with
    | zero => exact absurd hu (Nat.lt_irrefl 0)
    | succ j =>
      rw [MetaCtx.lookup_cons_succ] at hl
      cases hlj : MetaCtx.lookup Δ j with
      | none => simp [hlj] at hl
      | some W₀ =>
        simp only [hlj, Option.map_some, Option.some.injEq] at hl
        subst hl
        have hsh : metaSubstMetaType 0 C U.domSkels (shiftMetaType 1 W₀) = W₀ := by
          simpa [shiftMetaType_eq, shiftAt_zero] using
            metaSubstMetaType_shiftAt 0 C U.domSkels W₀
        simpa [hsh] using hlj
  map_eq_ctxObj Φ P hl := by
    rw [MetaCtx.lookup_cons_zero] at hl
    injection hl with hl
    cases U with
    | schema _ => exact nomatch hl
    | ctxObj Φ₀ P₀ =>
      injection hl with hΦ hP
      subst hΦ; subst hP
      cases hC with
      | ctxObj _ hr =>
        rename_i Ψhat r₀ _
        have hsb : substBase 0 (.ctxObj Ψhat r₀) (renMetaLFCtx Nat.succ Φ₀).base = Φ₀.base := by
          simpa [shiftAt_zero] using
            substBase_shiftAt 0 (.ctxObj Ψhat r₀) Φ₀.base
        refine ⟨Ψhat, r₀, rfl, (renMetaLFCtx_skels Nat.succ Φ₀).symm, ?_⟩
        rw [hsb, renMetaLFCtx_skels]
        exact hr.canon
  map_eq_schema G hl := by
    rw [MetaCtx.lookup_cons_zero] at hl
    injection hl with hl
    cases U with
    | ctxObj _ _ => exact nomatch hl
    | schema G₀ =>
      cases hC with
      | schema hΨ => exact ⟨_, rfl, hΨ.canon hU⟩

private theorem CanonMetaSubstRel.lift {sig : Signature} {k : Nat} {C : MetaTerm}
    {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx}
    (h : CanonMetaSubstRel sig k C skels Δ₁ Δ₂) (V : MetaType) :
    CanonMetaSubstRel sig (k + 1) (renMetaTerm Nat.succ C) skels
      (V :: Δ₁) (metaSubstMetaType k C skels V :: Δ₂) where
  map_lt u W hu hl := by
    cases u with
    | zero =>
      rw [MetaCtx.lookup_cons_zero] at hl
      injection hl with hl; subst hl
      rw [MetaCtx.lookup_cons_zero]
      congr 1
      exact renMetaType_metaSubstMetaType_compat (RenCompat.succ k) C skels V
    | succ j =>
      rw [MetaCtx.lookup_cons_succ] at hl
      cases hlj : MetaCtx.lookup Δ₁ j with
      | none => simp [hlj] at hl
      | some W₀ =>
        simp only [hlj, Option.map_some, Option.some.injEq] at hl
        subst hl
        rw [MetaCtx.lookup_cons_succ, h.map_lt j W₀ (by omega) hlj]
        simp only [Option.map_some, Option.some.injEq]
        exact renMetaType_metaSubstMetaType_compat (RenCompat.succ k) C skels W₀
  map_gt u W hu hl := by
    cases u with
    | zero => omega
    | succ j =>
      cases j with
      | zero => omega
      | succ m =>
        rw [MetaCtx.lookup_cons_succ] at hl
        cases hlj : MetaCtx.lookup Δ₁ (m + 1) with
        | none => simp [hlj] at hl
        | some W₀ =>
          simp only [hlj, Option.map_some, Option.some.injEq] at hl
          subst hl
          have hgt : m + 1 > k := by omega
          have hm := h.map_gt (m + 1) W₀ hgt hlj
          simp only [Nat.add_sub_cancel] at hm ⊢
          rw [MetaCtx.lookup_cons_succ, hm]
          simp only [Option.map_some, Option.some.injEq]
          exact renMetaType_metaSubstMetaType_compat (RenCompat.succ k) C skels W₀
  map_eq_ctxObj Φ P hl := by
    rw [MetaCtx.lookup_cons_succ] at hl
    cases hlk : MetaCtx.lookup Δ₁ k with
    | none => simp [hlk] at hl
    | some W₀ =>
      simp only [hlk, Option.map_some, Option.some.injEq] at hl
      cases W₀ with
      | schema _ => exact nomatch hl
      | ctxObj Φ₀ P₀ =>
        injection hl with hΦ hP
        subst hΦ; subst hP
        rcases h.map_eq_ctxObj Φ₀ P₀ hlk with ⟨Ψhat, r₀, rfl, hsk, hr₀⟩
        refine ⟨renMetaErasedCtx Nat.succ Ψhat, renMetaNeut Nat.succ r₀, rfl, ?_, ?_⟩
        · simpa [renMetaLFCtx_skels] using hsk
        · have hren := hr₀.renMeta
            (MetaRen.weaken (metaSubstMetaType k (.ctxObj Ψhat r₀) skels V) Δ₂)
          have hsb := renMetaLFBase_substBase k (.ctxObj Ψhat r₀) Φ₀.base
          have hsk0 : (renMetaLFCtx (fun x ↦ x + 1) Φ₀).skels = Φ₀.skels :=
            renMetaLFCtx_skels (fun x ↦ x + 1) Φ₀
          have hsucc : (fun x : Nat ↦ x + 1) = Nat.succ := rfl
          rw [hsk0, hsucc, renMetaLFCtx_base, ← hsb]
          exact hren
  map_eq_schema G hl := by
    rw [MetaCtx.lookup_cons_succ] at hl
    cases hlk : MetaCtx.lookup Δ₁ k with
    | none => simp [hlk] at hl
    | some W₀ =>
      simp only [hlk, Option.map_some, Option.some.injEq] at hl
      cases W₀ with
      | ctxObj _ _ => exact nomatch hl
      | schema G₀ =>
        rcases h.map_eq_schema G₀ hlk with ⟨Ψ₀, rfl, hΨ₀⟩
        exact ⟨renMetaLFCtx Nat.succ Ψ₀, rfl,
          hΨ₀.renMeta (MetaRen.weaken (metaSubstMetaType k (.ctx Ψ₀) skels V) Δ₂)⟩

private theorem canonBase_metaSubst {sig : Signature} {k : Nat} {C : MetaTerm}
    {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx}
    (h : CanonMetaSubstRel sig k C skels Δ₁ Δ₂) :
    ∀ {b : LFBase}, CanonBase Δ₁ b → CanonBase Δ₂ (substBase k C b)
  | .empty, _ => trivial
  | .cvar ψ, ⟨G, hG⟩ => by
      simp only [substBase]
      by_cases heq : ψ = k
      · subst heq
        rcases h.map_eq_schema G hG with ⟨Ψ₀, rfl, hΨ₀⟩
        simpa using hΨ₀.1
      · by_cases hgt : ψ > k
        · simp only [heq, hgt, ite_false, ite_true]
          exact ⟨metaSubstSchema k C skels G, h.map_gt ψ (.schema G) hgt hG⟩
        · have hlt : ψ < k := by omega
          simp only [heq, hgt, ite_false]
          exact ⟨metaSubstSchema k C skels G, h.map_lt ψ (.schema G) hlt hG⟩

mutual
  private theorem canonNeut_metaSubst {sig : Signature} {k : Nat} {C : MetaTerm}
      {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx}
      (h : CanonMetaSubstRel sig k C skels Δ₁ Δ₂) {b : LFBase} :
      ∀ {Γs : List SimpleTy} {r : Neutral} {β : SimpleTy},
        CanonNeut sig Δ₁ b Γs r β →
        CanonNeut sig Δ₂ (substBase k C b) (substSkels k C b Γs)
          (metaSubstNeut k C skels Γs.length r) β
    | _, _, _, .var hi => .var (substSkels_getElem?_of_some k C b hi)
    | _, _, _, .const hc => .const hc
    | _, _, _, .app hr hn =>
        .app (canonNeut_metaSubst h hr) (canonNorm_metaSubst h hn)
    | Γs, _, _, .mvar (u := u) (σ := σ) (Φ := Φ) (P := P) hu hσ => by
        have hσ' := canonSubst_metaSubst h hσ
        simp only [metaSubstNeut]
        by_cases heq : u = k
        · subst heq
          simp only [ite_true]
          rcases h.map_eq_ctxObj Φ P hu with ⟨Ψhat, r₀, rfl, hsk, hr₀⟩
          subst hsk
          have hskEq : substSkels u (.ctxObj Ψhat r₀) Φ.base Φ.skels = Φ.skels := by
            cases Φ.base with
            | empty => rfl
            | cvar ψ =>
              simp only [substSkels]
              split <;> rfl
          rw [hskEq] at hσ'
          have hnorm := CanonNorm.simulSubst (pre := []) hσ' (.neut hr₀)
          simp only [List.nil_append, List.length_nil] at hnorm
          cases hres : simulSubstNorm 0 Φ.skels
              (metaSubstSubst u (.ctxObj Ψhat r₀) Φ.skels Γs.length σ) (.neut r₀) with
          | neut r' =>
            rw [hres] at hnorm
            cases hnorm with
            | neut hr' =>
              dsimp only
              rw [hres]
              exact hr'
          | lam _ =>
            rw [hres] at hnorm
            cases hnorm
        · by_cases hgt : u > k
          · simp only [heq, hgt, ite_false, ite_true]
            have hu' := h.map_gt u (.ctxObj Φ P) hgt hu
            refine .mvar hu' ?_
            simpa [metaSubstLFCtx_base, metaSubstLFCtx_skels] using hσ'
          · have hlt : u < k := by omega
            simp only [heq, hgt, ite_false]
            have hu' := h.map_lt u (.ctxObj Φ P) hlt hu
            refine .mvar hu' ?_
            simpa [metaSubstLFCtx_base, metaSubstLFCtx_skels] using hσ'

  private theorem canonNorm_metaSubst {sig : Signature} {k : Nat} {C : MetaTerm}
      {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx}
      (h : CanonMetaSubstRel sig k C skels Δ₁ Δ₂) {b : LFBase} :
      ∀ {Γs : List SimpleTy} {m : Normal} {β : SimpleTy},
        CanonNorm sig Δ₁ b Γs m β →
        CanonNorm sig Δ₂ (substBase k C b) (substSkels k C b Γs)
          (metaSubstNorm k C skels Γs.length m) β
    | _, _, _, .neut hr => .neut (canonNeut_metaSubst h hr)
    | Γs, _, _, .lam hbody => by
        apply CanonNorm.lam
        have hstep := canonNorm_metaSubst h hbody
        simpa [substSkels_cons, List.length_cons] using hstep

  private theorem canonSubst_metaSubst {sig : Signature} {k : Nat} {C : MetaTerm}
      {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx}
      (h : CanonMetaSubstRel sig k C skels Δ₁ Δ₂) {b : LFBase} :
      ∀ {Γs : List SimpleTy} {σ : LFSubst} {Φb : LFBase} {Φsk : List SimpleTy},
        CanonSubst sig Δ₁ b Γs σ Φb Φsk →
        CanonSubst sig Δ₂ (substBase k C b) (substSkels k C b Γs)
          (metaSubstSubst k C skels Γs.length σ) (substBase k C Φb) (substSkels k C Φb Φsk)
    | _, _, _, _, .empty => .empty
    | Γs, _, _, _, .wk (ψ := ψ) (G := G) hb hG => by
        subst hb
        simp only [metaSubstSubst, substBase, substSkels]
        by_cases heq : ψ = k
        · subst heq
          rcases h.map_eq_schema G hG with ⟨Ψ₀, rfl, hΨ₀⟩
          simpa using canonSubst_idSubstGo (sig := sig) hΨ₀.1 Γs Ψ₀.skels
        · by_cases hgt : ψ > k
          · simp only [heq, hgt, ite_false, ite_true]
            exact .wk rfl (h.map_gt ψ (.schema G) hgt hG)
          · have hlt : ψ < k := by omega
            simp only [heq, hgt, ite_false]
            exact .wk rfl (h.map_lt ψ (.schema G) hlt hG)
    | _, _, _, _, .snoc hσ hm => by
        rw [substSkels_cons]
        exact .snoc (canonSubst_metaSubst h hσ) (canonNorm_metaSubst h hm)
end

private theorem canonAtom_metaSubst {sig : Signature} {k : Nat} {C : MetaTerm}
    {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx}
    (h : CanonMetaSubstRel sig k C skels Δ₁ Δ₂) {b : LFBase} {Γs : List SimpleTy} {P : Atom}
    (hP : CanonAtom sig Δ₁ b Γs P) :
    CanonAtom sig Δ₂ (substBase k C b) (substSkels k C b Γs)
      (metaSubstAtom k C skels Γs.length P) := by
  cases P with
  | mk hd args =>
    rw [canonAtom_iff] at hP ⊢
    simp only [metaSubstAtom_mk]
    suffices ∀ {ms : List Normal} {sks : List SimpleTy},
        CanonArgs sig Δ₁ b Γs ms sks →
        CanonArgs sig Δ₂ (substBase k C b) (substSkels k C b Γs)
          (ms.map (metaSubstNorm k C skels Γs.length)) sks from this hP
    intro ms sks hargs
    induction ms generalizing sks with
    | nil => cases sks <;> exact hargs
    | cons m rest ih =>
      cases sks with
      | nil => exact hargs
      | cons β sks => exact ⟨canonNorm_metaSubst h hargs.1, ih hargs.2⟩

private theorem canonType_metaSubst {sig : Signature} {k : Nat} {C : MetaTerm}
    {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx}
    (h : CanonMetaSubstRel sig k C skels Δ₁ Δ₂) {b : LFBase} :
    ∀ {Γs : List SimpleTy} {A : LFType},
      CanonType sig Δ₁ b Γs A →
      CanonType sig Δ₂ (substBase k C b) (substSkels k C b Γs)
        (metaSubstLFType k C skels Γs.length A)
  | _, .atom _, hP => canonAtom_metaSubst h hP
  | _, .imp _ _, ⟨ha, hc⟩ => ⟨canonType_metaSubst h ha, canonType_metaSubst h hc⟩
  | _, .pi _ _, ⟨ha, hc⟩ => by
      refine ⟨canonType_metaSubst h ha, ?_⟩
      have hstep := canonType_metaSubst h hc
      simpa [metaSubstLFType_erase, substSkels_cons, List.length_cons] using hstep

private theorem canonLFCtx_metaSubst {sig : Signature} {k : Nat} {C : MetaTerm}
    {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx}
    (h : CanonMetaSubstRel sig k C skels Δ₁ Δ₂) {Ψ : LFCtx}
    (hΨ : CanonLFCtx sig Δ₁ Ψ) :
    CanonLFCtx sig Δ₂ (metaSubstLFCtx k C skels Ψ) := by
  cases Ψ with
  | mk b es =>
    rcases hΨ with ⟨hb, hes⟩
    dsimp only at hb hes
    refine ⟨?_, ?_⟩
    · rw [metaSubstLFCtx_base]
      exact canonBase_metaSubst h hb
    · cases b with
      | empty =>
        simp only [metaSubstLFCtx_empty_base]
        induction es with
        | nil => trivial
        | cons e rest ih =>
          rcases hes with ⟨hrest, he⟩
          refine ⟨ih hrest, ?_⟩
          have hstep := canonType_metaSubst h he
          simpa [substBase, substSkels, metaSubstLFEntries_skels, List.length_map] using hstep
      | cvar ψ =>
        simp only [metaSubstLFCtx_cvar]
        by_cases heq : ψ = k
        · subst heq
          rcases hb with ⟨G, hG⟩
          rcases h.map_eq_schema G hG with ⟨Ψ₀, rfl, hΨ₀⟩
          simp only [ite_true]
          induction es with
          | nil => simpa using hΨ₀.2
          | cons e rest ih =>
            rcases hes with ⟨hrest, he⟩
            refine ⟨ih hrest, ?_⟩
            have hstep := canonType_metaSubst h he
            simpa [substBase, substSkels, List.map_append, metaSubstLFEntries_skels,
              LFCtx.skels_eq_map, List.length_map] using hstep
        · by_cases hgt : ψ > k
          · simp only [heq, hgt, ite_false, ite_true]
            induction es with
            | nil => trivial
            | cons e rest ih =>
              rcases hes with ⟨hrest, he⟩
              refine ⟨ih hrest, ?_⟩
              have hstep := canonType_metaSubst h he
              simpa [substBase, substSkels, heq, hgt, metaSubstLFEntries_skels,
                List.length_map] using hstep
          · simp only [heq, hgt, ite_false]
            induction es with
            | nil => trivial
            | cons e rest ih =>
              rcases hes with ⟨hrest, he⟩
              refine ⟨ih hrest, ?_⟩
              have hstep := canonType_metaSubst h he
              simpa [substBase, substSkels, heq, hgt, metaSubstLFEntries_skels,
                List.length_map] using hstep

private theorem canonSchemaElem_metaSubst {sig : Signature} {k : Nat} {C : MetaTerm}
    {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx}
    (h : CanonMetaSubstRel sig k C skels Δ₁ Δ₂) {se : SchemaElem}
    (hse : CanonSchemaElem sig Δ₁ se) :
    CanonSchemaElem sig Δ₂ (metaSubstSchemaElem k C skels se) := by
  cases se with
  | mk exts body =>
    rw [canonSchemaElem_iff] at hse ⊢
    simp only [metaSubstSchemaElem_mk]
    suffices ∀ (Γs : List SimpleTy) (es : List LFType),
        CanonSchemaElem.go sig Δ₁ body Γs es →
        CanonSchemaElem.go sig Δ₂ (metaSubstLFType k C skels (Γs.length + es.length) body)
          Γs (metaSubstSchemaExts k C skels Γs.length es) by
      simpa using this [] exts hse
    intro Γs es hgo
    induction es generalizing Γs with
    | nil =>
      have hstep := canonType_metaSubst h hgo
      simpa [canonSchemaElemGo_nil, substBase, substSkels] using hstep
    | cons a rest ih =>
      rcases hgo with ⟨ha, hrest⟩
      have ha' := canonType_metaSubst h ha
      have hstep := ih (a.erase :: Γs) hrest
      have hlen : Γs.length + (a :: rest).length = (a.erase :: Γs).length + rest.length := by
        simp; omega
      refine ⟨by simpa [substBase, substSkels] using ha', ?_⟩
      rw [metaSubstLFType_erase, hlen]
      exact hstep

private theorem canonMetaType_metaSubst {sig : Signature} {k : Nat} {C : MetaTerm}
    {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx}
    (h : CanonMetaSubstRel sig k C skels Δ₁ Δ₂) :
    ∀ {U : MetaType}, CanonMetaType sig Δ₁ U → CanonMetaType sig Δ₂ (metaSubstMetaType k C skels U)
  | .ctxObj Φ P, ⟨hΦ, hP⟩ => by
      refine ⟨canonLFCtx_metaSubst h hΦ, ?_⟩
      have hP' := canonAtom_metaSubst h hP
      rw [metaSubstLFCtx_base, metaSubstLFCtx_skels]
      simpa [LFCtx.skels_eq_map, List.length_map] using hP'
  | .schema G, hG => by
      intro se hse
      simp only [mem_metaSubstSchema] at hse
      rcases hse with ⟨se₀, hse₀, rfl⟩
      exact canonSchemaElem_metaSubst h (hG se₀ hse₀)

private theorem canonCompType_metaSubst {sig : Signature} :
    ∀ {τ : CompType} {k : Nat} {C : MetaTerm} {skels : List SimpleTy} {Δ₁ Δ₂ : MetaCtx},
      CanonMetaSubstRel sig k C skels Δ₁ Δ₂ →
      CanonCompType sig Δ₁ τ →
      CanonCompType sig Δ₂ (metaSubstCompType k C skels τ)
  | .box Ψ P, _, _, _, _, _, h, ⟨hΨ, hP⟩ => by
      refine ⟨canonLFCtx_metaSubst h hΨ, ?_⟩
      have hP' := canonAtom_metaSubst h hP
      rw [metaSubstLFCtx_base, metaSubstLFCtx_skels]
      simpa [LFCtx.skels_eq_map, List.length_map] using hP'
  | .arr _ _, _, _, _, _, _, h, ⟨h₁, h₂⟩ =>
      ⟨canonCompType_metaSubst h h₁, canonCompType_metaSubst h h₂⟩
  | .piBox U _, _, _, _, _, _, h, ⟨hU, hτ⟩ =>
      ⟨canonMetaType_metaSubst h hU, canonCompType_metaSubst (h.lift U) hτ⟩

/-- Meta-substitution of a well-typed meta-term preserves computation-type canonicality. -/
theorem CanonCompType.applyMetaSubst {sig : Signature} {Δ : MetaCtx} {C : MetaTerm}
    {U : MetaType} {τ : CompType}
    (hU : CanonMetaType sig Δ U) (hC : MetaCheck sig Δ C U)
    (hτ : CanonCompType sig (U :: Δ) τ) :
    CanonCompType sig Δ (applyMetaSubst C U τ) :=
  canonCompType_metaSubst (CanonMetaSubstRel.zero hU hC) hτ

end Papers.arxiv_2311_10439
