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

public import Papers.arxiv_2311_10439.HSubst

/-!
# Simultaneous Hereditary Substitution, Meta-Substitution, and Computation Substitution

This module implements:

1. **Simultaneous hereditary substitution** `simulSubst*` (`[σ]`, `main.tex:473, 637`) mapping an
   LF context domain `Φ` to a target context `Ψ` via `σ : LFSubst`, together with renaming,
   neutral-substitution, canonicality-preservation, and `idSubst` identity theorems.
2. **Meta-substitution** `metaSubst*` (`[\![ C / X ]\!]`, `main.tex:501-507, 690, 799`) for both
   contextual objects `(\hat{Φ} ⊢ R)` and first-class contexts `Ψ`, together with meta-renaming
   commutation and canonical identity theorems (`metaSubstCompType_idMetaTerm_zero`).
3. **Computation-expression substitution** `compSubst` (`[E₁ / y] E₂`, `main.tex:690, 692`) used
   to witness proof-term construction in Figure 2.
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Simultaneous Hereditary Substitution (`simulSubst*`) -/

/-- Look up the `i`-th entry (0 = newest `snoc`) in a simultaneous LF substitution `σ`. -/
@[expose] def substLookup : LFSubst → Nat → Option Normal
  | .snoc _ m, 0 => some m
  | .snoc σ _, i + 1 => substLookup σ i
  | _, _ => none

/-- `substLookup` commutes with LF renamings. -/
theorem substLookup_renLF (ρ : Nat → Nat) :
    ∀ (σ : LFSubst) (i : Nat), substLookup (renLFSubst ρ σ) i = (substLookup σ i).map (renLFNorm ρ)
  | .empty, _ => rfl
  | .wk _, _ => rfl
  | .snoc _ _, 0 => rfl
  | .snoc σ _, i + 1 => substLookup_renLF ρ σ i

/-- `substLookup` commutes with meta renamings. -/
theorem substLookup_renMeta (μ : Nat → Nat) :
    ∀ (σ : LFSubst) (i : Nat),
      substLookup (renMetaSubst μ σ) i = (substLookup σ i).map (renMetaNorm μ)
  | .empty, _ => rfl
  | .wk _, _ => rfl
  | .snoc _ _, 0 => rfl
  | .snoc σ _, i + 1 => substLookup_renMeta μ σ i

/-- `substLookup` commutes with neutral substitution. -/
theorem substLookup_nsubst (j : Nat) (r₀ : Neutral) :
    ∀ (σ : LFSubst) (i : Nat),
      substLookup (nsubstSubst j r₀ σ) i = (substLookup σ i).map (nsubstNorm j r₀)
  | .empty, _ => rfl
  | .wk _, _ => rfl
  | .snoc _ _, 0 => rfl
  | .snoc σ _, i + 1 => substLookup_nsubst j r₀ σ i

/-- Lookup in `idSubstGo base offset skels` returns the η-expanded variable `offset + i`. -/
theorem substLookup_idSubstGo (base : LFBase) (offset : Nat) :
    ∀ (skels : List SimpleTy) (i : Nat),
      substLookup (idSubstGo base offset skels) i =
        (skels[i]?).map fun α ↦ etaExpand α (.var (offset + i))
  | [], _ => by cases base <;> rfl
  | α :: _, 0 => by simp [idSubstGo, substLookup]
  | _ :: rest, i + 1 => by
      simp only [idSubstGo, substLookup, List.getElem?_cons_succ]
      rw [substLookup_idSubstGo base (offset + 1) rest i]
      cases rest[i]? with
      | none => rfl
      | some β =>
        simp only [Option.map_some]
        have hadd : offset + 1 + i = offset + (i + 1) := by omega
        rw [hadd]

/-- Result of simultaneous hereditary substitution into a neutral term. -/
inductive SRes where
  /-- Term remained neutral. -/
  | neut (r : Neutral) : SRes
  /-- Term substituted to normal `m` carrying skeleton `α`. -/
  | norm (m : Normal) (α : SimpleTy) : SRes

/-- Extract the normal term from an `SRes`. -/
@[expose] def SRes.toNorm : SRes → Normal
  | .neut r => .neut r
  | .norm m _ => m

/-- Map an LF renaming across an `SRes`. -/
@[expose] def SRes.mapRenLF (ρ : Nat → Nat) : SRes → SRes
  | .neut r => .neut (renLFNeut ρ r)
  | .norm m α => .norm (renLFNorm ρ m) α

/-- Map a meta renaming across an `SRes`. -/
@[expose] def SRes.mapRenMeta (μ : Nat → Nat) : SRes → SRes
  | .neut r => .neut (renMetaNeut μ r)
  | .norm m α => .norm (renMetaNorm μ m) α

/-- Map neutral substitution across an `SRes`. -/
@[expose] def SRes.mapNSubst (j : Nat) (r₀ : Neutral) : SRes → SRes
  | .neut r => .neut (nsubstNeut j r₀ r)
  | .norm m α => .norm (nsubstNorm j r₀ m) α

mutual
  /-- Simultaneous hereditary substitution `[σ]` into a neutral term under `d` local LF binders. -/
  @[expose] def simulSubstNeut (d : Nat) (skels : List SimpleTy) (σ : LFSubst) : Neutral → SRes
    | .var i =>
        if i < d then .neut (.var i)
        else
          match skels[i - d]?, substLookup σ (i - d) with
          | some α, some m => .norm (shiftLFNorm d m) α
          | _, _ => .neut (.const 0)
    | .const c => .neut (.const c)
    | .mvar u τ => .neut (.mvar u (simulSubstSubst d skels σ τ))
    | .app r₁ n =>
        let n' := simulSubstNorm d skels σ n
        match simulSubstNeut d skels σ r₁ with
        | .neut r₁' => .neut (.app r₁' n')
        | .norm (.lam body) (.arr α₁ α₂) => .norm (hsubstNorm α₁ 0 n' body) α₂
        | .norm (.neut r₁') (.arr _ α₂) => .norm (.neut (.app r₁' n')) α₂
        | .norm _ .base => .neut (.const 0)

  /-- Simultaneous hereditary substitution `[σ]` into a normal term under `d` local LF binders. -/
  @[expose] def simulSubstNorm (d : Nat) (skels : List SimpleTy) (σ : LFSubst) : Normal → Normal
    | .neut r => (simulSubstNeut d skels σ r).toNorm
    | .lam body => .lam (simulSubstNorm (d + 1) skels σ body)

  /-- Simultaneous hereditary substitution `[σ]` into an LF substitution under `d` local binders. -/
  @[expose] def simulSubstSubst (d : Nat) (skels : List SimpleTy) (σ : LFSubst) :
      LFSubst → LFSubst
    | .empty => .empty
    | .wk ψ => .wk ψ
    | .snoc τ m => .snoc (simulSubstSubst d skels σ τ) (simulSubstNorm d skels σ m)
end

/-- Simultaneous hereditary substitution `[σ]` into an atomic LF type under `d` local binders. -/
@[expose] def simulSubstAtom (d : Nat) (skels : List SimpleTy) (σ : LFSubst) (P : Atom) : Atom :=
  ⟨P.head, P.args.map (simulSubstNorm d skels σ)⟩

/-- Simultaneous hereditary substitution `[σ]` into an LF type under `d` local binders. -/
@[expose] def simulSubstType (d : Nat) (skels : List SimpleTy) (σ : LFSubst) : LFType → LFType
  | .atom P => .atom (simulSubstAtom d skels σ P)
  | .imp a b => .imp (simulSubstType d skels σ a) (simulSubstType d skels σ b)
  | .pi a b => .pi (simulSubstType d skels σ a) (simulSubstType (d + 1) skels σ b)

/-- Apply simultaneous substitution `σ` (for LF context `Φ`) to an atomic LF type `P`. -/
@[expose] def applySubstAtom (Φ : LFCtx) (σ : LFSubst) (P : Atom) : Atom :=
  simulSubstAtom 0 Φ.skels σ P

/-- Apply simultaneous substitution `σ` (for LF context `Φ`) to an LF type `A`. -/
@[expose] def applySubstType (Φ : LFCtx) (σ : LFSubst) (A : LFType) : LFType :=
  simulSubstType 0 Φ.skels σ A

/-- Simultaneous hereditary substitution preserves simple type skeletons. -/
@[simp] theorem simulSubstType_erase (d : Nat) (skels : List SimpleTy) (σ : LFSubst) :
    ∀ A : LFType, (simulSubstType d skels σ A).erase = A.erase
  | .atom _ => rfl
  | .imp a b => by
      simp [simulSubstType, LFType.erase, simulSubstType_erase d skels σ a,
        simulSubstType_erase d skels σ b]
  | .pi a b => by
      simp [simulSubstType, LFType.erase, simulSubstType_erase d skels σ a,
        simulSubstType_erase (d + 1) skels σ b]

@[simp] theorem applySubstType_erase (Φ : LFCtx) (σ : LFSubst) (A : LFType) :
    (applySubstType Φ σ A).erase = A.erase :=
  simulSubstType_erase 0 Φ.skels σ A

mutual
  /-- Meta renaming commutes with simultaneous substitution on neutral terms. -/
  theorem renMetaNeut_simulSubstNeut (μ : Nat → Nat) (d : Nat) (skels : List SimpleTy)
      (σ : LFSubst) :
      ∀ r : Neutral,
        (simulSubstNeut d skels σ r).mapRenMeta μ =
          simulSubstNeut d skels (renMetaSubst μ σ) (renMetaNeut μ r)
    | .var i => by
        simp only [renMetaNeut, simulSubstNeut]
        by_cases hlt : i < d
        · simp [hlt, SRes.mapRenMeta, renMetaNeut]
        · simp only [hlt, ite_false, substLookup_renMeta]
          cases skels[i - d]? with
          | none => rfl
          | some α =>
            cases substLookup σ (i - d) with
            | none => rfl
            | some m =>
              simp only [Option.map_some, SRes.mapRenMeta, shiftLFNorm]
              rw [renLFNorm_renMetaNorm]
    | .const _ => rfl
    | .mvar _ τ => by
        simp only [renMetaNeut, simulSubstNeut, SRes.mapRenMeta]
        rw [renMetaSubst_simulSubstSubst μ d skels σ τ]
    | .app r₁ arg => by
        simp only [renMetaNeut, simulSubstNeut]
        rw [← renMetaNorm_simulSubstNorm μ d skels σ arg,
          ← renMetaNeut_simulSubstNeut μ d skels σ r₁]
        cases simulSubstNeut d skels σ r₁ with
        | neut _ => rfl
        | norm m' β =>
          cases β with
          | base => cases m' <;> rfl
          | arr α₁ α₂ =>
            cases m' with
            | neut _ => rfl
            | lam body =>
              simp only [SRes.mapRenMeta, renMetaNorm, renMetaNorm_hsubstNorm]

  /-- Meta renaming commutes with simultaneous substitution on normal terms. -/
  theorem renMetaNorm_simulSubstNorm (μ : Nat → Nat) (d : Nat) (skels : List SimpleTy)
      (σ : LFSubst) :
      ∀ m : Normal,
        renMetaNorm μ (simulSubstNorm d skels σ m) =
          simulSubstNorm d skels (renMetaSubst μ σ) (renMetaNorm μ m)
    | .neut r => by
        simp only [renMetaNorm, simulSubstNorm, ← renMetaNeut_simulSubstNeut μ d skels σ r]
        cases simulSubstNeut d skels σ r <;> rfl
    | .lam body => by
        simp [renMetaNorm, simulSubstNorm, renMetaNorm_simulSubstNorm μ (d + 1) skels σ body]

  /-- Meta renaming commutes with simultaneous substitution on LF substitutions. -/
  theorem renMetaSubst_simulSubstSubst (μ : Nat → Nat) (d : Nat) (skels : List SimpleTy)
      (σ : LFSubst) :
      ∀ τ : LFSubst,
        renMetaSubst μ (simulSubstSubst d skels σ τ) =
          simulSubstSubst d skels (renMetaSubst μ σ) (renMetaSubst μ τ)
    | .empty => rfl
    | .wk _ => rfl
    | .snoc τ₁ m => by
        simp [renMetaSubst, simulSubstSubst, renMetaSubst_simulSubstSubst μ d skels σ τ₁,
          renMetaNorm_simulSubstNorm μ d skels σ m]
end

/-- Meta renaming commutes with simultaneous substitution on atomic types. -/
theorem renMetaAtom_simulSubstAtom (μ : Nat → Nat) (d : Nat) (skels : List SimpleTy)
    (σ : LFSubst) (P : Atom) :
    renMetaAtom μ (simulSubstAtom d skels σ P) =
      simulSubstAtom d skels (renMetaSubst μ σ) (renMetaAtom μ P) := by
  cases P with
  | mk h args =>
    simp only [renMetaAtom_mk, simulSubstAtom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact renMetaNorm_simulSubstNorm μ d skels σ m

/-- Meta renaming commutes with simultaneous substitution on LF types. -/
theorem renMetaLFType_simulSubstType (μ : Nat → Nat) (d : Nat) (skels : List SimpleTy)
    (σ : LFSubst) :
    ∀ A : LFType,
      renMetaLFType μ (simulSubstType d skels σ A) =
        simulSubstType d skels (renMetaSubst μ σ) (renMetaLFType μ A)
  | .atom P => by simp [simulSubstType, renMetaLFType, renMetaAtom_simulSubstAtom]
  | .imp a b => by
      simp [simulSubstType, renMetaLFType, renMetaLFType_simulSubstType μ d skels σ a,
        renMetaLFType_simulSubstType μ d skels σ b]
  | .pi a b => by
      simp [simulSubstType, renMetaLFType, renMetaLFType_simulSubstType μ d skels σ a,
        renMetaLFType_simulSubstType μ (d + 1) skels σ b]

/-- Meta renaming commutes with `applySubstAtom`. -/
theorem renMetaAtom_applySubstAtom (μ : Nat → Nat) (Φ : LFCtx) (σ : LFSubst) (P : Atom) :
    renMetaAtom μ (applySubstAtom Φ σ P) =
      applySubstAtom (renMetaLFCtx μ Φ) (renMetaSubst μ σ) (renMetaAtom μ P) := by
  simp [applySubstAtom, renMetaLFCtx_skels, renMetaAtom_simulSubstAtom]

/-- Meta renaming commutes with `applySubstType`. -/
theorem renMetaLFType_applySubstType (μ : Nat → Nat) (Φ : LFCtx) (σ : LFSubst) (A : LFType) :
    renMetaLFType μ (applySubstType Φ σ A) =
      applySubstType (renMetaLFCtx μ Φ) (renMetaSubst μ σ) (renMetaLFType μ A) := by
  simp [applySubstType, renMetaLFCtx_skels, renMetaLFType_simulSubstType]

mutual
  /-- LF renaming commutes with simultaneous substitution on neutral terms. -/
  theorem renLFNeut_simulSubstNeut (ρ : Nat → Nat) (d : Nat) (skels : List SimpleTy)
      (σ : LFSubst) :
      ∀ r : Neutral,
        (simulSubstNeut d skels σ r).mapRenLF (liftRenN d ρ) =
          simulSubstNeut d skels (renLFSubst ρ σ) r
    | .var i => by
        simp only [simulSubstNeut]
        by_cases hlt : i < d
        · simp [hlt, SRes.mapRenLF, renLFNeut, liftRenN_lt ρ hlt]
        · simp only [hlt, ite_false, substLookup_renLF]
          cases skels[i - d]? with
          | none => rfl
          | some α =>
            cases substLookup σ (i - d) with
            | none => rfl
            | some m =>
              simp only [Option.map_some, SRes.mapRenLF, shiftLFNorm, renLFNorm_comp]
              rw [liftRen_shift]
    | .const _ => rfl
    | .mvar _ τ => by
        simp only [simulSubstNeut, SRes.mapRenLF, renLFNeut]
        rw [renLFSubst_simulSubstSubst ρ d skels σ τ]
    | .app r₁ arg => by
        simp only [simulSubstNeut]
        rw [← renLFNorm_simulSubstNorm ρ d skels σ arg,
          ← renLFNeut_simulSubstNeut ρ d skels σ r₁]
        cases simulSubstNeut d skels σ r₁ with
        | neut _ => rfl
        | norm m' β =>
          cases β with
          | base => cases m' <;> rfl
          | arr α₁ α₂ =>
            cases m' with
            | neut _ => rfl
            | lam body =>
              simp only [SRes.mapRenLF, renLFNorm]
              have hc0 : RenCompat (liftRenN d ρ) (liftRen (liftRenN d ρ)) 0 0 :=
                RenCompat.liftN (liftRenN d ρ) 0
              rw [renLFNorm_hsubstNorm_compat hc0 α₁ (simulSubstNorm d skels σ arg) body]

  /-- LF renaming commutes with simultaneous substitution on normal terms. -/
  theorem renLFNorm_simulSubstNorm (ρ : Nat → Nat) (d : Nat) (skels : List SimpleTy)
      (σ : LFSubst) :
      ∀ m : Normal,
        renLFNorm (liftRenN d ρ) (simulSubstNorm d skels σ m) =
          simulSubstNorm d skels (renLFSubst ρ σ) m
    | .neut r => by
        simp only [simulSubstNorm, ← renLFNeut_simulSubstNeut ρ d skels σ r]
        cases simulSubstNeut d skels σ r <;> rfl
    | .lam body => by
        simp only [simulSubstNorm, renLFNorm]
        exact congrArg Normal.lam (renLFNorm_simulSubstNorm ρ (d + 1) skels σ body)

  /-- LF renaming commutes with simultaneous substitution on LF substitutions. -/
  theorem renLFSubst_simulSubstSubst (ρ : Nat → Nat) (d : Nat) (skels : List SimpleTy)
      (σ : LFSubst) :
      ∀ τ : LFSubst,
        renLFSubst (liftRenN d ρ) (simulSubstSubst d skels σ τ) =
          simulSubstSubst d skels (renLFSubst ρ σ) τ
    | .empty => rfl
    | .wk _ => rfl
    | .snoc τ₁ m => by
        simp [simulSubstSubst, renLFSubst, renLFSubst_simulSubstSubst ρ d skels σ τ₁,
          renLFNorm_simulSubstNorm ρ d skels σ m]
end

/-- LF renaming commutes with `applySubstAtom`. -/
theorem renLFAtom_applySubstAtom (ρ : Nat → Nat) (Φ : LFCtx) (σ : LFSubst) (P : Atom) :
    renLFAtom ρ (applySubstAtom Φ σ P) = applySubstAtom Φ (renLFSubst ρ σ) P := by
  cases P with
  | mk h args =>
    simp only [applySubstAtom, simulSubstAtom, renLFAtom_mk, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact renLFNorm_simulSubstNorm ρ 0 Φ.skels σ m

/-- LF renaming commutes with `applySubstType`. -/
theorem renLFType_applySubstType (ρ : Nat → Nat) (Φ : LFCtx) (σ : LFSubst) (A : LFType) :
    renLFType ρ (applySubstType Φ σ A) = applySubstType Φ (renLFSubst ρ σ) A := by
  suffices ∀ (d : Nat) (B : LFType),
      renLFType (liftRenN d ρ) (simulSubstType d Φ.skels σ B) =
        simulSubstType d Φ.skels (renLFSubst ρ σ) B from this 0 A
  intro d B
  induction B generalizing d with
  | atom P =>
    cases P with
    | mk h args =>
      simp only [simulSubstType, renLFType_atom, simulSubstAtom, renLFAtom_mk, List.map_map]
      congr 2
      apply List.map_congr_left
      intro m _
      exact renLFNorm_simulSubstNorm ρ d Φ.skels σ m
  | imp a b iha ihb => simp [simulSubstType, iha d, ihb d]
  | pi a b iha ihb =>
    simp only [simulSubstType, renLFType_pi, iha d]
    exact congrArg (LFType.pi _) (ihb (d + 1))

private theorem nsubstNorm_shiftLFNorm (j d : Nat) (r₀ : Neutral) (m : Normal) :
    nsubstNorm (j + d) (shiftLFNeut d r₀) (shiftLFNorm d m) =
      shiftLFNorm d (nsubstNorm j r₀ m) := by
  have hc : RenCompat (· + d) (· + d) j (j + d) :=
    ⟨rfl, fun _ h ↦ ⟨by omega, rfl⟩, fun _ h ↦ ⟨by omega, by omega⟩⟩
  exact (renLFNorm_nsubstNorm_compat hc r₀ m).symm

mutual
  /-- Neutral substitution commutes with simultaneous substitution on neutral terms. -/
  theorem nsubstNeut_simulSubstNeut (j d : Nat) (r₀ : Neutral) (skels : List SimpleTy)
      (σ : LFSubst) :
      ∀ r : Neutral,
        (simulSubstNeut d skels σ r).mapNSubst (j + d) (shiftLFNeut d r₀) =
          simulSubstNeut d skels (nsubstSubst j r₀ σ) r
    | .var i => by
        simp only [simulSubstNeut]
        by_cases hlt : i < d
        · have hne : ¬ (i = j + d) := by omega
          have hng : ¬ (i > j + d) := by omega
          simp [hlt, SRes.mapNSubst, nsubstNeut, hne, hng]
        · simp only [hlt, ite_false, substLookup_nsubst]
          cases skels[i - d]? with
          | none => rfl
          | some α =>
            cases substLookup σ (i - d) with
            | none => rfl
            | some m =>
              simp only [Option.map_some, SRes.mapNSubst, nsubstNorm_shiftLFNorm]
    | .const _ => rfl
    | .mvar _ τ => by
        simp only [simulSubstNeut, SRes.mapNSubst, nsubstNeut]
        rw [nsubstSubst_simulSubstSubst j d r₀ skels σ τ]
    | .app r₁ arg => by
        simp only [simulSubstNeut]
        rw [← nsubstNorm_simulSubstNorm j d r₀ skels σ arg,
          ← nsubstNeut_simulSubstNeut j d r₀ skels σ r₁]
        cases simulSubstNeut d skels σ r₁ with
        | neut _ => rfl
        | norm m' β =>
          cases β with
          | base => cases m' <;> rfl
          | arr α₁ α₂ =>
            cases m' with
            | neut _ => rfl
            | lam body =>
              simp only [SRes.mapNSubst, nsubstNorm]
              have hstep := nsubstNorm_hsubstNorm (Nat.zero_le (j + d)) α₁ (shiftLFNeut d r₀)
                (simulSubstNorm d skels σ arg) body
              simpa [shiftAt_zero] using hstep

  /-- Neutral substitution commutes with simultaneous substitution on normal terms. -/
  theorem nsubstNorm_simulSubstNorm (j d : Nat) (r₀ : Neutral) (skels : List SimpleTy)
      (σ : LFSubst) :
      ∀ m : Normal,
        nsubstNorm (j + d) (shiftLFNeut d r₀) (simulSubstNorm d skels σ m) =
          simulSubstNorm d skels (nsubstSubst j r₀ σ) m
    | .neut r => by
        simp only [simulSubstNorm, ← nsubstNeut_simulSubstNeut j d r₀ skels σ r]
        cases simulSubstNeut d skels σ r <;> rfl
    | .lam body => by
        simp only [simulSubstNorm, nsubstNorm]
        have hsh : renLFNeut Nat.succ (shiftLFNeut d r₀) = shiftLFNeut (d + 1) r₀ := by
          simp only [shiftLFNeut, renLFNeut_comp]
          rfl
        rw [hsh]
        exact congrArg Normal.lam (nsubstNorm_simulSubstNorm j (d + 1) r₀ skels σ body)

  /-- Neutral substitution commutes with simultaneous substitution on LF substitutions. -/
  theorem nsubstSubst_simulSubstSubst (j d : Nat) (r₀ : Neutral) (skels : List SimpleTy)
      (σ : LFSubst) :
      ∀ τ : LFSubst,
        nsubstSubst (j + d) (shiftLFNeut d r₀) (simulSubstSubst d skels σ τ) =
          simulSubstSubst d skels (nsubstSubst j r₀ σ) τ
    | .empty => rfl
    | .wk _ => rfl
    | .snoc τ₁ m => by
        simp [simulSubstSubst, nsubstSubst, nsubstSubst_simulSubstSubst j d r₀ skels σ τ₁,
          nsubstNorm_simulSubstNorm j d r₀ skels σ m]
end

/-- Neutral substitution commutes with `applySubstAtom`. -/
theorem nsubstAtom_applySubstAtom (j : Nat) (r₀ : Neutral) (Φ : LFCtx) (σ : LFSubst) (P : Atom) :
    nsubstAtom j r₀ (applySubstAtom Φ σ P) = applySubstAtom Φ (nsubstSubst j r₀ σ) P := by
  cases P with
  | mk h args =>
    simp only [applySubstAtom, simulSubstAtom, nsubstAtom_mk, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    have hid : shiftLFNeut 0 r₀ = r₀ := renLFNeut_id r₀
    have h := nsubstNorm_simulSubstNorm j 0 r₀ Φ.skels σ m
    simpa [hid] using h

/-- Neutral substitution commutes with `applySubstType`. -/
theorem nsubstType_applySubstType (j : Nat) (r₀ : Neutral) (Φ : LFCtx) (σ : LFSubst) (A : LFType) :
    nsubstType j r₀ (applySubstType Φ σ A) = applySubstType Φ (nsubstSubst j r₀ σ) A := by
  suffices ∀ (d : Nat) (B : LFType),
      nsubstType (j + d) (shiftLFNeut d r₀) (simulSubstType d Φ.skels σ B) =
        simulSubstType d Φ.skels (nsubstSubst j r₀ σ) B by
    have hid : shiftLFNeut 0 r₀ = r₀ := renLFNeut_id r₀
    have h := this 0 A
    simpa [applySubstType, hid] using h
  intro d B
  induction B generalizing d with
  | atom P =>
    cases P with
    | mk h args =>
      simp only [simulSubstType, nsubstType_atom, simulSubstAtom, nsubstAtom_mk, List.map_map]
      congr 2
      apply List.map_congr_left
      intro m _
      exact nsubstNorm_simulSubstNorm j d r₀ Φ.skels σ m
  | imp a b iha ihb => simp [simulSubstType, iha d, ihb d]
  | pi a b iha ihb =>
    simp only [simulSubstType, nsubstType_pi, iha d]
    have hsh : renLFNeut Nat.succ (shiftLFNeut d r₀) = shiftLFNeut (d + 1) r₀ := by
      simp only [shiftLFNeut_eq, renLFNeut_comp]
      rfl
    rw [hsh]
    exact congrArg (LFType.pi _) (ihb (d + 1))

/-! ## Canonicality Preservation and `idSubst` Identity -/

/-- Extract a canonical entry from `CanonSubst` by index. -/
theorem CanonSubst.lookup {sig : Signature} {Δ : MetaCtx} {b : LFBase} {Γs : List SimpleTy} :
    ∀ {σ : LFSubst} {Φb : LFBase} {skels : List SimpleTy},
      CanonSubst sig Δ b Γs σ Φb skels →
      ∀ {i : Nat} {α : SimpleTy}, skels[i]? = some α →
        ∃ m, substLookup σ i = some m ∧ CanonNorm sig Δ b Γs m α
  | _, _, _, .empty, _, _, hi => by simp at hi
  | _, _, _, .wk _ _, _, _, hi => by simp at hi
  | _, _, _, .snoc _ hm, 0, _, hi => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨_, rfl, hm⟩
  | _, _, _, .snoc hσ₁ _, i + 1, _, hi => by
      simp only [List.getElem?_cons_succ] at hi
      exact hσ₁.lookup hi

/-- `CanonSubst` preserves context variable bases. -/
theorem CanonSubst.map_base {sig : Signature} {Δ : MetaCtx} {b : LFBase} {Γs : List SimpleTy} :
    ∀ {σ : LFSubst} {Φb : LFBase} {skels : List SimpleTy},
      CanonSubst sig Δ b Γs σ Φb skels → ∀ {ψ : Nat}, Φb = .cvar ψ → b = .cvar ψ
  | _, _, _, .empty, _, hb => by cases hb
  | _, _, _, .wk h _, _, hb => by cases hb; exact h
  | _, _, _, .snoc hσ₁ _, _, hb => hσ₁.map_base hb

/-- Canonicality predicate for `SRes`. -/
@[expose] def CanonSRes (sig : Signature) (Δ : MetaCtx) (b : LFBase) (Γs : List SimpleTy)
    (res : SRes) (β : SimpleTy) : Prop :=
  match res with
  | .neut r => CanonNeut sig Δ b Γs r β
  | .norm m γ => γ = β ∧ CanonNorm sig Δ b Γs m β

mutual
  /-- Simultaneous hereditary substitution preserves neutral canonicality. -/
  theorem CanonNeut.simulSubst {sig : Signature} {Δ : MetaCtx} {b Φb : LFBase}
      {Γs skels : List SimpleTy} {σ : LFSubst}
      (hσ : CanonSubst sig Δ b Γs σ Φb skels) :
      ∀ {pre : List SimpleTy} {r : Neutral} {β : SimpleTy},
        CanonNeut sig Δ Φb (pre ++ skels) r β →
        CanonSRes sig Δ b (pre ++ Γs) (simulSubstNeut pre.length skels σ r) β
    | pre, _, β, .var (i := i) hi => by
        simp only [simulSubstNeut]
        by_cases hlt : i < pre.length
        · simp only [hlt, ite_true]
          rw [List.getElem?_append_left hlt] at hi
          exact .var (by rw [List.getElem?_append_left hlt]; exact hi)
        · simp only [hlt, ite_false]
          have hge : pre.length ≤ i := by omega
          rw [List.getElem?_append_right hge] at hi
          rw [hi]
          rcases hσ.lookup hi with ⟨m, hlu, hm⟩
          rw [hlu]
          refine ⟨rfl, ?_⟩
          have hsk : SkelRen (· + pre.length) Γs (pre ++ Γs) := by
            intro k γ hk
            rw [List.getElem?_append_right (Nat.le_add_left pre.length k)]
            simpa [Nat.add_sub_cancel] using hk
          exact hm.renLF (fun _ h ↦ h) hsk
    | _, _, _, .const hc => .const hc
    | pre, _, _, .mvar hu hτ => .mvar hu (CanonSubst.simulSubst hσ hτ)
    | pre, _, _, .app hr₁ harg => by
        simp only [simulSubstNeut]
        have h1 := CanonNeut.simulSubst hσ hr₁
        have h2 := CanonNorm.simulSubst hσ harg
        cases hres : simulSubstNeut pre.length skels σ _ with
        | neut _ => rw [hres] at h1; exact .app h1 h2
        | norm m' γ =>
          rw [hres] at h1
          rcases h1 with ⟨rfl, hm'⟩
          cases hm' with
          | lam hbody => exact ⟨rfl, CanonNorm.hsubst (Nat.zero_le _) h2 hbody⟩

  /-- Simultaneous hereditary substitution preserves normal canonicality. -/
  theorem CanonNorm.simulSubst {sig : Signature} {Δ : MetaCtx} {b Φb : LFBase}
      {Γs skels : List SimpleTy} {σ : LFSubst}
      (hσ : CanonSubst sig Δ b Γs σ Φb skels) :
      ∀ {pre : List SimpleTy} {m : Normal} {β : SimpleTy},
        CanonNorm sig Δ Φb (pre ++ skels) m β →
        CanonNorm sig Δ b (pre ++ Γs) (simulSubstNorm pre.length skels σ m) β
    | pre, _, _, .neut hr => by
        simp only [simulSubstNorm]
        have h1 := CanonNeut.simulSubst hσ hr
        cases hres : simulSubstNeut pre.length skels σ _ with
        | neut _ => rw [hres] at h1; exact .neut h1
        | norm _ _ =>
          rw [hres] at h1
          rcases h1 with ⟨rfl, hm'⟩
          exact hm'
    | pre, _, _, .lam hbody => by
        simp only [simulSubstNorm]
        exact .lam (CanonNorm.simulSubst hσ (pre := _ :: pre) hbody)

  /-- Simultaneous hereditary substitution preserves substitution canonicality. -/
  theorem CanonSubst.simulSubst {sig : Signature} {Δ : MetaCtx} {b Φb : LFBase}
      {Γs skels : List SimpleTy} {σ : LFSubst}
      (hσ : CanonSubst sig Δ b Γs σ Φb skels) :
      ∀ {pre : List SimpleTy} {τ : LFSubst} {Ψb : LFBase} {sks : List SimpleTy},
        CanonSubst sig Δ Φb (pre ++ skels) τ Ψb sks →
        CanonSubst sig Δ b (pre ++ Γs) (simulSubstSubst pre.length skels σ τ) Ψb sks
    | _, _, _, _, .empty => .empty
    | _, _, _, _, .wk h hG => .wk (hσ.map_base h) hG
    | pre, _, _, _, .snoc hτ hm =>
        .snoc (CanonSubst.simulSubst hσ hτ) (CanonNorm.simulSubst hσ hm)
end

/-- Simultaneous hereditary substitution preserves atomic type canonicality. -/
theorem CanonAtom.applySubst {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {Φ : LFCtx} {σ : LFSubst} {P : Atom}
    (hσ : CanonSubst sig Δ b Γs σ Φ.base Φ.skels)
    (hP : CanonAtom sig Δ Φ.base Φ.skels P) :
    CanonAtom sig Δ b Γs (applySubstAtom Φ σ P) := by
  rw [canonAtom_iff] at hP ⊢
  unfold applySubstAtom
  simp only [simulSubstAtom]
  suffices ∀ {ms : List Normal} {sks : List SimpleTy},
      CanonArgs sig Δ Φ.base Φ.skels ms sks →
      CanonArgs sig Δ b Γs (ms.map (simulSubstNorm 0 Φ.skels σ)) sks from this hP
  intro ms sks h
  induction ms generalizing sks with
  | nil => cases sks <;> exact h
  | cons m ms ih =>
    cases sks with
    | nil => exact h
    | cons β sks =>
      exact ⟨CanonNorm.simulSubst hσ (pre := []) h.1, ih h.2⟩

/-- Simultaneous hereditary substitution preserves LF type canonicality. -/
theorem CanonType.applySubst {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {Φ : LFCtx} {σ : LFSubst}
    (hσ : CanonSubst sig Δ b Γs σ Φ.base Φ.skels) {A : LFType}
    (hA : CanonType sig Δ Φ.base Φ.skels A) :
    CanonType sig Δ b Γs (applySubstType Φ σ A) := by
  suffices ∀ (B : LFType) (pre : List SimpleTy),
      CanonType sig Δ Φ.base (pre ++ Φ.skels) B →
      CanonType sig Δ b (pre ++ Γs) (simulSubstType pre.length Φ.skels σ B) from
    this A [] hA
  intro B
  induction B with
  | atom P =>
    intro pre hP
    simp only [simulSubstType, simulSubstAtom]
    rw [canonType_atom, canonAtom_iff] at hP ⊢
    suffices ∀ {ms : List Normal} {sks : List SimpleTy},
        CanonArgs sig Δ Φ.base (pre ++ Φ.skels) ms sks →
        CanonArgs sig Δ b (pre ++ Γs) (ms.map (simulSubstNorm pre.length Φ.skels σ)) sks from
      this hP
    intro ms sks h
    induction ms generalizing sks with
    | nil => cases sks <;> exact h
    | cons m ms ih =>
      cases sks with
      | nil => exact h
      | cons β sks => exact ⟨CanonNorm.simulSubst hσ h.1, ih h.2⟩
  | imp a c iha ihc =>
    intro pre ⟨ha, hc⟩
    exact ⟨iha pre ha, ihc pre hc⟩
  | pi a c iha ihc =>
    intro pre ⟨ha, hc⟩
    refine ⟨iha pre ha, ?_⟩
    simpa [simulSubstType_erase] using ihc (a.erase :: pre) hc

mutual
  private theorem simulSubstNeut_idSubst_step {sig : Signature} {Δ : MetaCtx} {Φ : LFCtx} :
      ∀ {pre : List SimpleTy} {r : Neutral} {β : SimpleTy},
        CanonNeut sig Δ Φ.base (pre ++ Φ.skels) r β →
        (simulSubstNeut pre.length Φ.skels (idSubst Φ) r = .neut r) ∨
        (simulSubstNeut pre.length Φ.skels (idSubst Φ) r = .norm (etaExpand β r) β)
    | pre, _, β, .var (i := i) hi => by
        simp only [simulSubstNeut]
        by_cases hlt : i < pre.length
        · simp only [hlt, ite_true]
          exact .inl trivial
        · simp only [hlt, ite_false]
          have hge : pre.length ≤ i := by omega
          rw [List.getElem?_append_right hge] at hi
          rw [hi]
          rw [idSubst_eq_go]
          rw [substLookup_idSubstGo, hi]
          simp only [Option.map_some, shiftLFNorm, renLFNorm_etaExpand, renLFNeut]
          have heq : 0 + (i - pre.length) + pre.length = i := by omega
          rw [heq]
          exact .inr rfl
    | _, _, _, .const _ => .inl rfl
    | pre, _, _, .mvar _ hτ => by
        simp only [simulSubstNeut, simulSubstSubst_idSubst_step hτ]
        exact .inl trivial
    | pre, _, β, .app (r := r₁) (n := arg) (α := α₁) hr₁ harg => by
        simp only [simulSubstNeut, simulSubstNorm_idSubst_step harg]
        rcases simulSubstNeut_idSubst_step hr₁ with h1 | h1
        · rw [h1]; exact .inl rfl
        · rw [h1]
          simp only [etaExpand]
          have hstep :
              hsubstNorm α₁ 0 arg
                (etaExpand β (.app (renLFNeut Nat.succ r₁) (etaExpand α₁ (.var 0)))) =
              etaExpand β (.app r₁ arg) := by
            apply hsubstNorm_etaExpand_of_neut α₁ β
            rw [hsubstNeut]
            have hr₁' : hsubstNeut α₁ 0 arg (renLFNeut Nat.succ r₁) = .neut r₁ := by
              simpa [shiftAt_zero] using hsubstNeut_shiftAt α₁ 0 arg r₁
            rw [hr₁', hsubstNorm_of_etaExpand harg]
          rw [hstep]
          exact .inr rfl

  private theorem simulSubstNorm_idSubst_step {sig : Signature} {Δ : MetaCtx} {Φ : LFCtx} :
      ∀ {pre : List SimpleTy} {m : Normal} {β : SimpleTy},
        CanonNorm sig Δ Φ.base (pre ++ Φ.skels) m β →
        simulSubstNorm pre.length Φ.skels (idSubst Φ) m = m
    | pre, _, _, .neut hr => by
        simp only [simulSubstNorm]
        rcases simulSubstNeut_idSubst_step hr with h | h <;> simp [h, SRes.toNorm, etaExpand]
    | pre, _, _, .lam hbody => by
        simp only [simulSubstNorm]
        exact congrArg Normal.lam (simulSubstNorm_idSubst_step (pre := _ :: pre) hbody)

  private theorem simulSubstSubst_idSubst_step {sig : Signature} {Δ : MetaCtx} {Φ : LFCtx} :
      ∀ {pre : List SimpleTy} {τ : LFSubst} {Ψb : LFBase} {sks : List SimpleTy},
        CanonSubst sig Δ Φ.base (pre ++ Φ.skels) τ Ψb sks →
        simulSubstSubst pre.length Φ.skels (idSubst Φ) τ = τ
    | _, _, _, _, .empty => rfl
    | _, _, _, _, .wk _ _ => rfl
    | pre, _, _, _, .snoc hτ hm => by
        simp [simulSubstSubst, simulSubstSubst_idSubst_step hτ, simulSubstNorm_idSubst_step hm]
end

/-- Applying `idSubst Φ` to a canonical atomic type `P` in `Φ` returns `P`. -/
theorem applySubstAtom_idSubst {sig : Signature} {Δ : MetaCtx} {Φ : LFCtx} {P : Atom}
    (hP : CanonAtom sig Δ Φ.base Φ.skels P) :
    applySubstAtom Φ (idSubst Φ) P = P := by
  cases P with
  | mk h args =>
    rw [canonAtom_iff] at hP
    simp only [applySubstAtom, simulSubstAtom]
    congr 1
    suffices ∀ {ms : List Normal} {sks : List SimpleTy},
        CanonArgs sig Δ Φ.base Φ.skels ms sks →
        ms.map (simulSubstNorm 0 Φ.skels (idSubst Φ)) = ms from this hP
    intro ms sks h
    induction ms generalizing sks with
    | nil => rfl
    | cons m ms ih =>
      cases sks with
      | nil => exact False.elim h
      | cons β sks =>
        have h1 : simulSubstNorm 0 Φ.skels (idSubst Φ) m = m :=
          simulSubstNorm_idSubst_step (pre := []) h.1
        simp only [List.map_cons, h1, ih h.2]

/-- Applying `idSubst Φ` to a canonical LF type `A` in `Φ` returns `A`. -/
theorem applySubstType_idSubst {sig : Signature} {Δ : MetaCtx} {Φ : LFCtx} {A : LFType}
    (hA : CanonType sig Δ Φ.base Φ.skels A) :
    applySubstType Φ (idSubst Φ) A = A := by
  suffices ∀ (B : LFType) (pre : List SimpleTy),
      CanonType sig Δ Φ.base (pre ++ Φ.skels) B →
      simulSubstType pre.length Φ.skels (idSubst Φ) B = B from this A [] hA
  intro B
  induction B with
  | atom P =>
    intro pre hP
    cases P with
    | mk h args =>
      rw [canonType_atom, canonAtom_iff] at hP
      simp only [simulSubstType, simulSubstAtom]
      congr 2
      suffices ∀ {ms : List Normal} {sks : List SimpleTy},
          CanonArgs sig Δ Φ.base (pre ++ Φ.skels) ms sks →
          ms.map (simulSubstNorm pre.length Φ.skels (idSubst Φ)) = ms from this hP
      intro ms sks h
      induction ms generalizing sks with
      | nil => rfl
      | cons m ms ih =>
        cases sks with
        | nil => exact False.elim h
        | cons β sks =>
          simp only [List.map_cons, simulSubstNorm_idSubst_step h.1, ih h.2]
  | imp a c iha ihc =>
    intro pre ⟨ha, hc⟩
    simp [simulSubstType, iha pre ha, ihc pre hc]
  | pi a c iha ihc =>
    intro pre ⟨ha, hc⟩
    have hc' : simulSubstType (pre.length + 1) Φ.skels (idSubst Φ) c = c := ihc (a.erase :: pre) hc
    simp [simulSubstType, iha pre ha, hc']

mutual
  /-- Shifting under `e ≤ d` local binders commutes with simultaneous substitution on neutrals. -/
  theorem simulSubstNeut_shiftAt {e d : Nat} (hed : e ≤ d) (skels : List SimpleTy) (σ : LFSubst) :
      ∀ r : Neutral,
        (simulSubstNeut d skels σ r).mapRenLF (shiftAt e) =
          simulSubstNeut (d + 1) skels σ (renLFNeut (shiftAt e) r)
    | .var i => by
        simp only [renLFNeut, simulSubstNeut]
        by_cases hlt : i < d
        · have hsh : shiftAt e i < d + 1 := by
            simp only [shiftAt]; by_cases h : i < e <;> simp [h] <;> omega
          simp [hlt, hsh, SRes.mapRenLF, renLFNeut]
        · have hge : ¬ (i < e) := by omega
          have hsh : ¬ (shiftAt e i < d + 1) := by simp [shiftAt, hge]; omega
          have hsub : shiftAt e i - (d + 1) = i - d := by simp [shiftAt, hge]
          simp only [hlt, hsh, ite_false, hsub]
          cases skels[i - d]? with
          | none => rfl
          | some α =>
            cases substLookup σ (i - d) with
            | none => rfl
            | some m =>
              simp only [SRes.mapRenLF, shiftLFNorm, renLFNorm_comp]
              congr 2
              funext k
              simp only [Function.comp_apply, shiftAt]
              have hnk : ¬ (k + d < e) := by omega
              simp only [hnk, ite_false]
              omega
    | .const _ => rfl
    | .mvar _ τ => by
        simp only [renLFNeut, simulSubstNeut, SRes.mapRenLF]
        rw [simulSubstSubst_shiftAt hed skels σ τ]
    | .app r₁ arg => by
        simp only [renLFNeut, simulSubstNeut]
        rw [← simulSubstNorm_shiftAt hed skels σ arg,
          ← simulSubstNeut_shiftAt hed skels σ r₁]
        cases simulSubstNeut d skels σ r₁ with
        | neut _ => rfl
        | norm m' β =>
          cases β with
          | base => cases m' <;> rfl
          | arr α₁ α₂ =>
            cases m' with
            | neut _ => rfl
            | lam body =>
              simp only [SRes.mapRenLF, renLFNorm]
              have hc0 : RenCompat (shiftAt e) (liftRen (shiftAt e)) 0 0 :=
                RenCompat.liftN (shiftAt e) 0
              rw [renLFNorm_hsubstNorm_compat hc0 α₁ (simulSubstNorm d skels σ arg) body]

  /-- Shifting under `e ≤ d` local binders commutes with simultaneous substitution on normals. -/
  theorem simulSubstNorm_shiftAt {e d : Nat} (hed : e ≤ d) (skels : List SimpleTy) (σ : LFSubst) :
      ∀ m : Normal,
        renLFNorm (shiftAt e) (simulSubstNorm d skels σ m) =
          simulSubstNorm (d + 1) skels σ (renLFNorm (shiftAt e) m)
    | .neut r => by
        simp only [renLFNorm, simulSubstNorm, ← simulSubstNeut_shiftAt hed skels σ r]
        cases simulSubstNeut d skels σ r <;> rfl
    | .lam body => by
        simp only [renLFNorm, simulSubstNorm, liftRen_shiftAt]
        exact congrArg Normal.lam (simulSubstNorm_shiftAt (Nat.succ_le_succ hed) skels σ body)

  /-- Shifting under `e ≤ d` binders commutes with simultaneous substitution on substitutions. -/
  theorem simulSubstSubst_shiftAt {e d : Nat} (hed : e ≤ d) (skels : List SimpleTy)
      (σ : LFSubst) :
      ∀ τ : LFSubst,
        renLFSubst (shiftAt e) (simulSubstSubst d skels σ τ) =
          simulSubstSubst (d + 1) skels σ (renLFSubst (shiftAt e) τ)
    | .empty => rfl
    | .wk _ => rfl
    | .snoc τ₁ m => by
        simp [renLFSubst, simulSubstSubst, simulSubstSubst_shiftAt hed skels σ τ₁,
          simulSubstNorm_shiftAt hed skels σ m]
end

/-- Simultaneous substitution preserves `etaExpand` on neutral terms staying neutral. -/
theorem simulSubstNorm_etaExpand_of_neut (skels : List SimpleTy) (σ : LFSubst) :
    ∀ (δ : SimpleTy) {d : Nat} {s s' : Neutral},
      simulSubstNeut d skels σ s = .neut s' →
      simulSubstNorm d skels σ (etaExpand δ s) = etaExpand δ s'
  | .base, _, _, _, hs => by simp [etaExpand, simulSubstNorm, hs, SRes.toNorm]
  | .arr δ₁ δ₂, d, s, s', hs => by
      simp only [etaExpand, simulSubstNorm]
      congr 1
      apply simulSubstNorm_etaExpand_of_neut skels σ δ₂
      simp only [simulSubstNeut]
      have hs' : simulSubstNeut (d + 1) skels σ (renLFNeut Nat.succ s) =
          .neut (renLFNeut Nat.succ s') := by
        have h := simulSubstNeut_shiftAt (Nat.zero_le d) skels σ s
        rw [hs] at h
        simpa [shiftAt_zero, SRes.mapRenLF] using h.symm
      rw [hs']
      have hloc : simulSubstNorm (d + 1) skels σ (etaExpand δ₁ (.var 0)) = etaExpand δ₁ (.var 0) :=
        simulSubstNorm_etaExpand_of_neut skels σ δ₁ (d := d + 1) (s := .var 0) (s' := .var 0)
          (by simp [simulSubstNeut])
      rw [hloc]

/-- Substituting a canonical `σ` into `etaExpand γ s` recovers `m` when `s` substitutes to `m`. -/
theorem simulSubstNorm_etaExpand_of_norm {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {skels : List SimpleTy} {σ : LFSubst} :
    ∀ (γ : SimpleTy) {pre Γs : List SimpleTy} {s : Neutral} {m : Normal},
      CanonNorm sig Δ b (pre ++ Γs) m γ →
      simulSubstNeut pre.length skels σ s = .norm m γ →
      simulSubstNorm pre.length skels σ (etaExpand γ s) = m
  | .base, _, _, _, _, _, hs => by simp [etaExpand, simulSubstNorm, hs, SRes.toNorm]
  | .arr γ₁ γ₂, pre, Γs, s, _, .lam hbody, hs => by
      rename_i body
      simp only [etaExpand, simulSubstNorm]
      congr 1
      apply simulSubstNorm_etaExpand_of_norm γ₂ (pre := γ₁ :: pre) hbody
      simp only [List.length_cons, simulSubstNeut]
      have hs' : simulSubstNeut (pre.length + 1) skels σ (renLFNeut Nat.succ s) =
          .norm (renLFNorm Nat.succ (.lam body)) (.arr γ₁ γ₂) := by
        have h := simulSubstNeut_shiftAt (Nat.zero_le pre.length) skels σ s
        rw [hs] at h
        simpa [shiftAt_zero, SRes.mapRenLF] using h.symm
      rw [hs']
      have hloc : simulSubstNorm (pre.length + 1) skels σ (etaExpand γ₁ (.var 0)) =
          etaExpand γ₁ (.var 0) :=
        simulSubstNorm_etaExpand_of_neut skels σ γ₁ (d := pre.length + 1)
          (s := .var 0) (s' := .var 0) (by simp [simulSubstNeut])
      rw [hloc]
      simp only [renLFNorm]
      have hdup := hsubstNorm_etaExpand_dupAt (Γs := γ₁ :: (pre ++ Γs)) (k := 0) rfl hbody
      simpa [dupAt_zero] using hdup

private theorem simulSubstSubst_idSubstGo_aux {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {Φ : LFCtx} {σ : LFSubst} :
    ∀ {pre suf : List SimpleTy} {τ : LFSubst} {Φb : LFBase},
      CanonSubst sig Δ b Γs τ Φb suf →
      Φ.skels = pre ++ suf →
      (∀ i, substLookup τ i = substLookup σ (pre.length + i)) →
      simulSubstSubst 0 Φ.skels σ (idSubstGo Φb pre.length suf) = τ
  | _, _, _, _, .empty, _, _ => rfl
  | _, _, _, _, .wk _ _, _, _ => rfl
  | pre, _, _, Φb, .snoc (σ := τ₁) (m := m₀) (α := α) (skels := rest) hτ₁ hm, hsplit, hτeq => by
      simp only [idSubstGo, simulSubstSubst]
      congr 1
      · have hlen : (pre ++ [α]).length = pre.length + 1 := by simp
        rw [← hlen]
        apply simulSubstSubst_idSubstGo_aux (Φ := Φ) (σ := σ) (pre := pre ++ [α]) hτ₁
        · simpa [List.append_assoc] using hsplit
        · intro i
          have h := hτeq (i + 1)
          simpa [substLookup, List.length_append, Nat.add_assoc, Nat.add_comm 1 i] using h
      · apply simulSubstNorm_etaExpand_of_norm α (pre := []) (Γs := Γs) hm
        simp only [List.length_nil, simulSubstNeut, Nat.not_lt_zero, ite_false, Nat.sub_zero]
        have hsk : Φ.skels[pre.length]? = some α := by
          rw [hsplit, List.getElem?_append_right (Nat.le_refl _)]
          simp
        have h0 : substLookup σ pre.length = some m₀ := by
          have h := hτeq 0
          simpa [substLookup] using h.symm
        rw [hsk, h0]
        exact congrArg (fun x ↦ SRes.norm x α) (renLFNorm_id m₀)

/-- Applying a canonical substitution `σ : Φ → Ψ` to `idSubst Φ` recovers `σ`. -/
theorem simulSubstSubst_idSubst_of_canonSubst {sig : Signature} {Δ : MetaCtx} {b : LFBase}
    {Γs : List SimpleTy} {Φ : LFCtx} {σ : LFSubst}
    (hσ : CanonSubst sig Δ b Γs σ Φ.base Φ.skels) :
    simulSubstSubst 0 Φ.skels σ (idSubst Φ) = σ :=
  simulSubstSubst_idSubstGo_aux (pre := []) hσ rfl (fun i ↦ by simp)

/-! ## Public Semantic API Lemmas -/

/-- `SRes.toNorm` on `.neut`. -/
@[simp] theorem SRes.toNorm_neut (r : Neutral) : (SRes.neut r).toNorm = .neut r := rfl

/-- `SRes.toNorm` on `.norm`. -/
@[simp] theorem SRes.toNorm_norm (m : Normal) (α : SimpleTy) :
    (SRes.norm m α).toNorm = m := rfl

/-- Simultaneous hereditary substitution on an atomic type `⟨h, args⟩`. -/
@[simp] theorem simulSubstAtom_mk (d : Nat) (skels : List SimpleTy) (σ : LFSubst)
    (h : Nat) (args : List Normal) :
    simulSubstAtom d skels σ ⟨h, args⟩ = ⟨h, args.map (simulSubstNorm d skels σ)⟩ := rfl

/-- Characterization of `applySubstAtom` via `simulSubstAtom`. -/
theorem applySubstAtom_eq (Φ : LFCtx) (σ : LFSubst) (P : Atom) :
    applySubstAtom Φ σ P = simulSubstAtom 0 Φ.skels σ P := rfl

/-- Applying a substitution to a literal atomic type `⟨h, args⟩`. -/
@[simp] theorem applySubstAtom_mk (Φ : LFCtx) (σ : LFSubst) (h : Nat) (args : List Normal) :
    applySubstAtom Φ σ ⟨h, args⟩ = ⟨h, args.map (simulSubstNorm 0 Φ.skels σ)⟩ := rfl

end Papers.arxiv_2311_10439
