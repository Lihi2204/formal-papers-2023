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

public import Papers.arxiv_2311_10439.Soundness

/-!
# Theorem 2(a–c): Completeness of Contextual LF Focusing and LF Counterexamples

This module proves parts (a)–(c) of Theorem 2 (`main.tex:826-829`) for the contextual LF focusing
calculus:
* Neutral-substitution elimination (`LFUnif.nsubst`, `LFUnifSub.nsubst`, `LFFocSpine.nsubst`,
  `LFFocDelta.nsubst`), eliminating `→ L`, `Π L`, `→L^Σ`, `ΠL^Σ`, and `reflect` into `focLF`.
* Admissible non-atomic `initPsi`/`initSig` (`lfUnif_initPsi`, `lfUnif_initSig`) and identity
  substitution derivability (`lfUnifSub_of_idSubst`).
* (a) `completeness_lf_unif`: `Δ; Ψ ⟹ M : A → Δ; Ψ ⟹ᵤ M : A` (exact same canonical proof term `M`).
* (b) `completeness_lf_sub`: `Δ; Ψ ⟹ σ : Φ → Δ; Ψ ⟹ᵤ σ : Φ` (exact same canonical substitution `σ`).
* (c) `completeness_lf_foc` (arbitrary canonical signature `Σ`, with `Ψ`/`Δ`/`Σ` disjuncts) and
  `completeness_lf_foc_emptySig` (exact literal 2-disjunct statement for `Signature.empty`).
* Public counterexamples `counterexample_literal_completeness_lf` (refuting literal Figure 3 on
  non-empty `Σ`) and `counterexample_non_canonical_completeness` (refuting non-η-long `LFSeqLit`).
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Weakening Canonical Types from a Global Signature -/

/-- Any type canonical in empty contexts (`·; ·`) is canonical in any `Δ; b, Γs`. -/
theorem CanonSig.canonType {sig : Signature} (hSig : CanonSig sig) {c : Nat} {A : LFType}
    (hc : sig.constTy c = some A) (Δ : MetaCtx) (b : LFBase) (Γs : List SimpleTy) :
    CanonType sig Δ b Γs A := by
  have hA := hSig c A hc
  have hμ : MetaRen _root_.id [] Δ := ⟨fun _ _ h ↦ by simp at h⟩
  have h1 := hA.renMeta hμ
  rw [renMetaLFType_id] at h1
  have h2 := h1.renLF (b₂ := b) (Γ₂ := Γs) (ρ := _root_.id)
    (fun _ h ↦ LFBase.noConfusion h) (fun _ _ h ↦ by simp at h)
  rwa [renLFType_id] at h2

/-! ## Neutral-Substitution Elimination in Contextual LF Focusing -/

/-- Context relation for eliminating LF variable `k` via neutral term `r₀` in `focLF`. -/
structure LFFocNSubstRel (sig : Signature) (Δ : MetaCtx) (k : Nat) (r₀ : Neutral)
    (Ψ₁ Ψ₂ : LFCtx) : Prop where
  /-- Typing neutral-substitution relation (for `LFCheck.nsubst`). -/
  toTyping : LFNSubstRel sig Δ k r₀ Ψ₁ Ψ₂
  /-- Focusing on `r₀` at the substituted proof-relevant type of `k` yields a uniform proof
  under any further LF context renaming `ρ : Ψ₂ → Ψ'`. -/
  map_eq_foc : ∀ A, Ψ₁.lookup k = some ⟨.proof, A⟩ →
      ∀ {Ψ' : LFCtx} {ρ : Nat → Nat}, LFRen ρ Ψ₂ Ψ' →
        ∀ {r_out : Neutral} {P : Atom},
          LFFocSpine sig Δ Ψ' (renLFNeut ρ r₀) (renLFType ρ (nsubstType k r₀ A)) r_out P →
          LFUnif sig Δ Ψ' (.neut r_out) (.atom P)

/-- Lifting `LFFocNSubstRel` under one new LF binding `e₀`. -/
theorem LFFocNSubstRel.lift {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {k : Nat} {r₀ : Neutral} {Ψ₁ Ψ₂ : LFCtx} (h : LFFocNSubstRel sig Δ k r₀ Ψ₁ Ψ₂)
    (e₀ : LFEntry) :
    LFFocNSubstRel sig Δ (k + 1) (renLFNeut Nat.succ r₀)
      (Ψ₁.cons e₀) (Ψ₂.cons (nsubstEntry k r₀ e₀)) where
  toTyping := h.toTyping.lift hSig e₀
  map_eq_foc A hl Ψ' ρ hρ r_out P hsp := by
    rw [LFCtx.lookup_cons_succ] at hl
    cases hlk : Ψ₁.lookup k with
    | none => simp [hlk] at hl
    | some e' =>
      simp only [hlk, Option.map_some, Option.some.injEq] at hl
      cases e' with
      | mk kind ty =>
        injection hl with hkEq htyEq
        subst hkEq; subst htyEq
        have hcomm : nsubstType (k + 1) (renLFNeut Nat.succ r₀) (shiftLFType 1 ty) =
            shiftLFType 1 (nsubstType k r₀ ty) :=
          (renLFType_nsubstType_compat (RenCompat.succ k) r₀ ty).symm
        change LFFocSpine sig Δ Ψ' (renLFNeut ρ (renLFNeut Nat.succ r₀))
          (renLFType ρ (nsubstType (k + 1) (renLFNeut Nat.succ r₀) (shiftLFType 1 ty)))
          r_out P at hsp
        rw [hcomm, renLFNeut_comp] at hsp
        have htyComp : renLFType ρ (shiftLFType 1 (nsubstType k r₀ ty)) =
            renLFType (ρ ∘ Nat.succ) (nsubstType k r₀ ty) := renLFType_comp ρ Nat.succ _
        rw [htyComp] at hsp
        exact h.map_eq_foc ty hlk (hρ.comp (LFRen.weaken (nsubstEntry k r₀ e₀) Ψ₂)) hsp

/-- `LFFocNSubstRel` for `LFSeq.impL` (`x : A → B ∈ Ψ`, `M : A`, eliminating `0 : B`). -/
theorem LFFocNSubstRel.zero_impL {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {Ψ : LFCtx} {x : Nat} {A B : LFType} {M : Normal}
    (hl : Ψ.lookup x = some ⟨.proof, .imp A B⟩) (hM : LFUnif sig Δ Ψ M A) :
    LFFocNSubstRel sig Δ 0 (.app (.var x) M) (Ψ.cons ⟨.proof, B⟩) Ψ where
  toTyping := LFNSubstRel.zero (.app_imp (.var hl) hM.toCheck)
  map_eq_foc A' hl0 Ψ' ρ hρ r_out P hsp := by
    rw [LFCtx.lookup_cons_zero] at hl0
    injection hl0 with hl0; injection hl0 with _ hEq; subst hEq
    rw [nsubstType_shift1] at hsp
    exact .transitionPsi (hρ.map_lookup _ _ hl) (.impL (hM.renLF hSig hρ) hsp)

/-- `LFFocNSubstRel` for `LFSeq.impLSig` (`c : A → B ∈ Σ`, `M : A`, eliminating `0 : B`). -/
theorem LFFocNSubstRel.zero_impLSig {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {Ψ : LFCtx} {c : Nat} {A B : LFType} {M : Normal}
    (hc : sig.constTy c = some (.imp A B)) (hM : LFUnif sig Δ Ψ M A) :
    LFFocNSubstRel sig Δ 0 (.app (.const c) M) (Ψ.cons ⟨.proof, B⟩) Ψ where
  toTyping := LFNSubstRel.zero (.app_imp (.const hc) hM.toCheck)
  map_eq_foc A' hl0 Ψ' ρ hρ r_out P hsp := by
    rw [LFCtx.lookup_cons_zero] at hl0
    injection hl0 with hl0; injection hl0 with _ hEq; subst hEq
    rw [nsubstType_shift1] at hsp
    have hcl := (hSig c (.imp A B) hc).1 ρ
    simp only [renLFType_imp] at hcl
    have hAeq : renLFType ρ A = A := by injection hcl
    have hBeq : renLFType ρ B = B := by injection hcl
    have hM' : LFUnif sig Δ Ψ' (renLFNorm ρ M) A := hAeq ▸ hM.renLF hSig hρ
    rw [hBeq] at hsp
    exact .transitionSig hc (.impL hM' hsp)

/-- `LFFocNSubstRel` for `LFSeq.piL` (`x : Π x̂:A. B ∈ Ψ`, `M ⇐ A`, eliminating `0 : [M/0]B`). -/
theorem LFFocNSubstRel.zero_piL {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {Ψ : LFCtx} {x : Nat} {A B : LFType} {M : Normal}
    (hl : Ψ.lookup x = some ⟨.proof, .pi A B⟩) (hM : LFCheck sig Δ Ψ M A) :
    LFFocNSubstRel sig Δ 0 (.app (.var x) M)
      (Ψ.cons ⟨.proof, hsubstType A.erase 0 M B⟩) Ψ where
  toTyping := LFNSubstRel.zero (.app_pi (.var hl) hM)
  map_eq_foc A' hl0 Ψ' ρ hρ r_out P hsp := by
    rw [LFCtx.lookup_cons_zero] at hl0
    injection hl0 with hl0; injection hl0 with _ hEq; subst hEq
    rw [nsubstType_shift1] at hsp
    have hc0 : RenCompat ρ (liftRen ρ) 0 0 :=
      ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
    have hsub : renLFType ρ (hsubstType A.erase 0 M B) =
        hsubstType (renLFType ρ A).erase 0 (renLFNorm ρ M) (renLFType (liftRen ρ) B) := by
      rw [renLFType_erase]
      exact renLFType_hsubstType_compat hc0 A.erase M B
    rw [hsub] at hsp
    exact .transitionPsi (hρ.map_lookup _ _ hl) (.piL (hM.renLF hSig hρ) hsp)

/-- `LFFocNSubstRel` for `LFSeq.piLSig` (`c : Π x̂:A. B ∈ Σ`, `M ⇐ A`, eliminating `0 : [M/0]B`). -/
theorem LFFocNSubstRel.zero_piLSig {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {Ψ : LFCtx} {c : Nat} {A B : LFType} {M : Normal}
    (hc : sig.constTy c = some (.pi A B)) (hM : LFCheck sig Δ Ψ M A) :
    LFFocNSubstRel sig Δ 0 (.app (.const c) M)
      (Ψ.cons ⟨.proof, hsubstType A.erase 0 M B⟩) Ψ where
  toTyping := LFNSubstRel.zero (.app_pi (.const hc) hM)
  map_eq_foc A' hl0 Ψ' ρ hρ r_out P hsp := by
    rw [LFCtx.lookup_cons_zero] at hl0
    injection hl0 with hl0; injection hl0 with _ hEq; subst hEq
    rw [nsubstType_shift1] at hsp
    have hcl := (hSig c (.pi A B) hc).1 ρ
    simp only [renLFType_pi] at hcl
    have hAeq : renLFType ρ A = A := by injection hcl
    have hBeq : renLFType (liftRen ρ) B = B := by injection hcl
    have hM' : LFCheck sig Δ Ψ' (renLFNorm ρ M) A := hAeq ▸ hM.renLF hSig hρ
    have hc0 : RenCompat ρ (liftRen ρ) 0 0 :=
      ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
    have hsub : renLFType ρ (hsubstType A.erase 0 M B) =
        hsubstType A.erase 0 (renLFNorm ρ M) B := by
      have := renLFType_hsubstType_compat hc0 A.erase M B
      rwa [hBeq] at this
    rw [hsub] at hsp
    exact .transitionSig hc (.piL hM' hsp)

/-- `LFFocNSubstRel` for `LFSeq.reflect` (`u : (Φ ⊢ P) ∈ Δ`, `σ : Φ`, eliminating `0 : [σ]P`). -/
theorem LFFocNSubstRel.zero_reflect {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {Ψ Φ : LFCtx} {u : Nat} {σ : LFSubst} {P : Atom}
    (hu : MetaCtx.lookup Δ u = some (.ctxObj Φ P)) (hσ : LFUnifSub sig Δ Ψ σ Φ) :
    LFFocNSubstRel sig Δ 0 (.mvar u σ)
      (Ψ.cons ⟨.proof, .atom (applySubstAtom Φ σ P)⟩) Ψ where
  toTyping := LFNSubstRel.zero (.mvar hu hσ.toCheck)
  map_eq_foc A' hl0 Ψ' ρ hρ r_out P' hsp := by
    rw [LFCtx.lookup_cons_zero] at hl0
    injection hl0 with hl0; injection hl0 with _ hEq; subst hEq
    rw [nsubstType_shift1] at hsp
    cases hsp with
    | init =>
      refine .transitionDelta hu (.ctxObj (hσ.renLF hSig hρ) ?_)
      exact (renLFAtom_applySubstAtom ρ Φ σ P).symm

mutual
  /-- Neutral-substitution elimination for `LFUnif`. -/
  theorem LFUnif.nsubst {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ : LFCtx} {k : Nat} {r₀ : Neutral} {M : Normal} {A : LFType},
        LFFocNSubstRel sig Δ k r₀ Ψ₁ Ψ₂ → LFUnif sig Δ Ψ₁ M A →
        LFUnif sig Δ Ψ₂ (nsubstNorm k r₀ M) (nsubstType k r₀ A)
    | _, _, _, _, _, _, hrel, .piR (A := A) h =>
        .piR (by simpa [nsubstEntry] using h.nsubst hSig (hrel.lift hSig ⟨.param, A⟩))
    | _, _, k, r₀, _, _, hrel, .impR (A := A) (B := B) h => by
        apply LFUnif.impR
        have hstep := h.nsubst hSig (hrel.lift hSig ⟨.proof, A⟩)
        have hsh : nsubstType (k + 1) (renLFNeut Nat.succ r₀) (shiftLFType 1 B) =
            shiftLFType 1 (nsubstType k r₀ B) :=
          (renLFType_nsubstType_compat (RenCompat.succ k) r₀ B).symm
        simpa [nsubstEntry, hsh] using hstep
    | _, _, _, _, _, _, hrel, .transitionDelta hu hd =>
        .transitionDelta hu (hd.nsubst hSig hrel)
    | _, Ψ₂, k, r₀, _, _, hrel, .transitionPsi (x := x) (A := A) (r_out := r_out) (P :=
      P) hl hsp => by
        have hsp' := hsp.nsubst hSig hrel
        simp only [nsubstNeut] at hsp'
        by_cases heq : x = k
        · subst heq
          simp only [ite_true] at hsp'
          have hsp'' : LFFocSpine sig Δ Ψ₂ (renLFNeut _root_.id r₀)
              (renLFType _root_.id (nsubstType x r₀ A))
              (nsubstNeut x r₀ r_out) (nsubstAtom x r₀ P) := by
            simpa [renLFNeut_id, renLFType_id] using hsp'
          exact hrel.map_eq_foc A hl (LFRen.id Ψ₂) hsp''
        · by_cases hgt : x > k
          · simp only [heq, hgt, ite_false, ite_true] at hsp'
            exact .transitionPsi (hrel.toTyping.map_gt x _ hgt hl) hsp'
          · have hlt : x < k := by omega
            simp only [heq, hgt, ite_false] at hsp'
            exact .transitionPsi (hrel.toTyping.map_lt x _ hlt hl) hsp'
    | _, _, k, r₀, _, _, hrel, .transitionSig hc hsp => by
        have hsp' := hsp.nsubst hSig hrel
        rw [hSig.nsubst_eq hc k r₀] at hsp'
        exact .transitionSig hc hsp'

  /-- Neutral-substitution elimination for `LFUnifSub`. -/
  theorem LFUnifSub.nsubst {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ Φ : LFCtx} {k : Nat} {r₀ : Neutral} {σ : LFSubst},
        LFFocNSubstRel sig Δ k r₀ Ψ₁ Ψ₂ → LFUnifSub sig Δ Ψ₁ σ Φ →
        LFUnifSub sig Δ Ψ₂ (nsubstSubst k r₀ σ) Φ
    | _, _, _, _, _, _, _, .empty => .empty
    | _, _, _, _, _, _, hrel, .wk hb hG => .wk (hrel.toTyping.map_base _ hb) hG
    | _, _, _, k, r₀, _, hrel, .sub_p (Φ := Φ) (σ := σ) (B := B) hσ hN => by
        refine .sub_p (hσ.nsubst hSig hrel) ?_
        have hN' := hN.nsubst hSig hrel
        rwa [nsubstType_applySubstType] at hN'
    | _, _, _, k, r₀, _, hrel, .sub_u (Φ := Φ) (σ := σ) (B := B) hσ hM => by
        refine .sub_u (hσ.nsubst hSig hrel) ?_
        have hM' := hM.nsubst hSig hrel.toTyping
        rwa [nsubstType_applySubstType] at hM'

  /-- Neutral-substitution elimination for `LFFocSpine`. -/
  theorem LFFocSpine.nsubst {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ₁ Ψ₂ : LFCtx} {k : Nat} {r₀ r r_out : Neutral} {A : LFType} {P : Atom},
        LFFocNSubstRel sig Δ k r₀ Ψ₁ Ψ₂ → LFFocSpine sig Δ Ψ₁ r A r_out P →
        LFFocSpine sig Δ Ψ₂ (nsubstNeut k r₀ r) (nsubstType k r₀ A)
          (nsubstNeut k r₀ r_out) (nsubstAtom k r₀ P)
    | _, _, _, _, _, _, _, _, _, .init => .init
    | _, _, _, _, _, _, _, _, hrel, .impL hM hB =>
        .impL (hM.nsubst hSig hrel) (hB.nsubst hSig hrel)
    | _, _, k, r₀, _, _, _, _, hrel, .piL (A := A) (B := B) (M := M) hM hB => by
        have hM' := hM.nsubst hSig hrel.toTyping
        have hB' := hB.nsubst hSig hrel
        have hsub : nsubstType k r₀ (hsubstType A.erase 0 M B) =
            hsubstType (nsubstType k r₀ A).erase 0 (nsubstNorm k r₀ M)
              (nsubstType (k + 1) (renLFNeut Nat.succ r₀) B) := by
          rw [nsubstType_erase]
          simpa [shiftAt_zero] using nsubstType_hsubstType (Nat.zero_le k) A.erase r₀ M B
        rw [hsub] at hB'
        exact .piL hM' hB'

  /-- Neutral-substitution elimination for `LFFocDelta`. -/
  theorem LFFocDelta.nsubst {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {U : MetaType} {Ψ₁ Ψ₂ : LFCtx} {k : Nat} {r₀ : Neutral} {σ : LFSubst} {P : Atom},
        LFFocNSubstRel sig Δ k r₀ Ψ₁ Ψ₂ → LFFocDelta sig Δ U Ψ₁ σ P →
        LFFocDelta sig Δ U Ψ₂ (nsubstSubst k r₀ σ) (nsubstAtom k r₀ P)
    | _, _, _, k, r₀, _, _, hrel, .ctxObj (Φ := Φ) (σ := σ) (Q := Q) hσ hEq => by
        refine .ctxObj (hσ.nsubst hSig hrel) ?_
        rw [← nsubstAtom_applySubstAtom, hEq]
end

/-! ## Admissible Non-Atomic `initPsi`, `initSig`, and `idSubst` in `focLF` -/

private theorem lfUnif_of_headFocus {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
    ∀ {A : LFType} {Ψ : LFCtx} {r : Neutral},
      CanonType sig Δ Ψ.base Ψ.skels A →
      (∀ {Ψ' : LFCtx} {ρ : Nat → Nat}, LFRen ρ Ψ Ψ' →
        ∀ {r_out : Neutral} {P : Atom},
          LFFocSpine sig Δ Ψ' (renLFNeut ρ r) (renLFType ρ A) r_out P →
          LFUnif sig Δ Ψ' (.neut r_out) (.atom P)) →
      LFUnif sig Δ Ψ (etaExpand A.erase r) A
  | .atom P, Ψ, r, _, hfoc => by
      have hsp : LFFocSpine sig Δ Ψ (renLFNeut _root_.id r)
        (renLFType _root_.id (.atom P)) r P := by
        simpa [renLFNeut_id, renLFType_id] using LFFocSpine.init (sig := sig) (Δ := Δ) (Ψ := Ψ)
      exact hfoc (LFRen.id Ψ) hsp
  | .imp A₁ A₂, Ψ, r, ⟨hA₁, hA₂⟩, hfoc => by
      apply LFUnif.impR
      let Ψ₁ := Ψ.cons ⟨.proof, A₁⟩
      have hwk := LFRen.weaken ⟨.proof, A₁⟩ Ψ
      have hA₁' : CanonType sig Δ Ψ₁.base Ψ₁.skels (shiftLFType 1 A₁) :=
        hA₁.renLF (fun _ h ↦ h) hwk.toSkelRen
      have hA₂' : CanonType sig Δ Ψ₁.base Ψ₁.skels (shiftLFType 1 A₂) :=
        hA₂.renLF (fun _ h ↦ h) hwk.toSkelRen
      have hArg : LFUnif sig Δ Ψ₁ (etaExpand A₁.erase (.var 0)) (shiftLFType 1 A₁) := by
        simpa [shiftLFType_eq, renLFType_erase] using
          lfUnif_of_headFocus hSig hA₁' (r := .var 0) (fun {Ψ' ρ} hρ {r_out P} hsp ↦
            .transitionPsi (hρ.map_lookup 0 _ (LFCtx.lookup_cons_zero ⟨.proof, A₁⟩ Ψ)) hsp)
      simpa [shiftLFType_eq, renLFType_erase] using
        lfUnif_of_headFocus hSig hA₂'
          (r := .app (renLFNeut Nat.succ r) (etaExpand A₁.erase (.var 0)))
          (fun {Ψ' ρ} hρ {r_out P} hsp ↦ by
            have hArg' : LFUnif sig Δ Ψ' (renLFNorm ρ (etaExpand A₁.erase (.var 0)))
                (renLFType (ρ ∘ Nat.succ) A₁) := by
              simpa [shiftLFType_eq, renLFType_comp] using hArg.renLF hSig hρ
            have hsp' : LFFocSpine sig Δ Ψ'
                (.app (renLFNeut (ρ ∘ Nat.succ) r) (renLFNorm ρ (etaExpand A₁.erase (.var 0))))
                (renLFType (ρ ∘ Nat.succ) A₂) r_out P := by
              simpa [renLFNeut, renLFNeut_comp, shiftLFType_eq, renLFType_comp] using hsp
            exact hfoc (hρ.comp hwk) (.impL hArg' hsp'))
  | .pi A₁ A₂, Ψ, r, ⟨hA₁, hA₂⟩, hfoc => by
      apply LFUnif.piR
      let Ψ₁ := Ψ.cons ⟨.param, A₁⟩
      have hwk := LFRen.weaken ⟨.param, A₁⟩ Ψ
      have hA₁' : CanonType sig Δ Ψ₁.base Ψ₁.skels (shiftLFType 1 A₁) :=
        hA₁.renLF (fun _ h ↦ h) hwk.toSkelRen
      have hArg : LFCheck sig Δ Ψ₁ (etaExpand A₁.erase (.var 0)) (shiftLFType 1 A₁) := by
        simpa [shiftLFType_eq, renLFType_erase] using
          LFCheck.of_etaExpand hSig hA₁' (.var (LFCtx.lookup_cons_zero ⟨.param, A₁⟩ Ψ))
      exact lfUnif_of_headFocus hSig hA₂
        (r := .app (renLFNeut Nat.succ r) (etaExpand A₁.erase (.var 0)))
        (fun {Ψ' ρ} hρ {r_out P} hsp ↦ by
          have hArg' : LFCheck sig Δ Ψ' (renLFNorm ρ (etaExpand A₁.erase (.var 0)))
              (renLFType (ρ ∘ Nat.succ) A₁) := by
            simpa [shiftLFType_eq, renLFType_comp] using hArg.renLF hSig hρ
          have hc : RenCompat ρ (liftRen ρ) 0 0 :=
            ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
              fun i hi ↦ by
                cases i with
                | zero => omega
                | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
          have hsub : hsubstType (renLFType (ρ ∘ Nat.succ) A₁).erase 0
              (renLFNorm ρ (etaExpand A₁.erase (.var 0)))
              (renLFType (liftRen (ρ ∘ Nat.succ)) A₂) = renLFType ρ A₂ := by
            have h1 := renLFType_hsubstType_compat hc A₁.erase (etaExpand A₁.erase (.var 0))
              (renLFType (liftRen Nat.succ) A₂)
            have hren : renLFType (liftRen ρ) (renLFType (liftRen Nat.succ) A₂) =
                renLFType (liftRen (ρ ∘ Nat.succ)) A₂ := by
              rw [renLFType_comp]
              congr 1
              funext i
              cases i <;> rfl
            have h2 := hsubstType_etaExpand_zero hA₂
            rw [renLFType_erase, ← hren, ← h1, h2]
          have hsp' : LFFocSpine sig Δ Ψ'
              (.app (renLFNeut (ρ ∘ Nat.succ) r) (renLFNorm ρ (etaExpand A₁.erase (.var 0))))
              (hsubstType (renLFType (ρ ∘ Nat.succ) A₁).erase 0
                (renLFNorm ρ (etaExpand A₁.erase (.var 0)))
                (renLFType (liftRen (ρ ∘ Nat.succ)) A₂)) r_out P := by
            rw [hsub]
            simpa [renLFNeut, renLFNeut_comp] using hsp
          exact hfoc (hρ.comp hwk) (.piL hArg' hsp'))
termination_by A => A.erase.size
decreasing_by
  all_goals simp [shiftLFType_eq, renLFType_erase]; omega

/-- Admissible non-atomic `initPsi` in the LF focusing calculus (`main.tex:835`). -/
theorem lfUnif_initPsi {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {Ψ : LFCtx} {x : Nat} {A : LFType}
    (hl : Ψ.lookup x = some ⟨.proof, A⟩)
    (hA : CanonType sig Δ Ψ.base Ψ.skels A) :
    LFUnif sig Δ Ψ (etaExpand A.erase (.var x)) A :=
  lfUnif_of_headFocus hSig hA (fun {_ _} hρ {_ _} hsp ↦ .transitionPsi (hρ.map_lookup _ _ hl) hsp)

/-- Admissible non-atomic `initSig` in the LF focusing calculus. -/
theorem lfUnif_initSig {sig : Signature} {Δ : MetaCtx} (hSig : CanonSig sig)
    {Ψ : LFCtx} {c : Nat} {A : LFType}
    (hc : sig.constTy c = some A) :
    LFUnif sig Δ Ψ (etaExpand A.erase (.const c)) A :=
  lfUnif_of_headFocus hSig.toClosedSig (hSig.canonType hc Δ Ψ.base Ψ.skels)
    (fun {Ψ' ρ} _ {_ _} hsp ↦ by
      rw [(hSig.toClosedSig c A hc).1 ρ] at hsp
      exact .transitionSig hc hsp)

/-- Canonical identity substitution `idSubst Φ` is derivable in `LFUnifSub`. -/
theorem lfUnifSub_of_idSubst {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {Φ : LFCtx} (hΦ : CanonLFCtx sig Δ Φ) :
    LFUnifSub sig Δ Φ (idSubst Φ) Φ := by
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
      have hΦ' : LFUnifSub sig Δ ⟨b, rest⟩ (idSubst ⟨b, rest⟩) ⟨b, rest⟩ := ih hrest
      have hwk := LFRen.weaken e ⟨b, rest⟩
      have hsub := hΦ'.renLF hSig hwk
      have hEq : applySubstType ⟨b, rest⟩ (renLFSubst Nat.succ (idSubst ⟨b, rest⟩)) e.ty =
          shiftLFType 1 e.ty := by
        rw [← renLFType_applySubstType, applySubstType_idSubst he]
        rfl
      change LFUnifSub sig Δ (LFCtx.cons e ⟨b, rest⟩)
        (idSubst (LFCtx.cons e ⟨b, rest⟩)) (LFCtx.cons e ⟨b, rest⟩)
      rw [idSubst_cons]
      cases e with
      | mk kind ty =>
        have he' : CanonType sig Δ (LFCtx.cons ⟨kind, ty⟩ ⟨b, rest⟩).base
            (LFCtx.cons ⟨kind, ty⟩ ⟨b, rest⟩).skels (shiftLFType 1 ty) :=
          he.renLF (fun _ h ↦ h) hwk.toSkelRen
        cases kind with
        | proof =>
          have harg : LFUnif sig Δ (LFCtx.cons ⟨.proof, ty⟩ ⟨b, rest⟩) (etaExpand ty.erase (.var 0))
              (applySubstType ⟨b, rest⟩ (renLFSubst Nat.succ (idSubst ⟨b, rest⟩)) ty) := by
            rw [hEq]
            simpa [shiftLFType_eq, renLFType_erase] using
              lfUnif_initPsi hSig (LFCtx.lookup_cons_zero ⟨.proof, ty⟩ ⟨b, rest⟩) he'
          exact .sub_p hsub harg
        | param =>
          have harg : LFCheck sig Δ (LFCtx.cons ⟨.param, ty⟩ ⟨b,
            rest⟩) (etaExpand ty.erase (.var 0))
              (applySubstType ⟨b, rest⟩ (renLFSubst Nat.succ (idSubst ⟨b, rest⟩)) ty) := by
            rw [hEq]
            simpa [shiftLFType_eq, renLFType_erase] using
              LFCheck.of_etaExpand hSig he' (.var (LFCtx.lookup_cons_zero ⟨.param, ty⟩ ⟨b, rest⟩))
          exact .sub_u hsub harg

/-! ## Theorem 2(a–c): Completeness of Contextual LF Focusing -/

mutual
  /-- **Theorem 2(a)** (`main.tex:827`): Completeness of uniform LF proof search
  (`Δ; Ψ ⟹ M : A → Δ; Ψ ⟹ᵤ M : A`), preserving the exact canonical LF proof term `M`. -/
  theorem completeness_lf_unif {sig : Signature} {Δ : MetaCtx}
      (hSig : CanonSig sig) (hΔ : CanonMetaCtx sig Δ) :
      ∀ {Ψ : LFCtx} {M : Normal} {A : LFType},
        LFSeq sig Δ Ψ M A →
        CanonLFCtx sig Δ Ψ →
        CanonType sig Δ Ψ.base Ψ.skels A →
        LFUnif sig Δ Ψ M A
    | _, _, _, .initPsi hl, _, hA => lfUnif_initPsi hSig.toClosedSig hl hA
    | _, _, _, .initSig hc, _, _ => lfUnif_initSig hSig hc
    | _, _, _, .piR h, ⟨hb, hes⟩, hAB => by
        rcases hAB with ⟨hA, hB⟩
        exact .piR (completeness_lf_unif hSig hΔ h ⟨hb, ⟨hes, hA⟩⟩ hB)
    | Ψ, _, _, .impR (A := A) (B := B) h, ⟨hb, hes⟩, hAB => by
        rcases hAB with ⟨hA, hB⟩
        have hB' : CanonType sig Δ (Ψ.cons ⟨.proof, A⟩).base (Ψ.cons ⟨.proof, A⟩).skels
            (shiftLFType 1 B) :=
          hB.renLF (fun _ h ↦ h) (LFRen.weaken ⟨.proof, A⟩ Ψ).toSkelRen
        exact .impR (completeness_lf_unif hSig hΔ h ⟨hb, ⟨hes, hA⟩⟩ hB')
    | Ψ, _, A', .piL (A := A) (B := B) (M := M) hl hM hN, hΨ, hA' => by
        have ⟨_, hB⟩ := hΨ.lookup_canon hl
        have hsub : CanonType sig Δ Ψ.base Ψ.skels (hsubstType A.erase 0 M B) :=
          CanonType.hsubst (Nat.zero_le _) hM.canon hB
        have hA'' : CanonType sig Δ (Ψ.cons ⟨.proof, hsubstType A.erase 0 M B⟩).base
            (Ψ.cons ⟨.proof, hsubstType A.erase 0 M B⟩).skels (shiftLFType 1 A') :=
          hA'.renLF (fun _ h ↦ h) (LFRen.weaken _ Ψ).toSkelRen
        have hNu := completeness_lf_unif hSig hΔ hN ⟨hΨ.1, ⟨hΨ.2, hsub⟩⟩ hA''
        have hres := hNu.nsubst hSig.toClosedSig (LFFocNSubstRel.zero_piL hSig.toClosedSig hl hM)
        rwa [nsubstType_shift1] at hres
    | Ψ, _, A', .piLSig (A := A) (B := B) (M := M) hc hM hN, hΨ, hA' => by
        have ⟨_, hB⟩ := hSig.canonType hc Δ Ψ.base Ψ.skels
        have hsub : CanonType sig Δ Ψ.base Ψ.skels (hsubstType A.erase 0 M B) :=
          CanonType.hsubst (Nat.zero_le _) hM.canon hB
        have hA'' : CanonType sig Δ (Ψ.cons ⟨.proof, hsubstType A.erase 0 M B⟩).base
            (Ψ.cons ⟨.proof, hsubstType A.erase 0 M B⟩).skels (shiftLFType 1 A') :=
          hA'.renLF (fun _ h ↦ h) (LFRen.weaken _ Ψ).toSkelRen
        have hNu := completeness_lf_unif hSig hΔ hN ⟨hΨ.1, ⟨hΨ.2, hsub⟩⟩ hA''
        have hres := hNu.nsubst hSig.toClosedSig (LFFocNSubstRel.zero_piLSig hSig.toClosedSig hc hM)
        rwa [nsubstType_shift1] at hres
    | Ψ, _, A', .impL (A := A) (B := B) hl hM hN, hΨ, hA' => by
        have ⟨hA, hB⟩ := hΨ.lookup_canon hl
        have hMu := completeness_lf_unif hSig hΔ hM hΨ hA
        have hA'' : CanonType sig Δ (Ψ.cons ⟨.proof, B⟩).base (Ψ.cons ⟨.proof, B⟩).skels
            (shiftLFType 1 A') :=
          hA'.renLF (fun _ h ↦ h) (LFRen.weaken _ Ψ).toSkelRen
        have hNu := completeness_lf_unif hSig hΔ hN ⟨hΨ.1, ⟨hΨ.2, hB⟩⟩ hA''
        have hres := hNu.nsubst hSig.toClosedSig (LFFocNSubstRel.zero_impL hSig.toClosedSig hl hMu)
        rwa [nsubstType_shift1] at hres
    | Ψ, _, A', .impLSig (A := A) (B := B) hc hM hN, hΨ, hA' => by
        have ⟨hA, hB⟩ := hSig.canonType hc Δ Ψ.base Ψ.skels
        have hMu := completeness_lf_unif hSig hΔ hM hΨ hA
        have hA'' : CanonType sig Δ (Ψ.cons ⟨.proof, B⟩).base (Ψ.cons ⟨.proof, B⟩).skels
            (shiftLFType 1 A') :=
          hA'.renLF (fun _ h ↦ h) (LFRen.weaken _ Ψ).toSkelRen
        have hNu := completeness_lf_unif hSig hΔ hN ⟨hΨ.1, ⟨hΨ.2, hB⟩⟩ hA''
        have hres := hNu.nsubst hSig.toClosedSig
          (LFFocNSubstRel.zero_impLSig hSig.toClosedSig hc hMu)
        rwa [nsubstType_shift1] at hres
    | Ψ, _, A, .reflect (Φ := Φ) (σ := σ) (P := P) hu hσ hM, hΨ, hA => by
        have ⟨hΦ, hP⟩ := hΔ.lookup_canon hu
        have hσu := completeness_lf_sub hSig hΔ hσ hΨ hΦ
        have hPsub : CanonAtom sig Δ Ψ.base Ψ.skels (applySubstAtom Φ σ P) :=
          hP.applySubst hσu.toCheck.canon
        have hA' : CanonType sig Δ (Ψ.cons ⟨.proof, .atom (applySubstAtom Φ σ P)⟩).base
            (Ψ.cons ⟨.proof, .atom (applySubstAtom Φ σ P)⟩).skels (shiftLFType 1 A) :=
          hA.renLF (fun _ h ↦ h) (LFRen.weaken _ Ψ).toSkelRen
        have hMu := completeness_lf_unif hSig hΔ hM ⟨hΨ.1, ⟨hΨ.2, hPsub⟩⟩ hA'
        have hres := hMu.nsubst hSig.toClosedSig
          (LFFocNSubstRel.zero_reflect hSig.toClosedSig hu hσu)
        rwa [nsubstType_shift1] at hres

  /-- **Theorem 2(b)** (`main.tex:828`): Completeness of uniform LF substitution proof search
  (`Δ; Ψ ⟹ σ : Φ → Δ; Ψ ⟹ᵤ σ : Φ`), preserving the exact canonical substitution `σ`. -/
  theorem completeness_lf_sub {sig : Signature} {Δ : MetaCtx}
      (hSig : CanonSig sig) (hΔ : CanonMetaCtx sig Δ) :
      ∀ {Ψ Φ : LFCtx} {σ : LFSubst},
        LFSeqSub sig Δ Ψ σ Φ →
        CanonLFCtx sig Δ Ψ →
        CanonLFCtx sig Δ Φ →
        LFUnifSub sig Δ Ψ σ Φ
    | _, _, _, .empty, _, _ => .empty
    | _, _, _, .wk hb hG, _, _ => .wk hb hG
    | _, _, _, .sub_p hσ hN, hΨ, hΦ => by
        rcases hΦ with ⟨hb, hrest, hB⟩
        have hσu := completeness_lf_sub hSig hΔ hσ hΨ ⟨hb, hrest⟩
        have hBsub : CanonType sig Δ _ _ (applySubstType _ _ _) :=
          hB.applySubst hσu.toCheck.canon
        exact .sub_p hσu (completeness_lf_unif hSig hΔ hN hΨ hBsub)
    | _, _, _, .sub_u hσ hM, hΨ, hΦ => by
        rcases hΦ with ⟨hb, hrest, _⟩
        exact .sub_u (completeness_lf_sub hSig hΔ hσ hΨ ⟨hb, hrest⟩) hM
end

/-- **Theorem 2(c)** (`main.tex:829`): Completeness of focused LF proof search for atomic goals
`P` over an arbitrary canonical signature `Σ`. Every canonical proof `Δ; Ψ ⟹ M : P` arises by
focusing on an assumption in `Ψ`, a contextual assumption in `Δ`, or a global constant in `Σ`. -/
theorem completeness_lf_foc {sig : Signature} {Δ : MetaCtx} {Ψ : LFCtx}
    {M : Normal} {P : Atom}
    (hSig : CanonSig sig) (hΔ : CanonMetaCtx sig Δ) (hΨ : CanonLFCtx sig Δ Ψ)
    (hP : CanonAtom sig Δ Ψ.base Ψ.skels P)
    (h : LFSeq sig Δ Ψ M (.atom P)) :
    (∃ x A r_out, Ψ.lookup x = some ⟨.proof, A⟩ ∧ M = .neut r_out ∧
      LFFocPsi sig Δ Ψ x A r_out P) ∨
    (∃ u U σ, MetaCtx.lookup Δ u = some U ∧ M = .neut (.mvar u σ) ∧
      LFFocDelta sig Δ U Ψ σ P) ∨
    (∃ c A r_out, sig.constTy c = some A ∧ M = .neut r_out ∧
      LFFocSpine sig Δ Ψ (.const c) A r_out P) := by
  have hunif := completeness_lf_unif hSig hΔ h hΨ hP
  cases hunif with
  | transitionPsi hl hsp => exact Or.inl ⟨_, _, _, hl, rfl, hsp⟩
  | transitionDelta hu hd => exact Or.inr (Or.inl ⟨_, _, _, hu, rfl, hd⟩)
  | transitionSig hc hsp => exact Or.inr (Or.inr ⟨_, _, _, hc, rfl, hsp⟩)

/-- **Theorem 2(c) over empty global signature** (`main.tex:829`): recovers the literal two-disjunct
statement of the paper when `Σ = Signature.empty`. -/
theorem completeness_lf_foc_emptySig {Δ : MetaCtx} {Ψ : LFCtx} {M : Normal} {P : Atom}
    (hΔ : CanonMetaCtx Signature.empty Δ) (hΨ : CanonLFCtx Signature.empty Δ Ψ)
    (hP : CanonAtom Signature.empty Δ Ψ.base Ψ.skels P)
    (h : LFSeq Signature.empty Δ Ψ M (.atom P)) :
    (∃ x A r_out, Ψ.lookup x = some ⟨.proof, A⟩ ∧ M = .neut r_out ∧
      LFFocPsi Signature.empty Δ Ψ x A r_out P) ∨
    (∃ u U σ, MetaCtx.lookup Δ u = some U ∧ M = .neut (.mvar u σ) ∧
      LFFocDelta Signature.empty Δ U Ψ σ P) := by
  have hSig : CanonSig Signature.empty := fun _ _ hc ↦ nomatch hc
  rcases completeness_lf_foc hSig hΔ hΨ hP h with h1 | h2 | ⟨_, _, _, hc, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exact nomatch hc

/-! ## Public Counterexamples to Literal Figure 3 and Non-Canonical `LFSeqLit` -/

/-- Canonical signature declaring a single atomic global constant `c₀ : a₀`. -/
@[expose] def sigAtomConst : Signature where
  atomArity := fun _ ↦ []
  constTy := fun
    | 0 => some (.atom ⟨0, []⟩)
    | _ => none

/-- `sigAtomConst` is canonical (hence closed). -/
theorem canonSig_sigAtomConst : CanonSig sigAtomConst := by
  intro c A hc
  cases c with
  | zero =>
    injection hc with hc; subst hc
    trivial
  | succ _ => exact nomatch hc

/-- **Public counterexample to literal Figure 3 Theorem 2(a),(c)** (`main.tex:625, 738-745`):
under the canonical signature `sigAtomConst` with `c₀ : a₀ ∈ Σ`, `LFSeqLit` (and `LFSeq`) proves
`·; · ⟹ c₀ : a₀`, yet literal Figure 3 (`LFUnifLit`, which omits `transitionSig`) has no proof
of `·; · ⟹ᵤ M : a₀` for any `M` (`main.tex:827-829`). -/
theorem counterexample_literal_completeness_lf :
    CanonSig sigAtomConst ∧
    LFSeqLit sigAtomConst [] LFCtx.empty (.neut (.const 0)) (.atom ⟨0, []⟩) ∧
    LFSeq sigAtomConst [] LFCtx.empty (.neut (.const 0)) (.atom ⟨0, []⟩) ∧
    ¬ ∃ M, LFUnifLit sigAtomConst [] LFCtx.empty M (.atom ⟨0, []⟩) := by
  refine ⟨canonSig_sigAtomConst, .initSig rfl, LFSeq.initSig (c := 0) (A := .atom ⟨0, []⟩) rfl, ?_⟩
  rintro ⟨M, h⟩
  cases h with
  | transitionDelta hu => simp at hu
  | transitionPsi hl =>
    rename_i x _ _
    cases x <;> simp at hl

/-- Canonical signature with a type family `a₀` indexed by a function of skeleton `base → base`
(so canonical terms of type `a₀ M` must have `M` η-long of form `λ z. R`). -/
@[expose] def sigHigherOrderAtom : Signature where
  atomArity := fun
    | 0 => [.arr .base .base]
    | _ => []
  constTy := fun _ ↦ none

/-- **Public counterexample to completeness without canonical η-longness**
(`main.tex:442-444, 627, 754`): in `LFSeqLit` (non-η-expanded `init^Ψ`), `x : a₁ → a₂` produces
the non-η-long term `.neut (.var 0)` of type `a₁ → a₂`, whereas `LFUnif` only produces the
η-long term `.lam (.neut (.app (.var 1) (.neut (.var 0))))`. -/
theorem counterexample_non_canonical_completeness :
    let Ψ := LFCtx.empty.cons ⟨.proof, .imp (.atom ⟨1, []⟩) (.atom ⟨2, []⟩)⟩
    let A := LFType.imp (.atom ⟨1, []⟩) (.atom ⟨2, []⟩)
    LFSeqLit sigHigherOrderAtom [] Ψ (.neut (.var 0)) A ∧
    ¬ LFUnif sigHigherOrderAtom [] Ψ (.neut (.var 0)) A := by
  refine ⟨.initPsi rfl, ?_⟩
  intro h
  cases h

end Papers.arxiv_2311_10439
