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

public import Papers.arxiv_2311_10439.Invertibility

/-!
# Theorem 1: Soundness of the Focusing Calculi

This module proves all seven parts of Theorem 1 (`main.tex:816-824`), showing that the contextual
LF focusing calculus (Figure 3) and the Beluga computation-level focusing calculus (Figure 4) are
sound with respect to the sequent calculi (Figures 1–2):
* (a) `soundness_lf_unif`: `Δ; Ψ ⟹ᵤ M : A → Δ; Ψ ⟹ M : A` (preserving the exact LF proof term `M`).
* (b) `soundness_lf_sub`: `Δ; Ψ ⟹ᵤ σ : Φ → Δ; Ψ ⟹ σ : Φ` (preserving the exact substitution `σ`).
* (c) `soundness_lf_focPsi`: `Δ; Ψ > x:A ⇉ P → ∃ M, Δ; Ψ, x:A ⟹ M : P`.
* (d) `soundness_lf_focDelta`: `Δ > X:U ; Ψ ⇉ σ : P → Δ, X:U; ↑Ψ ⟹ 0[↑σ] : ↑P`.
* (e) `soundness_comp_unifR`: `Δ; Γ ⟹_R τ → Δ; Γ ⟹ τ` (plus `CompSeqTerm` proof-term extraction).
* (f) `soundness_comp_unifL`: `Δ; Γ ≫ Γ' ⟹_L ⌈Ψ ⊢ P⌉ → Δ; Γ, Γ' ⟹ ⌈Ψ ⊢ P⌉`.
* (g) `soundness_comp_focus`: `Δ; Γ > y:τ ⇒ ⌈Ψ ⊢ P⌉ → Δ; Γ, y:τ ⟹ ⌈Ψ ⊢ P⌉`.

All seven parts require only signature closedness (`ClosedSig sig`), with zero canonicality
assumptions.
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Neutral-Substitution Composition Helpers for LF Soundness -/

mutual
  private theorem nsubstNeut_nsubstNeut_liftSucc :
      ∀ (d : Nat) (r₁ r₂ s : Neutral),
        nsubstNeut d r₁ (nsubstNeut d r₂ (renLFNeut (liftRenN d (liftRen Nat.succ)) s)) =
          nsubstNeut d (nsubstNeut d r₁ r₂) s
    | d, r₁, r₂, .var i => by
        by_cases hlt : i < d
        · rw [renLFNeut, liftRenN_lt _ hlt]
          have h1 : ¬ (i = d) := by omega
          have h2 : ¬ (i > d) := by omega
          simp [nsubstNeut, h1, h2]
        · have hge : d ≤ i := by omega
          rw [renLFNeut, liftRenN_ge _ hge]
          by_cases heq : i = d
          · subst heq
            rw [Nat.sub_self]
            simp [liftRen, nsubstNeut]
          · obtain ⟨k, hk⟩ : ∃ k, i - d = k + 1 := ⟨i - d - 1, by omega⟩
            rw [hk]
            have ha : ¬ (k + 2 + d = d) := by omega
            have hb : k + 2 + d > d := by omega
            have hc : ¬ (k + 2 + d - 1 = d) := by omega
            have hd : k + 2 + d - 1 > d := by omega
            have he : i > d := by omega
            simp only [liftRen, nsubstNeut, ha, hb, hc, hd, heq, he, ite_false, ite_true]
            congr 1; omega
    | _, _, _, .const _ => rfl
    | d, r₁, r₂, .app s n => by
        simp [renLFNeut, nsubstNeut, nsubstNeut_nsubstNeut_liftSucc d r₁ r₂ s,
          nsubstNorm_nsubstNorm_liftSucc d r₁ r₂ n]
    | d, r₁, r₂, .mvar _ σ => by
        simp [renLFNeut, nsubstNeut, nsubstSubst_nsubstSubst_liftSucc d r₁ r₂ σ]

  private theorem nsubstNorm_nsubstNorm_liftSucc :
      ∀ (d : Nat) (r₁ r₂ : Neutral) (m : Normal),
        nsubstNorm d r₁ (nsubstNorm d r₂ (renLFNorm (liftRenN d (liftRen Nat.succ)) m)) =
          nsubstNorm d (nsubstNeut d r₁ r₂) m
    | d, r₁, r₂, .neut s => by
        simp [renLFNorm, nsubstNorm, nsubstNeut_nsubstNeut_liftSucc d r₁ r₂ s]
    | d, r₁, r₂, .lam body => by
        simp only [renLFNorm, nsubstNorm]
        have hr : nsubstNeut (d + 1) (renLFNeut Nat.succ r₁) (renLFNeut Nat.succ r₂) =
            renLFNeut Nat.succ (nsubstNeut d r₁ r₂) :=
          (renLFNeut_nsubstNeut_compat (RenCompat.succ d) r₁ r₂).symm
        rw [← hr]
        exact congrArg Normal.lam
          (nsubstNorm_nsubstNorm_liftSucc (d + 1) (renLFNeut Nat.succ r₁)
            (renLFNeut Nat.succ r₂) body)

  private theorem nsubstSubst_nsubstSubst_liftSucc :
      ∀ (d : Nat) (r₁ r₂ : Neutral) (σ : LFSubst),
        nsubstSubst d r₁ (nsubstSubst d r₂ (renLFSubst (liftRenN d (liftRen Nat.succ)) σ)) =
          nsubstSubst d (nsubstNeut d r₁ r₂) σ
    | _, _, _, .empty => rfl
    | _, _, _, .wk _ => rfl
    | d, r₁, r₂, .snoc σ m => by
        simp [renLFSubst, nsubstSubst, nsubstSubst_nsubstSubst_liftSucc d r₁ r₂ σ,
          nsubstNorm_nsubstNorm_liftSucc d r₁ r₂ m]
end

private theorem nsubstNorm_zero_nsubstNorm_liftSucc (r₁ r₂ : Neutral) (N : Normal) :
    nsubstNorm 0 r₁ (nsubstNorm 0 r₂ (renLFNorm (liftRen Nat.succ) N)) =
      nsubstNorm 0 (nsubstNeut 0 r₁ r₂) N :=
  nsubstNorm_nsubstNorm_liftSucc 0 r₁ r₂ N

private abbrev contractFn (x : Nat) : Nat → Nat
  | 0 => x
  | i + 1 => i

mutual
  private theorem renLFNeut_contract_eq_nsubst (x : Nat) :
      ∀ (d : Nat) (s : Neutral),
        renLFNeut (liftRenN d (contractFn x)) s = nsubstNeut d (.var (x + d)) s
    | d, .var i => by
        by_cases hlt : i < d
        · rw [renLFNeut, liftRenN_lt _ hlt]
          have h1 : ¬ (i = d) := by omega
          have h2 : ¬ (i > d) := by omega
          simp [nsubstNeut, h1, h2]
        · have hge : d ≤ i := by omega
          rw [renLFNeut, liftRenN_ge _ hge]
          by_cases heq : i = d
          · subst heq
            rw [Nat.sub_self]
            simp [contractFn, nsubstNeut]
          · obtain ⟨k, hk⟩ : ∃ k, i - d = k + 1 := ⟨i - d - 1, by omega⟩
            rw [hk]
            have hgt : i > d := by omega
            simp only [contractFn, nsubstNeut, heq, hgt, ite_false, ite_true]
            congr 1; omega
    | _, .const _ => rfl
    | d, .app s n => by
        simp [renLFNeut, nsubstNeut, renLFNeut_contract_eq_nsubst x d s,
          renLFNorm_contract_eq_nsubst x d n]
    | d, .mvar _ σ => by
        simp [renLFNeut, nsubstNeut, renLFSubst_contract_eq_nsubst x d σ]

  private theorem renLFNorm_contract_eq_nsubst (x : Nat) :
      ∀ (d : Nat) (m : Normal),
        renLFNorm (liftRenN d (contractFn x)) m = nsubstNorm d (.var (x + d)) m
    | d, .neut s => by simp [renLFNorm, nsubstNorm, renLFNeut_contract_eq_nsubst x d s]
    | d, .lam body => by
        simp only [renLFNorm, nsubstNorm, renLFNeut]
        exact congrArg Normal.lam (renLFNorm_contract_eq_nsubst x (d + 1) body)

  private theorem renLFSubst_contract_eq_nsubst (x : Nat) :
      ∀ (d : Nat) (σ : LFSubst),
        renLFSubst (liftRenN d (contractFn x)) σ = nsubstSubst d (.var (x + d)) σ
    | _, .empty => rfl
    | _, .wk _ => rfl
    | d, .snoc σ m => by
        simp [renLFSubst, nsubstSubst, renLFSubst_contract_eq_nsubst x d σ,
          renLFNorm_contract_eq_nsubst x d m]
end

/-! ## Theorem 1(a–d): Soundness of Contextual LF Focusing -/

mutual
  /-- **Theorem 1(a)** (`main.tex:817`): Soundness of uniform LF proof search (`Δ; Ψ ⟹ᵤ M : A →
  Δ; Ψ ⟹ M : A`), preserving the exact LF normal proof term `M`. -/
  theorem soundness_lf_unif {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ : LFCtx} {M : Normal} {A : LFType},
        LFUnif sig Δ Ψ M A → LFSeq sig Δ Ψ M A
    | _, _, _, .piR h => .piR (soundness_lf_unif hSig h)
    | _, _, _, .impR h => .impR (soundness_lf_unif hSig h)
    | _, _, _, .transitionDelta hu hd => soundness_lf_focDelta_lookup hSig hd hu
    | Ψ, _, _, .transitionPsi (x := x) (A := A) (r_out := r_out) (P := P) hl hsp => by
        rcases (soundness_lf_focSpine_aux hSig hsp).1 with ⟨N, hEq, hN⟩
        have hcon : LFRen (contractFn x) (Ψ.cons ⟨.proof, A⟩) Ψ := LFRen.contract hl
        have hres := hN.renLF hSig hcon
        have hterm : renLFNorm (contractFn x) N = .neut r_out := by
          have := renLFNorm_contract_eq_nsubst x 0 N
          simpa [liftRenN] using this.trans hEq
        have hty : renLFType (contractFn x) (shiftLFType 1 (.atom P)) = .atom P := by
          simp only [shiftLFType, renLFType_comp]
          have hid : contractFn x ∘ (· + 1) = _root_.id := funext fun _ ↦ rfl
          rw [hid, renLFType_id]
        rwa [hterm, hty] at hres
    | _, _, _, .transitionSig (c := c) hc hsp =>
        (soundness_lf_focSpine_aux hSig hsp).2 c rfl hc

  /-- **Theorem 1(b)** (`main.tex:818`): Soundness of uniform LF substitution proof search
  (`Δ; Ψ ⟹ᵤ σ : Φ → Δ; Ψ ⟹ σ : Φ`), preserving the exact substitution `σ`. -/
  theorem soundness_lf_sub {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ Φ : LFCtx} {σ : LFSubst},
        LFUnifSub sig Δ Ψ σ Φ → LFSeqSub sig Δ Ψ σ Φ
    | _, _, _, .empty => .empty
    | _, _, _, .wk hb hG => .wk hb hG
    | _, _, _, .sub_p hσ hN => .sub_p (soundness_lf_sub hSig hσ) (soundness_lf_unif hSig hN)
    | _, _, _, .sub_u hσ hM => .sub_u (soundness_lf_sub hSig hσ) hM

  /-- Combined soundness for `LFFocSpine`: (1) extended-context soundness (`Ψ, x:A ⟹ N : ↑P` with
  `[r / 0]N = r_out`), and (2) global-constant soundness when `r = .const c`. -/
  private theorem soundness_lf_focSpine_aux {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {Ψ : LFCtx} {r : Neutral} {A : LFType} {r_out : Neutral} {P : Atom},
        LFFocSpine sig Δ Ψ r A r_out P →
        (∃ N, nsubstNorm 0 r N = .neut r_out ∧
          LFSeq sig Δ (Ψ.cons ⟨.proof, A⟩) N (shiftLFType 1 (.atom P))) ∧
        (∀ c, r = .const c → sig.constTy c = some A → LFSeq sig Δ Ψ (.neut r_out) (.atom P))
    | Ψ, r, _, _, P, .init =>
        ⟨⟨.neut (.var 0), rfl, LFSeq.initPsi (LFCtx.lookup_cons_zero ⟨.proof, .atom P⟩ Ψ)⟩,
          fun c hr hc ↦ by subst hr; exact LFSeq.initSig hc⟩
    | Ψ, r, _, r_out, P, .impL (M := M) (A := A₁) (B := B) hM hB => by
        rcases (soundness_lf_focSpine_aux hSig hB).1 with ⟨N_B, hEqB, hNB⟩
        have hMs := soundness_lf_unif hSig hM
        constructor
        · let Ψ₁ := Ψ.cons ⟨.proof, .imp A₁ B⟩
          have hwk := LFRen.weaken ⟨.proof, .imp A₁ B⟩ Ψ
          have hM' : LFSeq sig Δ Ψ₁ (renLFNorm Nat.succ M) (shiftLFType 1 A₁) :=
            hMs.renLF hSig hwk
          have hNB' := hNB.renLF hSig (hwk.lift ⟨.proof, B⟩)
          have hsh : renLFType (liftRen Nat.succ) (shiftLFType 1 (.atom P)) =
              shiftLFType 1 (shiftLFType 1 (.atom P)) := by
            simp only [shiftLFType, renLFType_comp]; congr 1
          rw [hsh] at hNB'
          have hl0 : Ψ₁.lookup 0 = some ⟨.proof, .imp (shiftLFType 1 A₁) (shiftLFType 1 B)⟩ :=
            LFCtx.lookup_cons_zero ⟨.proof, .imp A₁ B⟩ Ψ
          have hseq := LFSeq.impL hl0 hM' hNB'
          refine ⟨_, ?_, hseq⟩
          rw [nsubstNorm_zero_nsubstNorm_liftSucc]
          have harg : nsubstNeut 0 r (.app (.var 0) (renLFNorm Nat.succ M)) = .app r M := by
            simp only [nsubstNeut, ite_true]
            congr 1
            simpa [shiftAt_zero] using nsubstNorm_shiftAt 0 r M
          rw [harg]
          exact hEqB
        · intro c hr hc
          subst hr
          have hseq := LFSeq.impLSig hc hMs hNB
          rwa [hEqB] at hseq
    | Ψ, r, _, r_out, P, .piL (M := M) (A := A₁) (B := B) hM hB => by
        rcases (soundness_lf_focSpine_aux hSig hB).1 with ⟨N_B, hEqB, hNB⟩
        constructor
        · let Ψ₁ := Ψ.cons ⟨.proof, .pi A₁ B⟩
          have hwk := LFRen.weaken ⟨.proof, .pi A₁ B⟩ Ψ
          have hM' : LFCheck sig Δ Ψ₁ (renLFNorm Nat.succ M) (shiftLFType 1 A₁) :=
            hM.renLF hSig hwk
          have hNB' := hNB.renLF hSig (hwk.lift ⟨.proof, hsubstType A₁.erase 0 M B⟩)
          have hsh : renLFType (liftRen Nat.succ) (shiftLFType 1 (.atom P)) =
              shiftLFType 1 (shiftLFType 1 (.atom P)) := by
            simp only [shiftLFType, renLFType_comp]; congr 1
          have hc0 : RenCompat Nat.succ (liftRen Nat.succ) 0 0 :=
            ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
              fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
          have hsub : renLFType Nat.succ (hsubstType A₁.erase 0 M B) =
              hsubstType (shiftLFType 1 A₁).erase 0 (renLFNorm Nat.succ M)
                (renLFType (liftRen Nat.succ) B) := by
            rw [shiftLFType, renLFType_erase]
            exact renLFType_hsubstType_compat hc0 A₁.erase M B
          rw [hsh] at hNB'
          have hl0 : Ψ₁.lookup 0 =
              some ⟨.proof, .pi (shiftLFType 1 A₁) (renLFType (liftRen Nat.succ) B)⟩ :=
            LFCtx.lookup_cons_zero ⟨.proof, .pi A₁ B⟩ Ψ
          have hNB'' : LFSeq sig Δ (Ψ₁.cons ⟨.proof,
              hsubstType (shiftLFType 1 A₁).erase 0 (renLFNorm Nat.succ M)
                (renLFType (liftRen Nat.succ) B)⟩)
              (renLFNorm (liftRen Nat.succ) N_B) (shiftLFType 1 (shiftLFType 1 (.atom P))) := by
            rw [← hsub]
            exact hNB'
          have hseq := LFSeq.piL hl0 hM' hNB''
          refine ⟨_, ?_, hseq⟩
          rw [nsubstNorm_zero_nsubstNorm_liftSucc]
          have harg : nsubstNeut 0 r (.app (.var 0) (renLFNorm Nat.succ M)) = .app r M := by
            simp only [nsubstNeut, ite_true]
            congr 1
            simpa [shiftAt_zero] using nsubstNorm_shiftAt 0 r M
          rw [harg]
          exact hEqB
        · intro c hr hc
          subst hr
          have hseq := LFSeq.piLSig hc hM hNB
          rwa [hEqB] at hseq

  /-- Exact-term soundness of focusing on a declared meta-assumption `u : U ∈ Δ`. -/
  theorem soundness_lf_focDelta_lookup {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
      ∀ {U : MetaType} {Ψ : LFCtx} {σ : LFSubst} {P : Atom} {u : Nat},
        LFFocDelta sig Δ U Ψ σ P →
        MetaCtx.lookup Δ u = some U →
        LFSeq sig Δ Ψ (.neut (.mvar u σ)) (.atom P)
    | _, Ψ, σ, P, _, .ctxObj (Φ := Φ) (Q := Q) hσ hEq, hu => by
        subst hEq
        have h0 : LFSeq sig Δ (Ψ.cons ⟨.proof, .atom (applySubstAtom Φ σ Q)⟩)
            (.neut (.var 0)) (shiftLFType 1 (.atom (applySubstAtom Φ σ Q))) :=
          LFSeq.initPsi (LFCtx.lookup_cons_zero ⟨.proof, .atom (applySubstAtom Φ σ Q)⟩ Ψ)
        exact LFSeq.reflect hu (soundness_lf_sub hSig hσ) h0
end

/-- **Theorem 1(c)** (`main.tex:819`): Soundness of LF local-variable focusing
(`Δ; Ψ > x:A ⇉ P → Δ; Ψ, x:A ⟹ P`). -/
theorem soundness_lf_focPsi {sig : Signature} {Δ : MetaCtx} {Ψ : LFCtx}
    {x : Nat} {A : LFType} {r_out : Neutral} {P : Atom} (hSig : ClosedSig sig)
    (h : LFFocPsi sig Δ Ψ x A r_out P) :
    ∃ M, LFSeq sig Δ (Ψ.cons ⟨.proof, A⟩) M (shiftLFType 1 (.atom P)) := by
  rcases (soundness_lf_focSpine_aux hSig h).1 with ⟨N, _, hN⟩
  exact ⟨N, hN⟩

/-- **Theorem 1(d)** (`main.tex:820`): Soundness of LF meta-assumption focusing
(`Δ > X:U ; Ψ ⇉ σ : P → Δ, X:U; ↑Ψ ⟹ 0[↑σ] : ↑P`). -/
theorem soundness_lf_focDelta {sig : Signature} {Δ : MetaCtx} {U : MetaType}
    {Ψ : LFCtx} {σ : LFSubst} {P : Atom} (hSig : ClosedSig sig)
    (h : LFFocDelta sig Δ U Ψ σ P) :
    LFSeq sig (U :: Δ) (shiftMetaLFCtx 1 Ψ)
      (.neut (.mvar 0 (shiftMetaSubst 1 σ))) (.atom (shiftMetaAtom 1 P)) := by
  have h' := h.renMeta hSig (MetaRen.weaken U Δ)
  have h0 : MetaCtx.lookup (U :: Δ) 0 = some (renMetaType Nat.succ U) := rfl
  exact soundness_lf_focDelta_lookup hSig h' h0

/-! ## Theorem 1(e–g): Soundness of Computation-Level Focusing -/

mutual
  /-- **Theorem 1(e)** (`main.tex:821`): Soundness of uniform right proofs
  (`Δ; Γ ⟹_R τ → Δ; Γ ⟹ τ`). -/
  theorem soundness_comp_unifR {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType},
        CompUnifR sig Δ Γ τ → CompSeq sig Δ Γ τ
    | _, _, _, .impR h => .impR (soundness_comp_unifR hSig h)
    | _, _, _, .piBoxR h => .piBoxR (soundness_comp_unifR hSig h)
    | _, _, _, .leftToRight h => soundness_comp_unifL hSig h

  /-- **Theorem 1(f)** (`main.tex:822`): Soundness of uniform left proofs
  (`Δ; Γ ≫ Γ' ⟹_L ⌈Ψ ⊢ P⌉ → Δ; Γ, Γ' ⟹ ⌈Ψ ⊢ P⌉`). -/
  theorem soundness_comp_unifL {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ : MetaCtx} {Γ Γ' : CompCtx} {Ψ : LFCtx} {P : Atom},
        CompUnifL sig Δ Γ Γ' Ψ P → CompSeq sig Δ (Γ ++ Γ') (.box Ψ P)
    | _, Γ, _, _, _, .boxL (Φ := Φ) (Q := Q) h => by
        refine .boxL (List.mem_append_right Γ (List.mem_cons_self)) ?_
        have ih := soundness_comp_unifL hSig h
        refine ih.mono hSig ?_
        intro σ hσ
        simp only [List.mem_append, renMetaCompCtx, List.mem_map] at hσ ⊢
        rcases hσ with ⟨σ₀, hmem, rfl⟩ | ⟨σ₀, hmem, rfl⟩
        · exact ⟨σ₀, by simp [hmem], rfl⟩
        · exact ⟨σ₀, by simp [hmem], rfl⟩
    | _, _, _, _, _, .shift _ h => by
        refine (soundness_comp_unifL hSig h).mono hSig ?_
        intro σ hσ
        simp only [List.mem_append, List.mem_cons] at hσ ⊢
        rcases hσ with (rfl | h1) | h2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
    | _, _, _, _, _, .level hlf => by
        have hseq := soundness_lf_unif hSig hlf
        rcases hseq.atom_is_neut with ⟨r, rfl⟩
        exact .boxR hseq
    | _, Γ, _, _, _, .focusToUniform hmem hf => by
        simp only [List.append_nil]
        refine (soundness_comp_focus hSig hf).mono hSig ?_
        intro σ hσ
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · exact hmem
        · exact hσ'

  /-- **Theorem 1(g)** (`main.tex:823`): Soundness of left-focused computation proofs
  (`Δ; Γ > y:τ ⇒ ⌈Ψ ⊢ P⌉ → Δ; Γ, y:τ ⟹ ⌈Ψ ⊢ P⌉`). -/
  theorem soundness_comp_focus {sig : Signature} (hSig : ClosedSig sig) :
      ∀ {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType} {Ψ : LFCtx} {P : Atom},
        CompFocus sig Δ Γ τ Ψ P → CompSeq sig Δ (τ :: Γ) (.box Ψ P)
    | _, _, _, _, _, .piBoxL hC hf => by
        refine .piBoxL List.mem_cons_self hC ?_
        refine (soundness_comp_focus hSig hf).mono hSig ?_
        intro σ hσ
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hσ')
    | _, _, _, _, _, .impL hR hf => by
        refine .impL List.mem_cons_self
          ((soundness_comp_unifR hSig hR).mono hSig (fun _ h ↦ List.mem_cons_of_mem _ h)) ?_
        refine (soundness_comp_focus hSig hf).mono hSig ?_
        intro σ hσ
        rcases List.mem_cons.mp hσ with rfl | hσ'
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hσ')
    | _, _, _, _, _, .blur h => soundness_comp_unifL hSig h
end

/-- Proof-term extraction corollary of Theorem 1(e): every uniform right proof `Δ; Γ ⟹_R τ`
yields an explicit Figure 2 computation proof term `E` with `Δ; Γ ⟹ E : τ`. -/
theorem soundness_comp_unifR_term {sig : Signature} (hSig : ClosedSig sig)
    {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType} (h : CompUnifR sig Δ Γ τ) :
    ∃ E, CompSeqTerm sig Δ Γ E τ :=
  compSeq_iff_exists_term.mp (soundness_comp_unifR hSig h)

/-- **Theorem 1 (Soundness)** (`main.tex:816-824`), bundling all seven parts (a)–(g). -/
theorem theorem_soundness {sig : Signature} (hSig : ClosedSig sig) :
    (∀ {Δ Ψ M A}, LFUnif sig Δ Ψ M A → LFSeq sig Δ Ψ M A) ∧
    (∀ {Δ Ψ σ Φ}, LFUnifSub sig Δ Ψ σ Φ → LFSeqSub sig Δ Ψ σ Φ) ∧
    (∀ {Δ Ψ x A r_out P}, LFFocPsi sig Δ Ψ x A r_out P →
      ∃ M, LFSeq sig Δ (Ψ.cons ⟨.proof, A⟩) M (shiftLFType 1 (.atom P))) ∧
    (∀ {Δ U Ψ σ P}, LFFocDelta sig Δ U Ψ σ P →
      LFSeq sig (U :: Δ) (shiftMetaLFCtx 1 Ψ)
        (.neut (.mvar 0 (shiftMetaSubst 1 σ))) (.atom (shiftMetaAtom 1 P))) ∧
    (∀ {Δ Γ τ}, CompUnifR sig Δ Γ τ → CompSeq sig Δ Γ τ) ∧
    (∀ {Δ Γ Γ' Ψ P}, CompUnifL sig Δ Γ Γ' Ψ P → CompSeq sig Δ (Γ ++ Γ') (.box Ψ P)) ∧
    (∀ {Δ Γ τ Ψ P}, CompFocus sig Δ Γ τ Ψ P → CompSeq sig Δ (τ :: Γ) (.box Ψ P)) :=
  ⟨soundness_lf_unif hSig, soundness_lf_sub hSig, soundness_lf_focPsi hSig,
    soundness_lf_focDelta hSig, soundness_comp_unifR hSig, soundness_comp_unifL hSig,
    soundness_comp_focus hSig⟩

end Papers.arxiv_2311_10439
