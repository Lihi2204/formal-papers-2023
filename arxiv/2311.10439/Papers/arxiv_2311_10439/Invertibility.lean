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

public import Papers.arxiv_2311_10439.Structural

/-!
# Lemma 1: Invertibility in the Sequent Calculi and Counterexamples to Literal Figure 1

This module proves all five parts of Lemma 1 (`main.tex:712-722`):
* `lemma1_lf_piR` — invertibility of `Π R` in contextual LF (`LFSeq`), preserving the body `M'`.
* `lemma1_lf_impR` — invertibility of `→ R` in contextual LF (`LFSeq`), preserving the body `M'`.
* `lemma1_comp_piBoxR` — invertibility of `Π^□ R` in the computation sequent calculus (`CompSeq`).
* `lemma1_comp_impR` — invertibility of `→ R` in the computation sequent calculus (`CompSeq`).
* `lemma1_comp_boxL` — invertibility of `□ L` in the computation sequent calculus (`CompSeq`),
  together with the strong unbox-elimination lemma `compSeq_unbox_elim` (`main.tex:814`).

It also proves `lfSeqSub_of_idSubst` (identity substitution derivability in `LFSeqSub`) and
two public counterexamples (`counterexample_literal_lemma1_piR`,
`counterexample_literal_lemma1_impR`) showing why literal Figure 1 without signature left rules
`ΠL^Σ`/`→L^Σ` violates Lemma 1(a) and 1(b) on non-empty canonical global signatures.
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Helper: Commutation of `swap01` with Neutral Substitution and `liftRen Nat.succ` -/

private abbrev swap01Fn : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i + 2 => i + 2

private theorem swap01_comp_liftSucc : swap01Fn ∘ liftRen Nat.succ = Nat.succ := by
  funext i
  cases i with
  | zero => rfl
  | succ i => rfl

private theorem renLFType_swap01_liftSucc (B : LFType) :
    renLFType swap01Fn (renLFType (liftRen Nat.succ) B) = shiftLFType 1 B := by
  rw [renLFType_comp, swap01_comp_liftSucc]
  rfl

private theorem renLFType_swap01_shift1_shift1 (B : LFType) :
    renLFType swap01Fn (shiftLFType 1 (renLFType (fun x ↦ x + 1) B)) =
      shiftLFType 1 (shiftLFType 1 B) := by
  simp only [shiftLFType_eq, renLFType_comp]
  congr 1

mutual
  private theorem nsubstNeut_zero_swap01 :
      ∀ (d : Nat) (r' s : Neutral),
        nsubstNeut d r' (renLFNeut (liftRenN d swap01Fn) s) = nsubstNeut (d + 1) r' s
    | d, _, .var i => by
        by_cases hlt : i < d
        · rw [renLFNeut, liftRenN_lt _ hlt]
          have h1 : ¬ (i = d) := by omega
          have h2 : ¬ (i > d) := by omega
          have h3 : ¬ (i = d + 1) := by omega
          have h4 : ¬ (i > d + 1) := by omega
          simp [nsubstNeut, h1, h2, h3, h4]
        · have hge : d ≤ i := by omega
          rw [renLFNeut, liftRenN_ge _ hge]
          by_cases h0 : i = d
          · subst h0
            rw [Nat.sub_self]
            have h2 : 1 + i > i := by omega
            have h4 : ¬ (i > i + 1) := by omega
            simp [swap01Fn, nsubstNeut, h2, h4]
          · by_cases h1 : i = d + 1
            · subst h1
              rw [Nat.add_sub_cancel_left]
              simp [swap01Fn, nsubstNeut]
            · obtain ⟨m, hm⟩ : ∃ m, i - d = m + 2 := ⟨i - d - 2, by omega⟩
              rw [hm]
              have ha : ¬ (m + 2 + d = d) := by omega
              have hb : m + 2 + d > d := by omega
              have hc : ¬ (i = d + 1) := by omega
              have hd : i > d + 1 := by omega
              simp only [swap01Fn, nsubstNeut, ha, hb, hc, hd, ite_false, ite_true]
              congr 1; omega
    | _, _, .const _ => rfl
    | d, r', .app s n => by
        simp [renLFNeut, nsubstNeut, nsubstNeut_zero_swap01 d r' s,
          nsubstNorm_zero_swap01_gen d r' n]
    | d, r', .mvar _ σ => by
        simp [renLFNeut, nsubstNeut, nsubstSubst_zero_swap01 d r' σ]

  private theorem nsubstNorm_zero_swap01_gen :
      ∀ (d : Nat) (r' : Neutral) (m : Normal),
        nsubstNorm d r' (renLFNorm (liftRenN d swap01Fn) m) = nsubstNorm (d + 1) r' m
    | d, r', .neut s => by simp [renLFNorm, nsubstNorm, nsubstNeut_zero_swap01 d r' s]
    | d, r', .lam body => by
        simp only [renLFNorm, nsubstNorm]
        exact congrArg Normal.lam (nsubstNorm_zero_swap01_gen (d + 1) (renLFNeut Nat.succ r') body)

  private theorem nsubstSubst_zero_swap01 :
      ∀ (d : Nat) (r' : Neutral) (σ : LFSubst),
        nsubstSubst d r' (renLFSubst (liftRenN d swap01Fn) σ) = nsubstSubst (d + 1) r' σ
    | _, _, .empty => rfl
    | _, _, .wk _ => rfl
    | d, r', .snoc σ m => by
        simp [renLFSubst, nsubstSubst, nsubstSubst_zero_swap01 d r' σ,
          nsubstNorm_zero_swap01_gen d r' m]
end

private theorem nsubstNorm_zero_swap01 (r' : Neutral) (N' : Normal) :
    nsubstNorm 0 r' (renLFNorm swap01Fn N') = nsubstNorm 1 r' N' :=
  nsubstNorm_zero_swap01_gen 0 r' N'

/-! ## Lemma 1(a): Invertibility of `Π R` in Contextual LF -/

private theorem lemma1_lf_piR_aux {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
    ∀ {Ψ : LFCtx} {M : Normal} {T : LFType},
      LFSeq sig Δ Ψ M T →
      ∀ {A B : LFType}, T = .pi A B →
        CanonType sig Δ Ψ.base Ψ.skels (.pi A B) →
        ∃ M', M = .lam M' ∧ LFSeq sig Δ (Ψ.cons ⟨.param, A⟩) M' B
  | Ψ, _, _, .initPsi (x := x) hl, A, B, hEq, hC => by
      subst hEq
      rcases hC with ⟨hA, hB⟩
      let Ψ' := Ψ.cons ⟨.param, A⟩
      have hwk := LFRen.weaken ⟨.param, A⟩ Ψ
      have hl' : Ψ'.lookup (x + 1) =
          some ⟨.proof, .pi (shiftLFType 1 A) (renLFType (liftRen Nat.succ) B)⟩ := by
        rw [LFCtx.lookup_cons_succ, hl]; rfl
      have hA' : CanonType sig Δ Ψ'.base Ψ'.skels (shiftLFType 1 A) :=
        hA.renLF (fun _ h ↦ h) hwk.toSkelRen
      have harg : LFCheck sig Δ Ψ' (etaExpand A.erase (.var 0)) (shiftLFType 1 A) := by
        simpa [shiftLFType_eq, renLFType_erase] using
          LFCheck.of_etaExpand hSig hA' (.var (LFCtx.lookup_cons_zero ⟨.param, A⟩ Ψ))
      have hsub : hsubstType (shiftLFType 1 A).erase 0 (etaExpand A.erase (.var 0))
          (renLFType (liftRen Nat.succ) B) = B := by
        rw [shiftLFType_eq, renLFType_erase]
        exact hsubstType_etaExpand_zero hB
      have h0 : LFSeq sig Δ (Ψ'.cons ⟨.proof, hsubstType (shiftLFType 1 A).erase 0
          (etaExpand A.erase (.var 0)) (renLFType (liftRen Nat.succ) B)⟩)
          (etaExpand B.erase (.var 0)) (shiftLFType 1 B) := by
        rw [hsub]
        simpa [shiftLFType_eq, renLFType_erase] using
          LFSeq.initPsi (sig := sig) (Δ := Δ) (LFCtx.lookup_cons_zero ⟨.proof, B⟩ Ψ')
      have hstep := LFSeq.piL hl' harg h0
      have hterm : nsubstNorm 0 (.app (.var (x + 1)) (etaExpand A.erase (.var 0)))
          (etaExpand B.erase (.var 0)) =
          etaExpand B.erase (.app (.var (x + 1)) (etaExpand A.erase (.var 0))) := by
        rw [nsubstNorm_etaExpand]
        rfl
      rw [hterm] at hstep
      exact ⟨_, rfl, hstep⟩
  | Ψ, _, _, .initSig (c := c) hc, A, B, hEq, hC => by
      subst hEq
      rcases hC with ⟨hA, hB⟩
      let Ψ' := Ψ.cons ⟨.param, A⟩
      have hwk := LFRen.weaken ⟨.param, A⟩ Ψ
      have hcl := (hSig c (.pi A B) hc).1 Nat.succ
      simp only [renLFType_pi] at hcl
      have hAeq : shiftLFType 1 A = A := by injection hcl
      have hBeq : renLFType (liftRen Nat.succ) B = B := by injection hcl
      have hA' : CanonType sig Δ Ψ'.base Ψ'.skels (shiftLFType 1 A) :=
        hA.renLF (fun _ h ↦ h) hwk.toSkelRen
      have harg : LFCheck sig Δ Ψ' (etaExpand A.erase (.var 0)) A := by
        rw [← hAeq]
        simpa [shiftLFType_eq, renLFType_erase] using
          LFCheck.of_etaExpand hSig hA' (.var (LFCtx.lookup_cons_zero ⟨.param, A⟩ Ψ))
      have hsub : hsubstType A.erase 0 (etaExpand A.erase (.var 0)) B = B := by
        have := hsubstType_etaExpand_zero hB
        rwa [hBeq] at this
      have h0 : LFSeq sig Δ (Ψ'.cons ⟨.proof, hsubstType A.erase 0 (etaExpand A.erase (.var 0)) B⟩)
          (etaExpand B.erase (.var 0)) (shiftLFType 1 B) := by
        rw [hsub]
        simpa [shiftLFType_eq, renLFType_erase] using
          LFSeq.initPsi (sig := sig) (Δ := Δ) (LFCtx.lookup_cons_zero ⟨.proof, B⟩ Ψ')
      have hstep := LFSeq.piLSig hc harg h0
      have hterm : nsubstNorm 0 (.app (.const c) (etaExpand A.erase (.var 0)))
          (etaExpand B.erase (.var 0)) =
          etaExpand B.erase (.app (.const c) (etaExpand A.erase (.var 0))) := by
        rw [nsubstNorm_etaExpand]
        rfl
      rw [hterm] at hstep
      exact ⟨_, rfl, hstep⟩
  | _, _, _, .piR h, _, _, hEq, _ => by
      injection hEq with h1 h2; subst h1; subst h2; exact ⟨_, rfl, h⟩
  | _, _, _, .impR _, _, _, h, _ => nomatch h
  | Ψ, _, _, .piL (x := x) (A := A₀) (B := B₀) (M := M₀) hl hM hN, A, B, hEq, hC => by
      let C₀ := hsubstType A₀.erase 0 M₀ B₀
      have hC' : CanonType sig Δ (Ψ.cons ⟨.proof, C₀⟩).base (Ψ.cons ⟨.proof, C₀⟩).skels
          (.pi (shiftLFType 1 A) (renLFType (liftRen Nat.succ) B)) :=
        hC.renLF (fun _ h ↦ h) (LFRen.weaken ⟨.proof, C₀⟩ Ψ).toSkelRen
      rcases lemma1_lf_piR_aux hSig hN (by rw [hEq]; rfl) hC' with ⟨N', rfl, hN'⟩
      subst hEq
      have hsw : LFRen swap01Fn ((Ψ.cons ⟨.proof, C₀⟩).cons ⟨.param, shiftLFType 1 A⟩)
          ((Ψ.cons ⟨.param, A⟩).cons ⟨.proof, shiftLFType 1 C₀⟩) :=
        LFRen.swap01 ⟨.proof, C₀⟩ ⟨.param, A⟩ Ψ
      have hNsw := hN'.renLF hSig hsw
      rw [renLFType_swap01_liftSucc] at hNsw
      have hwk := LFRen.weaken ⟨.param, A⟩ Ψ
      have hl' : (Ψ.cons ⟨.param, A⟩).lookup (x + 1) =
          some ⟨.proof, .pi (shiftLFType 1 A₀) (renLFType (liftRen Nat.succ) B₀)⟩ := by
        rw [LFCtx.lookup_cons_succ, hl]; rfl
      have hM' := hM.renLF hSig hwk
      have hc0 : RenCompat Nat.succ (liftRen Nat.succ) 0 0 :=
        ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
          fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
      have hsub : shiftLFType 1 C₀ =
          hsubstType (shiftLFType 1 A₀).erase 0 (renLFNorm Nat.succ M₀)
            (renLFType (liftRen Nat.succ) B₀) := by
        rw [shiftLFType_eq, shiftLFType_eq, renLFType_erase]
        exact renLFType_hsubstType_compat hc0 A₀.erase M₀ B₀
      rw [hsub] at hNsw
      have hres := LFSeq.piL hl' hM' hNsw
      refine ⟨_, rfl, ?_⟩
      simpa [renLFNeut, nsubstNorm_zero_swap01] using hres
  | Ψ, _, _, .piLSig (c := c) (A := A₀) (B := B₀) (M := M₀) hc hM hN, A, B, hEq, hC => by
      let C₀ := hsubstType A₀.erase 0 M₀ B₀
      have hC' : CanonType sig Δ (Ψ.cons ⟨.proof, C₀⟩).base (Ψ.cons ⟨.proof, C₀⟩).skels
          (.pi (shiftLFType 1 A) (renLFType (liftRen Nat.succ) B)) :=
        hC.renLF (fun _ h ↦ h) (LFRen.weaken ⟨.proof, C₀⟩ Ψ).toSkelRen
      rcases lemma1_lf_piR_aux hSig hN (by rw [hEq]; rfl) hC' with ⟨N', rfl, hN'⟩
      subst hEq
      have hsw : LFRen swap01Fn ((Ψ.cons ⟨.proof, C₀⟩).cons ⟨.param, shiftLFType 1 A⟩)
          ((Ψ.cons ⟨.param, A⟩).cons ⟨.proof, shiftLFType 1 C₀⟩) :=
        LFRen.swap01 ⟨.proof, C₀⟩ ⟨.param, A⟩ Ψ
      have hNsw := hN'.renLF hSig hsw
      rw [renLFType_swap01_liftSucc] at hNsw
      have hwk := LFRen.weaken ⟨.param, A⟩ Ψ
      have hcl := (hSig c (.pi A₀ B₀) hc).1 Nat.succ
      simp only [renLFType_pi] at hcl
      have hAeq : shiftLFType 1 A₀ = A₀ := by injection hcl
      have hBeq : renLFType (liftRen Nat.succ) B₀ = B₀ := by injection hcl
      have hM' : LFCheck sig Δ (Ψ.cons ⟨.param, A⟩) (renLFNorm Nat.succ M₀) A₀ :=
        hAeq ▸ hM.renLF hSig hwk
      have hc0 : RenCompat Nat.succ (liftRen Nat.succ) 0 0 :=
        ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
          fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
      have hsub : shiftLFType 1 C₀ = hsubstType A₀.erase 0 (renLFNorm Nat.succ M₀) B₀ := by
        have := renLFType_hsubstType_compat hc0 A₀.erase M₀ B₀
        rwa [hBeq] at this
      rw [hsub] at hNsw
      have hres := LFSeq.piLSig hc hM' hNsw
      refine ⟨_, rfl, ?_⟩
      simpa [renLFNeut, nsubstNorm_zero_swap01] using hres
  | Ψ, _, _, .impL (x := x) (A := A₀) (B := B₀) (M := M₀) hl hM hN, A, B, hEq, hC => by
      have hC' : CanonType sig Δ (Ψ.cons ⟨.proof, B₀⟩).base (Ψ.cons ⟨.proof, B₀⟩).skels
          (.pi (shiftLFType 1 A) (renLFType (liftRen Nat.succ) B)) :=
        hC.renLF (fun _ h ↦ h) (LFRen.weaken ⟨.proof, B₀⟩ Ψ).toSkelRen
      rcases lemma1_lf_piR_aux hSig hN (by rw [hEq]; rfl) hC' with ⟨N', rfl, hN'⟩
      subst hEq
      have hsw : LFRen swap01Fn ((Ψ.cons ⟨.proof, B₀⟩).cons ⟨.param, shiftLFType 1 A⟩)
          ((Ψ.cons ⟨.param, A⟩).cons ⟨.proof, shiftLFType 1 B₀⟩) :=
        LFRen.swap01 ⟨.proof, B₀⟩ ⟨.param, A⟩ Ψ
      have hNsw := hN'.renLF hSig hsw
      rw [renLFType_swap01_liftSucc] at hNsw
      have hwk := LFRen.weaken ⟨.param, A⟩ Ψ
      have hl' : (Ψ.cons ⟨.param, A⟩).lookup (x + 1) =
          some ⟨.proof, .imp (shiftLFType 1 A₀) (shiftLFType 1 B₀)⟩ := by
        rw [LFCtx.lookup_cons_succ, hl]; rfl
      have hM' := hM.renLF hSig hwk
      have hres := LFSeq.impL hl' hM' hNsw
      refine ⟨_, rfl, ?_⟩
      simpa [renLFNeut, nsubstNorm_zero_swap01] using hres
  | Ψ, _, _, .impLSig (c := c) (A := A₀) (B := B₀) (M := M₀) hc hM hN, A, B, hEq, hC => by
      have hC' : CanonType sig Δ (Ψ.cons ⟨.proof, B₀⟩).base (Ψ.cons ⟨.proof, B₀⟩).skels
          (.pi (shiftLFType 1 A) (renLFType (liftRen Nat.succ) B)) :=
        hC.renLF (fun _ h ↦ h) (LFRen.weaken ⟨.proof, B₀⟩ Ψ).toSkelRen
      rcases lemma1_lf_piR_aux hSig hN (by rw [hEq]; rfl) hC' with ⟨N', rfl, hN'⟩
      subst hEq
      have hsw : LFRen swap01Fn ((Ψ.cons ⟨.proof, B₀⟩).cons ⟨.param, shiftLFType 1 A⟩)
          ((Ψ.cons ⟨.param, A⟩).cons ⟨.proof, shiftLFType 1 B₀⟩) :=
        LFRen.swap01 ⟨.proof, B₀⟩ ⟨.param, A⟩ Ψ
      have hNsw := hN'.renLF hSig hsw
      rw [renLFType_swap01_liftSucc] at hNsw
      have hwk := LFRen.weaken ⟨.param, A⟩ Ψ
      have hcl := (hSig c (.imp A₀ B₀) hc).1 Nat.succ
      simp only [renLFType_imp] at hcl
      have hAeq : shiftLFType 1 A₀ = A₀ := by injection hcl
      have hBeq : shiftLFType 1 B₀ = B₀ := by injection hcl
      have hM' : LFSeq sig Δ (Ψ.cons ⟨.param, A⟩) (renLFNorm Nat.succ M₀) A₀ :=
        hAeq ▸ hM.renLF hSig hwk
      rw [hBeq] at hNsw
      have hres := LFSeq.impLSig hc hM' hNsw
      refine ⟨_, rfl, ?_⟩
      simpa [renLFNeut, nsubstNorm_zero_swap01] using hres
  | Ψ, _, _, .reflect (Φ := Φ) (u := u) (σ := σ) (P := P) hu hσ hM, A, B, hEq, hC => by
      let C₀ := LFType.atom (applySubstAtom Φ σ P)
      have hC' : CanonType sig Δ (Ψ.cons ⟨.proof, C₀⟩).base (Ψ.cons ⟨.proof, C₀⟩).skels
          (.pi (shiftLFType 1 A) (renLFType (liftRen Nat.succ) B)) :=
        hC.renLF (fun _ h ↦ h) (LFRen.weaken ⟨.proof, C₀⟩ Ψ).toSkelRen
      rcases lemma1_lf_piR_aux hSig hM (by rw [hEq]; rfl) hC' with ⟨M', rfl, hM'⟩
      subst hEq
      have hsw : LFRen swap01Fn ((Ψ.cons ⟨.proof, C₀⟩).cons ⟨.param, shiftLFType 1 A⟩)
          ((Ψ.cons ⟨.param, A⟩).cons ⟨.proof, shiftLFType 1 C₀⟩) :=
        LFRen.swap01 ⟨.proof, C₀⟩ ⟨.param, A⟩ Ψ
      have hMsw := hM'.renLF hSig hsw
      rw [renLFType_swap01_liftSucc] at hMsw
      have hwk := LFRen.weaken ⟨.param, A⟩ Ψ
      have hσ' := hσ.renLF hSig hwk
      have hsub : shiftLFType 1 C₀ = .atom (applySubstAtom Φ (renLFSubst Nat.succ σ) P) := by
        simp [C₀, shiftLFType_eq, renLFAtom_applySubstAtom]
      rw [hsub] at hMsw
      have hres := LFSeq.reflect hu hσ' hMsw
      refine ⟨_, rfl, ?_⟩
      simpa [renLFNeut, nsubstNorm_zero_swap01] using hres

/-- **Lemma 1(a)** (`main.tex:713`): Invertibility of `Π R` in the contextual LF sequent calculus.
If `Δ; Ψ ⟹ M : Π x̂:A. B` (with canonical `Π x̂:A. B`), then `M = λ x. M'` and
`Δ; Ψ, x̂:A ⟹ M' : B`. -/
theorem lemma1_lf_piR {sig : Signature} {Δ : MetaCtx} {Ψ : LFCtx}
    {M : Normal} {A B : LFType} (hSig : ClosedSig sig)
    (hC : CanonType sig Δ Ψ.base Ψ.skels (.pi A B))
    (h : LFSeq sig Δ Ψ M (.pi A B)) :
    ∃ M', M = .lam M' ∧ LFSeq sig Δ (Ψ.cons ⟨.param, A⟩) M' B :=
  lemma1_lf_piR_aux hSig h rfl hC

/-! ## Lemma 1(b): Invertibility of `→ R` in Contextual LF -/

private theorem lemma1_lf_impR_aux {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig) :
    ∀ {Ψ : LFCtx} {M : Normal} {T : LFType},
      LFSeq sig Δ Ψ M T →
      ∀ {A B : LFType}, T = .imp A B →
        ∃ M', M = .lam M' ∧ LFSeq sig Δ (Ψ.cons ⟨.proof, A⟩) M' (shiftLFType 1 B)
  | Ψ, _, _, .initPsi (x := x) hl, A, B, hEq => by
      subst hEq
      let Ψ' := Ψ.cons ⟨.proof, A⟩
      have hl' : Ψ'.lookup (x + 1) =
          some ⟨.proof, .imp (shiftLFType 1 A) (shiftLFType 1 B)⟩ := by
        rw [LFCtx.lookup_cons_succ, hl]; rfl
      have harg : LFSeq sig Δ Ψ' (etaExpand A.erase (.var 0)) (shiftLFType 1 A) := by
        simpa [shiftLFType_eq, renLFType_erase] using
          LFSeq.initPsi (sig := sig) (Δ := Δ) (LFCtx.lookup_cons_zero ⟨.proof, A⟩ Ψ)
      have h0 : LFSeq sig Δ (Ψ'.cons ⟨.proof, shiftLFType 1 B⟩)
          (etaExpand B.erase (.var 0)) (shiftLFType 1 (shiftLFType 1 B)) := by
        simpa [shiftLFType_eq, renLFType_erase] using
          LFSeq.initPsi (sig := sig) (Δ := Δ) (LFCtx.lookup_cons_zero ⟨.proof, shiftLFType 1 B⟩ Ψ')
      have hstep := LFSeq.impL hl' harg h0
      have hterm : nsubstNorm 0 (.app (.var (x + 1)) (etaExpand A.erase (.var 0)))
          (etaExpand B.erase (.var 0)) =
          etaExpand B.erase (.app (.var (x + 1)) (etaExpand A.erase (.var 0))) := by
        rw [nsubstNorm_etaExpand]
        rfl
      rw [hterm] at hstep
      exact ⟨_, rfl, hstep⟩
  | Ψ, _, _, .initSig (c := c) hc, A, B, hEq => by
      subst hEq
      let Ψ' := Ψ.cons ⟨.proof, A⟩
      have hcl := (hSig c (.imp A B) hc).1 Nat.succ
      simp only [renLFType_imp] at hcl
      have hAeq : shiftLFType 1 A = A := by injection hcl
      have hBeq : shiftLFType 1 B = B := by injection hcl
      have harg : LFSeq sig Δ Ψ' (etaExpand A.erase (.var 0)) A := by
        rw [← hAeq]
        simpa [shiftLFType_eq, renLFType_erase] using
          LFSeq.initPsi (sig := sig) (Δ := Δ) (LFCtx.lookup_cons_zero ⟨.proof, A⟩ Ψ)
      have h0 : LFSeq sig Δ (Ψ'.cons ⟨.proof, B⟩)
          (etaExpand B.erase (.var 0)) (shiftLFType 1 (shiftLFType 1 B)) := by
        rw [hBeq]
        simpa [shiftLFType_eq, renLFType_erase] using
          LFSeq.initPsi (sig := sig) (Δ := Δ) (LFCtx.lookup_cons_zero ⟨.proof, B⟩ Ψ')
      have hstep := LFSeq.impLSig hc harg h0
      have hterm : nsubstNorm 0 (.app (.const c) (etaExpand A.erase (.var 0)))
          (etaExpand B.erase (.var 0)) =
          etaExpand B.erase (.app (.const c) (etaExpand A.erase (.var 0))) := by
        rw [nsubstNorm_etaExpand]
        rfl
      rw [hterm] at hstep
      exact ⟨_, rfl, hstep⟩
  | _, _, _, .piR _, _, _, h => nomatch h
  | _, _, _, .impR h, _, _, hEq => by
      injection hEq with h1 h2; subst h1; subst h2; exact ⟨_, rfl, h⟩
  | Ψ, _, _, .piL (x := x) (A := A₀) (B := B₀) (M := M₀) hl hM hN, A, B, hEq => by
      let C₀ := hsubstType A₀.erase 0 M₀ B₀
      rcases lemma1_lf_impR_aux hSig hN (by rw [hEq]; rfl) with ⟨N', rfl, hN'⟩
      subst hEq
      have hsw : LFRen swap01Fn ((Ψ.cons ⟨.proof, C₀⟩).cons ⟨.proof, shiftLFType 1 A⟩)
          ((Ψ.cons ⟨.proof, A⟩).cons ⟨.proof, shiftLFType 1 C₀⟩) :=
        LFRen.swap01 ⟨.proof, C₀⟩ ⟨.proof, A⟩ Ψ
      have hNsw := hN'.renLF hSig hsw
      rw [renLFType_swap01_shift1_shift1] at hNsw
      have hwk := LFRen.weaken ⟨.proof, A⟩ Ψ
      have hl' : (Ψ.cons ⟨.proof, A⟩).lookup (x + 1) =
          some ⟨.proof, .pi (shiftLFType 1 A₀) (renLFType (liftRen Nat.succ) B₀)⟩ := by
        rw [LFCtx.lookup_cons_succ, hl]; rfl
      have hM' := hM.renLF hSig hwk
      have hc0 : RenCompat Nat.succ (liftRen Nat.succ) 0 0 :=
        ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
          fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
      have hsub : shiftLFType 1 C₀ =
          hsubstType (shiftLFType 1 A₀).erase 0 (renLFNorm Nat.succ M₀)
            (renLFType (liftRen Nat.succ) B₀) := by
        rw [shiftLFType_eq, shiftLFType_eq, renLFType_erase]
        exact renLFType_hsubstType_compat hc0 A₀.erase M₀ B₀
      rw [hsub] at hNsw
      have hres := LFSeq.piL hl' hM' hNsw
      refine ⟨_, rfl, ?_⟩
      simpa [renLFNeut, nsubstNorm_zero_swap01] using hres
  | Ψ, _, _, .piLSig (c := c) (A := A₀) (B := B₀) (M := M₀) hc hM hN, A, B, hEq => by
      let C₀ := hsubstType A₀.erase 0 M₀ B₀
      rcases lemma1_lf_impR_aux hSig hN (by rw [hEq]; rfl) with ⟨N', rfl, hN'⟩
      subst hEq
      have hsw : LFRen swap01Fn ((Ψ.cons ⟨.proof, C₀⟩).cons ⟨.proof, shiftLFType 1 A⟩)
          ((Ψ.cons ⟨.proof, A⟩).cons ⟨.proof, shiftLFType 1 C₀⟩) :=
        LFRen.swap01 ⟨.proof, C₀⟩ ⟨.proof, A⟩ Ψ
      have hNsw := hN'.renLF hSig hsw
      rw [renLFType_swap01_shift1_shift1] at hNsw
      have hwk := LFRen.weaken ⟨.proof, A⟩ Ψ
      have hcl := (hSig c (.pi A₀ B₀) hc).1 Nat.succ
      simp only [renLFType_pi] at hcl
      have hAeq : shiftLFType 1 A₀ = A₀ := by injection hcl
      have hBeq : renLFType (liftRen Nat.succ) B₀ = B₀ := by injection hcl
      have hM' : LFCheck sig Δ (Ψ.cons ⟨.proof, A⟩) (renLFNorm Nat.succ M₀) A₀ :=
        hAeq ▸ hM.renLF hSig hwk
      have hc0 : RenCompat Nat.succ (liftRen Nat.succ) 0 0 :=
        ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
          fun i hi ↦ by cases i with | zero => omega | succ j => exact ⟨Nat.succ_pos _, rfl⟩⟩
      have hsub : shiftLFType 1 C₀ = hsubstType A₀.erase 0 (renLFNorm Nat.succ M₀) B₀ := by
        have := renLFType_hsubstType_compat hc0 A₀.erase M₀ B₀
        rwa [hBeq] at this
      rw [hsub] at hNsw
      have hres := LFSeq.piLSig hc hM' hNsw
      refine ⟨_, rfl, ?_⟩
      simpa [renLFNeut, nsubstNorm_zero_swap01] using hres
  | Ψ, _, _, .impL (x := x) (A := A₀) (B := B₀) (M := M₀) hl hM hN, A, B, hEq => by
      rcases lemma1_lf_impR_aux hSig hN (by rw [hEq]; rfl) with ⟨N', rfl, hN'⟩
      subst hEq
      have hsw : LFRen swap01Fn ((Ψ.cons ⟨.proof, B₀⟩).cons ⟨.proof, shiftLFType 1 A⟩)
          ((Ψ.cons ⟨.proof, A⟩).cons ⟨.proof, shiftLFType 1 B₀⟩) :=
        LFRen.swap01 ⟨.proof, B₀⟩ ⟨.proof, A⟩ Ψ
      have hNsw := hN'.renLF hSig hsw
      rw [renLFType_swap01_shift1_shift1] at hNsw
      have hwk := LFRen.weaken ⟨.proof, A⟩ Ψ
      have hl' : (Ψ.cons ⟨.proof, A⟩).lookup (x + 1) =
          some ⟨.proof, .imp (shiftLFType 1 A₀) (shiftLFType 1 B₀)⟩ := by
        rw [LFCtx.lookup_cons_succ, hl]; rfl
      have hM' := hM.renLF hSig hwk
      have hres := LFSeq.impL hl' hM' hNsw
      refine ⟨_, rfl, ?_⟩
      simpa [renLFNeut, nsubstNorm_zero_swap01] using hres
  | Ψ, _, _, .impLSig (c := c) (A := A₀) (B := B₀) (M := M₀) hc hM hN, A, B, hEq => by
      rcases lemma1_lf_impR_aux hSig hN (by rw [hEq]; rfl) with ⟨N', rfl, hN'⟩
      subst hEq
      have hsw : LFRen swap01Fn ((Ψ.cons ⟨.proof, B₀⟩).cons ⟨.proof, shiftLFType 1 A⟩)
          ((Ψ.cons ⟨.proof, A⟩).cons ⟨.proof, shiftLFType 1 B₀⟩) :=
        LFRen.swap01 ⟨.proof, B₀⟩ ⟨.proof, A⟩ Ψ
      have hNsw := hN'.renLF hSig hsw
      rw [renLFType_swap01_shift1_shift1] at hNsw
      have hwk := LFRen.weaken ⟨.proof, A⟩ Ψ
      have hcl := (hSig c (.imp A₀ B₀) hc).1 Nat.succ
      simp only [renLFType_imp] at hcl
      have hAeq : shiftLFType 1 A₀ = A₀ := by injection hcl
      have hBeq : shiftLFType 1 B₀ = B₀ := by injection hcl
      have hM' : LFSeq sig Δ (Ψ.cons ⟨.proof, A⟩) (renLFNorm Nat.succ M₀) A₀ :=
        hAeq ▸ hM.renLF hSig hwk
      rw [hBeq] at hNsw
      have hres := LFSeq.impLSig hc hM' hNsw
      refine ⟨_, rfl, ?_⟩
      simpa [renLFNeut, nsubstNorm_zero_swap01] using hres
  | Ψ, _, _, .reflect (Φ := Φ) (u := u) (σ := σ) (P := P) hu hσ hM, A, B, hEq => by
      let C₀ := LFType.atom (applySubstAtom Φ σ P)
      rcases lemma1_lf_impR_aux hSig hM (by rw [hEq]; rfl) with ⟨M', rfl, hM'⟩
      subst hEq
      have hsw : LFRen swap01Fn ((Ψ.cons ⟨.proof, C₀⟩).cons ⟨.proof, shiftLFType 1 A⟩)
          ((Ψ.cons ⟨.proof, A⟩).cons ⟨.proof, shiftLFType 1 C₀⟩) :=
        LFRen.swap01 ⟨.proof, C₀⟩ ⟨.proof, A⟩ Ψ
      have hMsw := hM'.renLF hSig hsw
      rw [renLFType_swap01_shift1_shift1] at hMsw
      have hwk := LFRen.weaken ⟨.proof, A⟩ Ψ
      have hσ' := hσ.renLF hSig hwk
      have hsub : shiftLFType 1 C₀ = .atom (applySubstAtom Φ (renLFSubst Nat.succ σ) P) := by
        simp [C₀, shiftLFType_eq, renLFAtom_applySubstAtom]
      rw [hsub] at hMsw
      have hres := LFSeq.reflect hu hσ' hMsw
      refine ⟨_, rfl, ?_⟩
      simpa [renLFNeut, nsubstNorm_zero_swap01] using hres

/-- **Lemma 1(b)** (`main.tex:715`): Invertibility of `→ R` in the contextual LF sequent calculus.
If `Δ; Ψ ⟹ M : A → B`, then `M = λ x. M'` and `Δ; Ψ, x:A ⟹ M' : B`. -/
theorem lemma1_lf_impR {sig : Signature} {Δ : MetaCtx} {Ψ : LFCtx}
    {M : Normal} {A B : LFType} (hSig : ClosedSig sig)
    (h : LFSeq sig Δ Ψ M (.imp A B)) :
    ∃ M', M = .lam M' ∧ LFSeq sig Δ (Ψ.cons ⟨.proof, A⟩) M' (shiftLFType 1 B) :=
  lemma1_lf_impR_aux hSig h rfl

/-! ## Lemma 1(c): Invertibility of `Π^□ R` in Computation Logic -/

/-- **Lemma 1(c)** (`main.tex:717`): Invertibility of `Π^□ R` in the computation sequent calculus.
If `Δ; Γ ⟹ Π^□ X:U. τ` (with canonical `Π^□ X:U. τ`), then `Δ, X:U; ↑Γ ⟹ τ`. -/
theorem lemma1_comp_piBoxR {sig : Signature} (hSig : ClosedSig sig)
    {Δ : MetaCtx} {Γ : CompCtx} {U : MetaType} {τ : CompType}
    (hC : CanonCompType sig Δ (.piBox U τ))
    (h : CompSeq sig Δ Γ (.piBox U τ)) :
    CompSeq sig (U :: Δ) (renMetaCompCtx Nat.succ Γ) τ := by
  generalize hT : CompType.piBox U τ = T at h
  induction h generalizing U τ with
  | @init Δ' Γ' _ hmem =>
    subst hT
    rcases hC with ⟨hU, hτ⟩
    have hmem' : .piBox (shiftMetaType 1 U) (renMetaCompType (liftRen Nat.succ) τ) ∈
        renMetaCompCtx Nat.succ Γ' := by
      rw [mem_renMetaCompCtx]
      exact ⟨.piBox U τ, hmem, rfl⟩
    have hU' : CanonMetaType sig (U :: Δ') (shiftMetaType 1 U) :=
      hU.renMeta (MetaRen.weaken U Δ')
    have hC' := MetaCheck.of_idMetaTerm hSig (k := 0) (U := shiftMetaType 1 U) rfl hU'
    have hsub := applyMetaSubst_idMetaTerm_zero hτ
    refine .piBoxL hmem' hC' ?_
    rw [hsub]
    exact .init (by simp)
  | piBoxR hbody =>
    injection hT with hU hτ
    subst hU; subst hτ
    exact hbody
  | @piBoxL Δ' Γ' V σ _ C hmem hCheck _ ih =>
    subst hT
    have hstep := ih hC rfl
    have hmem' : .piBox (renMetaType Nat.succ V) (renMetaCompType (liftRen Nat.succ) σ) ∈
        renMetaCompCtx Nat.succ Γ' := by
      rw [mem_renMetaCompCtx]
      exact ⟨.piBox V σ, hmem, rfl⟩
    have hCheck' := hCheck.renMeta hSig (MetaRen.weaken U Δ')
    have hsub := renMetaCompType_applyMetaSubst Nat.succ C V σ
    refine .piBoxL hmem' hCheck' ?_
    simpa [hsub] using hstep
  | impR _ => exact nomatch hT
  | @impL Δ' Γ' τ₁ τ₂ _ hmem h₁ _ _ ih₂ =>
    subst hT
    have hmem' : .arr (renMetaCompType Nat.succ τ₁) (renMetaCompType Nat.succ τ₂) ∈
        renMetaCompCtx Nat.succ Γ' := by
      rw [mem_renMetaCompCtx]
      exact ⟨.arr τ₁ τ₂, hmem, rfl⟩
    have h₁' := h₁.ren hSig (MetaRen.weaken U Δ') (Γ₂ := renMetaCompCtx Nat.succ Γ')
      (fun σ hσ ↦ by rw [mem_renMetaCompCtx]; exact ⟨σ, hσ, rfl⟩)
    exact .impL hmem' h₁' (ih₂ hC rfl)
  | boxR _ => exact nomatch hT
  | @boxL Δ' Γ' Φ Q _ hmem _ ih =>
    subst hT
    have hC' : CanonCompType sig (.ctxObj Φ Q :: Δ')
        (.piBox (shiftMetaType 1 U) (renMetaCompType (liftRen Nat.succ) τ)) :=
      hC.renMeta (MetaRen.weaken (.ctxObj Φ Q) Δ')
    have hstep := ih hC' rfl
    have hsw : MetaRen swap01Fn (shiftMetaType 1 U :: .ctxObj Φ Q :: Δ')
        (shiftMetaType 1 (.ctxObj Φ Q) :: U :: Δ') := MetaRen.swap01 (.ctxObj Φ Q) U Δ'
    have hswStep := hstep.ren hSig hsw (Γ₂ := renMetaCompCtx Nat.succ (renMetaCompCtx Nat.succ Γ'))
      (fun σ hσ ↦ by
        simp only [mem_renMetaCompCtx] at hσ ⊢
        rcases hσ with ⟨σ₀, hσ₀, rfl⟩
        rcases hσ₀ with ⟨σ₁, hσ₁, rfl⟩
        refine ⟨renMetaCompType Nat.succ σ₁, ⟨σ₁, hσ₁, rfl⟩, ?_⟩
        rw [renMetaCompType_comp, renMetaCompType_comp]
        rfl)
    have hτeq : renMetaCompType swap01Fn (renMetaCompType (liftRen Nat.succ) τ) =
        renMetaCompType Nat.succ τ := by
      rw [renMetaCompType_comp]
      congr 1
      funext i
      cases i <;> rfl
    rw [hτeq] at hswStep
    have hmem' : .box (shiftMetaLFCtx 1 Φ) (shiftMetaAtom 1 Q) ∈ renMetaCompCtx Nat.succ Γ' := by
      rw [mem_renMetaCompCtx]
      exact ⟨.box Φ Q, hmem, rfl⟩
    exact .boxL hmem' hswStep

/-! ## Lemma 1(d): Invertibility of `→ R` in Computation Logic -/

/-- **Lemma 1(d)** (`main.tex:719`): Invertibility of `→ R` in the computation sequent calculus.
If `Δ; Γ ⟹ τ₁ → τ₂`, then `Δ; τ₁ :: Γ ⟹ τ₂`. -/
theorem lemma1_comp_impR {sig : Signature} (hSig : ClosedSig sig)
    {Δ : MetaCtx} {Γ : CompCtx} {τ₁ τ₂ : CompType}
    (h : CompSeq sig Δ Γ (.arr τ₁ τ₂)) :
    CompSeq sig Δ (τ₁ :: Γ) τ₂ := by
  generalize hT : CompType.arr τ₁ τ₂ = T at h
  induction h generalizing τ₁ τ₂ with
  | init hmem =>
    subst hT
    exact .impL (List.mem_cons_of_mem _ hmem) (.init (by simp)) (.init (by simp))
  | piBoxR _ => exact nomatch hT
  | piBoxL hmem hC _ ih =>
    subst hT
    refine .piBoxL (List.mem_cons_of_mem _ hmem) hC ?_
    refine (ih rfl).mono hSig ?_
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hσ'
    · exact List.mem_cons_of_mem _ (by simp)
    · rcases List.mem_cons.mp hσ' with rfl | hσ''
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hσ'')
  | impR hbody =>
    injection hT with h1 h2
    subst h1; subst h2
    exact hbody
  | impL hmem h₁ _ _ ih₂ =>
    subst hT
    refine .impL (List.mem_cons_of_mem _ hmem)
      (h₁.mono hSig (fun _ hσ ↦ List.mem_cons_of_mem _ hσ)) ?_
    refine (ih₂ rfl).mono hSig ?_
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hσ'
    · exact List.mem_cons_of_mem _ (by simp)
    · rcases List.mem_cons.mp hσ' with rfl | hσ''
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hσ'')
  | boxR _ => exact nomatch hT
  | boxL hmem _ ih =>
    subst hT
    refine .boxL (List.mem_cons_of_mem _ hmem) ?_
    simpa using ih rfl

/-! ## Lemma 1(e): Invertibility of `□ L` and Strong Unbox Elimination -/

/-- **Lemma 1(e)** (`main.tex:721`): Invertibility of `□ L` in the computation sequent calculus.
If `Δ; Γ ⟹ τ` (with `y : ⌈Φ ⊢ Q⌉ ∈ Γ`), then `Δ, X:(Φ ⊢ Q); ↑Γ ⟹ ↑τ`. -/
theorem lemma1_comp_boxL {sig : Signature} (hSig : ClosedSig sig)
    {Δ : MetaCtx} {Γ : CompCtx} {Φ : LFCtx} {Q : Atom} {τ : CompType}
    (_hmem : .box Φ Q ∈ Γ) (h : CompSeq sig Δ Γ τ) :
    CompSeq sig (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ Γ) (renMetaCompType Nat.succ τ) :=
  h.ren hSig (MetaRen.weaken (.ctxObj Φ Q) Δ)
    (fun σ hσ ↦ by rw [mem_renMetaCompCtx]; exact ⟨σ, hσ, rfl⟩)

/-- Canonical identity substitution `idSubst Φ` is derivable in `LFSeqSub`. -/
theorem lfSeqSub_of_idSubst {sig : Signature} {Δ : MetaCtx} (hSig : ClosedSig sig)
    {Φ : LFCtx} (hΦ : CanonLFCtx sig Δ Φ) :
    LFSeqSub sig Δ Φ (idSubst Φ) Φ := by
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
      have hΦ' : LFSeqSub sig Δ ⟨b, rest⟩ (idSubst ⟨b, rest⟩) ⟨b, rest⟩ := ih hrest
      have hwk := LFRen.weaken e ⟨b, rest⟩
      have hsub := hΦ'.renLF hSig hwk
      have hEq : applySubstType ⟨b, rest⟩ (renLFSubst Nat.succ (idSubst ⟨b, rest⟩)) e.ty =
          shiftLFType 1 e.ty := by
        rw [← renLFType_applySubstType, applySubstType_idSubst he]
        rfl
      change LFSeqSub sig Δ (LFCtx.cons e ⟨b, rest⟩)
        (idSubst (LFCtx.cons e ⟨b, rest⟩)) (LFCtx.cons e ⟨b, rest⟩)
      rw [idSubst_cons]
      cases e with
      | mk kind ty =>
        cases kind with
        | proof =>
          have harg : LFSeq sig Δ (LFCtx.cons ⟨.proof, ty⟩ ⟨b, rest⟩) (etaExpand ty.erase (.var 0))
              (applySubstType ⟨b, rest⟩ (renLFSubst Nat.succ (idSubst ⟨b, rest⟩)) ty) := by
            rw [hEq]
            simpa [shiftLFType_eq, renLFType_erase] using
              LFSeq.initPsi (sig := sig) (Δ := Δ) (LFCtx.lookup_cons_zero ⟨.proof, ty⟩ ⟨b, rest⟩)
          exact .sub_p hsub harg
        | param =>
          have he' : CanonType sig Δ (LFCtx.cons ⟨.param, ty⟩ ⟨b, rest⟩).base
              (LFCtx.cons ⟨.param, ty⟩ ⟨b, rest⟩).skels (shiftLFType 1 ty) :=
            he.renLF (fun _ h ↦ h) hwk.toSkelRen
          have harg : LFCheck sig Δ (LFCtx.cons ⟨.param, ty⟩ ⟨b,
            rest⟩) (etaExpand ty.erase (.var 0))
              (applySubstType ⟨b, rest⟩ (renLFSubst Nat.succ (idSubst ⟨b, rest⟩)) ty) := by
            rw [hEq]
            simpa [shiftLFType_eq, renLFType_erase] using
              LFCheck.of_etaExpand hSig he' (.var (LFCtx.lookup_cons_zero ⟨.param, ty⟩ ⟨b, rest⟩))
          exact .sub_u hsub harg

/-- General unboxing elimination in `CompSeq`: boxed assumptions in `Γ₁` whose unboxed forms are
already present in `Δ₂` can be omitted from `Γ₂` (`main.tex:814`). -/
theorem compSeq_unbox_elim_gen {sig : Signature} (hSig : ClosedSig sig) :
    ∀ {Δ₁ : MetaCtx} {Γ₁ : CompCtx} {τ : CompType},
      CompSeq sig Δ₁ Γ₁ τ →
      ∀ {Δ₂ : MetaCtx} {μ : Nat → Nat} {Γ₂ : CompCtx},
        MetaRen μ Δ₁ Δ₂ →
        (∀ σ ∈ Γ₁,
          (∃ Φ Q, σ = .box Φ Q ∧ CanonLFCtx sig Δ₁ Φ ∧ CanonAtom sig Δ₁ Φ.base Φ.skels Q ∧
            ∃ k, MetaCtx.lookup Δ₂ k = some (.ctxObj (renMetaLFCtx μ Φ) (renMetaAtom μ Q))) ∨
          renMetaCompType μ σ ∈ Γ₂) →
        CompSeq sig Δ₂ Γ₂ (renMetaCompType μ τ)
  | _, _, _, .init hmem, Δ₂, μ, _, hμ, hΓ => by
      rcases hΓ _ hmem with ⟨Φ, Q, rfl, hΦ, hQ, k, hk⟩ | hmem₂
      · have hΦ' : CanonLFCtx sig Δ₂ (renMetaLFCtx μ Φ) := hΦ.renMeta hμ
        have hQ' : CanonAtom sig Δ₂ (renMetaLFCtx μ Φ).base (renMetaLFCtx μ Φ).skels
            (renMetaAtom μ Q) := by
          have := hQ.renMeta hμ
          change CanonAtom sig Δ₂ (renMetaLFCtx μ Φ).base (renMetaLFCtx μ Φ).skels (renMetaAtom μ Q)
          rwa [renMetaLFCtx_skels]
        have hsub := lfSeqSub_of_idSubst hSig hΦ'
        have h0 : LFSeq sig Δ₂ ((renMetaLFCtx μ Φ).cons ⟨.proof,
            .atom (applySubstAtom (renMetaLFCtx μ Φ) (idSubst (renMetaLFCtx μ Φ))
              (renMetaAtom μ Q))⟩)
            (.neut (.var 0))
            (shiftLFType 1 (.atom (renMetaAtom μ Q))) := by
          rw [applySubstAtom_idSubst hQ']
          exact LFSeq.initPsi (LFCtx.lookup_cons_zero ⟨.proof, .atom (renMetaAtom μ Q)⟩ _)
        exact .boxR (.reflect hk hsub h0)
      · exact .init hmem₂
  | Δ₁, _, _, .piBoxR (U := U) hbody, _, μ, _, hμ, hΓ => by
      apply CompSeq.piBoxR
      refine compSeq_unbox_elim_gen hSig hbody (hμ.lift U) ?_
      intro σ hmem
      simp only [mem_renMetaCompCtx] at hmem
      rcases hmem with ⟨σ₀, hmem₀, rfl⟩
      rcases hΓ σ₀ hmem₀ with ⟨Φ, Q, rfl, hΦ, hQ, k, hk⟩ | hmem₂
      · left
        refine ⟨renMetaLFCtx Nat.succ Φ, renMetaAtom Nat.succ Q, rfl,
          hΦ.renMeta (MetaRen.weaken U Δ₁), ?_, k + 1, ?_⟩
        · have := hQ.renMeta (MetaRen.weaken U Δ₁)
          change CanonAtom sig (U :: Δ₁) (renMetaLFCtx Nat.succ Φ).base
            (renMetaLFCtx Nat.succ Φ).skels (renMetaAtom Nat.succ Q)
          rwa [renMetaLFCtx_skels]
        · rw [MetaCtx.lookup_cons_succ, hk]
          simp only [Option.map_some, Option.some.injEq, shiftMetaType_eq, renMetaType_ctxObj,
            renMetaLFCtx_comp, renMetaAtom_comp]
          rfl
      · right
        rw [mem_renMetaCompCtx]
        refine ⟨renMetaCompType μ σ₀, hmem₂, ?_⟩
        rw [renMetaCompType_comp, renMetaCompType_comp]; rfl
  | _, _, _, .piBoxL (U := U) (τ' := τ') (C := C) hmem hC hbody, _, μ, Γ₂, hμ, hΓ => by
      have hmem₂ : renMetaCompType μ (.piBox U τ') ∈ Γ₂ := by
        rcases hΓ _ hmem with ⟨_, _, hEq, _⟩ | h₂
        · exact nomatch hEq
        · exact h₂
      refine .piBoxL hmem₂ (hC.renMeta hSig hμ) ?_
      have hsub := renMetaCompType_applyMetaSubst μ C U τ'
      refine compSeq_unbox_elim_gen hSig hbody hμ ?_
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ'
      · right; rw [hsub]; simp
      · rcases hΓ σ hσ' with hbox | h₂
        · exact Or.inl hbox
        · exact Or.inr (List.mem_cons_of_mem _ h₂)
  | _, _, _, .impR hbody, _, _, _, hμ, hΓ => by
      apply CompSeq.impR
      refine compSeq_unbox_elim_gen hSig hbody hμ ?_
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ'
      · right; simp
      · rcases hΓ σ hσ' with hbox | h₂
        · exact Or.inl hbox
        · exact Or.inr (List.mem_cons_of_mem _ h₂)
  | _, _, _, .impL (τ₁ := τ₁) (τ₂ := τ₂) hmem h₁ h₂, _, μ, Γ₂, hμ, hΓ => by
      have hmem₂ : renMetaCompType μ (.arr τ₁ τ₂) ∈ Γ₂ := by
        rcases hΓ _ hmem with ⟨_, _, hEq, _⟩ | h₂'
        · exact nomatch hEq
        · exact h₂'
      refine .impL hmem₂ (compSeq_unbox_elim_gen hSig h₁ hμ hΓ) ?_
      refine compSeq_unbox_elim_gen hSig h₂ hμ ?_
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ'
      · right; simp
      · rcases hΓ σ hσ' with hbox | h₂'
        · exact Or.inl hbox
        · exact Or.inr (List.mem_cons_of_mem _ h₂')
  | _, _, _, .boxR hlf, _, _, _, hμ, _ => .boxR (hlf.renMeta hSig hμ)
  | Δ₁, _, _, .boxL (Φ := Φ) (Q := Q) (τ := τ₀) hmem hbody, Δ₂, μ, Γ₂, hμ, hΓ => by
      rcases hΓ _ hmem with ⟨Φ', Q', hEq, _, _, k, hk⟩ | hmem₂
      · injection hEq with hΦ hQ
        subst hΦ; subst hQ
        have hμ' : MetaRen ((fun | 0 => k | i + 1 => i) ∘ liftRen μ) (.ctxObj Φ Q :: Δ₁) Δ₂ :=
          (MetaRen.contract hk).comp (hμ.lift (.ctxObj Φ Q))
        have hcomp : ((fun | 0 => k | i + 1 => i) ∘ liftRen μ) ∘ Nat.succ = μ := by
          funext i; rfl
        have hres := compSeq_unbox_elim_gen hSig hbody hμ' (Γ₂ := Γ₂) (fun σ hσ ↦ by
          simp only [mem_renMetaCompCtx] at hσ
          rcases hσ with ⟨σ₀, hσ₀, rfl⟩
          rcases hΓ σ₀ hσ₀ with ⟨Φ₀, Q₀, rfl, hΦ₀, hQ₀, k₀, hk₀⟩ | h₂
          · left
            refine ⟨renMetaLFCtx Nat.succ Φ₀, renMetaAtom Nat.succ Q₀, rfl,
              hΦ₀.renMeta (MetaRen.weaken (.ctxObj Φ Q) Δ₁), ?_, k₀, ?_⟩
            · have := hQ₀.renMeta (MetaRen.weaken (.ctxObj Φ Q) Δ₁)
              change CanonAtom sig (.ctxObj Φ Q :: Δ₁) (renMetaLFCtx Nat.succ Φ₀).base
                (renMetaLFCtx Nat.succ Φ₀).skels (renMetaAtom Nat.succ Q₀)
              rwa [renMetaLFCtx_skels]
            · simpa [renMetaLFCtx_comp, renMetaAtom_comp, hcomp] using hk₀
          · right
            rw [renMetaCompType_comp, hcomp]
            exact h₂)
        simpa [renMetaCompType_comp, hcomp] using hres
      · refine .boxL hmem₂ ?_
        have hcomm : renMetaCompType (liftRen μ) (renMetaCompType Nat.succ τ₀) =
            renMetaCompType Nat.succ (renMetaCompType μ τ₀) := by
          rw [renMetaCompType_comp, renMetaCompType_comp]; rfl
        rw [← hcomm]
        refine compSeq_unbox_elim_gen hSig hbody (hμ.lift (.ctxObj Φ Q)) ?_
        intro σ hσ
        simp only [mem_renMetaCompCtx] at hσ
        rcases hσ with ⟨σ₀, hσ₀, rfl⟩
        rcases hΓ σ₀ hσ₀ with ⟨Φ₀, Q₀, rfl, hΦ₀, hQ₀, k₀, hk₀⟩ | h₂
        · left
          refine ⟨renMetaLFCtx Nat.succ Φ₀, renMetaAtom Nat.succ Q₀, rfl,
            hΦ₀.renMeta (MetaRen.weaken (.ctxObj Φ Q) Δ₁), ?_, k₀ + 1, ?_⟩
          · have := hQ₀.renMeta (MetaRen.weaken (.ctxObj Φ Q) Δ₁)
            change CanonAtom sig (.ctxObj Φ Q :: Δ₁) (renMetaLFCtx Nat.succ Φ₀).base
              (renMetaLFCtx Nat.succ Φ₀).skels (renMetaAtom Nat.succ Q₀)
            rwa [renMetaLFCtx_skels]
          · rw [MetaCtx.lookup_cons_succ, hk₀]
            simp only [Option.map_some, Option.some.injEq, shiftMetaType_eq, renMetaType_ctxObj,
              renMetaLFCtx_comp, renMetaAtom_comp]
            rfl
        · right
          rw [mem_renMetaCompCtx]
          refine ⟨renMetaCompType μ σ₀, h₂, ?_⟩
          rw [renMetaCompType_comp, renMetaCompType_comp]; rfl

/-- Strong unbox elimination (`main.tex:814`): a canonical boxed assumption `y : ⌈Φ ⊢ Q⌉` in `Γ`
can be moved to `X : (Φ ⊢ Q)` in `Δ` and dropped from `Γ`. -/
theorem compSeq_unbox_elim {sig : Signature} (hSig : ClosedSig sig)
    {Δ : MetaCtx} {Γ : CompCtx} {Φ : LFCtx} {Q : Atom} {τ : CompType}
    (hΦ : CanonLFCtx sig Δ Φ) (hQ : CanonAtom sig Δ Φ.base Φ.skels Q)
    (h : CompSeq sig Δ (.box Φ Q :: Γ) τ) :
    CompSeq sig (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ Γ) (renMetaCompType Nat.succ τ) := by
  refine compSeq_unbox_elim_gen hSig h (MetaRen.weaken (.ctxObj Φ Q) Δ) ?_
  intro σ hσ
  rcases List.mem_cons.mp hσ with rfl | hσ'
  · exact Or.inl ⟨Φ, Q, rfl, hΦ, hQ, 0, rfl⟩
  · exact Or.inr (by rw [mem_renMetaCompCtx]; exact ⟨σ, hσ', rfl⟩)

/-! ## Public Counterexamples to Literal Figure 1 Lemma 1(a) and 1(b) -/

/-- Canonical signature declaring a single dependent global constant `c₀ : Π x̂:a₀. a₁`. -/
@[expose] def sigPiConst : Signature where
  atomArity := fun _ ↦ []
  constTy := fun
    | 0 => some (.pi (.atom ⟨0, []⟩) (.atom ⟨1, []⟩))
    | _ => none

/-- `sigPiConst` is canonical (hence closed). -/
theorem canonSig_sigPiConst : CanonSig sigPiConst := by
  intro c A hc
  cases c with
  | zero =>
    injection hc with hc; subst hc
    exact ⟨trivial, trivial⟩
  | succ _ => exact nomatch hc

/-- **Public counterexample to literal Figure 1 Lemma 1(a)** (`main.tex:625, 713`):
in `LFSeqLit` (Figure 1 without signature left rule `ΠL^Σ`), the canonical signature `sigPiConst`
proves `·; · ⟹ c₀ : Π x̂:a₀. a₁` by `init^Σ`, yet `·; x̂:a₀ ⟹ M : a₁` has no derivation. -/
theorem counterexample_literal_lemma1_piR :
    CanonSig sigPiConst ∧
    LFSeqLit sigPiConst [] LFCtx.empty (.neut (.const 0))
      (.pi (.atom ⟨0, []⟩) (.atom ⟨1, []⟩)) ∧
    ¬ ∃ M, LFSeqLit sigPiConst [] (LFCtx.empty.cons ⟨.param, .atom ⟨0, []⟩⟩) M (.atom ⟨1, []⟩) := by
  refine ⟨canonSig_sigPiConst, .initSig rfl, ?_⟩
  rintro ⟨M, h⟩
  cases h with
  | initSig hc =>
    rename_i c
    cases c with
    | zero => simp [sigPiConst] at hc
    | succ _ => simp [sigPiConst] at hc
  | initPsi hl =>
    rename_i x
    cases x with
    | zero => rw [LFCtx.lookup_cons_zero] at hl; simp at hl
    | succ _ => rw [LFCtx.lookup_cons_succ, LFCtx.lookup_empty] at hl; simp at hl
  | piL hl =>
    rename_i x _ _ _ _ _ _
    cases x with
    | zero => rw [LFCtx.lookup_cons_zero] at hl; simp at hl
    | succ _ => rw [LFCtx.lookup_cons_succ, LFCtx.lookup_empty] at hl; simp at hl
  | impL hl =>
    rename_i x _ _ _ _ _ _
    cases x with
    | zero => rw [LFCtx.lookup_cons_zero] at hl; simp at hl
    | succ _ => rw [LFCtx.lookup_cons_succ, LFCtx.lookup_empty] at hl; simp at hl
  | reflect hu => simp at hu

/-- Canonical signature declaring a single implicational global constant `c₀ : a₀ → a₁`. -/
@[expose] def sigImpConst : Signature where
  atomArity := fun _ ↦ []
  constTy := fun
    | 0 => some (.imp (.atom ⟨0, []⟩) (.atom ⟨1, []⟩))
    | _ => none

/-- `sigImpConst` is canonical (hence closed). -/
theorem canonSig_sigImpConst : CanonSig sigImpConst := by
  intro c A hc
  cases c with
  | zero =>
    injection hc with hc; subst hc
    exact ⟨trivial, trivial⟩
  | succ _ => exact nomatch hc

/-- **Public counterexample to literal Figure 1 Lemma 1(b)** (`main.tex:625, 715`):
in `LFSeqLit` (Figure 1 without signature left rule `→L^Σ`), the canonical signature `sigImpConst`
proves `·; · ⟹ c₀ : a₀ → a₁` by `init^Σ`, yet `·; x:a₀ ⟹ M : a₁` has no derivation. -/
theorem counterexample_literal_lemma1_impR :
    CanonSig sigImpConst ∧
    LFSeqLit sigImpConst [] LFCtx.empty (.neut (.const 0))
      (.imp (.atom ⟨0, []⟩) (.atom ⟨1, []⟩)) ∧
    ¬ ∃ M, LFSeqLit sigImpConst [] (LFCtx.empty.cons ⟨.proof, .atom ⟨0, []⟩⟩) M (.atom ⟨1,
      []⟩) := by
  refine ⟨canonSig_sigImpConst, .initSig rfl, ?_⟩
  rintro ⟨M, h⟩
  cases h with
  | initSig hc =>
    rename_i c
    cases c with
    | zero => simp [sigImpConst] at hc
    | succ _ => simp [sigImpConst] at hc
  | initPsi hl =>
    rename_i x
    cases x with
    | zero => rw [LFCtx.lookup_cons_zero] at hl; simp [shiftLFType_eq] at hl
    | succ _ => rw [LFCtx.lookup_cons_succ, LFCtx.lookup_empty] at hl; simp at hl
  | piL hl =>
    rename_i x _ _ _ _ _ _
    cases x with
    | zero => rw [LFCtx.lookup_cons_zero] at hl; simp [shiftLFType_eq] at hl
    | succ _ => rw [LFCtx.lookup_cons_succ, LFCtx.lookup_empty] at hl; simp at hl
  | impL hl =>
    rename_i x _ _ _ _ _ _
    cases x with
    | zero => rw [LFCtx.lookup_cons_zero] at hl; simp [shiftLFType_eq] at hl
    | succ _ => rw [LFCtx.lookup_cons_succ, LFCtx.lookup_empty] at hl; simp at hl
  | reflect hu => simp at hu

end Papers.arxiv_2311_10439
