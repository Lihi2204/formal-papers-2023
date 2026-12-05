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
public import Papers.arxiv_2311_10439.Soundness
public import Papers.arxiv_2311_10439.Completeness

/-!
# Section 2.1 STLC Running Example and Joint Non-Vacuity Witnesses

This module encodes the simply-typed lambda-calculus (STLC) signature from Section 2.1
(`main.tex:284-408`) with genuine higher-order abstract syntax (`abs`, `beta`, `val/abs`), proves
its canonicality (`canonSig_stlcSig`), constructs concrete LF and computation-level focusing
derivations (including the `halts_step` multi-step expansion pattern from `main.tex:381` and
explicit `CompSeqTerm` proof terms), and provides joint non-degenerate non-vacuity witnesses for
**Lemma 1**, **Theorem 1 (Soundness)**, and **Theorem 2 (Completeness)**.
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Section 2.1 STLC Signature Encoding (`main.tex:296-352`) -/

/-- Atomic LF type `tp` (type family `0`). -/
@[expose] def stlcTp : Atom := ⟨0, []⟩

/-- Atomic LF type `term A` (type family `1`). -/
@[expose] def stlcTerm (A : Normal) : Atom := ⟨1, [A]⟩

/-- Atomic LF type `step A M N` (type family `2`). -/
@[expose] def stlcStep (A M N : Normal) : Atom := ⟨2, [A, M, N]⟩

/-- Atomic LF type `steps A M N` (type family `3`). -/
@[expose] def stlcSteps (A M N : Normal) : Atom := ⟨3, [A, M, N]⟩

/-- Atomic LF type `val A M` (type family `4`). -/
@[expose] def stlcVal (A M : Normal) : Atom := ⟨4, [A, M]⟩

/-- Atomic LF type `halts A M` (type family `5`). -/
@[expose] def stlcHalts (A M : Normal) : Atom := ⟨5, [A, M]⟩

/-- LF constant `b : tp` (`0`). -/
@[expose] def stlcB : Normal := .neut (.const 0)

/-- LF term `arr A B : tp` (`const 1`). -/
@[expose] def stlcArr (A B : Normal) : Normal :=
  .neut (.app (.app (.const 1) A) B)

/-- LF constant `c : term b` (`2`). -/
@[expose] def stlcC : Normal := .neut (.const 2)

/-- LF term `app A B M N : term B` (`const 3`). -/
@[expose] def stlcApp (A B M N : Normal) : Normal :=
  .neut (.app (.app (.app (.app (.const 3) A) B) M) N)

/-- LF term `abs A B F : term (arr A B)` (`const 4`, HOAS abstraction). -/
@[expose] def stlcAbs (A B F : Normal) : Normal :=
  .neut (.app (.app (.app (.const 4) A) B) F)

/-- Canonical LF signature of the simply-typed lambda-calculus from Section 2.1
(`main.tex:296-352`): type families `tp`, `term`, `step`, `steps`, `val`, `halts` and term
constants `b`, `arr`, `c`, `app`, `abs`, `beta`, `stepapp`, `id`, `sstep`, `val/c`, `val/abs`,
`halts/m`. -/
@[expose] def stlcSig : Signature where
  atomArity := fun
    | 0 => []
    | 1 => [.base]
    | 2 => [.base, .base, .base]
    | 3 => [.base, .base, .base]
    | 4 => [.base, .base]
    | 5 => [.base, .base]
    | _ => []
  constTy := fun
    | 0 => some (.atom stlcTp)
    | 1 => some (.imp (.atom stlcTp) (.imp (.atom stlcTp) (.atom stlcTp)))
    | 2 => some (.atom (stlcTerm stlcB))
    | 3 => some
        (.pi (.atom stlcTp)
          (.pi (.atom stlcTp)
            (.imp (.atom (stlcTerm (stlcArr (.neut (.var 1)) (.neut (.var 0)))))
              (.imp (.atom (stlcTerm (.neut (.var 1))))
                (.atom (stlcTerm (.neut (.var 0))))))))
    | 4 => some
        (.pi (.atom stlcTp)
          (.pi (.atom stlcTp)
            (.imp (.imp (.atom (stlcTerm (.neut (.var 1)))) (.atom (stlcTerm (.neut (.var 0)))))
              (.atom (stlcTerm (stlcArr (.neut (.var 1)) (.neut (.var 0))))))))
    | 5 => some
        (.pi (.atom stlcTp)
          (.pi (.atom stlcTp)
            (.pi (.imp (.atom (stlcTerm (.neut (.var 1)))) (.atom (stlcTerm (.neut (.var 0)))))
              (.pi (.atom (stlcTerm (.neut (.var 2))))
                (.atom (stlcStep (.neut (.var 2))
                  (stlcApp (.neut (.var 3)) (.neut (.var 2))
                    (stlcAbs (.neut (.var 3)) (.neut (.var 2))
                      (.lam (.neut (.app (.var 2) (.neut (.var 0))))))
                    (.neut (.var 0)))
                  (.neut (.app (.var 1) (.neut (.var 0))))))))))
    | 6 => some
        (.pi (.atom stlcTp)
          (.pi (.atom stlcTp)
            (.pi (.atom (stlcTerm (stlcArr (.neut (.var 1)) (.neut (.var 0)))))
              (.pi (.atom (stlcTerm (stlcArr (.neut (.var 2)) (.neut (.var 1)))))
                (.pi (.atom (stlcTerm (.neut (.var 3))))
                  (.imp (.atom (stlcStep (stlcArr (.neut (.var 4)) (.neut (.var 3)))
                      (.neut (.var 2)) (.neut (.var 1))))
                    (.atom (stlcStep (.neut (.var 3))
                      (stlcApp (.neut (.var 4)) (.neut (.var 3))
                        (.neut (.var 2)) (.neut (.var 0)))
                      (stlcApp (.neut (.var 4)) (.neut (.var 3))
                        (.neut (.var 1)) (.neut (.var 0)))))))))))
    | 7 => some
        (.pi (.atom stlcTp)
          (.pi (.atom (stlcTerm (.neut (.var 0))))
            (.atom (stlcSteps (.neut (.var 1)) (.neut (.var 0)) (.neut (.var 0))))))
    | 8 => some
        (.pi (.atom stlcTp)
          (.pi (.atom (stlcTerm (.neut (.var 0))))
            (.pi (.atom (stlcTerm (.neut (.var 1))))
              (.pi (.atom (stlcTerm (.neut (.var 2))))
                (.imp (.atom (stlcStep (.neut (.var 3)) (.neut (.var 2)) (.neut (.var 1))))
                  (.imp (.atom (stlcSteps (.neut (.var 3)) (.neut (.var 1)) (.neut (.var 0))))
                    (.atom (stlcSteps (.neut (.var 3)) (.neut (.var 2)) (.neut (.var 0))))))))))
    | 9 => some (.atom (stlcVal stlcB stlcC))
    | 10 => some
        (.pi (.atom stlcTp)
          (.pi (.atom stlcTp)
            (.pi (.imp (.atom (stlcTerm (.neut (.var 1)))) (.atom (stlcTerm (.neut (.var 0)))))
              (.atom (stlcVal (stlcArr (.neut (.var 2)) (.neut (.var 1)))
                (stlcAbs (.neut (.var 2)) (.neut (.var 1))
                  (.lam (.neut (.app (.var 1) (.neut (.var 0)))))))))))
    | 11 => some
        (.pi (.atom stlcTp)
          (.pi (.atom (stlcTerm (.neut (.var 0))))
            (.pi (.atom (stlcTerm (.neut (.var 1))))
              (.imp (.atom (stlcSteps (.neut (.var 2)) (.neut (.var 1)) (.neut (.var 0))))
                (.imp (.atom (stlcVal (.neut (.var 2)) (.neut (.var 0))))
                  (.atom (stlcHalts (.neut (.var 2)) (.neut (.var 1)))))))))
    | _ => none

private theorem canonNorm_stlcB {Δ : MetaCtx} {b : LFBase} {Γs : List SimpleTy} :
    CanonNorm stlcSig Δ b Γs stlcB .base :=
  .neut (CanonNeut.const (A := .atom stlcTp) rfl)

private theorem canonNorm_stlcC {Δ : MetaCtx} {b : LFBase} {Γs : List SimpleTy} :
    CanonNorm stlcSig Δ b Γs stlcC .base :=
  .neut (CanonNeut.const (A := .atom (stlcTerm stlcB)) rfl)

private theorem canonNorm_stlcArr {Δ : MetaCtx} {b : LFBase} {Γs : List SimpleTy}
    {A B : Normal}
    (hA : CanonNorm stlcSig Δ b Γs A .base) (hB : CanonNorm stlcSig Δ b Γs B .base) :
    CanonNorm stlcSig Δ b Γs (stlcArr A B) .base :=
  .neut (.app (.app (CanonNeut.const (c := 1)
    (A := .imp (.atom stlcTp) (.imp (.atom stlcTp) (.atom stlcTp))) rfl) hA) hB)

private theorem canonNorm_stlcAbs {Δ : MetaCtx} {b : LFBase} {Γs : List SimpleTy}
    {A B F : Normal}
    (hA : CanonNorm stlcSig Δ b Γs A .base) (hB : CanonNorm stlcSig Δ b Γs B .base)
    (hF : CanonNorm stlcSig Δ b Γs F (.arr .base .base)) :
    CanonNorm stlcSig Δ b Γs (stlcAbs A B F) .base :=
  .neut (.app (.app (.app (CanonNeut.const (c := 4)
    (A := .pi (.atom stlcTp) (.pi (.atom stlcTp)
      (.imp (.imp (.atom (stlcTerm (.neut (.var 1)))) (.atom (stlcTerm (.neut (.var 0)))))
        (.atom (stlcTerm (stlcArr (.neut (.var 1)) (.neut (.var 0)))))))) rfl) hA) hB) hF)

private theorem canonNorm_stlcApp {Δ : MetaCtx} {b : LFBase} {Γs : List SimpleTy}
    {A B M N : Normal}
    (hA : CanonNorm stlcSig Δ b Γs A .base) (hB : CanonNorm stlcSig Δ b Γs B .base)
    (hM : CanonNorm stlcSig Δ b Γs M .base) (hN : CanonNorm stlcSig Δ b Γs N .base) :
    CanonNorm stlcSig Δ b Γs (stlcApp A B M N) .base :=
  .neut (.app (.app (.app (.app (CanonNeut.const (c := 3)
    (A := .pi (.atom stlcTp) (.pi (.atom stlcTp)
      (.imp (.atom (stlcTerm (stlcArr (.neut (.var 1)) (.neut (.var 0)))))
        (.imp (.atom (stlcTerm (.neut (.var 1))))
          (.atom (stlcTerm (.neut (.var 0)))))))) rfl) hA) hB) hM) hN)

/-- The Section 2.1 STLC signature `stlcSig` is canonical (hence closed). -/
theorem canonSig_stlcSig : CanonSig stlcSig := by
  intro c A hc
  match c with
  | 0 => injection hc with hc; subst hc; trivial
  | 1 => injection hc with hc; subst hc; exact ⟨trivial, trivial, trivial⟩
  | 2 => injection hc with hc; subst hc; exact ⟨canonNorm_stlcB, trivial⟩
  | 3 =>
    injection hc with hc; subst hc
    exact ⟨trivial, trivial,
      ⟨canonNorm_stlcArr (.neut (.var rfl)) (.neut (.var rfl)), trivial⟩,
      ⟨.neut (.var rfl), trivial⟩, ⟨.neut (.var rfl), trivial⟩⟩
  | 4 =>
    injection hc with hc; subst hc
    exact ⟨trivial, trivial,
      ⟨⟨.neut (.var rfl), trivial⟩, ⟨.neut (.var rfl), trivial⟩⟩,
      ⟨canonNorm_stlcArr (.neut (.var rfl)) (.neut (.var rfl)), trivial⟩⟩
  | 5 =>
    injection hc with hc; subst hc
    refine ⟨trivial, trivial, ⟨⟨.neut (.var rfl), trivial⟩, ⟨.neut (.var rfl), trivial⟩⟩,
      ⟨.neut (.var rfl), trivial⟩, ?_⟩
    exact ⟨.neut (.var rfl),
      canonNorm_stlcApp (.neut (.var rfl)) (.neut (.var rfl))
        (canonNorm_stlcAbs (.neut (.var rfl)) (.neut (.var rfl))
          (.lam (.neut (.app (.var rfl) (.neut (.var rfl))))))
        (.neut (.var rfl)),
      .neut (.app (.var rfl) (.neut (.var rfl))), trivial⟩
  | 6 =>
    injection hc with hc; subst hc
    refine ⟨trivial, trivial,
      ⟨canonNorm_stlcArr (.neut (.var rfl)) (.neut (.var rfl)), trivial⟩,
      ⟨canonNorm_stlcArr (.neut (.var rfl)) (.neut (.var rfl)), trivial⟩,
      ⟨.neut (.var rfl), trivial⟩, ?_, ?_⟩
    · exact ⟨canonNorm_stlcArr (.neut (.var rfl)) (.neut (.var rfl)),
        .neut (.var rfl), .neut (.var rfl), trivial⟩
    · exact ⟨.neut (.var rfl),
        canonNorm_stlcApp (.neut (.var rfl)) (.neut (.var rfl))
          (.neut (.var rfl)) (.neut (.var rfl)),
        canonNorm_stlcApp (.neut (.var rfl)) (.neut (.var rfl))
          (.neut (.var rfl)) (.neut (.var rfl)), trivial⟩
  | 7 =>
    injection hc with hc; subst hc
    exact ⟨trivial, ⟨.neut (.var rfl), trivial⟩,
      ⟨.neut (.var rfl), .neut (.var rfl), .neut (.var rfl), trivial⟩⟩
  | 8 =>
    injection hc with hc; subst hc
    refine ⟨trivial, ⟨.neut (.var rfl), trivial⟩, ⟨.neut (.var rfl), trivial⟩,
      ⟨.neut (.var rfl), trivial⟩, ?_, ?_, ?_⟩
    · exact ⟨.neut (.var rfl), .neut (.var rfl), .neut (.var rfl), trivial⟩
    · exact ⟨.neut (.var rfl), .neut (.var rfl), .neut (.var rfl), trivial⟩
    · exact ⟨.neut (.var rfl), .neut (.var rfl), .neut (.var rfl), trivial⟩
  | 9 =>
    injection hc with hc; subst hc
    exact ⟨canonNorm_stlcB, canonNorm_stlcC, trivial⟩
  | 10 =>
    injection hc with hc; subst hc
    refine ⟨trivial, trivial, ⟨⟨.neut (.var rfl), trivial⟩, ⟨.neut (.var rfl), trivial⟩⟩, ?_⟩
    exact ⟨canonNorm_stlcArr (.neut (.var rfl)) (.neut (.var rfl)),
      canonNorm_stlcAbs (.neut (.var rfl)) (.neut (.var rfl))
        (.lam (.neut (.app (.var rfl) (.neut (.var rfl))))), trivial⟩
  | 11 =>
    injection hc with hc; subst hc
    refine ⟨trivial, ⟨.neut (.var rfl), trivial⟩, ⟨.neut (.var rfl), trivial⟩, ?_, ?_, ?_⟩
    · exact ⟨.neut (.var rfl), .neut (.var rfl), .neut (.var rfl), trivial⟩
    · exact ⟨.neut (.var rfl), .neut (.var rfl), trivial⟩
    · exact ⟨.neut (.var rfl), .neut (.var rfl), trivial⟩
  | n + 12 => exact nomatch hc

/-! ## Concrete STLC Derivations (LF and Computation Level) -/

/-- Closed STLC identity abstraction `abs b b (λ x. x) : term (arr b b)`. -/
@[expose] def stlcIdTerm : Normal :=
  stlcAbs stlcB stlcB (.lam (.neut (.var 0)))

/-- Closed STLC redex `app b b (abs b b (λ x. x)) c : term b`. -/
@[expose] def stlcIdRedex : Normal :=
  stlcApp stlcB stlcB stlcIdTerm stlcC

/-- Closed LF proof that `b : tp` checks in the empty context. -/
theorem stlcCheck_b : LFCheck stlcSig [] LFCtx.empty stlcB (.atom stlcTp) :=
  .neut (.const (c := 0) rfl)

/-- Closed LF proof that `c : term b` checks in the empty context. -/
theorem stlcCheck_c : LFCheck stlcSig [] LFCtx.empty stlcC (.atom (stlcTerm stlcB)) :=
  .neut (.const (c := 2) rfl)

/-- Closed LF proof that `λ x : term b. x` checks at `term b → term b`. -/
theorem stlcCheck_idLam :
    LFCheck stlcSig [] LFCtx.empty (.lam (.neut (.var 0)))
      (.imp (.atom (stlcTerm stlcB)) (.atom (stlcTerm stlcB))) :=
  .lam_imp (.neut (.var rfl))

private theorem lfInfer_pi_eq {sig : Signature} {Δ : MetaCtx} {Ψ : LFCtx}
    {r : Neutral} {A B B' : LFType} {m : Normal}
    (hr : LFInfer sig Δ Ψ r (.pi A B)) (hm : LFCheck sig Δ Ψ m A)
    (heq : hsubstType A.erase 0 m B = B') :
    LFInfer sig Δ Ψ (.app r m) B' :=
  heq ▸ .app_pi hr hm

private theorem lfFocSpine_piL_eq {sig : Signature} {Δ : MetaCtx} {Ψ : LFCtx}
    {r r_out : Neutral} {A B B' : LFType} {m : Normal} {P : Atom}
    (hm : LFCheck sig Δ Ψ m A)
    (heq : hsubstType A.erase 0 m B = B')
    (hsp : LFFocSpine sig Δ Ψ (.app r m) B' r_out P) :
    LFFocSpine sig Δ Ψ r (.pi A B) r_out P :=
  .piL hm (heq.symm ▸ hsp)

/-- Closed LF proof that `(λ x : term b. x) c` checks at `term b`. -/
theorem stlcCheck_idRedex :
    LFCheck stlcSig [] LFCtx.empty stlcIdRedex (.atom (stlcTerm stlcB)) := by
  have habs1 : LFInfer stlcSig [] LFCtx.empty (.app (.const 4) stlcB)
      (.pi (.atom stlcTp)
        (.imp (.imp (.atom (stlcTerm stlcB)) (.atom (stlcTerm (.neut (.var 0)))))
          (.atom (stlcTerm (stlcArr stlcB (.neut (.var 0))))))) :=
    lfInfer_pi_eq (.const (c := 4) rfl) stlcCheck_b (by
      simp [hsubstNorm, hsubstNeut, renLFNorm, renLFNeut, stlcTp, stlcTerm, stlcArr, stlcB])
  have habs2 : LFInfer stlcSig [] LFCtx.empty (.app (.app (.const 4) stlcB) stlcB)
      (.imp (.imp (.atom (stlcTerm stlcB)) (.atom (stlcTerm stlcB)))
        (.atom (stlcTerm (stlcArr stlcB stlcB)))) :=
    lfInfer_pi_eq habs1 stlcCheck_b (by
      simp [hsubstNorm, hsubstNeut, stlcTerm, stlcArr, stlcB])
  have habs : LFCheck stlcSig [] LFCtx.empty stlcIdTerm
      (.atom (stlcTerm (stlcArr stlcB stlcB))) :=
    .neut (.app_imp habs2 stlcCheck_idLam)
  have happ1 : LFInfer stlcSig [] LFCtx.empty (.app (.const 3) stlcB)
      (.pi (.atom stlcTp)
        (.imp (.atom (stlcTerm (stlcArr stlcB (.neut (.var 0)))))
          (.imp (.atom (stlcTerm stlcB)) (.atom (stlcTerm (.neut (.var 0))))))) :=
    lfInfer_pi_eq (.const (c := 3) rfl) stlcCheck_b (by
      simp [hsubstNorm, hsubstNeut, renLFNorm, renLFNeut, stlcTp, stlcTerm, stlcArr, stlcB])
  have happ2 : LFInfer stlcSig [] LFCtx.empty (.app (.app (.const 3) stlcB) stlcB)
      (.imp (.atom (stlcTerm (stlcArr stlcB stlcB)))
        (.imp (.atom (stlcTerm stlcB)) (.atom (stlcTerm stlcB)))) :=
    lfInfer_pi_eq happ1 stlcCheck_b (by
      simp [hsubstNorm, hsubstNeut, stlcTerm, stlcArr, stlcB])
  exact .neut (.app_imp (.app_imp happ2 habs) stlcCheck_c)

private theorem stlc_sstep_unif {Δ : MetaCtx} {Ψ : LFCtx}
    {A M M' M'' S MS : Normal}
    (hAc : ∀ ρ, renLFNorm ρ A = A) (hMc : ∀ ρ, renLFNorm ρ M = M)
    (hM'c : ∀ ρ, renLFNorm ρ M' = M')
    (hA : LFCheck stlcSig Δ Ψ A (.atom stlcTp))
    (hM : LFCheck stlcSig Δ Ψ M (.atom (stlcTerm A)))
    (hM' : LFCheck stlcSig Δ Ψ M' (.atom (stlcTerm A)))
    (hM'' : LFCheck stlcSig Δ Ψ M'' (.atom (stlcTerm A)))
    (hS : LFUnif stlcSig Δ Ψ S (.atom (stlcStep A M M')))
    (hMS : LFUnif stlcSig Δ Ψ MS (.atom (stlcSteps A M' M''))) :
    LFUnif stlcSig Δ Ψ
      (.neut (.app (.app (.app (.app (.app (.app (.const 8) A) M) M') M'') S) MS))
      (.atom (stlcSteps A M M'')) := by
  apply LFUnif.transitionSig (c := 8) rfl
  apply lfFocSpine_piL_eq hA (B' :=
    .pi (.atom (stlcTerm A))
      (.pi (.atom (stlcTerm A))
        (.pi (.atom (stlcTerm A))
          (.imp (.atom (stlcStep A (.neut (.var 2)) (.neut (.var 1))))
            (.imp (.atom (stlcSteps A (.neut (.var 1)) (.neut (.var 0))))
              (.atom (stlcSteps A (.neut (.var 2)) (.neut (.var 0))))))))) (by
    simp [hsubstNorm, hsubstNeut, stlcTerm, stlcStep, stlcSteps, hAc])
  apply lfFocSpine_piL_eq hM (B' :=
    .pi (.atom (stlcTerm A))
      (.pi (.atom (stlcTerm A))
        (.imp (.atom (stlcStep A M (.neut (.var 1))))
          (.imp (.atom (stlcSteps A (.neut (.var 1)) (.neut (.var 0))))
            (.atom (stlcSteps A M (.neut (.var 0)))))))) (by
    have hAsub : ∀ k, hsubstNorm .base k M A = A :=
      fun k ↦ by simpa [hAc] using hsubstNorm_shiftAt .base k M A
    simp [hsubstNorm, hsubstNeut, stlcTerm, stlcStep, stlcSteps, hMc, hAsub])
  apply lfFocSpine_piL_eq hM' (B' :=
    .pi (.atom (stlcTerm A))
      (.imp (.atom (stlcStep A M M'))
        (.imp (.atom (stlcSteps A M' (.neut (.var 0))))
          (.atom (stlcSteps A M (.neut (.var 0))))))) (by
    have hAsub : ∀ k, hsubstNorm .base k M' A = A :=
      fun k ↦ by simpa [hAc] using hsubstNorm_shiftAt .base k M' A
    have hMsub : ∀ k, hsubstNorm .base k M' M = M :=
      fun k ↦ by simpa [hMc] using hsubstNorm_shiftAt .base k M' M
    simp [hsubstNorm, hsubstNeut, stlcTerm, stlcStep, stlcSteps, hM'c, hAsub, hMsub])
  apply lfFocSpine_piL_eq hM'' (B' :=
    .imp (.atom (stlcStep A M M'))
      (.imp (.atom (stlcSteps A M' M'')) (.atom (stlcSteps A M M'')))) (by
    have hA0 : hsubstNorm .base 0 M'' A = A := by
      simpa [hAc] using hsubstNorm_shiftAt .base 0 M'' A
    have hM0 : hsubstNorm .base 0 M'' M = M := by
      simpa [hMc] using hsubstNorm_shiftAt .base 0 M'' M
    have hM'0 : hsubstNorm .base 0 M'' M' = M' := by
      simpa [hM'c] using hsubstNorm_shiftAt .base 0 M'' M'
    simp [hsubstNorm, hsubstNeut, stlcStep, stlcSteps, hA0, hM0, hM'0])
  exact .impL hS (.impL hMS .init)

private theorem stlc_halts_unif {Δ : MetaCtx} {Ψ : LFCtx}
    {A M M' MS V : Normal}
    (hAc : ∀ ρ, renLFNorm ρ A = A) (hMc : ∀ ρ, renLFNorm ρ M = M)
    (hA : LFCheck stlcSig Δ Ψ A (.atom stlcTp))
    (hM : LFCheck stlcSig Δ Ψ M (.atom (stlcTerm A)))
    (hM' : LFCheck stlcSig Δ Ψ M' (.atom (stlcTerm A)))
    (hMS : LFUnif stlcSig Δ Ψ MS (.atom (stlcSteps A M M')))
    (hV : LFUnif stlcSig Δ Ψ V (.atom (stlcVal A M'))) :
    LFUnif stlcSig Δ Ψ
      (.neut (.app (.app (.app (.app (.app (.const 11) A) M) M') MS) V))
      (.atom (stlcHalts A M)) := by
  apply LFUnif.transitionSig (c := 11) rfl
  apply lfFocSpine_piL_eq hA (B' :=
    .pi (.atom (stlcTerm A))
      (.pi (.atom (stlcTerm A))
        (.imp (.atom (stlcSteps A (.neut (.var 1)) (.neut (.var 0))))
          (.imp (.atom (stlcVal A (.neut (.var 0))))
            (.atom (stlcHalts A (.neut (.var 1)))))))) (by
    simp [hsubstNorm, hsubstNeut, stlcTerm, stlcSteps, stlcVal, stlcHalts, hAc])
  apply lfFocSpine_piL_eq hM (B' :=
    .pi (.atom (stlcTerm A))
      (.imp (.atom (stlcSteps A M (.neut (.var 0))))
        (.imp (.atom (stlcVal A (.neut (.var 0)))) (.atom (stlcHalts A M))))) (by
    have hAsub : ∀ k, hsubstNorm .base k M A = A :=
      fun k ↦ by simpa [hAc] using hsubstNorm_shiftAt .base k M A
    simp [hsubstNorm, hsubstNeut, stlcTerm, stlcSteps, stlcVal, stlcHalts, hMc, hAsub])
  apply lfFocSpine_piL_eq hM' (B' :=
    .imp (.atom (stlcSteps A M M'))
      (.imp (.atom (stlcVal A M')) (.atom (stlcHalts A M)))) (by
    have hA0 : hsubstNorm .base 0 M' A = A := by
      simpa [hAc] using hsubstNorm_shiftAt .base 0 M' A
    have hM0 : hsubstNorm .base 0 M' M = M := by
      simpa [hMc] using hsubstNorm_shiftAt .base 0 M' M
    simp [hsubstNorm, hsubstNeut, stlcSteps, stlcVal, stlcHalts, hA0, hM0])
  exact .impL hMS (.impL hV .init)

/-- Concrete focused LF derivation in `stlcSig`: `(λ x : b. x) c` halts via one β-step
(`halts/m b redex c (sstep b redex c c (beta b b (λ x. x) c) (id b c)) val/c`). -/
theorem stlc_beta_id_halts :
    ∃ M, LFUnif stlcSig [] LFCtx.empty M (.atom (stlcHalts stlcB stlcIdRedex)) := by
  have hbeta : LFUnif stlcSig [] LFCtx.empty
      (.neut (.app (.app (.app (.app (.const 5) stlcB) stlcB) (.lam (.neut (.var 0)))) stlcC))
      (.atom (stlcStep stlcB stlcIdRedex stlcC)) := by
    apply LFUnif.transitionSig (c := 5) rfl
    apply lfFocSpine_piL_eq stlcCheck_b (B' := _) rfl
    apply lfFocSpine_piL_eq stlcCheck_b (B' :=
      .pi (.imp (.atom (stlcTerm stlcB)) (.atom (stlcTerm stlcB)))
        (.pi (.atom (stlcTerm stlcB))
          (.atom (stlcStep stlcB
            (stlcApp stlcB stlcB
              (stlcAbs stlcB stlcB (.lam (.neut (.app (.var 2) (.neut (.var 0))))))
              (.neut (.var 0)))
            (.neut (.app (.var 1) (.neut (.var 0)))))))) (by
      simp [hsubstNorm, hsubstNeut, renLFNorm, renLFNeut,
        stlcTerm, stlcStep, stlcApp, stlcAbs, stlcB])
    apply lfFocSpine_piL_eq stlcCheck_idLam (B' :=
      .pi (.atom (stlcTerm stlcB))
        (.atom (stlcStep stlcB
          (stlcApp stlcB stlcB stlcIdTerm (.neut (.var 0)))
          (.neut (.var 0))))) (by
      simp [hsubstNorm, hsubstNeut, renLFNorm, renLFNeut,
        stlcTerm, stlcStep, stlcApp, stlcAbs, stlcB, stlcIdTerm])
    apply lfFocSpine_piL_eq stlcCheck_c (B' := .atom (stlcStep stlcB stlcIdRedex stlcC)) (by
      simp [hsubstNorm, hsubstNeut, renLFNorm, renLFNeut,
        stlcStep, stlcApp, stlcAbs, stlcB, stlcC, stlcIdTerm, stlcIdRedex])
    exact .init
  have hid : LFUnif stlcSig [] LFCtx.empty
      (.neut (.app (.app (.const 7) stlcB) stlcC))
      (.atom (stlcSteps stlcB stlcC stlcC)) := by
    apply LFUnif.transitionSig (c := 7) rfl
    apply lfFocSpine_piL_eq stlcCheck_b (B' :=
      .pi (.atom (stlcTerm stlcB))
        (.atom (stlcSteps stlcB (.neut (.var 0)) (.neut (.var 0))))) (by
      simp [hsubstNorm, hsubstNeut, renLFNorm, renLFNeut, stlcTerm, stlcSteps, stlcB])
    apply lfFocSpine_piL_eq stlcCheck_c (B' := .atom (stlcSteps stlcB stlcC stlcC)) (by
      simp [hsubstNorm, hsubstNeut, stlcSteps, stlcB, stlcC])
    exact .init
  have hRedexClosed : ∀ ρ, renLFNorm ρ stlcIdRedex = stlcIdRedex := by
    intro ρ
    simp [stlcIdRedex, stlcIdTerm, stlcApp, stlcAbs, stlcB, stlcC, renLFNorm, renLFNeut]
  have hsteps := stlc_sstep_unif (fun _ ↦ rfl) hRedexClosed (fun _ ↦ rfl)
    stlcCheck_b stlcCheck_idRedex stlcCheck_c stlcCheck_c hbeta hid
  have hval : LFUnif stlcSig [] LFCtx.empty (.neut (.const 9)) (.atom (stlcVal stlcB stlcC)) :=
    .transitionSig (c := 9) rfl .init
  exact ⟨_, stlc_halts_unif (fun _ ↦ rfl) hRedexClosed
    stlcCheck_b stlcCheck_idRedex stlcCheck_c hsteps hval⟩

/-- Computation-level type encoding the multi-step halting closure lemma (`main.tex:381` pattern):
`Π^□ A : (· ⊢ tp). Π^□ M : (· ⊢ term A). Π^□ M' : (· ⊢ term A). Π^□ N : (· ⊢ term A).
  [· ⊢ step A M M'] → [· ⊢ steps A M' N] → [· ⊢ val A N] → [· ⊢ halts A M]`. -/
@[expose] def stlcHaltsStepTy : CompType :=
  .piBox (.ctxObj LFCtx.empty stlcTp)
    (.piBox (.ctxObj LFCtx.empty (stlcTerm (.neut (.mvar 0 .empty))))
      (.piBox (.ctxObj LFCtx.empty (stlcTerm (.neut (.mvar 1 .empty))))
        (.piBox (.ctxObj LFCtx.empty (stlcTerm (.neut (.mvar 2 .empty))))
          (.arr (.box LFCtx.empty
              (stlcStep (.neut (.mvar 3 .empty)) (.neut (.mvar 2 .empty)) (.neut (.mvar 1 .empty))))
            (.arr (.box LFCtx.empty
                (stlcSteps (.neut (.mvar 3 .empty))
                  (.neut (.mvar 1 .empty)) (.neut (.mvar 0 .empty))))
              (.arr (.box LFCtx.empty (stlcVal (.neut (.mvar 3 .empty)) (.neut (.mvar 0 .empty))))
                (.box LFCtx.empty
                  (stlcHalts (.neut (.mvar 3 .empty)) (.neut (.mvar 2 .empty))))))))))

/-- `stlcHaltsStepTy` is canonical in `stlcSig` under the empty meta-context. -/
theorem canonCompType_stlcHaltsStepTy : CanonCompType stlcSig [] stlcHaltsStepTy := by
  refine ⟨⟨⟨trivial, trivial⟩, trivial⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨.neut (.mvar (u := 0) rfl .empty), trivial⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨.neut (.mvar (u := 1) rfl .empty), trivial⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨.neut (.mvar (u := 2) rfl .empty), trivial⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨.neut (.mvar (u := 3) rfl .empty),
      .neut (.mvar (u := 2) rfl .empty), .neut (.mvar (u := 1) rfl .empty), trivial⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨.neut (.mvar (u := 3) rfl .empty),
      .neut (.mvar (u := 1) rfl .empty), .neut (.mvar (u := 0) rfl .empty), trivial⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, ⟨.neut (.mvar (u := 3) rfl .empty),
      .neut (.mvar (u := 0) rfl .empty), trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨.neut (.mvar (u := 3) rfl .empty),
      .neut (.mvar (u := 2) rfl .empty), trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem lfCheck_mvar_empty {sig : Signature} {Δ : MetaCtx} {u : Nat} {P : Atom}
    (hu : MetaCtx.lookup Δ u = some (.ctxObj LFCtx.empty P))
    (hP : applySubstAtom LFCtx.empty .empty P = P) :
    LFCheck sig Δ LFCtx.empty (.neut (.mvar u .empty)) (.atom P) :=
  .neut (hP ▸ LFInfer.mvar hu .empty)

/-- Concrete computation-level focusing derivation of `stlcHaltsStepTy` (`CompUnifR`), exercising
`piBoxR`, `impR`, `leftToRight`, `boxL`, `level`, `transitionSig`, `transitionDelta`, `piL`,
and `impL`. -/
theorem stlc_haltsStep_unifR : CompUnifR stlcSig [] [] stlcHaltsStepTy := by
  apply CompUnifR.piBoxR
  apply CompUnifR.piBoxR
  apply CompUnifR.piBoxR
  apply CompUnifR.piBoxR
  apply CompUnifR.impR
  apply CompUnifR.impR
  apply CompUnifR.impR
  apply CompUnifR.leftToRight
  apply CompUnifL.boxL
  apply CompUnifL.boxL
  apply CompUnifL.boxL
  simp only [shiftMetaLFCtx_empty, shiftMetaAtom_mk, renMetaLFCtx_empty, renMetaAtom_mk,
    renMetaNorm, renMetaNeut, renMetaSubst, renMetaCompCtx_nil, stlcHalts, stlcStep, stlcSteps,
    stlcVal, List.map_nil, List.map_cons]
  let Δs : MetaCtx :=
    [.ctxObj LFCtx.empty (stlcStep (.neut (.mvar 5 .empty))
        (.neut (.mvar 4 .empty)) (.neut (.mvar 3 .empty))),
     .ctxObj LFCtx.empty (stlcSteps (.neut (.mvar 4 .empty))
        (.neut (.mvar 2 .empty)) (.neut (.mvar 1 .empty))),
     .ctxObj LFCtx.empty (stlcVal (.neut (.mvar 3 .empty)) (.neut (.mvar 0 .empty))),
     .ctxObj LFCtx.empty (stlcTerm (.neut (.mvar 2 .empty))),
     .ctxObj LFCtx.empty (stlcTerm (.neut (.mvar 1 .empty))),
     .ctxObj LFCtx.empty (stlcTerm (.neut (.mvar 0 .empty))),
     .ctxObj LFCtx.empty stlcTp]
  have hA : LFCheck stlcSig Δs LFCtx.empty (.neut (.mvar 6 .empty)) (.atom stlcTp) :=
    lfCheck_mvar_empty (u := 6) rfl (by simp [stlcTp])
  have hM : LFCheck stlcSig Δs LFCtx.empty (.neut (.mvar 5 .empty))
      (.atom (stlcTerm (.neut (.mvar 6 .empty)))) :=
    lfCheck_mvar_empty (u := 5) rfl (by
      simp [simulSubstNorm, simulSubstNeut, simulSubstSubst, stlcTerm])
  have hM' : LFCheck stlcSig Δs LFCtx.empty (.neut (.mvar 4 .empty))
      (.atom (stlcTerm (.neut (.mvar 6 .empty)))) :=
    lfCheck_mvar_empty (u := 4) rfl (by
      simp [simulSubstNorm, simulSubstNeut, simulSubstSubst, stlcTerm])
  have hN : LFCheck stlcSig Δs LFCtx.empty (.neut (.mvar 3 .empty))
      (.atom (stlcTerm (.neut (.mvar 6 .empty)))) :=
    lfCheck_mvar_empty (u := 3) rfl (by
      simp [simulSubstNorm, simulSubstNeut, simulSubstSubst, stlcTerm])
  have hStep : LFUnif stlcSig Δs LFCtx.empty (.neut (.mvar 0 .empty))
      (.atom (stlcStep (.neut (.mvar 6 .empty))
        (.neut (.mvar 5 .empty)) (.neut (.mvar 4 .empty)))) :=
    .transitionDelta (u := 0) rfl (.ctxObj .empty (by
      simp [simulSubstNorm, simulSubstNeut, simulSubstSubst,
        renMetaNorm, renMetaNeut, renMetaSubst, stlcStep]))
  have hSteps : LFUnif stlcSig Δs LFCtx.empty (.neut (.mvar 1 .empty))
      (.atom (stlcSteps (.neut (.mvar 6 .empty))
        (.neut (.mvar 4 .empty)) (.neut (.mvar 3 .empty)))) :=
    .transitionDelta (u := 1) rfl (.ctxObj .empty (by
      simp [simulSubstNorm, simulSubstNeut, simulSubstSubst,
        renMetaNorm, renMetaNeut, renMetaSubst, stlcSteps]))
  have hVal : LFUnif stlcSig Δs LFCtx.empty (.neut (.mvar 2 .empty))
      (.atom (stlcVal (.neut (.mvar 6 .empty)) (.neut (.mvar 3 .empty)))) :=
    .transitionDelta (u := 2) rfl (.ctxObj .empty (by
      simp [simulSubstNorm, simulSubstNeut, simulSubstSubst,
        renMetaNorm, renMetaNeut, renMetaSubst, stlcVal]))
  have hAllSteps := stlc_sstep_unif (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hA hM hM' hN hStep hSteps
  exact .level (stlc_halts_unif (fun _ ↦ rfl) (fun _ ↦ rfl) hA hM hN hAllSteps hVal)

/-- Concrete Figure 2 Beluga proof term witnessing `stlcHaltsStepTy`, extracted directly via
Soundness (Theorem 1e + `compSeq_iff_exists_term`). -/
theorem stlc_haltsStep_seqTerm :
    ∃ E : CompExpr, CompSeqTerm stlcSig [] [] E stlcHaltsStepTy :=
  soundness_comp_unifR_term canonSig_stlcSig.toClosedSig stlc_haltsStep_unifR

/-- Computation-level hypothesis `∀^□ A : tp. ∀^□ M : term A. [· ⊢ val A M] → [· ⊢ halts A M]`. -/
@[expose] def stlcValToHaltsTy : CompType :=
  .piBox (.ctxObj LFCtx.empty stlcTp)
    (.piBox (.ctxObj LFCtx.empty (stlcTerm (.neut (.mvar 0 .empty))))
      (.arr (.box LFCtx.empty (stlcVal (.neut (.mvar 1 .empty)) (.neut (.mvar 0 .empty))))
        (.box LFCtx.empty (stlcHalts (.neut (.mvar 1 .empty)) (.neut (.mvar 0 .empty))))))

/-- Concrete computation-level focusing derivation (`CompFocus`) exercising `piBoxL`, `impL`,
`blur`, `boxL`, `shift`, `level`, and `transitionDelta` on `stlcSig`. -/
theorem stlc_valToHalts_focus :
    CompFocus stlcSig [] [stlcValToHaltsTy] stlcValToHaltsTy LFCtx.empty (stlcHalts stlcB stlcC)
      := by
  have hCb : MetaCheck stlcSig [] (.ctxObj LFCtx.empty.eraseCtx (.const 0))
      (.ctxObj LFCtx.empty stlcTp) :=
    .ctxObj rfl (.const (c := 0) rfl)
  have hCc : MetaCheck stlcSig [] (.ctxObj LFCtx.empty.eraseCtx (.const 2))
      (.ctxObj LFCtx.empty (stlcTerm stlcB)) :=
    .ctxObj rfl (.const (c := 2) rfl)
  have hValR : CompUnifR stlcSig [] [stlcValToHaltsTy]
      (.box LFCtx.empty (stlcVal stlcB stlcC)) :=
    .leftToRight (.shift rfl (.level (.transitionSig (c := 9) rfl .init)))
  have hBlur : CompFocus stlcSig [] [stlcValToHaltsTy]
      (.box LFCtx.empty (stlcHalts stlcB stlcC)) LFCtx.empty (stlcHalts stlcB stlcC) :=
    .blur (.boxL (.shift rfl (.level (.transitionDelta (u := 0) rfl (.ctxObj .empty (by
      simp [simulSubstNorm, simulSubstNeut, renMetaNorm, renMetaNeut,
        stlcHalts, stlcB, stlcC]))))))
  have hstep1 : applyMetaSubst (.ctxObj LFCtx.empty.eraseCtx (.const 0))
      (.ctxObj LFCtx.empty stlcTp)
      (.piBox (.ctxObj LFCtx.empty (stlcTerm (.neut (.mvar 0 .empty))))
        (.arr (.box LFCtx.empty (stlcVal (.neut (.mvar 1 .empty)) (.neut (.mvar 0 .empty))))
          (.box LFCtx.empty (stlcHalts (.neut (.mvar 1 .empty)) (.neut (.mvar 0 .empty)))))) =
      .piBox (.ctxObj LFCtx.empty (stlcTerm stlcB))
        (.arr (.box LFCtx.empty (stlcVal stlcB (.neut (.mvar 0 .empty))))
          (.box LFCtx.empty (stlcHalts stlcB (.neut (.mvar 0 .empty))))) := by
    simp [applyMetaSubst_eq, metaSubstNorm, metaSubstNeut, metaSubstSubst,
      simulSubstNorm, simulSubstNeut, renMetaNeut, stlcTerm, stlcVal, stlcHalts, stlcB]
  have hstep2 : applyMetaSubst (.ctxObj LFCtx.empty.eraseCtx (.const 2))
      (.ctxObj LFCtx.empty (stlcTerm stlcB))
      (.arr (.box LFCtx.empty (stlcVal stlcB (.neut (.mvar 0 .empty))))
        (.box LFCtx.empty (stlcHalts stlcB (.neut (.mvar 0 .empty))))) =
      .arr (.box LFCtx.empty (stlcVal stlcB stlcC))
        (.box LFCtx.empty (stlcHalts stlcB stlcC)) := by
    simp [applyMetaSubst_eq, metaSubstNorm, metaSubstNeut,
      simulSubstNorm, simulSubstNeut, stlcVal, stlcHalts, stlcB, stlcC]
  exact .piBoxL hCb (hstep1.symm ▸ .piBoxL hCc (hstep2.symm ▸ .impL hValR hBlur))

/-! ## Joint Non-Degenerate Non-Vacuity Witnesses (Lemma 1, Theorem 1, Theorem 2) -/

/-- Joint non-vacuity witness for **Lemma 1 (a)–(e)** (`Invertibility.lean`) on the canonical
non-empty STLC signature `stlcSig` with non-empty LF/meta/computation contexts. -/
theorem nonvacuity_lemma1 :
    let Ψ_pi := LFCtx.empty.cons ⟨.param, .atom stlcTp⟩
    let Ψ_imp := LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩
    let Γ_box : CompCtx := [.box LFCtx.empty (stlcVal stlcB stlcC)]
    (∃ M, LFSeq stlcSig [] LFCtx.empty (.lam M) (.pi (.atom stlcTp) (.atom stlcTp)) ∧
      LFSeq stlcSig [] Ψ_pi M (.atom stlcTp)) ∧
    (∃ M, LFSeq stlcSig [] LFCtx.empty (.lam M)
        (.imp (.atom (stlcVal stlcB stlcC)) (.atom (stlcVal stlcB stlcC))) ∧
      LFSeq stlcSig [] Ψ_imp M (shiftLFType 1 (.atom (stlcVal stlcB stlcC)))) ∧
    (CompSeq stlcSig [] [] stlcHaltsStepTy ∧
      CompSeq stlcSig [.ctxObj LFCtx.empty stlcTp] []
        (match stlcHaltsStepTy with | .piBox _ τ => τ | τ => τ)) ∧
    (CompSeq stlcSig [] []
        (.arr (.box LFCtx.empty (stlcVal stlcB stlcC))
          (.box LFCtx.empty (stlcVal stlcB stlcC))) ∧
      CompSeq stlcSig [] Γ_box (.box LFCtx.empty (stlcVal stlcB stlcC))) ∧
    (CompSeq stlcSig [.ctxObj LFCtx.empty (stlcVal stlcB stlcC)]
        (renMetaCompCtx Nat.succ Γ_box)
        (shiftMetaCompType 1 (.box LFCtx.empty (stlcVal stlcB stlcC)))) := by
  have hClosed := canonSig_stlcSig.toClosedSig
  have hSeqHalts := soundness_comp_unifR hClosed stlc_haltsStep_unifR
  have hPiLF : LFSeq stlcSig [] LFCtx.empty (.lam (.neut (.const 0)))
      (.pi (.atom stlcTp) (.atom stlcTp)) :=
    .piR (LFSeq.initSig (c := 0) (A := .atom stlcTp) rfl)
  have hPiCanon : CanonType stlcSig [] LFCtx.empty.base LFCtx.empty.skels
      (.pi (.atom stlcTp) (.atom stlcTp)) := ⟨trivial, trivial⟩
  have ⟨Mpi, hPiEq, hPiInv⟩ := lemma1_lf_piR hClosed hPiCanon hPiLF
  injection hPiEq with hPiEq; subst hPiEq
  have hImpLF : LFSeq stlcSig [] LFCtx.empty (.lam (.neut (.var 0)))
      (.imp (.atom (stlcVal stlcB stlcC)) (.atom (stlcVal stlcB stlcC))) :=
    .impR (LFSeq.initPsi (x := 0) (A := .atom (stlcVal stlcB stlcC)) rfl)
  have ⟨Mimp, hImpEq, hImpInv⟩ := lemma1_lf_impR hClosed hImpLF
  injection hImpEq with hImpEq; subst hImpEq
  have hImpComp : CompSeq stlcSig [] []
      (.arr (.box LFCtx.empty (stlcVal stlcB stlcC))
        (.box LFCtx.empty (stlcVal stlcB stlcC))) :=
    .impR (.init (by simp))
  have hBoxComp : CompSeq stlcSig [] [.box LFCtx.empty (stlcVal stlcB stlcC)]
      (.box LFCtx.empty (stlcVal stlcB stlcC)) :=
    lemma1_comp_impR hClosed hImpComp
  exact ⟨⟨.neut (.const 0), hPiLF, hPiInv⟩,
    ⟨.neut (.var 0), hImpLF, hImpInv⟩,
    ⟨hSeqHalts, lemma1_comp_piBoxR hClosed canonCompType_stlcHaltsStepTy hSeqHalts⟩,
    ⟨hImpComp, hBoxComp⟩,
    lemma1_comp_boxL hClosed (by simp) hBoxComp⟩

/-- Joint non-vacuity witness for **Theorem 1 (Soundness, a–g)** (`Soundness.lean`) on `stlcSig`,
instantiating every one of the 7 soundness implications on non-degenerate derivations. -/
theorem nonvacuity_soundness :
    let Δ₁ : MetaCtx := [.ctxObj LFCtx.empty (stlcVal stlcB stlcC)]
    let Ψ₁ : LFCtx := LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩
    let Γ₁ : CompCtx := [stlcValToHaltsTy]
    (∃ M, LFUnif stlcSig [] LFCtx.empty M (.atom (stlcHalts stlcB stlcIdRedex)) ∧
      LFSeq stlcSig [] LFCtx.empty M (.atom (stlcHalts stlcB stlcIdRedex))) ∧
    (LFUnifSub stlcSig [] Ψ₁ (idSubst Ψ₁) Ψ₁ ∧ LFSeqSub stlcSig [] Ψ₁ (idSubst Ψ₁) Ψ₁) ∧
    (LFFocPsi stlcSig [] Ψ₁ 0 (.atom (stlcVal stlcB stlcC)) (.var 0) (stlcVal stlcB stlcC) ∧
      ∃ M, LFSeq stlcSig [] (Ψ₁.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩) M
        (shiftLFType 1 (.atom (stlcVal stlcB stlcC)))) ∧
    (LFFocDelta stlcSig Δ₁ (.ctxObj LFCtx.empty (stlcVal stlcB stlcC)) LFCtx.empty .empty
        (stlcVal stlcB stlcC) ∧
      LFSeq stlcSig (.ctxObj LFCtx.empty (stlcVal stlcB stlcC) :: Δ₁)
        (shiftMetaLFCtx 1 LFCtx.empty) (.neut (.mvar 0 (shiftMetaSubst 1 .empty)))
        (.atom (shiftMetaAtom 1 (stlcVal stlcB stlcC)))) ∧
    (CompUnifR stlcSig [] [] stlcHaltsStepTy ∧ CompSeq stlcSig [] [] stlcHaltsStepTy) ∧
    (CompUnifL stlcSig [] Γ₁ [] LFCtx.empty (stlcHalts stlcB stlcC) ∧
      CompSeq stlcSig [] Γ₁ (.box LFCtx.empty (stlcHalts stlcB stlcC))) ∧
    (CompFocus stlcSig [] Γ₁ stlcValToHaltsTy LFCtx.empty (stlcHalts stlcB stlcC) ∧
      CompSeq stlcSig [] (stlcValToHaltsTy :: Γ₁) (.box LFCtx.empty (stlcHalts stlcB stlcC))) := by
  have hClosed := canonSig_stlcSig.toClosedSig
  rcases stlc_beta_id_halts with ⟨M, hM⟩
  have hΨ₁c : CanonLFCtx stlcSig [] (LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩) :=
    ⟨trivial, ⟨trivial, ⟨canonNorm_stlcB, canonNorm_stlcC, trivial⟩⟩⟩
  have hSubU : LFUnifSub stlcSig []
      (LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩)
      (idSubst (LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩))
      (LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩) :=
    lfUnifSub_of_idSubst hClosed hΨ₁c
  have hFocPsi : LFFocPsi stlcSig []
      (LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩)
      0 (.atom (stlcVal stlcB stlcC)) (.var 0) (stlcVal stlcB stlcC) := .init
  have hFocDelta : LFFocDelta stlcSig [.ctxObj LFCtx.empty (stlcVal stlcB stlcC)]
      (.ctxObj LFCtx.empty (stlcVal stlcB stlcC)) LFCtx.empty .empty (stlcVal stlcB stlcC) :=
    .ctxObj .empty (by
      simp [simulSubstNorm, simulSubstNeut, stlcVal, stlcB, stlcC])
  have hUnifL : CompUnifL stlcSig [] [stlcValToHaltsTy] [] LFCtx.empty (stlcHalts stlcB stlcC) :=
    .focusToUniform (by simp) stlc_valToHalts_focus
  exact ⟨⟨M, hM, soundness_lf_unif hClosed hM⟩,
    ⟨hSubU, soundness_lf_sub hClosed hSubU⟩,
    ⟨hFocPsi, soundness_lf_focPsi hClosed hFocPsi⟩,
    ⟨hFocDelta, soundness_lf_focDelta hClosed hFocDelta⟩,
    ⟨stlc_haltsStep_unifR, soundness_comp_unifR hClosed stlc_haltsStep_unifR⟩,
    ⟨hUnifL, by simpa using soundness_comp_unifL hClosed hUnifL⟩,
    ⟨stlc_valToHalts_focus, soundness_comp_focus hClosed stlc_valToHalts_focus⟩⟩

/-- Joint non-vacuity witness for **Theorem 2 (Completeness, a–f)** (`Completeness.lean`) on
`stlcSig`, instantiating every one of the 6 completeness implications on canonical, non-degenerate
STLC derivations. -/
theorem nonvacuity_completeness :
    let Ψ₁ : LFCtx := LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩
    let Γ₁ : CompCtx := [stlcValToHaltsTy]
    (∃ M, LFSeq stlcSig [] LFCtx.empty M (.atom (stlcHalts stlcB stlcIdRedex)) ∧
      LFUnif stlcSig [] LFCtx.empty M (.atom (stlcHalts stlcB stlcIdRedex))) ∧
    (LFSeqSub stlcSig [] Ψ₁ (idSubst Ψ₁) Ψ₁ ∧ LFUnifSub stlcSig [] Ψ₁ (idSubst Ψ₁) Ψ₁) ∧
    (∃ M, LFSeq stlcSig [] LFCtx.empty M (.atom (stlcHalts stlcB stlcIdRedex)) ∧
      ((∃ x A r_out, LFCtx.empty.lookup x = some ⟨.proof, A⟩ ∧ M = .neut r_out ∧
          LFFocPsi stlcSig [] LFCtx.empty x A r_out (stlcHalts stlcB stlcIdRedex)) ∨
        (∃ u U σ, MetaCtx.lookup [] u = some U ∧ M = .neut (.mvar u σ) ∧
          LFFocDelta stlcSig [] U LFCtx.empty σ (stlcHalts stlcB stlcIdRedex)) ∨
        (∃ c A r_out, stlcSig.constTy c = some A ∧ M = .neut r_out ∧
          LFFocSpine stlcSig [] LFCtx.empty (.const c) A r_out (stlcHalts stlcB stlcIdRedex)))) ∧
    (CompSeq stlcSig [] [] stlcHaltsStepTy ∧ CompUnifR stlcSig [] [] stlcHaltsStepTy) ∧
    (CompSeq stlcSig [] Γ₁ (.box LFCtx.empty (stlcHalts stlcB stlcC)) ∧
      CompUnifL stlcSig (negD [] Γ₁) (posG Γ₁) []
        (shiftMetaLFCtx (boxCount Γ₁) LFCtx.empty)
        (shiftMetaAtom (boxCount Γ₁) (stlcHalts stlcB stlcC))) ∧
    ((∃ M, LFUnif stlcSig (negD [] Γ₁) (shiftMetaLFCtx (boxCount Γ₁) LFCtx.empty) M
        (.atom (shiftMetaAtom (boxCount Γ₁) (stlcHalts stlcB stlcC)))) ∨
      (∃ τ, τ ∈ posG Γ₁ ∧ CompFocus stlcSig (negD [] Γ₁) (posG Γ₁) τ
        (shiftMetaLFCtx (boxCount Γ₁) LFCtx.empty)
        (shiftMetaAtom (boxCount Γ₁) (stlcHalts stlcB stlcC)))) := by
  have hSig := canonSig_stlcSig
  have hClosed := hSig.toClosedSig
  rcases stlc_beta_id_halts with ⟨M, hMu⟩
  have hMseq := soundness_lf_unif hClosed hMu
  have hHaltsCanon : CanonAtom stlcSig [] .empty [] (stlcHalts stlcB stlcIdRedex) :=
    ⟨canonNorm_stlcB,
      canonNorm_stlcApp canonNorm_stlcB canonNorm_stlcB
        (canonNorm_stlcAbs canonNorm_stlcB canonNorm_stlcB (.lam (.neut (.var rfl))))
        canonNorm_stlcC, trivial⟩
  have hΨ₁c : CanonLFCtx stlcSig [] (LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩) :=
    ⟨trivial, ⟨trivial, ⟨canonNorm_stlcB, canonNorm_stlcC, trivial⟩⟩⟩
  have hSubSeq : LFSeqSub stlcSig []
      (LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩)
      (idSubst (LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩))
      (LFCtx.empty.cons ⟨.proof, .atom (stlcVal stlcB stlcC)⟩) :=
    lfSeqSub_of_idSubst hClosed hΨ₁c
  have hSeqHalts := soundness_comp_unifR hClosed stlc_haltsStep_unifR
  have hValToHaltsCanon : CanonCompType stlcSig [] stlcValToHaltsTy :=
    ⟨⟨⟨trivial, trivial⟩, trivial⟩,
      ⟨⟨⟨trivial, trivial⟩, ⟨.neut (.mvar (u := 0) rfl .empty), trivial⟩⟩,
      ⟨⟨⟨trivial, trivial⟩, ⟨.neut (.mvar (u := 1) rfl .empty),
        .neut (.mvar (u := 0) rfl .empty), trivial⟩⟩,
      ⟨⟨trivial, trivial⟩, ⟨.neut (.mvar (u := 1) rfl .empty),
        .neut (.mvar (u := 0) rfl .empty), trivial⟩⟩⟩⟩⟩
  have hΓ₁c : CanonCompCtx stlcSig [] [stlcValToHaltsTy] := fun σ hσ ↦ by
    rcases List.mem_cons.mp hσ with rfl | hnil
    · exact hValToHaltsCanon
    · exact (List.not_mem_nil hnil).elim
  have hHaltsBC : CanonAtom stlcSig [] .empty [] (stlcHalts stlcB stlcC) :=
    ⟨canonNorm_stlcB, canonNorm_stlcC, trivial⟩
  have hCompSeqFocus : CompSeq stlcSig [] [stlcValToHaltsTy]
      (.box LFCtx.empty (stlcHalts stlcB stlcC)) := by
    have hL : CompUnifL stlcSig [] [stlcValToHaltsTy] [] LFCtx.empty (stlcHalts stlcB stlcC) :=
      .focusToUniform (by simp) stlc_valToHalts_focus
    simpa using soundness_comp_unifL hClosed hL
  refine ⟨⟨M, hMseq, completeness_lf_unif (Δ :=
    []) hSig trivial hMseq ⟨trivial, trivial⟩ hHaltsCanon⟩,
    ⟨hSubSeq, completeness_lf_sub (Δ := []) hSig trivial hSubSeq hΨ₁c hΨ₁c⟩,
    ⟨M, hMseq, completeness_lf_foc hSig trivial ⟨trivial, trivial⟩ hHaltsCanon hMseq⟩,
    ⟨hSeqHalts, by
      have hcomp := completeness_comp_unifR hSig hSeqHalts trivial
        (fun _ h ↦ (List.not_mem_nil h).elim) canonCompType_stlcHaltsStepTy
      have hsh0 : shiftMetaCompType (boxCount ([] : CompCtx)) stlcHaltsStepTy =
          stlcHaltsStepTy := by
        have hid : (· + 0) = _root_.id := funext Nat.add_zero
        change renMetaCompType (· + 0) stlcHaltsStepTy = stlcHaltsStepTy
        rw [hid, renMetaCompType_id]
      rw [hsh0] at hcomp
      simpa using hcomp⟩,
    ⟨hCompSeqFocus, completeness_comp_unifL hSig trivial hΓ₁c ⟨trivial, trivial⟩ hHaltsBC
      hCompSeqFocus⟩,
    completeness_comp_focus hSig trivial hΓ₁c ⟨trivial, trivial⟩ hHaltsBC hCompSeqFocus⟩

end Papers.arxiv_2311_10439
