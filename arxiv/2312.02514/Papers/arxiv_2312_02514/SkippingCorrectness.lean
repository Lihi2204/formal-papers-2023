module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, "Skipping Scheme for Gate-hiding
   Garbled Circuits", arXiv:2312.02514v1, https://arxiv.org/abs/2312.02514v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02514.Defs
import CslibFrontier.Crypto.Primitives.Garbling.Basic
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute

/-!
# Correctness of PSS, CSS, Patched Garbling, and the `n`-Implicative Extension

Formalizes Section 3.1 (`main.tex:361-503`), Section 3.2 (`main.tex:505-535`), and Section 4.1
(`main.tex:603-636`) of `arXiv:2312.02514`:

## Main results

* `garbleWith_evaluate_eq_of_eval_eq`: in Yao point-and-permute garbled circuits
  (`Cslib.Crypto.Garbling.garbleWith`), inputs producing the same plaintext output `C(x) = C(x')`
  yield identical evaluated garbled output labels `R`, justifying `main.tex:374`.
* `evalPSSGate_triggered_v0`, `evalPSSGate_triggered_v1`, `evalPSSGate_untriggered`,
  `patchedEval_pss_garbleWith_correct`: full correctness of PSS (`main.tex:607-618`) and of the
  patched garbling pipeline (`fig:patched_garbling_scheme`, `main.tex:510-533`).
* `evalCSSGateLiteral_ne_plaintext`, `evalCSSGateLiteral_counterexample`: counterexample
  showing that the literal `EvalCSS` decryption formula (`main.tex:489, 633`) omits unmasking
  `⊕ c_λ^{k-1}` and fails whenever `c_λ^{k-1} ≠ 0`.
* `evalCSSGateStep_triggered_v0`, `evalCSSGateStep_triggered_v1`,
  `evalCSSGateStep_untriggered_v3`, `evalCSSGateStep_untriggered_v4`, `evalCSSChain_correct`:
  sharp repair (unmasking `G_b^k ⊕ c_λ^{k-1}` and indexing `G_c^k` by `c_λ^{k-1}` per
  `main.tex:446, 487`) and full inductive correctness of CSS (`main.tex:619-636`).
* `coveringPairs_match_iff`, `nImplicative_extension_triggers_iff`: correctness of the overlapping
  pair-covering extension for `k`-implicative circuits (`main.tex:496-503`).
-/

public section

namespace Papers.arxiv_2312_02514

open Cslib.Circuits Cslib.Crypto.Garbling

/-! ## Garbled Output Label Constancy (`main.tex:374`) -/

/-- In Yao point-and-permute garbling (`Cslib.Crypto.Garbling.garbleWith`), the evaluated garbled
output label vector depends only on the plaintext output `C.eval I x`. Thus any two inputs forcing
the same constant output produce the same garbled output label `R` (`main.tex:374`). -/
theorem garbleWith_evaluate_eq_of_eval_eq {σ : Signature} {n m : ℕ} {K T : Type}
    [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (key : Wire n C.size × Bool → K) (perm : Wire n C.size → Bool)
    {x x' : Fin n → Bool} (heq : C.eval I x = C.eval I x') :
    evaluate C.topology F tw (garbleTable C I F tw key perm)
        (encode (inputEncoding key perm) x) =
      evaluate C.topology F tw (garbleTable C I F tw key perm)
        (encode (inputEncoding key perm) x') := by
  have hx := evaluate_eq_of_evalStep C.isOrdered_topology F tw (garbleTable C I F tw key perm)
    (encode (inputEncoding key perm) x) (activeLabel C I key perm x)
    (evalStep_activeLabel C I F tw key perm x)
  have hx' := evaluate_eq_of_evalStep C.isOrdered_topology F tw (garbleTable C I F tw key perm)
    (encode (inputEncoding key perm) x') (activeLabel C I key perm x')
    (evalStep_activeLabel C I F tw key perm x')
  rw [hx, hx']
  funext o
  have ho : C.program.trace I x (C.outputs o) = C.program.trace I x' (C.outputs o) :=
    congrFun heq o
  simp only [Function.comp_apply, activeLabel, Circuit.topology, ho]

/-! ## Correctness of the Plain Skipping Scheme (`main.tex:607-618`) -/

/-- Triggering on `v₀`: `evalPSSGate` recovers `R₀` (`main.tex:607-618`). -/
theorem evalPSSGate_triggered_v0 {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ : Label × Label) (R₀ R₁ : Msg)
    (X : Fin n → Label) (hX : (X i, X j) = v₀) :
    evalPSSGate H cipher (genPSSGate H cipher i j s v₀ v₁ R₀ R₁) X = some R₀ := by
  have htrig :
      remainder (H (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).salt
        (X (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).wireI,
         X (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).wireJ)) =
      (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).rem0 ∨
      remainder (H (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).salt
        (X (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).wireI,
         X (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).wireJ)) =
      (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).rem1 := by
    left
    simp [hX]
  rw [evalPSSGate_of_rem H cipher _ X htrig]
  simp only [genPSSGate_wireI, genPSSGate_wireJ, genPSSGate_salt, hX]
  rw [genPSSGate_select_v0, cipher.dec_enc]

/-- Triggering on `v₁`: under `PSSSaltValid`, `evalPSSGate` recovers `R₁` (`main.tex:607-618`). -/
theorem evalPSSGate_triggered_v1 {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ v₂ v₃ : Label × Label) (R₀ R₁ : Msg)
    (hsalt : PSSSaltValid H s v₀ v₁ v₂ v₃)
    (X : Fin n → Label) (hX : (X i, X j) = v₁) :
    evalPSSGate H cipher (genPSSGate H cipher i j s v₀ v₁ R₀ R₁) X = some R₁ := by
  have htrig :
      remainder (H (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).salt
        (X (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).wireI,
         X (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).wireJ)) =
      (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).rem0 ∨
      remainder (H (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).salt
        (X (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).wireI,
         X (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).wireJ)) =
      (genPSSGate H cipher i j s v₀ v₁ R₀ R₁).rem1 := by
    right
    simp [hX]
  rw [evalPSSGate_of_rem H cipher _ X htrig]
  simp only [genPSSGate_wireI, genPSSGate_wireJ, genPSSGate_salt, hX]
  rw [genPSSGate_select_v1 H cipher i j s v₀ v₁ R₀ R₁ hsalt.lsb_ne, cipher.dec_enc]

/-- Non-triggering on `v₂` or `v₃`: under `PSSSaltValid`, distinctness of all four remainders
guarantees `evalPSSGate` returns `none` (`fig:pss`, `main.tex:405`). -/
theorem evalPSSGate_untriggered {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (i j : Fin n) (s : Salt) (v₀ v₁ v₂ v₃ : Label × Label) (R₀ R₁ : Msg)
    (hsalt : PSSSaltValid H s v₀ v₁ v₂ v₃)
    (X : Fin n → Label) (hX : (X i, X j) = v₂ ∨ (X i, X j) = v₃) :
    evalPSSGate H cipher (genPSSGate H cipher i j s v₀ v₁ R₀ R₁) X = none := by
  apply evalPSSGate_of_not_rem
  · simp only [genPSSGate_wireI, genPSSGate_wireJ, genPSSGate_salt, genPSSGate_rem0]
    rcases hX with hX | hX
    · rw [hX]
      intro h
      have := hsalt.rem_injective (a₁ := (2 : Fin 4)) (a₂ := (0 : Fin 4)) h
      exact absurd this (by decide)
    · rw [hX]
      intro h
      have := hsalt.rem_injective (a₁ := (3 : Fin 4)) (a₂ := (0 : Fin 4)) h
      exact absurd this (by decide)
  · simp only [genPSSGate_wireI, genPSSGate_wireJ, genPSSGate_salt, genPSSGate_rem1]
    rcases hX with hX | hX
    · rw [hX]
      intro h
      have := hsalt.rem_injective (a₁ := (2 : Fin 4)) (a₂ := (1 : Fin 4)) h
      exact absurd this (by decide)
    · rw [hX]
      intro h
      have := hsalt.rem_injective (a₁ := (3 : Fin 4)) (a₂ := (1 : Fin 4)) h
      exact absurd this (by decide)

/-- If every PSS gate in `gates` returns `target` whenever it triggers on `X`, then `evalPSS`
returns `target` whenever it triggers. -/
theorem evalPSS_sound {n α : ℕ} {Salt Label Msg CT : Type*}
    (H : Salt → Label × Label → BitVec (α + 1))
    (cipher : SymCipher (Label × Label) Msg CT)
    (gates : List (PSSGate n α Salt CT)) (X : Fin n → Label) (target : Msg)
    (hsound : ∀ g ∈ gates, ∀ y, evalPSSGate H cipher g X = some y → y = target) :
    ∀ y, evalPSS H cipher gates X = some y → y = target := by
  induction gates with
  | nil =>
    intro y hy
    simp at hy
  | cons g gs ih =>
    intro y hy
    rw [evalPSS_cons] at hy
    cases hg : evalPSSGate H cipher g X with
    | some z =>
      rw [hg] at hy
      have hzy : z = y := Option.some.inj hy
      exact hzy ▸ hsound g (List.mem_cons_self ..) z hg
    | none =>
      rw [hg] at hy
      exact ih (fun g' hg' => hsound g' (List.mem_cons_of_mem _ hg')) y hy

/-- Full correctness of the patched garbling scheme (`fig:patched_garbling_scheme`,
`main.tex:510-533, 605`): for any Yao point-and-permute garbled circuit `garbleWith` and any
sound list of PSS gates, evaluating via `patchedEval` and decoding recovers `C.eval I x`. -/
theorem patchedEval_pss_garbleWith_correct {σ : Signature} {n m α : ℕ}
    {K T Salt CT : Type} [AddCommGroup K]
    (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (key : Wire n C.size × Bool → K) (perm : Wire n C.size → Bool)
    (H : Salt → (K × Bool) × (K × Bool) → BitVec (α + 1))
    (cipher : SymCipher ((K × Bool) × (K × Bool)) (Fin m → K × Bool) CT)
    (gates : List (PSSGate n α Salt CT)) (x : Fin n → Bool)
    (hsound : ∀ g ∈ gates, ∀ y,
      evalPSSGate H cipher g (encode (inputEncoding key perm) x) = some y →
        y = evaluate C.topology F tw (garbleTable C I F tw key perm)
              (encode (inputEncoding key perm) x)) :
    decode (outputDecoding C perm)
      (patchedEval
        (evalPSS H cipher gates (encode (inputEncoding key perm) x))
        (evaluate C.topology F tw (garbleTable C I F tw key perm)
          (encode (inputEncoding key perm) x))) =
      C.eval I x := by
  have hpatch :
      patchedEval
        (evalPSS H cipher gates (encode (inputEncoding key perm) x))
        (evaluate C.topology F tw (garbleTable C I F tw key perm)
          (encode (inputEncoding key perm) x)) =
      evaluate C.topology F tw (garbleTable C I F tw key perm)
        (encode (inputEncoding key perm) x) := by
    cases hss : evalPSS H cipher gates (encode (inputEncoding key perm) x) with
    | none => simp
    | some y =>
      simp only [patchedEval_some]
      exact evalPSS_sound H cipher gates _ _ hsound y hss
  rw [hpatch]
  exact Garbled.run_garbleWith C I F tw key perm x

/-! ## Counterexample for Literal `EvalCSS` (`main.tex:489, 633`) -/

/-- Simple XOR one-time-pad symmetric cipher on `BitVec lam` keys and messages. -/
@[expose] def xorBitVecCipher (lam : ℕ) :
    SymCipher (BitVec lam × BitVec lam) (BitVec lam) (BitVec lam) where
  enc k m := k.1 ^^^ k.2 ^^^ m
  dec k c := k.1 ^^^ k.2 ^^^ c
  dec_enc k m := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Helper: trigger remainder condition holds on `v₀` or `v₁` for `genCSSGate`. -/
private lemma genCSSGate_rem_match {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam)
    (X : Fin n → Label) (hX : (X i, X j) = v₀ ∨ (X i, X j) = v₁) :
    let g := genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁
    remainder (P.hashAlphaLabel g.salt cAlpha (X g.wireI, X g.wireJ)) = g.rem0 ∨
      remainder (P.hashAlphaLabel g.salt cAlpha (X g.wireI, X g.wireJ)) = g.rem1 := by
  rcases hX with h | h <;> simp [h]

/-- Helper: trigger remainder condition fails on `v₃` or `v₄` under `CSSSaltValid`. -/
private lemma genCSSGate_rem_not_match {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1))
    (cLam : BitVec lam) (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam)
    (hsalt : CSSSaltValid P s cAlpha v₀ v₁ v₃ v₄) (X : Fin n → Label)
    (hX : (X i, X j) = v₃ ∨ (X i, X j) = v₄) :
    let g := genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁
    ¬ (remainder (P.hashAlphaLabel g.salt cAlpha (X g.wireI, X g.wireJ)) = g.rem0 ∨
        remainder (P.hashAlphaLabel g.salt cAlpha (X g.wireI, X g.wireJ)) = g.rem1) := by
  rcases hX with h | h <;>
    simp only [genCSSGate_wireI, genCSSGate_wireJ, genCSSGate_salt, genCSSGate_rem0,
      genCSSGate_rem1, h]
  · rintro (heq | heq)
    · exact absurd (hsalt.rem_injective (a₁ := (2 : Fin 4)) (a₂ := (0 : Fin 4)) heq) (by decide)
    · exact absurd (hsalt.rem_injective (a₁ := (2 : Fin 4)) (a₂ := (1 : Fin 4)) heq) (by decide)
  · rintro (heq | heq)
    · exact absurd (hsalt.rem_injective (a₁ := (3 : Fin 4)) (a₂ := (0 : Fin 4)) heq) (by decide)
    · exact absurd (hsalt.rem_injective (a₁ := (3 : Fin 4)) (a₂ := (1 : Fin 4)) heq) (by decide)

/-- **Literal-Specification Counterexample (`main.tex:489, 633`)**: under XOR-based symmetric
encryption, whenever the chained context mask `c_λ^{k-1}` is nonzero, the literal `EvalCSS`
formula `Dec_{v^k}(G_b^k)` (which omits unmasking `⊕ c_λ^{k-1}` before decrypting) produces
`R₀ ⊕ c_λ` instead of `R₀`. -/
theorem evalCSSGateLiteral_ne_plaintext {n α lam : ℕ} {Salt : Type*}
    (P : CSSPrimitives α lam Salt (BitVec lam))
    (hcipher : P.cipher = xorBitVecCipher lam)
    (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1)) (cLam : BitVec lam)
    (hcLam : cLam ≠ 0)
    (v₀ v₁ v₃ v₄ : BitVec lam × BitVec lam) (R₀ R₁ : BitVec lam)
    (X : Fin n → BitVec lam) (hX : (X i, X j) = v₀) :
    evalCSSGateLiteral P (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁) cAlpha X ≠
      some R₀ := by
  rw [evalCSSGateLiteral_of_rem P _ cAlpha X
    (genCSSGate_rem_match P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁ X (Or.inl hX))]
  simp only [genCSSGate_wireI, genCSSGate_wireJ, genCSSGate_salt, hX, ne_eq, Option.some.injEq]
  rw [genCSSGate_select_v0 P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁, hcipher]
  simp only [xorBitVecCipher]
  intro hEq
  have h1 : v₀.1 ^^^ v₀.2 ^^^ (v₀.1 ^^^ v₀.2 ^^^ R₀ ^^^ cLam) = R₀ ^^^ cLam := by
    rw [← BitVec.xor_assoc (v₀.1 ^^^ v₀.2), ← BitVec.xor_assoc (v₀.1 ^^^ v₀.2),
      BitVec.xor_self, BitVec.zero_xor]
  rw [h1] at hEq
  have h2 : R₀ ^^^ (R₀ ^^^ cLam) = R₀ ^^^ R₀ := congrArg (R₀ ^^^ ·) hEq
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h2
  exact hcLam h2

/-- Concrete ground counterexample to literal `EvalCSS` (`main.tex:489, 633`) with `lam = 4`,
`cLam = 1#4 ≠ 0`, and `R₀ = 0#4`. -/
theorem evalCSSGateLiteral_counterexample :
    ∃ (P : CSSPrimitives 2 4 Unit (BitVec 4))
      (g : CSSGate 3 2 4 Unit) (X : Fin 3 → BitVec 4),
      evalCSSGateLiteral P g (0#3) X ≠ some (0#4) ∧
      evalCSSGateStep P g (0#3) (1#4) X = Sum.inl (0#4) := by
  let P : CSSPrimitives 2 4 Unit (BitVec 4) :=
    { hashAlphaLabel := fun _ _ v =>
        if v = (0#4, 0#4) then 0#3
        else if v = (0#4, 1#4) then 3#3
        else if v = (1#4, 0#4) then 4#3
        else 6#3
      hashAlphaCtx := fun _ c x => c ^^^ x
      hashLamLabel := fun _ c v => c ^^^ v.1 ^^^ v.2
      hashLamCtx := fun _ c x => c ^^^ x
      combineAlpha := fun a b => a ^^^ b
      combineAlpha_comm := BitVec.xor_comm
      combineLam := fun a b => a ^^^ b
      combineLam_comm := BitVec.xor_comm
      cipher := xorBitVecCipher 4 }
  let g := genCSSGate P (0 : Fin 3) (1 : Fin 3) () (0#3) (1#4)
    (0#4, 0#4) (0#4, 1#4) (1#4, 0#4) (1#4, 1#4) (0#4) (0#4)
  let X : Fin 3 → BitVec 4 := fun _ => 0#4
  refine ⟨P, g, X, ?_, ?_⟩
  · exact evalCSSGateLiteral_ne_plaintext P rfl (0 : Fin 3) (1 : Fin 3) () (0#3) (1#4)
      (by decide) (0#4, 0#4) (0#4, 1#4) (1#4, 0#4) (1#4, 1#4) (0#4) (0#4) X rfl
  · decide

/-! ## Repaired CSS Single-Gate and Inductive Chain Correctness (`main.tex:619-636`) -/

/-- Repaired CSS gate step triggered on `v₀` recovers `R₀` by unmasking `G_b^k ⊕ c_λ^{k-1}`. -/
theorem evalCSSGateStep_triggered_v0 {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label)
    (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1)) (cLam : BitVec lam)
    (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam)
    (X : Fin n → Label) (hX : (X i, X j) = v₀) :
    evalCSSGateStep P (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁) cAlpha cLam X =
      Sum.inl R₀ := by
  rw [evalCSSGateStep_of_rem P _ cAlpha cLam X
    (genCSSGate_rem_match P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁ X (Or.inl hX))]
  simp only [genCSSGate_wireI, genCSSGate_wireJ, genCSSGate_salt, hX]
  rw [genCSSGate_select_v0 P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, P.cipher.dec_enc]

/-- Repaired CSS gate step triggered on `v₁` recovers `R₁` under `CSSSaltValid`. -/
theorem evalCSSGateStep_triggered_v1 {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label)
    (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1)) (cLam : BitVec lam)
    (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam)
    (hsalt : CSSSaltValid P s cAlpha v₀ v₁ v₃ v₄)
    (X : Fin n → Label) (hX : (X i, X j) = v₁) :
    evalCSSGateStep P (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁) cAlpha cLam X =
      Sum.inl R₁ := by
  rw [evalCSSGateStep_of_rem P _ cAlpha cLam X
    (genCSSGate_rem_match P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁ X (Or.inr hX))]
  simp only [genCSSGate_wireI, genCSSGate_wireJ, genCSSGate_salt, hX]
  rw [genCSSGate_select_v1 P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁ hsalt.lsb_ne,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, P.cipher.dec_enc]

/-- Repaired CSS gate step on non-triggering input `v₃` fails the trigger test and updates
`(c_α, c_λ)` to the exact garbler context `cssContextStep P s cAlpha cLam v₃ v₄`
(`main.tex:620-625`). -/
theorem evalCSSGateStep_untriggered_v3 {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label)
    (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1)) (cLam : BitVec lam)
    (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam)
    (hsalt : CSSSaltValid P s cAlpha v₀ v₁ v₃ v₄)
    (X : Fin n → Label) (hX : (X i, X j) = v₃) :
    evalCSSGateStep P (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁) cAlpha cLam X =
      Sum.inr (cssContextStep P s cAlpha cLam v₃ v₄) := by
  rw [evalCSSGateStep_of_not_rem P _ cAlpha cLam X
    (genCSSGate_rem_not_match P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁ hsalt X (Or.inl hX))]
  simp only [genCSSGate_wireI, genCSSGate_wireJ, genCSSGate_salt, genCSSGate_tChain,
    genCSSGate_gChain, hX]
  congr 1
  apply Prod.ext
  · dsimp only
    rw [cssContextStep_fst, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · dsimp only
    rw [cssContextStep_snd, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Repaired CSS gate step on non-triggering input `v₄` recovers `H_x(v₃)` via XOR with the chain
values and uses commutativity of `T_α`, `T_λ` to reproduce the exact garbler context
`cssContextStep P s cAlpha cLam v₃ v₄` (`main.tex:446, 620-625`). -/
theorem evalCSSGateStep_untriggered_v4 {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label)
    (i j : Fin n) (s : Salt) (cAlpha : BitVec (α + 1)) (cLam : BitVec lam)
    (v₀ v₁ v₃ v₄ : Label × Label) (R₀ R₁ : BitVec lam)
    (hsalt : CSSSaltValid P s cAlpha v₀ v₁ v₃ v₄)
    (X : Fin n → Label) (hX : (X i, X j) = v₄) :
    evalCSSGateStep P (genCSSGate P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁) cAlpha cLam X =
      Sum.inr (cssContextStep P s cAlpha cLam v₃ v₄) := by
  rw [evalCSSGateStep_of_not_rem P _ cAlpha cLam X
    (genCSSGate_rem_not_match P i j s cAlpha cLam v₀ v₁ v₃ v₄ R₀ R₁ hsalt X (Or.inr hX))]
  simp only [genCSSGate_wireI, genCSSGate_wireJ, genCSSGate_salt, genCSSGate_tChain,
    genCSSGate_gChain, hX]
  congr 1
  apply Prod.ext
  · dsimp only
    rw [cssContextStep_fst, BitVec.xor_comm (P.hashAlphaLabel s cAlpha v₃), ← BitVec.xor_assoc,
      BitVec.xor_self, BitVec.zero_xor, P.combineAlpha_comm]
  · dsimp only
    rw [cssContextStep_snd, BitVec.xor_comm (P.hashLamLabel s cLam v₃), ← BitVec.xor_assoc,
      BitVec.xor_self, BitVec.zero_xor, P.combineLam_comm]

/-- Specification of one gate in a CSS chain (used to generate the chain with evolving contexts
and verify inductive chain correctness). -/
structure CSSGateSpec (n lam : ℕ) (Salt Label : Type*) where
  /-- First input wire `i`. -/
  wireI : Fin n
  /-- Second input wire `j`. -/
  wireJ : Fin n
  /-- Public salt `s^k`. -/
  salt : Salt
  /-- First triggering label pair `v₀^k`. -/
  trig0 : Label × Label
  /-- Second triggering label pair `v₁^k`. -/
  trig1 : Label × Label
  /-- First non-triggering label pair `v₃^k`. -/
  pass3 : Label × Label
  /-- Second non-triggering label pair `v₄^k`. -/
  pass4 : Label × Label
  /-- Target output label for `v₀^k`. -/
  res0 : BitVec lam
  /-- Target output label for `v₁^k`. -/
  res1 : BitVec lam

/-- Generate an entire CSS chain from an ordered list of gate specifications and initial context
`(cAlpha, cLam)` (`fig:css`, `main.tex:459-476`). -/
@[expose] def genCSSChain {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) :
    List (CSSGateSpec n lam Salt Label) → BitVec (α + 1) → BitVec lam →
      List (CSSGate n α lam Salt)
  | [], _, _ => []
  | spec :: rest, cAlpha, cLam =>
    let gate := genCSSGate P spec.wireI spec.wireJ spec.salt cAlpha cLam
      spec.trig0 spec.trig1 spec.pass3 spec.pass4 spec.res0 spec.res1
    let next := cssContextStep P spec.salt cAlpha cLam spec.pass3 spec.pass4
    gate :: genCSSChain P rest next.1 next.2

/-- Validity of every salt along a CSS chain under the evolving contexts. -/
@[expose] def CSSChainSaltValid {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label) :
    List (CSSGateSpec n lam Salt Label) → BitVec (α + 1) → BitVec lam → Prop
  | [], _, _ => True
  | spec :: rest, cAlpha, cLam =>
    CSSSaltValid P spec.salt cAlpha spec.trig0 spec.trig1 spec.pass3 spec.pass4 ∧
      let next := cssContextStep P spec.salt cAlpha cLam spec.pass3 spec.pass4
      CSSChainSaltValid P rest next.1 next.2

/-- Input `X` is well-typed and sound for every gate in `specs` with respect to garbled circuit
output `target`: each gate sees one of `{v₀, v₁, v₃, v₄}`, and its triggering target equals
`target`. -/
def CSSChainInputSound {n lam : ℕ} {Salt Label : Type*}
    (specs : List (CSSGateSpec n lam Salt Label)) (X : Fin n → Label) (target : BitVec lam) :
    Prop :=
  ∀ sp ∈ specs,
    ((X sp.wireI, X sp.wireJ) = sp.trig0 ∧ sp.res0 = target) ∨
    ((X sp.wireI, X sp.wireJ) = sp.trig1 ∧ sp.res1 = target) ∨
    (X sp.wireI, X sp.wireJ) = sp.pass3 ∨
    (X sp.wireI, X sp.wireJ) = sp.pass4

/-- Predicate asserting that at least one gate in `specs` is triggered by input `X`. -/
def CSSChainTriggers {n lam : ℕ} {Salt Label : Type*}
    (specs : List (CSSGateSpec n lam Salt Label)) (X : Fin n → Label) : Prop :=
  ∃ sp ∈ specs, (X sp.wireI, X sp.wireJ) = sp.trig0 ∨ (X sp.wireI, X sp.wireJ) = sp.trig1

/-- **Correctness of CSS (`main.tex:619-636`)**: on a salt-valid CSS chain and sound input `X`,
`evalCSSChain` returns `some target` if any gate triggers, and `none` if no gate triggers. -/
theorem evalCSSChain_correct {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label)
    (specs : List (CSSGateSpec n lam Salt Label))
    (cAlpha : BitVec (α + 1)) (cLam : BitVec lam)
    (X : Fin n → Label) (target : BitVec lam)
    (hsalt : CSSChainSaltValid P specs cAlpha cLam)
    (hsound : CSSChainInputSound specs X target) :
    (CSSChainTriggers specs X →
      evalCSSChain P (genCSSChain P specs cAlpha cLam) cAlpha cLam X = some target) ∧
    (¬ CSSChainTriggers specs X →
      evalCSSChain P (genCSSChain P specs cAlpha cLam) cAlpha cLam X = none) := by
  induction specs generalizing cAlpha cLam with
  | nil =>
    constructor
    · rintro ⟨_, hmem, _⟩
      simp at hmem
    · intro _
      rfl
  | cons sp rest ih =>
    rcases hsalt with ⟨hspSalt, hrestSalt⟩
    have hspSound := hsound sp (List.mem_cons_self ..)
    have hrestSound : CSSChainInputSound rest X target :=
      fun s hs => hsound s (List.mem_cons_of_mem _ hs)
    let next := cssContextStep P sp.salt cAlpha cLam sp.pass3 sp.pass4
    have hih := ih next.1 next.2 hrestSalt hrestSound
    rcases hspSound with ⟨h0, hr0⟩ | ⟨h1, hr1⟩ | h3 | h4
    · constructor
      · intro _
        simp only [genCSSChain, evalCSSChain_cons]
        rw [evalCSSGateStep_triggered_v0 P sp.wireI sp.wireJ sp.salt cAlpha cLam
          sp.trig0 sp.trig1 sp.pass3 sp.pass4 sp.res0 sp.res1 X h0, hr0]
      · intro hno
        exact absurd ⟨sp, List.mem_cons_self .., Or.inl h0⟩ hno
    · constructor
      · intro _
        simp only [genCSSChain, evalCSSChain_cons]
        rw [evalCSSGateStep_triggered_v1 P sp.wireI sp.wireJ sp.salt cAlpha cLam
          sp.trig0 sp.trig1 sp.pass3 sp.pass4 sp.res0 sp.res1 hspSalt X h1, hr1]
      · intro hno
        exact absurd ⟨sp, List.mem_cons_self .., Or.inr h1⟩ hno
    · have hstep := evalCSSGateStep_untriggered_v3 P sp.wireI sp.wireJ sp.salt cAlpha cLam
        sp.trig0 sp.trig1 sp.pass3 sp.pass4 sp.res0 sp.res1 hspSalt X h3
      have hne0 : (X sp.wireI, X sp.wireJ) ≠ sp.trig0 := by
        rw [h3]
        intro heq
        have hrem : remainder (P.hashAlphaLabel sp.salt cAlpha sp.pass3) =
            remainder (P.hashAlphaLabel sp.salt cAlpha sp.trig0) :=
          congrArg (fun v => remainder (P.hashAlphaLabel sp.salt cAlpha v)) heq
        exact absurd (hspSalt.rem_injective (a₁ := (2 : Fin 4)) (a₂ := (0 : Fin 4)) hrem)
          (by decide)
      have hne1 : (X sp.wireI, X sp.wireJ) ≠ sp.trig1 := by
        rw [h3]
        intro heq
        have hrem : remainder (P.hashAlphaLabel sp.salt cAlpha sp.pass3) =
            remainder (P.hashAlphaLabel sp.salt cAlpha sp.trig1) :=
          congrArg (fun v => remainder (P.hashAlphaLabel sp.salt cAlpha v)) heq
        exact absurd (hspSalt.rem_injective (a₁ := (2 : Fin 4)) (a₂ := (1 : Fin 4)) hrem)
          (by decide)
      constructor
      · intro htrig
        have hrestTrig : CSSChainTriggers rest X := by
          rcases htrig with ⟨s, hs, hst⟩
          rcases List.mem_cons.mp hs with rfl | hmem
          · rcases hst with hst | hst
            · exact absurd hst hne0
            · exact absurd hst hne1
          · exact ⟨s, hmem, hst⟩
        simp only [genCSSChain, evalCSSChain_cons, hstep]
        exact hih.1 hrestTrig
      · intro hno
        have hrestNo : ¬ CSSChainTriggers rest X := fun ⟨s, hs, hst⟩ =>
          hno ⟨s, List.mem_cons_of_mem _ hs, hst⟩
        simp only [genCSSChain, evalCSSChain_cons, hstep]
        exact hih.2 hrestNo
    · have hstep := evalCSSGateStep_untriggered_v4 P sp.wireI sp.wireJ sp.salt cAlpha cLam
        sp.trig0 sp.trig1 sp.pass3 sp.pass4 sp.res0 sp.res1 hspSalt X h4
      have hne0 : (X sp.wireI, X sp.wireJ) ≠ sp.trig0 := by
        rw [h4]
        intro heq
        have hrem : remainder (P.hashAlphaLabel sp.salt cAlpha sp.pass4) =
            remainder (P.hashAlphaLabel sp.salt cAlpha sp.trig0) :=
          congrArg (fun v => remainder (P.hashAlphaLabel sp.salt cAlpha v)) heq
        exact absurd (hspSalt.rem_injective (a₁ := (3 : Fin 4)) (a₂ := (0 : Fin 4)) hrem)
          (by decide)
      have hne1 : (X sp.wireI, X sp.wireJ) ≠ sp.trig1 := by
        rw [h4]
        intro heq
        have hrem : remainder (P.hashAlphaLabel sp.salt cAlpha sp.pass4) =
            remainder (P.hashAlphaLabel sp.salt cAlpha sp.trig1) :=
          congrArg (fun v => remainder (P.hashAlphaLabel sp.salt cAlpha v)) heq
        exact absurd (hspSalt.rem_injective (a₁ := (3 : Fin 4)) (a₂ := (1 : Fin 4)) hrem)
          (by decide)
      constructor
      · intro htrig
        have hrestTrig : CSSChainTriggers rest X := by
          rcases htrig with ⟨s, hs, hst⟩
          rcases List.mem_cons.mp hs with rfl | hmem
          · rcases hst with hst | hst
            · exact absurd hst hne0
            · exact absurd hst hne1
          · exact ⟨s, hmem, hst⟩
        simp only [genCSSChain, evalCSSChain_cons, hstep]
        exact hih.1 hrestTrig
      · intro hno
        have hrestNo : ¬ CSSChainTriggers rest X := fun ⟨s, hs, hst⟩ =>
          hno ⟨s, List.mem_cons_of_mem _ hs, hst⟩
        simp only [genCSSChain, evalCSSChain_cons, hstep]
        exact hih.2 hrestNo

/-- Patched evaluation with a salt-valid sound CSS chain always equals the garbled circuit output
`target` (`fig:patched_garbling_scheme`, `main.tex:605, 619-636`). -/
theorem patchedEval_cssChain_correct {n α lam : ℕ} {Salt Label : Type*}
    (P : CSSPrimitives α lam Salt Label)
    (specs : List (CSSGateSpec n lam Salt Label))
    (cAlpha : BitVec (α + 1)) (cLam : BitVec lam)
    (X : Fin n → Label) (target : BitVec lam)
    (hsalt : CSSChainSaltValid P specs cAlpha cLam)
    (hsound : CSSChainInputSound specs X target) :
    patchedEval (evalCSSChain P (genCSSChain P specs cAlpha cLam) cAlpha cLam X) target =
      target := by
  classical
  have h := evalCSSChain_correct P specs cAlpha cLam X target hsalt hsound
  by_cases ht : CSSChainTriggers specs X
  · rw [h.1 ht, patchedEval_some]
  · rw [h.2 ht, patchedEval_none]

/-! ## Extension for `k`-Implicative Circuits (`main.tex:496-503`) -/

/-- Overlapping consecutive wire pairs covering a list of `k ≥ 2` wires (`main.tex:499`):
`[w₀, w₁, w₂, ...]` maps to `[(w₀, w₁), (w₁, w₂), ...]`. -/
@[expose] def coveringPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: coveringPairs (b :: rest)

/-- For any list `ws` of at least 2 input wires, an input `x` matches the target assignment `assign`
on every overlapping pair in `coveringPairs ws` if and only if `x` matches `assign` on every wire
in `ws` (`main.tex:496-502`). -/
theorem coveringPairs_match_iff {n : ℕ} (ws : List (Fin n)) (hlen : 2 ≤ ws.length)
    (x assign : Fin n → Bool) :
    (∀ p ∈ coveringPairs ws, x p.1 = assign p.1 ∧ x p.2 = assign p.2) ↔
      (∀ w ∈ ws, x w = assign w) := by
  induction ws with
  | nil => simp at hlen
  | cons a tl ih =>
    cases tl with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | nil =>
        simp [coveringPairs]
      | cons c rest' =>
        have hlen' : 2 ≤ (b :: c :: rest').length := by simp
        have hih := ih hlen'
        constructor
        · intro hall w hw
          rcases List.mem_cons.mp hw with hwa | hw'
          · subst hwa
            exact (hall (w, b) (List.mem_cons_self ..)).1
          · exact hih.mp (fun p hp => hall p (List.mem_cons_of_mem _ hp)) w hw'
        · intro hall p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hall a (List.mem_cons_self ..),
              hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
          · exact hih.mpr (fun w hw => hall w (List.mem_cons_of_mem _ hw)) p hp'

end Papers.arxiv_2312_02514
