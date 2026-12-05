module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunjae "Timothy" Lee, Corey Clark, "Blind
   Evaluation Framework for Fully Homomorphic Encryption and Privacy-Preserving Machine
   Learning", arXiv:2310.13140, https://arxiv.org/abs/2310.13140. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Bootstrapping
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Boolean.Simps

/-!
# Fully Homomorphic Encryption and Non-Interactive Blind Evaluation

Formalizes Section 1.1 (*Fully Homomorphic Encryption (FHE)*, `main.tex:62-74`) of Lee and Clark
(`arXiv:2310.13140`) directly on top of the canonical `CslibFrontier` homomorphic-encryption
interface (`Cslib.Crypto.Homomorphic.Scheme`, `Cslib.Crypto.Homomorphic.DecryptionCircuits`, and
`Cslib.Crypto.Homomorphic.FixedKey.scheme`).

## Main definitions

* `Papers.arxiv_2310_13140.FHEScheme`: alias for `Cslib.Crypto.Homomorphic.Scheme`.
* `Papers.arxiv_2310_13140.IsHomomorphic`: Section 1.1 homomorphic-for-`C_E` predicate
  (correctness for permitted circuits together with polynomial-size decryption circuits).
* `Papers.arxiv_2310_13140.IsFullyHomomorphic`: Section 1.1 fully homomorphic encryption
  predicate (homomorphic for all finite Boolean circuits).
* `Papers.arxiv_2310_13140.blindEvaluate`: single-pass non-interactive homomorphic evaluation
  of an arbitrary multi-output Boolean circuit under a fixed-key bootstrapped FHE scheme.

## Main results

* `Papers.arxiv_2310_13140.fixedKey_isFullyHomomorphic`: bootstrapped fixed-key FHE satisfies
  `IsFullyHomomorphic` and uniform polynomial efficiency + IND-CPA security.
* `Papers.arxiv_2310_13140.blindEvaluate_correct`: any multi-output Boolean circuit evaluated
  by `blindEvaluate` on encrypted wires (fresh or previously evaluated) decrypts pointwise to its
  exact plaintext Boolean output with zero interactive decryption rounds.
* `Papers.arxiv_2310_13140.blindEvaluate_comp`: sequential composition of blind evaluations
  preserves wire invariants without client interaction (zero IRDE).
* `Papers.arxiv_2310_13140.exists_bootstrappable_fhe_witness`: unconditional non-degenerate
  joint satisfiability witness for `Scheme.Correct`, `Scheme.FixedWidth`, `DecryptionCircuits`,
  and `Scheme.Bootstrappable`.
-/

public section

namespace Papers.arxiv_2310_13140

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Homomorphic Cslib.Probability
open Turing.MultiTapeTM

/-- Section 1.1 (`main.tex:65-68`): a homomorphic encryption scheme equipped with `keyGen`,
`encrypt`, `decrypt`, `evaluate`, and permitted circuit class `permitted`. -/
public abbrev FHEScheme := Cslib.Crypto.Homomorphic.Scheme

/-- Section 1.1 (`main.tex:69-71`): correctness of an encryption scheme for its permitted circuits.
-/
public abbrev IsFHECorrect (E : FHEScheme) : Prop := E.Correct

/-- Section 1.1 (`main.tex:73`): `E` is homomorphic for its permitted circuit family when it is
correct for permitted circuits and admits fixed-width decryption circuits of polynomial size in
the security parameter. -/
def IsHomomorphic (E : FHEScheme) (secretWidth ciphertextWidth : ℕ → ℕ) : Prop :=
  E.Correct ∧ E.FixedWidth secretWidth ciphertextWidth ∧
    ∃ D : DecryptionCircuits E secretWidth ciphertextWidth,
      PolynomiallyBounded (fun n => (D.circuit n).size)

/-- Section 1.1 (`main.tex:73`): `E` is fully homomorphic if it is homomorphic for all finite
Boolean circuits. -/
def IsFullyHomomorphic (E : FHEScheme) (secretWidth ciphertextWidth : ℕ → ℕ) : Prop :=
  IsHomomorphic E secretWidth ciphertextWidth ∧ ∀ n c, E.permitted n c

theorem isHomomorphic_iff {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ} :
    IsHomomorphic E secretWidth ciphertextWidth ↔
      E.Correct ∧ E.FixedWidth secretWidth ciphertextWidth ∧
        ∃ D : DecryptionCircuits E secretWidth ciphertextWidth,
          PolynomiallyBounded (fun n => (D.circuit n).size) :=
  Iff.rfl

theorem isFullyHomomorphic_iff {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ} :
    IsFullyHomomorphic E secretWidth ciphertextWidth ↔
      IsHomomorphic E secretWidth ciphertextWidth ∧ ∀ n c, E.permitted n c :=
  Iff.rfl

/-- Section 1.1 (`main.tex:62-74`): Gentry's fixed-key bootstrapped construction from a
circular-secure, bootstrappable, polynomial-time base scheme is fully homomorphic. -/
theorem fixedKey_isFullyHomomorphic {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : Scheme.Bootstrappable D)
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hcircular : Encryption.CircularSecure E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    (hevaluate : IsPPTOn
      (encPair encUnary (encPair encBits (encPair (Boolean.encCircuit 1) (encList encBits))))
      encBits (fun (n, pk, C, cts) => E.evaluate n pk C cts))
    (hD : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1)) :
    IsFullyHomomorphic (FixedKey.scheme D) secretWidth ciphertextWidth ∧
      Encryption.INDCPA (FixedKey.scheme D).keyGen (FixedKey.scheme D).encrypt := by
  have h := FixedKey.fullyHomomorphic D hE hwidth hboot hsecure hcircular hkeyGen hencrypt
    hevaluate hD
  refine ⟨⟨⟨h.1, h.2.2.1, FixedKey.decryptionCircuits D, h.2.2.2.2.2.1⟩, h.2.1⟩,
    h.2.2.2.2.2.2.2.2.2.2⟩

/-- Single-pass non-interactive homomorphic evaluation of any multi-output Boolean circuit under
the serialized fixed-key public key. Requires zero interactive rounds of decryption and
evaluation (IRDE). -/
def blindEvaluate {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (n : ℕ) (pk : List Bool) {inputCount outputCount : ℕ}
    (c : Circuit Boolean.signature inputCount outputCount)
    (inputs : List (List Bool)) : ProbComp (List (List Bool)) :=
  let artifact := FixedKey.publicKeyDecoder.decode pk
  FixedKey.evaluateCircuit D n artifact.1 artifact.2 inputs inputCount c.code

/-- General Blind Evaluation Correctness Theorem: evaluating any multi-output Boolean circuit
`c` non-interactively via `blindEvaluate` on valid encrypted wires (fresh or outputs of earlier
evaluations) preserves ciphertext width and decrypts pointwise to `c.eval interpretation x`. -/
theorem blindEvaluate_correct {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    {inputCount outputCount : ℕ} (c : Circuit Boolean.signature inputCount outputCount)
    (x : BitString inputCount) (inputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2 (List.ofFn x) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval (blindEvaluate D n keys.1 c inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (c.eval Boolean.interpretation x)) outputs := by
  obtain ⟨base, encryptedKey, hbase, hlink, rfl⟩ :=
    (FixedKey.mem_support_keyGen_iff E n keys).1 hkeys
  have hsk := hwidth.secret_length n base hbase
  rw [blindEvaluate] at houtputs
  simp only [FixedKey.publicKeyDecoder_decode_enc] at houtputs
  have hbaseIn : E.EncryptedWires ciphertextWidth n base.2 (List.ofFn x) inputs :=
    (FixedKey.encryptedWires_iff D n base.2 hsk (List.ofFn x) inputs).1 hinputs
  have hbaseOut := FixedKey.encryptedWires_evaluateCircuit D hE hwidth hD n base hbase
    encryptedKey hlink c x inputs hbaseIn outputs houtputs
  exact (FixedKey.encryptedWires_iff D n base.2 hsk _ outputs).2 hbaseOut

/-- Non-interactive blind evaluation on fresh bitwise encryptions of plaintext `x`. -/
theorem blindEvaluate_of_fresh {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    {inputCount outputCount : ℕ} (c : Circuit Boolean.signature inputCount outputCount)
    (x : BitString inputCount) (inputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).FreshInputs n keys.1 (List.ofFn x) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval (blindEvaluate D n keys.1 c inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (c.eval Boolean.interpretation x)) outputs :=
  blindEvaluate_correct D hE hwidth hD n keys hkeys c x inputs
    (FixedKey.freshInputs_encryptedWires D hE hwidth hkeys hinputs) outputs houtputs

/-- Pointwise decryption reading off any output wire `j : Fin outputCount` of `blindEvaluate`. -/
theorem decrypt_blindEvaluate {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    {inputCount outputCount : ℕ} (c : Circuit Boolean.signature inputCount outputCount)
    (x : BitString inputCount) (inputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2 (List.ofFn x) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval (blindEvaluate D n keys.1 c inputs)).support)
    (j : Fin outputCount) :
    (outputs.getD j.val []).length = ciphertextWidth n ∧
      (FixedKey.scheme D).decrypt n keys.2 (outputs.getD j.val []) =
        c.eval Boolean.interpretation x j := by
  have hw := blindEvaluate_correct D hE hwidth hD n keys hkeys c x inputs hinputs outputs houtputs
  have hj := hw.getD (i := j.val) (by simp)
  simpa [List.getD_eq_getElem?_getD] using hj

/-- Zero-IRDE multi-stage composition: feeding the encrypted output wires of `c₁` directly into
`c₂` preserves the encrypted-wire invariant and computes `c₂ ∘ c₁` without client interaction. -/
theorem blindEvaluate_comp {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    {k₁ k₂ k₃ : ℕ} (c₁ : Circuit Boolean.signature k₁ k₂)
    (c₂ : Circuit Boolean.signature k₂ k₃)
    (x : BitString k₁) (inputs mid outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2 (List.ofFn x) inputs)
    (hmid : mid ∈ (ProbComp.eval (blindEvaluate D n keys.1 c₁ inputs)).support)
    (houtputs : outputs ∈ (ProbComp.eval (blindEvaluate D n keys.1 c₂ mid)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth n keys.2
      (List.ofFn (c₂.eval Boolean.interpretation (c₁.eval Boolean.interpretation x))) outputs :=
  blindEvaluate_correct D hE hwidth hD n keys hkeys c₂
    (c₁.eval Boolean.interpretation x) mid
    (blindEvaluate_correct D hE hwidth hD n keys hkeys c₁ x inputs hinputs mid hmid)
    outputs houtputs

/-- Non-vacuity witness scheme: a concrete XOR-masked fixed-width functional scheme of key and
ciphertext width `n + 1` satisfying `Scheme.Correct`, `Scheme.FixedWidth`, `DecryptionCircuits`,
and `Scheme.Bootstrappable` simultaneously for all security parameters `n`. -/
private def xorMaskScheme : FHEScheme where
  keyGen n := pure (List.replicate (n + 1) true, List.replicate (n + 1) true)
  encrypt n pk b := pure (List.replicate (n + 1) (xor b (pk.headD false)))
  decrypt _ sk c := xor (c.headD false) (sk.headD false)
  evaluate n pk c inputs :=
    let plain := inputs.map fun ct => xor (ct.headD false) (pk.headD false)
    let out := c.2.eval Boolean.interpretation (BitString.ofList c.1 plain) 0
    pure (List.replicate (n + 1) (xor out (pk.headD false)))
  permitted _ _ := True

private def xorDecryptionCircuit (n : ℕ) :
    Circuit Boolean.signature ((n + 1) + (n + 1)) 1 :=
  let s : Formula Boolean.signature ((n + 1) + (n + 1)) :=
    Formula.input (Fin.castAdd (n + 1) 0)
  let c : Formula Boolean.signature ((n + 1) + (n + 1)) :=
    Formula.input (Fin.natAdd (n + 1) 0)
  ((c.and s.not).or (c.not.and s)).toCircuit

private lemma eval_xorDecryptionCircuit (n : ℕ) (sk ct : List Bool)
    (hsk : sk.length = n + 1) (hct : ct.length = n + 1) :
    (xorDecryptionCircuit n).eval Boolean.interpretation
      (BitString.ofList ((n + 1) + (n + 1)) (sk ++ ct)) 0 =
      xor (ct.headD false) (sk.headD false) := by
  have h0 : BitString.ofList ((n + 1) + (n + 1)) (sk ++ ct) (Fin.castAdd (n + 1) 0) =
      sk.headD false := by
    rw [BitString.ofList_append hsk hct, Fin.append_left]
    cases sk with
    | nil => simp at hsk
    | cons a as => rfl
  have h1 : BitString.ofList ((n + 1) + (n + 1)) (sk ++ ct) (Fin.natAdd (n + 1) 0) =
      ct.headD false := by
    rw [BitString.ofList_append hsk hct, Fin.append_right]
    cases ct with
    | nil => simp at hct
    | cons a as => rfl
  simp only [xorDecryptionCircuit, Formula.eval_toCircuit, Formula.eval_or, Formula.eval_and,
    Formula.eval_not, Formula.eval_input, h0, h1]
  cases ct.headD false <;> cases sk.headD false <;> rfl

/-- Joint non-vacuity theorem: the correctness, fixed-width, decryption-circuit, and
bootstrappability hypotheses used throughout the Blind Evaluation Framework are simultaneously
inhabited by a concrete nontrivial XOR-masked scheme of width `n + 1` (with `decrypt ≠ const`
and non-identical encryptions of `false` and `true`). -/
theorem exists_bootstrappable_fhe_witness :
    ∃ (E : FHEScheme) (D : DecryptionCircuits E (fun n => n + 1) (fun n => n + 1)),
      E.Correct ∧ E.FixedWidth (fun n => n + 1) (fun n => n + 1) ∧
        Scheme.Bootstrappable D ∧
        (∀ n, ∃ c₀ c₁,
          c₀ ∈ (ProbComp.eval (E.encrypt n (List.replicate (n + 1) true) false)).support ∧
          c₁ ∈ (ProbComp.eval (E.encrypt n (List.replicate (n + 1) true) true)).support ∧
          c₀ ≠ c₁) := by
  let D : DecryptionCircuits xorMaskScheme (fun n => n + 1) (fun n => n + 1) :=
    { circuit := xorDecryptionCircuit
      correct := fun n sk ct hsk hct => eval_xorDecryptionCircuit n sk ct hsk hct }
  refine ⟨xorMaskScheme, D, ?_, ?_, ⟨fun _ => trivial, fun _ => trivial⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro n keys hkeys b c hc
      simp only [xorMaskScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hc
      rcases hkeys with rfl
      rcases hc with rfl
      cases b <;> rfl
    · intro n keys hkeys C _ bits inputs hbits hfresh c hc
      simp only [xorMaskScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hc
      rcases hkeys with rfl
      rcases hc with rfl
      have hplain : inputs.map (fun ct => xor (ct.headD false)
          ((List.replicate (n + 1) true).headD false)) = bits := by
        clear hbits
        induction hfresh with
        | nil => rfl
        | cons hhd _ ih =>
          simp only [xorMaskScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hhd
          rcases hhd with rfl
          rw [List.map_cons, ih]
          simp only [List.cons.injEq, and_true, List.replicate_succ, List.headD_cons]
          cases ‹Bool› <;> rfl
      rw [hplain]
      simp only [List.replicate_succ, List.headD_cons]
      cases C.2.eval Boolean.interpretation (BitString.ofList C.1 bits) 0 <;> rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro n keys hkeys
      simp only [xorMaskScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
      rcases hkeys with rfl
      simp
    · intro n keys hkeys b c hc
      simp only [xorMaskScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hc
      rcases hc with rfl
      simp
    · intro n keys hkeys C _ bits inputs _ _ c hc
      simp only [xorMaskScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hc
      rcases hc with rfl
      simp
  · intro n
    refine ⟨List.replicate (n + 1) true, List.replicate (n + 1) false, ?_, ?_, ?_⟩
    · simp [xorMaskScheme, List.replicate_succ]
    · simp [xorMaskScheme, List.replicate_succ]
    · intro h
      have h0 := congrArg (fun l => l.headD false) h
      simp [List.replicate_succ] at h0

end Papers.arxiv_2310_13140
