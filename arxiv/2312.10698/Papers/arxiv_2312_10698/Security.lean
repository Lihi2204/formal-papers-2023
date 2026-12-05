module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Yan, George Shao, Dennis Song, Mason
   Song, Yaochu Jin, "HE-DKSAP: Privacy-Preserving Stealth Address Protocol via Additively
   Homomorphic Encryption", arXiv:2312.10698, https://arxiv.org/abs/2312.10698. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Computational.Encryption.SymmetricCPA
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import Papers.arxiv_2312_10698.HEDKSAP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Ring

/-!
# Security Analysis of HE-DKSAP (`arXiv:2312.10698`, §§IV.A, VI.B.1–VI.B.4)

This module formalizes Section IV.A (Security requirements: Definitions 6–9 and Equation (10),
`main.tex` lines 447–480) and Section VI.B (Security analysis:
Theorem 1, Definition 10, data confidentiality, unlinkability, and Paillier CPA security,
lines 650–681):

* **Definition 9 & Equation (10) (CPA security, lines 466–479)**: links to `CslibFrontier`'s
  `SymmetricINDCPAOn`, `Encryption.INDCPAOn`, and `PKE.cpaExperiment`, plus the exact identity
  `|Pr[b' = b] - 1/2| = Game.advantage (g false) (g true) / 2` (`cpaGuessAdvantage_eq_half`).
* **Definition 6, Theorem 1 (ECDLP) & Section VI.B.1 (Data confidentiality, lines 450–452,
  654–661)**: algebraic ECDLP on `WeierstrassCurve.Affine.Point` linked to
  `PrimeOrderGroupFamily.DiscreteLog`; both fixed-parameter quantitative and full uniform
  strict-PPT asymptotic reductions proving that `DiscreteLog` + `INDCPAOn` (and for
  HE-DKSAP-Paillier, `DiscreteLog` + `DCR`) imply negligible secret-key recovery probability for
  both `sk₂` and the stealth private key `sk_z` (even against a semi-honest sender knowing `sk₁`).
* **Definition 7 & Section VI.B.2 (Unlinkability, lines 454–456, 663–664)**: exact
  information-theoretic uniformity (`heDKSAP_stealthPublicKey_uniform`) and zero distinguishing
  advantage of generated stealth public keys and stealth addresses (`heDKSAP_address_unlinkable`),
  plus computational unlinkability of the full Paillier protocol transcript `(PK_z, C)` under DCR
  (`heDKSAP_paillier_transcript_unlinkability_le_dcr`).
* **Section VI.B.4 (CPA security of HE-DKSAP-Paillier, Definition 10 DCRA, lines 671–681)**:
  recalls `Cslib.Crypto.DCR`, `Paillier.DCR.indcpaOn_paillier`, and
  `paillierCPAAdvantage_le_dcrAdvantage`, and extends to two-ciphertext `(C₁, C₂)` and protocol
  view `(C₂, C₁ * C₂)` CPA security under DCR.

The lattice-based LWE Equation (20) and BFV Ring-LWE IND-CPA reductions of Section VI.B.4
(lines 683–697) are formalized in `Papers.arxiv_2312_10698.SecurityLWE`.
-/

public section

namespace Papers.arxiv_2312_10698

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Crypto.Encryption Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Section IV.A: CPA Security and Equation (10) -/

/-- **Definition 9 (Many-query symmetric CPA security)** (`main.tex`, lines 466–479) recalled
from `CslibFrontier`. -/
abbrev SymmetricCPASecure := Cslib.Crypto.SymmetricINDCPAOn

/-- **Public-key IND-CPA security** recalled from `CslibFrontier`. -/
abbrev PublicKeyCPASecure {Msg : Type} := @Cslib.Crypto.Encryption.INDCPAOn Msg

/-- The bit-guessing experiment of Definition 9 (`main.tex`, lines 468–477): sample a uniform
challenge bit `b ← {false, true}`, run the game `g b` producing guess `b'`, and succeed iff
`b' = b`. -/
@[expose] noncomputable def cpaBitGuessGame (g : Bool → Game) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b => (g b).map fun b' => b' == b

/-- **Equation (10) (`main.tex`, line 476)**: the bit-guessing CPA advantage
`|Pr[b' = b] - 1 / 2|` equals half the left-or-right distinguishing advantage
`Game.advantage (g false) (g true)`. -/
theorem cpaGuessAdvantage_eq_half (g : Bool → Game) :
    |(Game.succProbability (cpaBitGuessGame g) : ℝ) - 1 / 2| =
      (Game.advantage (g false) (g true) : ℝ) / 2 := by
  have heq : cpaBitGuessGame g =
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (g b).map fun b' => b' ^^ b).map Bool.not := by
    simp only [cpaBitGuessGame, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun b => ?_)
    refine congrArg (fun f => (g b).map f) (funext fun b' => ?_)
    cases b <;> cases b' <;> rfl
  rw [heq, Game.succProbability_not, Game.failProbability_eq,
    NNReal.coe_sub (Game.succProbability_le_one _), NNReal.coe_one,
    Game.succProbability_uniform_bool_xor, Game.coe_advantage]
  have h1 : 1 - (1 + (Game.succProbability (g false) : ℝ) -
      (Game.succProbability (g true) : ℝ)) / 2 - 1 / 2 =
      -((Game.succProbability (g false) : ℝ) - (Game.succProbability (g true) : ℝ)) / 2 := by
    ring
  rw [h1, neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Equation (10) CPA guessing advantage is negligible iff the left-or-right distinguishing
advantage is negligible (`main.tex`, Definition 9, lines 474–478). -/
theorem negligible_cpaGuessAdvantage_iff (g : ℕ → Bool → Game) :
    Negligible (fun n => Game.guessingAdvantage (cpaBitGuessGame (g n))) ↔
      Negligible (fun n => Game.advantage (g n false) (g n true)) := by
  have hEq : ∀ n, Game.guessingAdvantage (cpaBitGuessGame (g n)) =
      Game.advantage (g n false) (g n true) / 2 := fun n => by
    apply NNReal.eq
    rw [Game.coe_guessingAdvantage, cpaGuessAdvantage_eq_half, NNReal.coe_div, NNReal.coe_ofNat]
  simp_rw [hEq]
  constructor
  · intro h
    refine negligible_of_le (h.const_mul 2) fun n => ?_
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]
  · intro h
    refine negligible_of_le h fun n => ?_
    rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
    have hle : (1 : ℝ≥0) ≤ 2 := by norm_num
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hle (zero_le (a := Game.advantage (g n false) (g n true)))

/-! ### Section VI.B.1: ECDLP (Theorem 1) and Data Confidentiality (Definition 6) -/

/-- **Theorem 1 (Elliptic Curve Discrete Logarithm Problem — ECDLP)** (`main.tex`, lines 656–658):
given points `P, Q ∈ E(K)` on an elliptic curve `W` over `K`, `(P, Q)` is an ECDLP instance
when `Q ∈ ⟨P⟩`, i.e., `∃ k : ℤ, k • P = Q`. -/
def IsECDLPInstance {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (P Q : W.toAffine.Point) : Prop :=
  Q ∈ AddSubgroup.zmultiples P

/-- Characterization of `IsECDLPInstance` in terms of an integer discrete logarithm `k`. -/
theorem isECDLPInstance_iff {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (P Q : W.toAffine.Point) :
    IsECDLPInstance W P Q ↔ ∃ k : ℤ, k • P = Q :=
  AddSubgroup.mem_zmultiples_iff

/-- Fixed-group HE-DKSAP key-recovery experiment (`main.tex`, Definition 6 & Section VI.B.1):
draw Bob's spending key `sk₂` uniformly in `ZMod q`, generate `(pk_b, sk_b) ← E.keyGen`,
encrypt `C₂ ← E.encrypt pk_b (embed sk₂)`, give `(sk₂ • G, pk_b, C₂)` to `A`, and succeed iff
`A` outputs `sk₂`. -/
@[expose] noncomputable def heDKSAPFixedConfExp {G PK SK M C : Type}
    [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (E : PKE PK SK M C) (embed : ZMod q → M)
    (A : G → PK → C → ProbComp (ZMod q)) : Experiment := do
  let sk₂ ← ProbComp.uniform (ZMod q)
  let keys ← E.keyGen
  let c₂ ← E.encrypt keys.1 (embed sk₂)
  let guess ← A (sk₂ • g) keys.1 c₂
  return decide (guess = sk₂)

/-- Two-stage CPA adversary constructed from a fixed-group HE-DKSAP key-recovery adversary `A`:
sample uniform `sk₂`, submit `(embed sk₂, embed 0)`, run `A` on `(sk₂ • g, pk, c*)`, and test
whether `A` recovers `sk₂`. -/
@[expose] noncomputable def heDKSAPConfToCPA {G PK M C : Type}
    [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (embed : ZMod q → M) (A : G → PK → C → ProbComp (ZMod q)) :
    TwoStage PK (MessagePair M) C Bool (PK × ZMod q) where
  choose pk := do
    let sk₂ ← ProbComp.uniform (ZMod q)
    return (⟨embed sk₂, embed 0⟩, (pk, sk₂))
  guess st c := do
    let guess ← A (st.2 • g) st.1 c
    return decide (guess = st.2)

/-- Discrete-logarithm adversary constructed from a fixed-group HE-DKSAP key-recovery adversary
`A`: sample a fresh HE key pair and encrypt `embed 0`, then invoke `A` on `(pk₂, pk, c₀)`. -/
@[expose] noncomputable def heDKSAPConfToDL {G PK SK M C : Type}
    (q : ℕ) (E : PKE PK SK M C) (embed : ZMod q → M)
    (A : G → PK → C → ProbComp (ZMod q)) (pk₂ : G) : ProbComp (ZMod q) := do
  let keys ← E.keyGen
  let c₀ ← E.encrypt keys.1 (embed 0)
  A pk₂ keys.1 c₀

/-- **Quantitative Data Confidentiality of HE-DKSAP (fixed-group reduction)**
(`main.tex`, Definition 6 & Section VI.B.1, lines 450–452, 654–661):
for any group `G` of order `q`, public-key encryption scheme `E`, embedding `embed`, and
key-recovery adversary `A`, the probability that `A` recovers Bob's spending secret key `sk₂`
from `(PK₂ = sk₂ • g, pk_b, C₂)` is at most the CPA advantage of `heDKSAPConfToCPA` plus the
discrete-logarithm advantage of `heDKSAPConfToDL`. -/
theorem heDKSAP_fixed_confidentiality_le_cpa_add_dl {G PK SK M C : Type}
    [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (E : PKE PK SK M C) (valid : PK → M → M → Bool) (embed : ZMod q → M)
    (hvalid : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ sk₂ : ZMod q, valid keys.1 (embed sk₂) (embed 0) = true)
    (A : G → PK → C → ProbComp (ZMod q)) :
    Game.succProbability (ProbComp.eval (heDKSAPFixedConfExp q g E embed A)) ≤
      Experiment.advantage
        (E.cpaExperiment valid (heDKSAPConfToCPA q g embed A) false)
        (E.cpaExperiment valid (heDKSAPConfToCPA q g embed A) true) +
      dlAdvantage q g (heDKSAPConfToDL q E embed A) := by
  have h0 : ProbComp.eval (heDKSAPFixedConfExp q g E embed A) =
      ProbComp.eval (E.cpaExperiment valid (heDKSAPConfToCPA q g embed A) false) := by
    simp only [heDKSAPFixedConfExp, PKE.cpaExperiment, eval_lrExperiment, heDKSAPConfToCPA,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, MessagePair.select_false]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    simp only [PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun sk₂ => ?_)
    simp only [hvalid keys hkeys sk₂, ↓reduceIte]
  have h1 : ProbComp.eval (dlExperiment q g (heDKSAPConfToDL q E embed A)) =
      ProbComp.eval (E.cpaExperiment valid (heDKSAPConfToCPA q g embed A) true) := by
    simp only [dlExperiment, heDKSAPConfToDL, PKE.cpaExperiment, eval_lrExperiment,
      heDKSAPConfToCPA, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, MessagePair.select_true]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    refine congrArg _ (funext fun sk₂ => ?_)
    simp only [hvalid keys hkeys sk₂, ↓reduceIte]
  rw [← Game.advantage_pure_false, h0]
  refine (Game.advantage_triangle _
    (ProbComp.eval (E.cpaExperiment valid (heDKSAPConfToCPA q g embed A) true)) _).trans ?_
  refine add_le_add le_rfl ?_
  rw [← h1, Game.advantage_pure_false]
  rfl

/-- **Protocol 3, Step 2 (`main.tex`, line 550: "Alice can not know SA's private key")**:
even for an adversary knowing Alice's ephemeral secret `sk₁`, recovering the stealth private
key `sk_z = sk₁ + sk₂` from `(PK₂, pk_b, C₂, sk₁)` has the exact same success probability as
recovering Bob's spending key `sk₂` from `(PK₂, pk_b, C₂)` by shifting the output by `-sk₁`. -/
theorem heDKSAP_stealthKey_recovery_eq_spendKey_recovery {G PK SK M C : Type}
    [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (E : PKE PK SK M C) (embed : ZMod q → M) (sk₁ : ZMod q)
    (A : G → PK → C → ProbComp (ZMod q)) :
    ProbComp.eval (do
        let sk₂ ← ProbComp.uniform (ZMod q)
        let keys ← E.keyGen
        let c₂ ← E.encrypt keys.1 (embed sk₂)
        let guess ← A (sk₂ • g) keys.1 c₂
        return decide (guess = sk₁ + sk₂)) =
      ProbComp.eval (heDKSAPFixedConfExp q g E embed
        (fun pk₂ pk c₂ => (fun z => z - sk₁) <$> A pk₂ pk c₂)) := by
  simp only [heDKSAPFixedConfExp, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun sk₂ => congrArg _ (funext fun keys =>
    congrArg _ (funext fun c₂ => congrArg _ (funext fun guess => ?_))))
  have hiff : (guess = sk₁ + sk₂) ↔ (guess - sk₁ = sk₂) := by
    constructor <;> intro h
    · rw [h, add_sub_cancel_left]
    · rw [← h, add_sub_cancel]
  simp only [hiff]

/-! ### Asymptotic Strict-PPT Data Confidentiality of HE-DKSAP -/

/-- Asymptotic HE-DKSAP key-recovery game over a `PrimeOrderGroupFamily` `F` with group-parameter
generator `setupGen` and public-key HE scheme `(heKeyGen, heEncrypt)`: draw `d ← setupGen n`,
uniform `sk₂ : ZMod (F.order d)`, `(pk_b, sk_b) ← heKeyGen n`, `C₂ ← heEncrypt n pk_b sk₂.val`,
give `(F.encDesc d, F.encode d (sk₂ • G), pk_b, C₂)` to `A`, and succeed iff `A`'s output equals
`sk₂` modulo `F.order d`. -/
@[expose] noncomputable def heDKSAPConfGame (F : PrimeOrderGroupFamily)
    (setupGen : ℕ → ProbComp F.Desc)
    (heKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (heEncrypt : ℕ → List Bool → ℕ → ProbComp (List Bool))
    (A : ℕ → List Bool × List Bool × List Bool × List Bool → ProbComp (List Bool))
    (n : ℕ) : Game := do
  let d ← ProbComp.eval (setupGen n)
  let sk₂ ← PMF.uniformOfFintype (ZMod (F.order d))
  let keys ← ProbComp.eval (heKeyGen n)
  let c₂ ← ProbComp.eval (heEncrypt n keys.1 sk₂.val)
  let guess ← ProbComp.eval (A n (F.encDesc d, F.encode d (sk₂ • F.generator d), keys.1, c₂))
  return decide ((ofBits guess : ZMod (F.order d)) = sk₂)

/-- Encoding of the 4-word input `(d, PK₂, pk_b, C₂)` given to an asymptotic HE-DKSAP
confidentiality adversary. -/
abbrev encConfInput : ℕ × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))

/-- Strict-PPT discrete-logarithm reduction built from a word-level confidentiality adversary
`A`: sample `(pk_b, _) ← heKeyGen n` and `C₀ ← heEncrypt n pk_b 0`, then run `A`. -/
@[expose] noncomputable def heDKSAPConfToDLWord (F : PrimeOrderGroupFamily)
    (heKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (heEncrypt : ℕ → List Bool → ℕ → ProbComp (List Bool))
    (A : ℕ → List Bool × List Bool × List Bool × List Bool → ProbComp (List Bool))
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let keys ← heKeyGen n
  let c₀ ← heEncrypt n keys.1 0
  A n (F.encDesc input.1, input.2, keys.1, c₀)

/-- `heDKSAPConfToDLWord` is uniform strict PPT whenever `heKeyGen`, `heEncrypt`, and `A` are. -/
theorem isPPTOn_heDKSAPConfToDLWord {F : PrimeOrderGroupFamily}
    {heKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {heEncrypt : ℕ → List Bool → ℕ → ProbComp (List Bool)}
    {A : ℕ → List Bool × List Bool × List Bool × List Bool → ProbComp (List Bool)}
    (hKG : IsPPTOn encUnary (encPair encBits encBits) heKeyGen)
    (hEnc : IsPPTOn (encPair encUnary (encPair encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => heEncrypt n pk m))
    (hA : IsPPTOn encConfInput encBits (fun x => A x.1 x.2)) :
    IsPPTOn (encPair encUnary (encPair F.encDesc encBits)) encBits
      (fun input => heDKSAPConfToDLWord F heKeyGen heEncrypt A input.1 input.2) := by
  unfold heDKSAPConfToDLWord
  let E0 := encPair encUnary (encPair F.encDesc encBits)
  let E1 := encPair E0 (encPair encBits encBits)
  let E2 := encPair E1 encBits
  have hKG' : IsPPTOn E0 (encPair encBits encBits)
      (fun x : ℕ × F.Desc × List Bool => heKeyGen x.1) :=
    hKG.preprocess (prepare := Prod.fst)
      (ComputableInPolyTime.fst encUnary (encPair F.encDesc encBits))
  have hEnc' : IsPPTOn E1 encBits
      (fun p : (ℕ × F.Desc × List Bool) × (List Bool × List Bool) => heEncrypt p.1.1 p.2.1 0) := by
    refine hEnc.preprocess
      (prepare := fun p : (ℕ × F.Desc × List Bool) × (List Bool × List Bool) =>
        (p.1.1, p.2.1, 0)) ?_
    have h0 := ComputableInPolyTime.fst E0 (encPair encBits encBits)
    have hkeys := ComputableInPolyTime.snd E0 (encPair encBits encBits)
    have hn := (ComputableInPolyTime.fst encUnary (encPair F.encDesc encBits)).comp h0
    have hpkb := (ComputableInPolyTime.fst encBits encBits).comp hkeys
    exact hn.prod (hpkb.prod (.const 0))
  have hDescBits : ComputableInPolyTime (fun d : F.Desc => F.encDesc d) F.encDesc encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hA' : IsPPTOn E2 encBits
      (fun p : ((ℕ × F.Desc × List Bool) × (List Bool × List Bool)) × List Bool =>
        A p.1.1.1 (F.encDesc p.1.1.2.1, p.1.1.2.2, p.1.2.1, p.2)) := by
    refine hA.preprocess
      (prepare := fun p : ((ℕ × F.Desc × List Bool) × (List Bool × List Bool)) × List Bool =>
        (p.1.1.1, F.encDesc p.1.1.2.1, p.1.1.2.2, p.1.2.1, p.2)) ?_
    have h1 := ComputableInPolyTime.fst E1 encBits
    have h0 := (ComputableInPolyTime.fst E0 (encPair encBits encBits)).comp h1
    have hkeys := (ComputableInPolyTime.snd E0 (encPair encBits encBits)).comp h1
    have hn := (ComputableInPolyTime.fst encUnary (encPair F.encDesc encBits)).comp h0
    have hdPair := (ComputableInPolyTime.snd encUnary (encPair F.encDesc encBits)).comp h0
    have hd := hDescBits.comp ((ComputableInPolyTime.fst F.encDesc encBits).comp hdPair)
    have hpk2 := (ComputableInPolyTime.snd F.encDesc encBits).comp hdPair
    have hpkb := (ComputableInPolyTime.fst encBits encBits).comp hkeys
    have hc0 := ComputableInPolyTime.snd E1 encBits
    exact hn.prod (hd.prod (hpk2.prod (hpkb.prod hc0)))
  exact hKG'.bind_with (hEnc'.bind_with hA')

/-- Encoding of the saved state `(dBits, ord, sk₂Mod, pk₂Bits, pkHE)` for
`heDKSAPConfToCPAWord`. -/
abbrev encConfState :
    List Bool × ℕ × ℕ × List Bool × List Bool ↪ List Bool :=
  encPair encBits (encPair encNat (encPair encNat (encPair encBits encBits)))

/-- Strict-PPT IND-CPA adversary built from a word-level HE-DKSAP confidentiality adversary `A`:
sample `d ← setupGen n` and `sk₂ ← F.sampleExp n d`, submit challenge pair `(sk₂ % q, 0)`,
and on challenge ciphertext `ct` test whether `A` recovers `sk₂ % q`. -/
@[expose] noncomputable def heDKSAPConfToCPAWord (F : PrimeOrderGroupFamily)
    (setupGen : ℕ → ProbComp F.Desc)
    (A : ℕ → List Bool × List Bool × List Bool × List Bool → ProbComp (List Bool)) :
    AdversaryOf ℕ where
  choose n pkHE := do
    let d ← setupGen n
    let sk₂ ← F.sampleExp n d
    let sk₂Mod := sk₂ % F.order d
    let pk₂Bits := F.encode d ((sk₂ : ZMod (F.order d)) • F.generator d)
    let st := encConfState (F.encDesc d, F.order d, sk₂Mod, pk₂Bits, pkHE)
    return ((sk₂Mod, 0), st)
  guess n st ct := do
    let dBits := unframe st
    let r1 := dropFrame st
    let ord := ofBits (unframe r1)
    let r2 := dropFrame r1
    let sk₂Mod := ofBits (unframe r2)
    let r3 := dropFrame r2
    let pk₂Bits := unframe r3
    let pkHE := dropFrame r3
    let guess ← A n (dBits, pk₂Bits, pkHE, ct)
    return decide (ofBits guess % ord = sk₂Mod)

/-- `heDKSAPConfToCPAWord` is uniform strict PPT whenever `setupGen` and `A` are. -/
theorem isPPT_heDKSAPConfToCPAWord {F : PrimeOrderGroupFamily}
    {setupGen : ℕ → ProbComp F.Desc}
    {A : ℕ → List Bool × List Bool × List Bool × List Bool → ProbComp (List Bool)}
    (hSetup : IsPPTOn encUnary F.encDesc setupGen)
    (hA : IsPPTOn encConfInput encBits (fun x => A x.1 x.2)) :
    (heDKSAPConfToCPAWord F setupGen A).IsPPT encNat where
  choose := by
    rw [Probability.IsPPT]
    let E0 := encPair encUnary encBits
    let E1 := encPair E0 F.encDesc
    let E2 := encPair E1 encNat
    have hSetup' : IsPPTOn E0 F.encDesc (fun x : ℕ × List Bool => setupGen x.1) :=
      hSetup.preprocess (prepare := Prod.fst) (ComputableInPolyTime.fst encUnary encBits)
    have hSamp : IsPPTOn E1 encNat
        (fun p : (ℕ × List Bool) × F.Desc => F.sampleExp p.1.1 p.2) :=
      F.isPPTOn_sampleExp
        ((ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst E0 F.encDesc))
        (ComputableInPolyTime.snd E0 F.encDesc)
    have hRet : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × F.Desc) × ℕ =>
          ((p.2 % F.order p.1.2, 0),
            encConfState (F.encDesc p.1.2, F.order p.1.2, p.2 % F.order p.1.2,
              F.encode p.1.2 ((p.2 : ZMod (F.order p.1.2)) • F.generator p.1.2), p.1.1.2)))
        E2 (encChoiceOut encNat) := by
      have h1 := ComputableInPolyTime.fst E1 encNat
      have h0 := (ComputableInPolyTime.fst E0 F.encDesc).comp h1
      have hd := (ComputableInPolyTime.snd E0 F.encDesc).comp h1
      have hsk := ComputableInPolyTime.snd E1 encNat
      have hpkHE := (ComputableInPolyTime.snd encUnary encBits).comp h0
      have hord := F.computableInPolyTime_order_comp hd
      have hskMod := ComputableInPolyTime.binary_mod' hsk hord
      have hDescBits : ComputableInPolyTime (fun d : F.Desc => F.encDesc d) F.encDesc encBits :=
        ComputableInPolyTime.of_eq fun _ => rfl
      have hdBits := hDescBits.comp hd
      have hpk2 := F.computableInPolyTime_encode_natCast_smul hd hsk
        (F.computableInPolyTime_encode_generator hd)
      have hst : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × F.Desc) × ℕ =>
            encConfState (F.encDesc p.1.2, F.order p.1.2, p.2 % F.order p.1.2,
              F.encode p.1.2 ((p.2 : ZMod (F.order p.1.2)) • F.generator p.1.2), p.1.1.2))
          E2 encBits :=
        (hdBits.prod (hord.prod (hskMod.prod (hpk2.prod hpkHE)))).encoding_comp
      exact (hskMod.prod (.const 0)).prod hst
    exact hSetup'.bind_with (hSamp.bind_with hRet.isPPTOn)
  guess := by
    let E0 := encGuessInput
    have hn := ComputableInPolyTime.fst encUnary (encPair encBits encBits)
    have hstct := ComputableInPolyTime.snd encUnary (encPair encBits encBits)
    have hst := (ComputableInPolyTime.fst encBits encBits).comp hstct
    have hct := (ComputableInPolyTime.snd encBits encBits).comp hstct
    have hdBits := ComputableInPolyTime.unframe.comp' hst
    have hr1 := ComputableInPolyTime.dropFrame.comp' hst
    have hord := ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.unframe.comp' hr1)
    have hr2 := ComputableInPolyTime.dropFrame.comp' hr1
    have hskMod := ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.unframe.comp' hr2)
    have hr3 := ComputableInPolyTime.dropFrame.comp' hr2
    have hpk2 := ComputableInPolyTime.unframe.comp' hr3
    have hpkHE := ComputableInPolyTime.dropFrame.comp' hr3
    have hRun : IsPPTOn E0 encBits
        (fun x : ℕ × List Bool × List Bool =>
          A x.1 (unframe x.2.1, unframe (dropFrame (dropFrame (dropFrame x.2.1))),
            dropFrame (dropFrame (dropFrame (dropFrame x.2.1))), x.2.2)) :=
      hA.preprocess
        (prepare := fun x : ℕ × List Bool × List Bool =>
          (x.1, unframe x.2.1, unframe (dropFrame (dropFrame (dropFrame x.2.1))),
            dropFrame (dropFrame (dropFrame (dropFrame x.2.1))), x.2.2))
        (hn.prod (hdBits.prod (hpk2.prod (hpkHE.prod hct))))
    have hCheck : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool =>
          decide (ofBits p.2 % ofBits (unframe (dropFrame p.1.2.1)) =
            ofBits (unframe (dropFrame (dropFrame p.1.2.1)))))
        (encPair E0 encBits) encBool := by
      have hp1 := ComputableInPolyTime.fst E0 encBits
      have hguess := ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.snd E0 encBits)
      exact (ComputableInPolyTime.binary_mod' hguess (hord.comp hp1)).decide_eq'
        (hskMod.comp hp1)
    exact hRun.bind_with hCheck.isPPTOn

/-- **Section VI.B.1 (Asymptotic Strict-PPT Data Confidentiality of HE-DKSAP)**
(`main.tex`, Definition 6 & Section VI.B.1, lines 450–452, 654–661):
if `F` satisfies the discrete-logarithm assumption (`F.DiscreteLog`) relative to a PPT
parameter generator `setupGen`, and `(heKeyGen, heEncrypt)` is a PPT `INDCPAOn`-secure
public-key encryption scheme admitting all pairs `(sk, 0)` with `sk < F.order d`, then every
uniform strict-PPT adversary `A` recovers Bob's spending secret key `sk₂` in
`heDKSAPConfGame` with negligible probability. -/
theorem heDKSAP_dataConfidentiality_of_discreteLog_and_indcpa
    {F : PrimeOrderGroupFamily} {setupGen : ℕ → ProbComp F.Desc}
    {valid : ℕ → List Bool → ℕ → ℕ → Bool}
    {heKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {heEncrypt : ℕ → List Bool → ℕ → ProbComp (List Bool)}
    (hSetup : IsPPTOn encUnary F.encDesc setupGen)
    (hKG : IsPPTOn encUnary (encPair encBits encBits) heKeyGen)
    (hEnc : IsPPTOn (encPair encUnary (encPair encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => heEncrypt n pk m))
    (hValid : ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      ∀ keys ∈ (ProbComp.eval (heKeyGen n)).support,
        ∀ m < F.order d, valid n keys.1 m 0 = true)
    (hDL : F.DiscreteLog (fun n => ProbComp.eval (setupGen n)))
    (hCPA : INDCPAOn valid encNat heKeyGen heEncrypt) :
    ∀ A : ℕ → List Bool × List Bool × List Bool × List Bool → ProbComp (List Bool),
      IsPPTOn encConfInput encBits (fun x => A x.1 x.2) →
      Negligible (fun n =>
        Game.succProbability (heDKSAPConfGame F setupGen heKeyGen heEncrypt A n)) := by
  intro A hA
  let advCPA := heDKSAPConfToCPAWord F setupGen A
  let advDL := heDKSAPConfToDLWord F heKeyGen heEncrypt A
  have hCPA_neg : Negligible fun n =>
      Game.advantage
        (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA false n))
        (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA true n)) :=
    hCPA advCPA (isPPT_heDKSAPConfToCPAWord hSetup hA)
  have hDL_neg : Negligible fun n =>
      Game.succProbability (F.discreteLogGame (fun k => ProbComp.eval (setupGen k)) advDL n) :=
    hDL advDL (isPPTOn_heDKSAPConfToDLWord hKG hEnc hA)
  have hHop0 : ∀ n, Game.advantage
      (heDKSAPConfGame F setupGen heKeyGen heEncrypt A n)
      (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA false n)) ≤ 1 / 2 ^ n := by
    intro n
    have heq : ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA false n) =
        (ProbComp.eval (setupGen n)).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun sk₂ =>
            (ProbComp.eval (heKeyGen n)).bind fun keys =>
              (ProbComp.eval (heEncrypt n keys.1 (sk₂ % F.order d))).bind fun ct =>
                (ProbComp.eval (A n (F.encDesc d,
                  F.encode d ((sk₂ : ZMod (F.order d)) • F.generator d), keys.1, ct))).bind
                  fun guess =>
                    PMF.pure (decide ((ofBits guess : ZMod (F.order d)) =
                      (sk₂ : ZMod (F.order d)))) := by
      rw [eval_gameOn]
      simp only [advCPA, heDKSAPConfToCPAWord, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_map, Function.comp_def, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, ChoiceOut.msg₀_mk, ChoiceOut.msg₁_mk, ChoiceOut.state_mk]
      rw [PMF.bind_comm (ProbComp.eval (heKeyGen n))]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
      rw [PMF.bind_comm (ProbComp.eval (heKeyGen n))]
      refine congrArg _ (funext fun sk₂ => ?_)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
      have hlt : sk₂ % F.order d < F.order d := Nat.mod_lt sk₂ (F.prime_order d).pos
      simp only [hValid n d hd keys hkeys (sk₂ % F.order d) hlt, ↓reduceIte, Bool.false_eq_true,
        encConfState, unframe_encPair, dropFrame_encPair, ofBits_encNat]
      refine congrArg _ (funext fun ct => congrArg _ (funext fun guess => ?_))
      have hiff : (ofBits guess % F.order d = sk₂ % F.order d) ↔
          ((ofBits guess : ZMod (F.order d)) = (sk₂ : ZMod (F.order d))) :=
        (ZMod.natCast_eq_natCast_iff' (ofBits guess) sk₂ (F.order d)).symm
      simp only [hiff]
    rw [heq, heDKSAPConfGame, Game.advantage_comm]
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    simpa only [ZMod.val_natCast, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] using
      F.advantage_bind_sampleExp_le n d fun sk₂ : ZMod (F.order d) =>
        (ProbComp.eval (heKeyGen n)).bind fun keys =>
          (ProbComp.eval (heEncrypt n keys.1 sk₂.val)).bind fun ct =>
            (ProbComp.eval (A n (F.encDesc d, F.encode d (sk₂ • F.generator d), keys.1, ct))).bind
              fun guess => PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = sk₂))
  have hHop1 : ∀ n, Game.advantage
      (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA true n))
      (F.discreteLogGame (fun k => ProbComp.eval (setupGen k)) advDL n) ≤ 1 / 2 ^ n := by
    intro n
    have heq : ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA true n) =
        (ProbComp.eval (setupGen n)).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun sk₂ =>
            (ProbComp.eval (heKeyGen n)).bind fun keys =>
              (ProbComp.eval (heEncrypt n keys.1 0)).bind fun ct =>
                (ProbComp.eval (A n (F.encDesc d,
                  F.encode d ((sk₂ : ZMod (F.order d)) • F.generator d), keys.1, ct))).bind
                  fun guess =>
                    PMF.pure (decide ((ofBits guess : ZMod (F.order d)) =
                      (sk₂ : ZMod (F.order d)))) := by
      rw [eval_gameOn]
      simp only [advCPA, heDKSAPConfToCPAWord, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_map, Function.comp_def, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, ChoiceOut.msg₀_mk, ChoiceOut.msg₁_mk, ChoiceOut.state_mk]
      rw [PMF.bind_comm (ProbComp.eval (heKeyGen n))]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
      rw [PMF.bind_comm (ProbComp.eval (heKeyGen n))]
      refine congrArg _ (funext fun sk₂ => ?_)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
      have hlt : sk₂ % F.order d < F.order d := Nat.mod_lt sk₂ (F.prime_order d).pos
      simp only [hValid n d hd keys hkeys (sk₂ % F.order d) hlt, ↓reduceIte,
        encConfState, unframe_encPair, dropFrame_encPair, ofBits_encNat]
      refine congrArg _ (funext fun ct => congrArg _ (funext fun guess => ?_))
      have hiff : (ofBits guess % F.order d = sk₂ % F.order d) ↔
          ((ofBits guess : ZMod (F.order d)) = (sk₂ : ZMod (F.order d))) :=
        (ZMod.natCast_eq_natCast_iff' (ofBits guess) sk₂ (F.order d)).symm
      simp only [hiff]
    rw [heq]
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    have hdl : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk₂ =>
        (ProbComp.eval (heKeyGen n)).bind fun keys =>
          (ProbComp.eval (heEncrypt n keys.1 0)).bind fun ct =>
            (ProbComp.eval (A n (F.encDesc d, F.encode d (sk₂ • F.generator d), keys.1, ct))).bind
              fun guess => PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = sk₂))) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (ProbComp.eval (advDL n (d, F.encode d (α • F.generator d)))).bind fun guess =>
            PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = α)) := by
      simp only [advDL, heDKSAPConfToDLWord, ProbComp.eval_bind, PMF.bind_bind]
    simpa only [PrimeOrderGroupFamily.discreteLogGame, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, ← hdl] using
      F.advantage_bind_sampleExp_le n d fun sk₂ : ZMod (F.order d) =>
        (ProbComp.eval (heKeyGen n)).bind fun keys =>
          (ProbComp.eval (heEncrypt n keys.1 0)).bind fun ct =>
            (ProbComp.eval (A n (F.encDesc d, F.encode d (sk₂ • F.generator d), keys.1, ct))).bind
              fun guess => PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = sk₂))
  have h1 : Negligible (fun n => (1 / 2 ^ n : ℝ≥0)) := by
    simpa only [Nat.cast_one] using negligible_const_div_two_pow 1
  refine negligible_of_le (((h1.add hCPA_neg).add h1).add hDL_neg) fun n => ?_
  rw [← Game.advantage_pure_false]
  calc Game.advantage (heDKSAPConfGame F setupGen heKeyGen heEncrypt A n) (PMF.pure false)
      ≤ Game.advantage (heDKSAPConfGame F setupGen heKeyGen heEncrypt A n)
          (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA false n)) +
        Game.advantage (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA false n))
          (PMF.pure false) := Game.advantage_triangle _ _ _
    _ ≤ 1 / 2 ^ n + (Game.advantage
          (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA false n))
          (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA true n)) +
        (Game.advantage (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA true n))
          (F.discreteLogGame (fun k => ProbComp.eval (setupGen k)) advDL n) +
        Game.advantage (F.discreteLogGame (fun k => ProbComp.eval (setupGen k)) advDL n)
          (PMF.pure false))) := by
        refine add_le_add (hHop0 n) ?_
        refine (Game.advantage_triangle _
          (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA true n)) _).trans ?_
        exact add_le_add le_rfl (Game.advantage_triangle _ _ _)
    _ ≤ 1 / 2 ^ n + Game.advantage
          (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA false n))
          (ProbComp.eval (gameOn valid heKeyGen heEncrypt advCPA true n)) +
        1 / 2 ^ n + Game.succProbability
          (F.discreteLogGame (fun k => ProbComp.eval (setupGen k)) advDL n) := by
        rw [Game.advantage_pure_false, add_assoc, add_assoc]
        gcongr
        exact hHop1 n

/-- **Corollary (Strict-PPT Data Confidentiality of HE-DKSAP-Paillier from DiscreteLog + DCR)**:
combining `heDKSAP_dataConfidentiality_of_discreteLog_and_indcpa` with
`Paillier.DCR.indcpaOn_paillier`, under `DiscreteLog` and `DCR` (when every supported Paillier
modulus exceeds every supported group order and has `n`-bit primes), HE-DKSAP-Paillier achieves
asymptotic strict-PPT data confidentiality. -/
theorem heDKSAP_paillier_dataConfidentiality_of_dl_and_dcr
    {F : PrimeOrderGroupFamily} {setupGen : ℕ → ProbComp F.Desc}
    {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hSetup : IsPPTOn encUnary F.encDesc setupGen)
    (hGen : IsPPTOn encUnary BalancedModulus.encDesc gen)
    (hSize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hOrder : ∀ n, ∀ gDesc ∈ (ProbComp.eval (setupGen n)).support,
      ∀ pDesc ∈ (ProbComp.eval (gen n)).support, F.order gDesc ≤ pDesc.modulus)
    (hDL : F.DiscreteLog (fun n => ProbComp.eval (setupGen n)))
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    ∀ A : ℕ → List Bool × List Bool × List Bool × List Bool → ProbComp (List Bool),
      IsPPTOn encConfInput encBits (fun x => A x.1 x.2) →
      Negligible (fun n =>
        Game.succProbability
          (heDKSAPConfGame F setupGen (Paillier.keyGen gen) Paillier.encrypt A n)) := by
  refine heDKSAP_dataConfidentiality_of_discreteLog_and_indcpa hSetup
    (Paillier.isPPTOn_keyGen hGen) Paillier.isPPTOn_encrypt ?_ hDL
    (Paillier.DCR.indcpaOn_paillier hSize hDCR)
  intro n gDesc hgDesc keys hkeys m hm
  simp only [Paillier.keyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨pDesc, hpDesc, rfl⟩ := hkeys
  simp only [Paillier.validMessages, ofBits_encNat, decide_eq_true_eq]
  have hle := hOrder n gDesc hgDesc pDesc hpDesc
  have hpos : 0 < pDesc.modulus := by have := pDesc.one_lt_modulus; omega
  exact ⟨lt_of_lt_of_le hm hle, hpos⟩

/-! ### Section VI.B.2: Unlinkability (Definition 7) -/

/-- **One-time stealth public-key uniformity (`main.tex`, Section VI.B.2, lines 663–664)**:
for any recipient public key `pk₂ : F.Carrier d`, drawing Alice's ephemeral key `sk₁` uniformly
in `ZMod (F.order d)` makes the stealth public key `PK_z = sk₁ • G + pk₂` distributed
identically to `sk₁ • G` (uniform on `F.Carrier d`), independent of `pk₂`. -/
theorem heDKSAP_stealthPublicKey_uniform {α : Type*} (F : PrimeOrderGroupFamily)
    (d : F.Desc) (pk₂ : F.Carrier d) (f : F.Carrier d → PMF α) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk₁ =>
      f (sk₁ • F.generator d + pk₂)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk₁ => f (sk₁ • F.generator d) :=
  F.uniform_smul_generator_add d pk₂ f

/-- **Definition 7 & Section VI.B.2 (Information-theoretic stealth-address unlinkability)**
(`main.tex`, lines 454–456, 663–664):
for ANY two recipient spending public keys `pk₂₀, pk₂₁ : F.Carrier d`, any address derivation
map `pkToAddress : F.Carrier d → Addr`, and any (even computationally unbounded) distinguisher
`D : Addr → ProbComp Bool`, the advantage of distinguishing whether a generated stealth address
`SA = pkToAddress (sk₁ • G + pk₂_b)` belongs to `pk₂₀` or `pk₂₁` is identically `0`. -/
theorem heDKSAP_address_unlinkable {Addr : Type*} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pkToAddress : F.Carrier d → Addr) (pk₂₀ pk₂₁ : F.Carrier d)
    (D : Addr → ProbComp Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk₁ =>
        ProbComp.eval (D (pkToAddress (sk₁ • F.generator d + pk₂₀))))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk₁ =>
        ProbComp.eval (D (pkToAddress (sk₁ • F.generator d + pk₂₁)))) = 0 := by
  rw [heDKSAP_stealthPublicKey_uniform F d pk₂₀ (fun x => ProbComp.eval (D (pkToAddress x))),
    heDKSAP_stealthPublicKey_uniform F d pk₂₁ (fun x => ProbComp.eval (D (pkToAddress x))),
    Game.advantage_self]

/-- Paillier HE-DKSAP transcript unlinkability game at fixed modulus `N` and group parameters
`d`: given a recipient key `sk₂ : ZMod (F.order d)` (mapped to `ZMod N`), draw uniform ephemeral
`sk₁ : ZMod (F.order d)`, compute `PK_z = sk₁ • G + sk₂ • G` and `C = C₁ * C₂` where
`C₁ ← paillierEncrypt N sk₁.val`, `C₂ ← paillierEncrypt N sk₂.val`, and invoke `D PK_z C`. -/
@[expose] noncomputable def heDKSAPPaillierTranscriptExp (F : PrimeOrderGroupFamily) (d : F.Desc)
    (N : ℕ) [NeZero N] (sk₂ : ZMod (F.order d))
    (D : F.Carrier d → (ZMod (N ^ 2))ˣ → ProbComp Bool) : Experiment := do
  let sk₁ ← ProbComp.uniform (ZMod (F.order d))
  let c₁ ← paillierEncrypt N (sk₁.val : ZMod N)
  let c₂ ← paillierEncrypt N (sk₂.val : ZMod N)
  D (sk₁ • F.generator d + sk₂ • F.generator d) (c₁ * c₂)

/-- Two-stage Paillier CPA adversary replacing `C = C₁ * C₂` (distributed as an encryption of
`sk₁ + sk₂`) with an encryption of `0` inside `heDKSAPPaillierTranscriptExp`. -/
@[expose] noncomputable def transcriptToPaillierCPA (F : PrimeOrderGroupFamily) (d : F.Desc)
    (N : ℕ) (sk₂ : ZMod (F.order d))
    (D : F.Carrier d → (ZMod (N ^ 2))ˣ → ProbComp Bool) :
    TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool (F.Carrier d) where
  choose _ := do
    let sk₁ ← ProbComp.uniform (ZMod (F.order d))
    return (⟨(sk₁.val : ZMod N) + (sk₂.val : ZMod N), 0⟩,
      sk₁ • F.generator d + sk₂ • F.generator d)
  guess pkZ c := D pkZ c

/-- **Computational transcript unlinkability of HE-DKSAP-Paillier under DCR**
(`main.tex`, Definition 7 & Sections VI.B.2, VI.B.4):
even when the distinguisher observes BOTH the stealth public key `PK_z` AND the combined
homomorphic ciphertext `C = C₁ * C₂ mod N ^ 2`, its advantage in distinguishing recipient `sk₂₀`
from recipient `sk₂₁` is bounded by the sum of four DCR advantages (`paillierToDCR`). -/
theorem heDKSAP_paillier_transcript_unlinkability_le_dcr (F : PrimeOrderGroupFamily) (d : F.Desc)
    (N : ℕ) [NeZero N] (sk₂₀ sk₂₁ : ZMod (F.order d))
    (D : F.Carrier d → (ZMod (N ^ 2))ˣ → ProbComp Bool) :
    Experiment.advantage
      (heDKSAPPaillierTranscriptExp F d N sk₂₀ D)
      (heDKSAPPaillierTranscriptExp F d N sk₂₁ D) ≤
      dcrAdvantage N (paillierToDCR N (transcriptToPaillierCPA F d N sk₂₀ D) false) +
      dcrAdvantage N (paillierToDCR N (transcriptToPaillierCPA F d N sk₂₀ D) true) +
      (dcrAdvantage N (paillierToDCR N (transcriptToPaillierCPA F d N sk₂₁ D) false) +
       dcrAdvantage N (paillierToDCR N (transcriptToPaillierCPA F d N sk₂₁ D) true)) := by
  have hReal (sk₂ : ZMod (F.order d)) :
      ProbComp.eval (heDKSAPPaillierTranscriptExp F d N sk₂ D) =
        ProbComp.eval (paillierCPAExperiment N (transcriptToPaillierCPA F d N sk₂ D) false) := by
    simp only [heDKSAPPaillierTranscriptExp, paillierCPAExperiment, eval_lrExperiment,
      transcriptToPaillierCPA, ite_true, MessagePair.select_false, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun sk₁ => ?_)
    have hmul := eval_paillierEncrypt_mul_paillierEncrypt (N := N)
      (sk₁.val : ZMod N) (sk₂.val : ZMod N)
    simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hmul
    rw [← hmul]
    simp only [PMF.bind_bind, PMF.pure_bind]
  have hIdeal :
      ProbComp.eval (paillierCPAExperiment N (transcriptToPaillierCPA F d N sk₂₀ D) true) =
        ProbComp.eval (paillierCPAExperiment N (transcriptToPaillierCPA F d N sk₂₁ D) true) := by
    simp only [paillierCPAExperiment, eval_lrExperiment, transcriptToPaillierCPA, ite_true,
      MessagePair.select_true, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    rw [heDKSAP_stealthPublicKey_uniform F d (sk₂₀ • F.generator d)
        (fun pkZ => (ProbComp.eval (paillierEncrypt N 0)).bind fun c => ProbComp.eval (D pkZ c)),
      heDKSAP_stealthPublicKey_uniform F d (sk₂₁ • F.generator d)
        (fun pkZ => (ProbComp.eval (paillierEncrypt N 0)).bind fun c => ProbComp.eval (D pkZ c))]
  rw [Experiment.advantage, hReal sk₂₀, hReal sk₂₁]
  refine (Game.advantage_triangle _
    (ProbComp.eval (paillierCPAExperiment N (transcriptToPaillierCPA F d N sk₂₀ D) true)) _).trans
      ?_
  refine add_le_add (paillierCPAAdvantage_le_dcrAdvantage _) ?_
  rw [hIdeal, Game.advantage_comm]
  exact paillierCPAAdvantage_le_dcrAdvantage _

/-! ### Section VI.B.4 (Part 1): DCRA (Definition 10) and CPA Security of HE-DKSAP-Paillier -/

/-- **Definition 10 (Decisional Composite Residuosity Assumption — DCRA)** (`main.tex`,
lines 672–677) recalled from `CslibFrontier`. -/
abbrev DCRAssumption := Cslib.Crypto.DCR

/-- **Section VI.B.4 Proof (Asymptotic Strict-PPT IND-CPA security of Paillier under DCRA)**
(`main.tex`, lines 679–681) recalled directly from `CslibFrontier`. -/
theorem heDKSAP_paillier_indcpa {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCRAssumption fun n => ProbComp.eval (gen n)) :
    INDCPAOn Paillier.validMessages encNat (Paillier.keyGen gen) Paillier.encrypt :=
  Paillier.DCR.indcpaOn_paillier hsize hDCR

/-- **Fixed-modulus Paillier CPA-to-DCR reduction** (`main.tex`, lines 679–681) recalled directly
from `CslibFrontier`. -/
theorem heDKSAP_paillier_fixed_cpa_le_dcr {N : ℕ} [NeZero N] {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) :
    paillierCPAAdvantage N A ≤
      dcrAdvantage N (paillierToDCR N A false) + dcrAdvantage N (paillierToDCR N A true) :=
  paillierCPAAdvantage_le_dcrAdvantage A

/-- Two-ciphertext Paillier experiment matching Section VI.B.4 line 680 ("`A` receives two
ciphertexts `C₁` and `C₂`"): independently encrypt `m₁` and `m₂` under modulus `N` and pass
`(C₁, C₂)` to `D`. -/
@[expose] noncomputable def paillierPairExp (N : ℕ) [NeZero N] (m₁ m₂ : ZMod N)
    (D : (ZMod (N ^ 2))ˣ → (ZMod (N ^ 2))ˣ → ProbComp Bool) : Experiment := do
  let c₁ ← paillierEncrypt N m₁
  let c₂ ← paillierEncrypt N m₂
  D c₁ c₂

/-- First-hop single-ciphertext Paillier CPA adversary switching `m₁₀` to `m₁₁` while fixing
`m₂₀`. -/
@[expose] noncomputable def paillierPairHop1 (N : ℕ) [NeZero N] (m₁₀ m₁₁ m₂₀ : ZMod N)
    (D : (ZMod (N ^ 2))ˣ → (ZMod (N ^ 2))ˣ → ProbComp Bool) :
    TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool Unit where
  choose _ := pure (⟨m₁₀, m₁₁⟩, ())
  guess _ c₁ := do
    let c₂ ← paillierEncrypt N m₂₀
    D c₁ c₂

/-- Second-hop single-ciphertext Paillier CPA adversary switching `m₂₀` to `m₂₁` while fixing
`m₁₁`. -/
@[expose] noncomputable def paillierPairHop2 (N : ℕ) [NeZero N] (m₁₁ m₂₀ m₂₁ : ZMod N)
    (D : (ZMod (N ^ 2))ˣ → (ZMod (N ^ 2))ˣ → ProbComp Bool) :
    TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool Unit where
  choose _ := pure (⟨m₂₀, m₂₁⟩, ())
  guess _ c₂ := do
    let c₁ ← paillierEncrypt N m₁₁
    D c₁ c₂

/-- **Section VI.B.4 Proof (Two-ciphertext CPA security of HE-DKSAP-Paillier under DCRA)**
(`main.tex`, lines 679–681):
for any two key pairs `(sk₁₀, sk₂₀)` and `(sk₁₁, sk₂₁)` in `(ZMod N)²` and any distinguisher
`D` receiving `(C₁, C₂)`, the distinguishing advantage is at most the sum of four DCR
advantages. -/
theorem heDKSAP_paillier_two_ciphertext_cpa_le_dcr (N : ℕ) [NeZero N]
    (sk₁₀ sk₂₀ sk₁₁ sk₂₁ : ZMod N)
    (D : (ZMod (N ^ 2))ˣ → (ZMod (N ^ 2))ˣ → ProbComp Bool) :
    Experiment.advantage
      (paillierPairExp N sk₁₀ sk₂₀ D) (paillierPairExp N sk₁₁ sk₂₁ D) ≤
      dcrAdvantage N (paillierToDCR N (paillierPairHop1 N sk₁₀ sk₁₁ sk₂₀ D) false) +
      dcrAdvantage N (paillierToDCR N (paillierPairHop1 N sk₁₀ sk₁₁ sk₂₀ D) true) +
      (dcrAdvantage N (paillierToDCR N (paillierPairHop2 N sk₁₁ sk₂₀ sk₂₁ D) false) +
       dcrAdvantage N (paillierToDCR N (paillierPairHop2 N sk₁₁ sk₂₀ sk₂₁ D) true)) := by
  have h1f : ProbComp.eval (paillierPairExp N sk₁₀ sk₂₀ D) =
      ProbComp.eval (paillierCPAExperiment N (paillierPairHop1 N sk₁₀ sk₁₁ sk₂₀ D) false) := by
    simp [paillierPairExp, paillierCPAExperiment, eval_lrExperiment, paillierPairHop1]
  have h1t : ProbComp.eval (paillierPairExp N sk₁₁ sk₂₀ D) =
      ProbComp.eval (paillierCPAExperiment N (paillierPairHop1 N sk₁₀ sk₁₁ sk₂₀ D) true) := by
    simp [paillierPairExp, paillierCPAExperiment, eval_lrExperiment, paillierPairHop1]
  have h2f : ProbComp.eval (paillierPairExp N sk₁₁ sk₂₀ D) =
      ProbComp.eval (paillierCPAExperiment N (paillierPairHop2 N sk₁₁ sk₂₀ sk₂₁ D) false) := by
    simp only [paillierPairExp, paillierCPAExperiment, eval_lrExperiment, paillierPairHop2,
      ite_true, MessagePair.select_false, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_comm]
  have h2t : ProbComp.eval (paillierPairExp N sk₁₁ sk₂₁ D) =
      ProbComp.eval (paillierCPAExperiment N (paillierPairHop2 N sk₁₁ sk₂₀ sk₂₁ D) true) := by
    simp only [paillierPairExp, paillierCPAExperiment, eval_lrExperiment, paillierPairHop2,
      ite_true, MessagePair.select_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_comm]
  rw [Experiment.advantage]
  refine (Game.advantage_triangle _ (ProbComp.eval (paillierPairExp N sk₁₁ sk₂₀ D)) _).trans ?_
  refine add_le_add ?_ ?_
  · rw [h1f, h1t]
    exact paillierCPAAdvantage_le_dcrAdvantage _
  · rw [h2f, h2t]
    exact paillierCPAAdvantage_le_dcrAdvantage _

/-- **HE-DKSAP-Paillier on-chain ciphertext view `(C₂, C = C₁ * C₂)` CPA security under DCRA**
(`main.tex`, Algorithm 1 & Section VI.B.4): follows immediately from two-ciphertext CPA
security by post-processing `(C₁, C₂) ↦ (C₂, C₁ * C₂)`. -/
theorem heDKSAP_paillier_protocol_view_cpa_le_dcr (N : ℕ) [NeZero N]
    (sk₁₀ sk₂₀ sk₁₁ sk₂₁ : ZMod N)
    (D : (ZMod (N ^ 2))ˣ → (ZMod (N ^ 2))ˣ → ProbComp Bool) :
    let view (a b : ZMod N) : Experiment := do
      let c₁ ← paillierEncrypt N a
      let c₂ ← paillierEncrypt N b
      D c₂ (c₁ * c₂)
    Experiment.advantage (view sk₁₀ sk₂₀) (view sk₁₁ sk₂₁) ≤
      dcrAdvantage N (paillierToDCR N
        (paillierPairHop1 N sk₁₀ sk₁₁ sk₂₀ (fun c₁ c₂ => D c₂ (c₁ * c₂))) false) +
      dcrAdvantage N (paillierToDCR N
        (paillierPairHop1 N sk₁₀ sk₁₁ sk₂₀ (fun c₁ c₂ => D c₂ (c₁ * c₂))) true) +
      (dcrAdvantage N (paillierToDCR N
        (paillierPairHop2 N sk₁₁ sk₂₀ sk₂₁ (fun c₁ c₂ => D c₂ (c₁ * c₂))) false) +
       dcrAdvantage N (paillierToDCR N
        (paillierPairHop2 N sk₁₁ sk₂₀ sk₂₁ (fun c₁ c₂ => D c₂ (c₁ * c₂))) true)) :=
  heDKSAP_paillier_two_ciphertext_cpa_le_dcr N sk₁₀ sk₂₀ sk₁₁ sk₂₁ (fun c₁ c₂ => D c₂ (c₁ * c₂))

/-- Non-degenerate witness verifying `IsECDLPInstance` on `secp256k1Curve (ZMod 11)` with
distinct nonzero points `P` and `Q = 2 • P`. -/
theorem ecdlp_nonvacuity :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ P Q : (secp256k1Curve (ZMod 11)).toAffine.Point,
      P ≠ 0 ∧ Q ≠ 0 ∧ P ≠ Q ∧ IsECDLPInstance (secp256k1Curve (ZMod 11)) P Q := by
  have hns : (secp256k1Curve (ZMod 11)).toAffine.Nonsingular 2 2 :=
    secp256k1Curve_point_2_2_nonsingular
  have h2y : (2 : ZMod 11) ≠ (secp256k1Curve (ZMod 11)).toAffine.negY 2 2 := by
    rw [secp256k1Curve_negY]
    decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : (secp256k1Curve (ZMod 11)).toAffine.Point := .some 2 2 hns
  have hP0 : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns
  have h2P_ne0 : (2 : ℤ) • P ≠ 0 := by
    have hadd : P + P = .some _ _ (WeierstrassCurve.Affine.nonsingular_add hns hns
        fun hxy => h2y hxy.2) :=
      WeierstrassCurve.Affine.Point.add_of_Y_ne h2y
    rw [two_zsmul, hadd]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have hPne : P ≠ (2 : ℤ) • P := by
    intro h
    have h0 : P = 0 := by
      have h' : P + 0 = P + P := by simpa only [add_zero, two_zsmul] using h
      exact (add_left_cancel h').symm
    exact hP0 h0
  exact ⟨P, (2 : ℤ) • P, hP0, h2P_ne0, hPne, (isECDLPInstance_iff _ _ _).mpr ⟨2, rfl⟩⟩

end Papers.arxiv_2312_10698
