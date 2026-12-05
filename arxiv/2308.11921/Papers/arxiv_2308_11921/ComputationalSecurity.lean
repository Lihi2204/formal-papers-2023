module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan De Oliveira Nunes, Seoyeon Hwang,
   Sashidhar Jakkamsetti, Norrathep Rattanavipanon, Gene Tsudik, "PARseL: Towards a Verified
   Root-of-Trust over seL4", arXiv:2308.11921, https://arxiv.org/abs/2308.11921. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.HashAndSign
public import CslibFrontier.Crypto.Computational.MAC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Computational Cryptographic Security Reductions for PARseL

Eliminates idealized unforgeability and collision-freeness assumptions from Section 6
(`sec:security_analysis`, `main.tex:1017-1058`) and Equation (1) (`eq:sign`, `main.tex:679-681`)
of `arXiv:2308.11921` via asymptotic polynomial-time (PPT) cryptographic reductions over
`CslibFrontier.Crypto.Computational`:

1. **Two-level PARseL Attestation Hash (`parselAttestHash`)**:
   On an encoded attestation triple `(chal, pk, bin)`, computes the boot measurement
   `m := H s bin` followed by the domain-separated runtime payload hash
   `H s (false :: encAttestTriple (chal, pk, m))` (and `H s (true :: x)` on non-triple words).
   We prove `parselAttestHash` is polynomial-time, length-preserving, and **collision-resistant**
   (`parselAttestHash_collisionResistant`) directly from `CollisionResistant H` via
   `Cslib.Crypto.CollisionResistantOn.of_extract`.
2. **Asymmetric PARseL (`EdDSA` / `SignatureScheme` + `HashFamily`, `main.tex:507, 686-697, 870`)**:
   Instantiates `Cslib.Crypto.HashAndSign.scheme S (parselAttestHash H)` as `parselAsymScheme`,
   proving:
   * `parselAsymScheme_sign_triple` & `parselAsymScheme_verify_triple`: exact Equation (1)
     semantics on `(chal, pk, bin)`;
   * `parselAsymScheme_eufCma`: full adaptive `WordSignatureScheme.EUFCMA` security directly from
     `S.EUFCMA` and `HashFamily H` via `Cslib.Crypto.SignatureScheme.EUFCMA.wordEUFCMA_hashAndSign`
     (simultaneously covering Cases (1), (2), and (3) of Section 6 against arbitrary oracle-PPT
     adversaries);
   * `parselAsymScheme_broken_of_boot_collision`: asymptotic sharpness converse via
     `Cslib.Crypto.HashAndSign.not_eufCMA_scheme_of_collision` showing that key-independent boot
     hash collisions break security with probability `1`.
3. **Symmetric PARseL (`HMAC` / `MACScheme` + `HashFamily`, `main.tex:507, 870`)**:
   Defines the adaptive symmetric PARseL attestation game `parselSymGame M H` for any `MACScheme`
   with `M.msgLen = id` and proves `parselSym_eufCma`: every oracle-PPT adversary has negligible
   forging probability under `M.EUFCMA` and `HashFamily H`, via an explicit pointwise reduction
   bound `succProbability_parselSymGame_le`.

## Main definitions

* `Papers.arxiv_2308_11921.encAttestTriple`, `Papers.arxiv_2308_11921.attestTripleDecoder`:
  injective polynomial-time encoding and decoding of `(chal, pk, bin)` bit-string triples.
* `Papers.arxiv_2308_11921.parselAttestHash`: two-level PARseL boot-measurement + runtime
  attestation hash family built from a keyed `HashFamily H`.
* `Papers.arxiv_2308_11921.parselAsymScheme`: asymmetric PARseL `WordSignatureScheme` built via
  `Cslib.Crypto.HashAndSign.scheme`.
* `Papers.arxiv_2308_11921.parselSymGame`: adaptive symmetric PARseL MAC attestation game.

## Main results

* `Papers.arxiv_2308_11921.parselAttestHash_collisionResistant`: collision resistance of
  `parselAttestHash H` reduced to `CollisionResistant H`.
* `Papers.arxiv_2308_11921.parselAsymScheme_eufCma`: full `EUFCMA` security of asymmetric
  PARseL from `S.EUFCMA` and `HashFamily H`.
* `Papers.arxiv_2308_11921.parselAsymScheme_broken_of_boot_collision`: converse showing boot
  hash collisions yield a probability-1 PPT attack.
* `Papers.arxiv_2308_11921.succProbability_parselSymGame_le`,
  `Papers.arxiv_2308_11921.parselSym_eufCma`: tight pointwise reduction and negligible-advantage
  security of symmetric PARseL from `M.EUFCMA` and `HashFamily H`.
-/

public section

namespace Papers.arxiv_2308_11921

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Framing injection encoding a triple `(chal, pk, bin)` of bit strings into a single `List Bool`
(reusing `Cslib.Crypto.encBitsTriple`). -/
abbrev encAttestTriple : List Bool × List Bool × List Bool ↪ List Bool :=
  encBitsTriple

/-- Polynomial-time total decoder for `encAttestTriple`. -/
def attestTripleDecoder : Decoder encAttestTriple :=
  Decoder.bits.pair (Decoder.bits.pair Decoder.bits)

/-- Domain-separated inner preimage builder for `parselAttestHash`:
on any properly encoded attestation triple `x = encAttestTriple (chal, pk, bin)`, produces
`false :: encAttestTriple (chal, pk, H s bin)` (boot measurement nested inside the runtime payload);
on non-triple words, produces `true :: x`. -/
def parselAttestInner (H : List Bool → List Bool → List Bool) (s x : List Bool) : List Bool :=
  if encAttestTriple (attestTripleDecoder.decode x) == x then
    let t := attestTripleDecoder.decode x
    false :: encAttestTriple (t.1, t.2.1, H s t.2.2)
  else
    true :: x

/-- Domain-separated two-level PARseL attestation hash on arbitrary bit words:
on any properly encoded attestation triple `x = encAttestTriple (chal, pk, bin)`, computes
`H s (false :: encAttestTriple (chal, pk, H s bin))` (boot-time measurement `H s bin` nested inside
runtime payload hash); on non-triple words, computes `H s (true :: x)`. -/
def parselAttestHash (H : List Bool → List Bool → List Bool) (s x : List Bool) : List Bool :=
  H s (parselAttestInner H s x)

/-- On any encoded attestation triple `(chal, pk, bin)`, `parselAttestHash` computes the exact
two-level PARseL hash `H s (false :: encAttestTriple (chal, pk, H s bin))`. -/
theorem parselAttestHash_encAttestTriple (H : List Bool → List Bool → List Bool)
    (s chal pk bin : List Bool) :
    parselAttestHash H s (encAttestTriple (chal, pk, bin)) =
      H s (false :: encAttestTriple (chal, pk, H s bin)) := by
  unfold parselAttestHash parselAttestInner
  rw [attestTripleDecoder.decode_enc (chal, pk, bin)]
  simp

/-- `parselAttestHash H` preserves digest length `s.length` whenever `H` does. -/
theorem parselAttestHash_length_eq {H : List Bool → List Bool → List Bool}
    (hlen : ∀ s msg, (H s msg).length = s.length) (s x : List Bool) :
    (parselAttestHash H s x).length = s.length :=
  hlen s (parselAttestInner H s x)

private theorem computableInPolyTime_parselAttestInner {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits) :
    ComputableInPolyTime (fun p : List Bool × List Bool => parselAttestInner H p.1 p.2)
      (encPair encBits encBits) encBits := by
  have hdec := attestTripleDecoder.computableInPolyTime
  have henc : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool =>
      encAttestTriple t)
      (encPair encBits (encPair encBits encBits)) encBits := .of_eq fun _ => rfl
  unfold parselAttestInner
  polytime

/-- `parselAttestHash H` is computable in deterministic polynomial time whenever `H` is. -/
theorem computableInPolyTime_parselAttestHash {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits) :
    ComputableInPolyTime (fun p : List Bool × List Bool => parselAttestHash H p.1 p.2)
      (encPair encBits encBits) encBits := by
  have hInner := computableInPolyTime_parselAttestInner hH
  unfold parselAttestHash
  polytime

/-- Deterministic polynomial-time collision extractor reducing any collision of `parselAttestHash H`
to a direct collision of the underlying hash family `H`. -/
def extractParselHashCollision (H : List Bool → List Bool → List Bool)
    (_ : ℕ) (s x₁ x₂ : List Bool) : List Bool × List Bool :=
  let q₁ := parselAttestInner H s x₁
  let q₂ := parselAttestInner H s x₂
  if q₁ == q₂ then
    ((attestTripleDecoder.decode x₁).2.2, (attestTripleDecoder.decode x₂).2.2)
  else
    (q₁, q₂)

private theorem computableInPolyTime_extractParselHashCollision
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool =>
        extractParselHashCollision H p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encBits (encPair encBits encBits)))
      (encPair encBits encBits) := by
  have hdec := attestTripleDecoder.computableInPolyTime
  have hInner := computableInPolyTime_parselAttestInner hH
  unfold extractParselHashCollision
  polytime

private theorem extractParselHashCollision_correct {H : List Bool → List Bool → List Bool}
    {n : ℕ} {s x₁ x₂ : List Bool}
    (hcol : isCollision (parselAttestHash H) (fun _ _ => true) n s x₁ x₂ = true) :
    isCollision H (fun _ _ => true) n s
      (extractParselHashCollision H n s x₁ x₂).1
      (extractParselHashCollision H n s x₁ x₂).2 = true := by
  rw [isCollision_eq_true_iff] at hcol ⊢
  rcases hcol with ⟨_, _, hne, hHeq⟩
  refine ⟨rfl, rfl, ?_⟩
  have hHq : H s (parselAttestInner H s x₁) = H s (parselAttestInner H s x₂) := hHeq
  unfold extractParselHashCollision
  by_cases hqeq : parselAttestInner H s x₁ = parselAttestInner H s x₂
  · simp only [hqeq, beq_self_eq_true, ↓reduceIte]
    unfold parselAttestInner at hqeq
    set t₁ := attestTripleDecoder.decode x₁
    set t₂ := attestTripleDecoder.decode x₂
    cases hv1 : (encAttestTriple t₁ == x₁) <;> cases hv2 : (encAttestTriple t₂ == x₂)
    · simp only [hv1, hv2, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at hqeq
      exact absurd hqeq hne
    · simp only [hv1, hv2, Bool.false_eq_true, ↓reduceIte] at hqeq
      exact absurd (List.cons.inj hqeq).1 (by decide)
    · simp only [hv1, hv2, Bool.false_eq_true, ↓reduceIte] at hqeq
      exact absurd (List.cons.inj hqeq).1 (by decide)
    · simp only [hv1, hv2, ↓reduceIte, List.cons.injEq, true_and] at hqeq
      have htEq := encAttestTriple.injective hqeq
      rcases Prod.mk.inj htEq with ⟨hcEq, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hpEq, hHbEq⟩
      have hx1 : encAttestTriple t₁ = x₁ := beq_iff_eq.mp hv1
      have hx2 : encAttestTriple t₂ = x₂ := beq_iff_eq.mp hv2
      have hbne : t₁.2.2 ≠ t₂.2.2 := by
        intro hbeq
        have htfull : t₁ = t₂ := by
          rcases t₁ with ⟨c1, p1, b1⟩
          rcases t₂ with ⟨c2, p2, b2⟩
          simp only at hcEq hpEq hbeq
          rw [hcEq, hpEq, hbeq]
        exact hne (by rw [← hx1, ← hx2, htfull])
      exact ⟨hbne, hHbEq⟩
  · simp only [beq_iff_eq, hqeq, ↓reduceIte]
    exact ⟨hqeq, hHq⟩

/-- **Collision Resistance of Two-Level PARseL Attestation Hashing**:
If `H` is a polynomial-time collision-resistant hash family (`CollisionResistant H`), then the
two-level PARseL hash `parselAttestHash H` (boot measurement nested inside runtime payload hash)
is `CollisionResistant`. -/
theorem parselAttestHash_collisionResistant {H : List Bool → List Bool → List Bool}
    (hcr : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits) :
    CollisionResistant (parselAttestHash H) :=
  CollisionResistantOn.of_extract hcr (extractParselHashCollision H)
    (computableInPolyTime_extractParselHashCollision hH)
    (Filter.Eventually.of_forall fun _ _ _ _ _ hcol => extractParselHashCollision_correct hcol)

/-- Bundled `HashFamily` instance for `parselAttestHash H` given `HashFamily H`. -/
theorem parselAttestHash_hashFamily {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    HashFamily (parselAttestHash H) where
  polyTime := computableInPolyTime_parselAttestHash hH.polyTime
  length_eq := parselAttestHash_length_eq hH.length_eq
  collisionResistant := parselAttestHash_collisionResistant hH.collisionResistant hH.polyTime

/-! ### Asymmetric PARseL (`EdDSA` / `SignatureScheme` + `HashFamily`) -/

/-- **Asymmetric PARseL Attestation Scheme** (`main.tex:507, 679-697, 870`):
Instantiates `Cslib.Crypto.HashAndSign.scheme` with fixed-length `SignatureScheme` `S` and the
two-level PARseL attestation hash `parselAttestHash H`. -/
noncomputable def parselAsymScheme (S : SignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length) : WordSignatureScheme :=
  HashAndSign.scheme S (parselAttestHash H)
    (computableInPolyTime_parselAttestHash hH)
    (parselAttestHash_length_eq hlen)

/-- Equation (1) signing identity for `parselAsymScheme` on an attestation triple
`(chal, pk, bin)`: signs `H s (false :: encAttestTriple (chal, pk, H s bin))` under `sk₀`. -/
theorem parselAsymScheme_sign_triple (S : SignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    (sk₀ s chal pk bin : List Bool) :
    (parselAsymScheme S hH hlen).sign (encPair encBits encBits (sk₀, s))
      (encAttestTriple (chal, pk, bin)) =
      S.sign sk₀ (H s (false :: encAttestTriple (chal, pk, H s bin))) := by
  change HashAndSign.sign S (parselAttestHash H) (encPair encBits encBits (sk₀, s))
    (encAttestTriple (chal, pk, bin)) = _
  rw [HashAndSign.sign_encPair, parselAttestHash_encAttestTriple]

/-- Verification identity for `parselAsymScheme` on an attestation triple `(chal, pk, bin)`. -/
theorem parselAsymScheme_verify_triple (S : SignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    (pk₀ s chal pk bin sig : List Bool) :
    (parselAsymScheme S hH hlen).verify (encPair encBits encBits (pk₀, s))
      (encAttestTriple (chal, pk, bin)) sig =
      S.verify pk₀ (H s (false :: encAttestTriple (chal, pk, H s bin))) sig := by
  change HashAndSign.verify S (parselAttestHash H) (encPair encBits encBits (pk₀, s))
    (encAttestTriple (chal, pk, bin)) sig = _
  rw [HashAndSign.verify_encPair, parselAttestHash_encAttestTriple]

/-- **Asymmetric PARseL Computational Security Theorem (Section 6, Cases 1–3)**:
If `S` is an `EUFCMA`-secure signature scheme and `H` is a `HashFamily`, then
`parselAsymScheme S H` is `WordSignatureScheme.EUFCMA`-secure against every adaptive oracle-PPT
adversary (including adversaries simulating arbitrary wrong devices and querying `Prv`'s `SP` on
arbitrary loaded binaries). -/
theorem parselAsymScheme_eufCma {S : SignatureScheme} (hS : S.EUFCMA)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    (parselAsymScheme S hH.polyTime hH.length_eq).EUFCMA :=
  hS.wordEUFCMA_of_hashFamily (parselAttestHash_hashFamily hH)

/-- **Asymptotic Sharpness Converse for Case (2)**:
If two distinct binaries `bin₀ ≠ bin₁` collide under every hash key (`∀ s, H s bin₀ = H s bin₁`),
then `parselAsymScheme S H` is **not** `EUFCMA`-secure for any underlying `SignatureScheme` `S`:
a 1-query PPT attacker querying `(chal, pk, bin₀)` forges a valid attestation for `(chal, pk, bin₁)`
with probability `1`. -/
theorem parselAsymScheme_broken_of_boot_collision (S : SignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {chal pk bin₀ bin₁ : List Bool} (hne : bin₁ ≠ bin₀)
    (hcoll : ∀ s, H s bin₀ = H s bin₁) :
    ¬ (parselAsymScheme S hH hlen).EUFCMA := by
  have hmne : encAttestTriple (chal, pk, bin₁) ≠ encAttestTriple (chal, pk, bin₀) := by
    intro heq
    have htri := encAttestTriple.injective heq
    exact hne (Prod.mk.inj (Prod.mk.inj htri).2).2
  have hmcoll : ∀ s,
      parselAttestHash H s (encAttestTriple (chal, pk, bin₀)) =
      parselAttestHash H s (encAttestTriple (chal, pk, bin₁)) := by
    intro s
    rw [parselAttestHash_encAttestTriple, parselAttestHash_encAttestTriple, hcoll s]
  exact HashAndSign.not_eufCMA_scheme_of_collision S (parselAttestHash H)
    (computableInPolyTime_parselAttestHash hH) (parselAttestHash_length_eq hlen) hmne hmcoll

/-! ### Symmetric PARseL (`HMAC` / `MACScheme` + `HashFamily`) -/

/-- Stateful signing oracle for symmetric PARseL (`HMAC` mode, `main.tex:507, 870`): tags any
bit-string attestation word `msg` by computing `M.sign sk (parselAttestHash H s msg)` and logging
`msg`. -/
noncomputable def parselSymOracle (M : MACScheme) (H : List Bool → List Bool → List Bool)
    (sk s : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  SignatureScheme.signingOracleOf (fun key msg => M.sign key (parselAttestHash H s msg)) sk request

/-- Adaptive chosen-message attestation game for symmetric PARseL (`HMAC` mode):
samples target device key `sk ← M.keyGen n` and public hash key `s ← {0, 1}^n`, runs oracle-PPT
`adversary n s` with access to `parselSymOracle M H sk s`, and accepts iff `adversary` outputs a
fresh `(msg*, tag*)` (`msg* ∉ queried`) passing `M.verify sk (parselAttestHash H s msg*) tag*`. -/
noncomputable def parselSymGame (M : MACScheme) (H : List Bool → List Bool → List Bool)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let sk ← M.keyGen n
  let s ← BitString.sampleList n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (parselSymOracle M H sk s)) (adversary n s)).run []
  let (msg, tag) := out.1
  return !out.2.contains msg && M.verify sk (parselAttestHash H s msg) tag

/-- MAC-forger reduction from a symmetric PARseL adversary to `M.eufCmaGame`. -/
noncomputable def parselSymBaseForger (H : List Bool → List Bool → List Bool)
    (bound : ℕ → ℕ) (adversary : Forger) : Forger := fun n _ => do
  let s ← ProbOracleComp.sample (BitString.sampleList n)
  let ((mStar, tag), _) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
      (HashAndSign.hashSigningHandler (parselAttestHash H) s (bound n)))
    (adversary n s)).run ()
  return (parselAttestHash H s mStar, tag)

/-- Collision-finder reduction from a symmetric PARseL adversary to `parselAttestHash H`. -/
noncomputable def parselSymCollisionFinder (M : MACScheme)
    (H : List Bool → List Bool → List Bool) (adversary : Forger) : CollisionFinder := fun n s => do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (parselSymOracle M H sk s)) (adversary n s)).run []
  return HashAndSign.collisionOf (parselAttestHash H) s out

private theorem isPPTOn_run_parselSymOracle (M : MACScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {adversary : Forger} (hadversary : IsOraclePPT (encPair encBits encBits) adversary) :
    IsPPTOn (encPair (encPair encUnary encBits) encBits)
      (encPair (encPair encBits encBits) (encList encBits))
      (fun caller : (ℕ × List Bool) × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (parselSymOracle M H caller.2 caller.1.2))
          (adversary caller.1.1 caller.1.2)).run []) := by
  let signFn : List Bool → List Bool → ProbComp (List Bool) := fun k m =>
    M.sign (HashAndSign.keyDecoder.decode k).1
      (parselAttestHash H (HashAndSign.keyDecoder.decode k).2 m)
  have hP := computableInPolyTime_parselAttestHash hH
  have hsign : IsPPTOn (encPair encBits encBits) encBits
      (fun p : List Bool × List Bool => signFn p.1 p.2) := by
    have hms := M.sign_ppt
    have hdec := HashAndSign.keyDecoder.computableInPolyTime
    dsimp only [signFn]
    ppt
  have hrun := SignatureScheme.isPPTOn_run_signingOracleOf (sign := signFn) hsign hadversary
  let EIn := encPair (encPair encUnary encBits) encBits
  have hf := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
  have hs := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
  have henc : ComputableInPolyTime (encPair encBits encBits)
      (encPair encBits encBits) encBits := .of_eq fun _ => rfl
  have hprep : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × List Bool =>
        (c.1.1, c.1.2, encPair encBits encBits (c.2, c.1.2)))
      EIn encKeyPairInput :=
    hf.fst'.prod (hf.snd'.prod (henc.comp (hs.prod hf.snd')))
  have hpre := hrun.preprocess hprep
  have hfun :
      (fun caller : (ℕ × List Bool) × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (parselSymOracle M H caller.2 caller.1.2))
          (adversary caller.1.1 caller.1.2)).run []) =
      (fun c : (ℕ × List Bool) × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (SignatureScheme.signingOracleOf signFn (encPair encBits encBits (c.2, c.1.2))))
          (adversary c.1.1 c.1.2)).run []) := by
    funext c
    congr 1
    congr 1
    funext q
    cases q with
    | inl _ => rfl
    | inr req =>
      funext queried
      simp only [OracleComp.sumHandler, signFn, parselSymOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, HashAndSign.keyDecoder.decode_enc]
  rw [hfun]
  exact hpre

private theorem isPPT_parselSymCollisionFinder (M : MACScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {adversary : Forger} (hadversary : IsOraclePPT (encPair encBits encBits) adversary) :
    IsPPT (encPair encBits encBits) (parselSymCollisionFinder M H adversary) := by
  change IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
    (fun p => parselSymCollisionFinder M H adversary p.1 p.2)
  have hsk : IsPPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => M.keyGen p.1) :=
    M.isPPTOn_keyGen_comp (ComputableInPolyTime.fst encUnary encBits)
  have hrun := isPPTOn_run_parselSymOracle M hH hadversary
  have hP := computableInPolyTime_parselAttestHash hH
  let E1 := encPair (encPair encUnary encBits) encBits
  let EOut := encPair (encPair encBits encBits) (encList encBits)
  have hpost : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × ((List Bool × List Bool) × List (List Bool)) =>
        HashAndSign.collisionOf (parselAttestHash H) r.1.1.2 r.2)
      (encPair E1 EOut) (encPair encBits encBits) :=
    (HashAndSign.computableInPolyTime_collisionOf (parselAttestHash H) hP).comp
      ((ComputableInPolyTime.fst E1 EOut).fst'.snd'.prod (ComputableInPolyTime.snd E1 EOut))
  unfold parselSymCollisionFinder
  exact hsk.bind_with (hrun.bind_with hpost.isPPTOn)

private theorem isOraclePPT_parselSymBaseForger {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {bound : ℕ → ℕ} (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encPair encBits encBits) adversary) :
    IsOraclePPT (encPair encBits encBits) (parselSymBaseForger H bound adversary) := by
  let advWrap : Forger := fun n pk => adversary n (HashAndSign.keyDecoder.decode pk).2
  have hadvWrap : IsOraclePPT (encPair encBits encBits) advWrap := by
    have hdec := HashAndSign.keyDecoder.computableInPolyTime
    have hprep : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.1, (HashAndSign.keyDecoder.decode p.2).2))
        (encPair encUnary encBits) (encPair encUnary encBits) :=
      (ComputableInPolyTime.fst encUnary encBits).prod
        (hdec.snd'.comp (ComputableInPolyTime.snd encUnary encBits))
    exact hadversary.preprocess hprep
  have hbase := HashAndSign.isOraclePPT_baseForger (parselAttestHash H)
    (computableInPolyTime_parselAttestHash hH) hboundPoly hadvWrap
  have heq : parselSymBaseForger H bound adversary =
      HashAndSign.baseForger (parselAttestHash H) bound advWrap := by
    funext n pk
    dsimp only [parselSymBaseForger, HashAndSign.baseForger, advWrap]
    congr 1
    funext s
    rw [HashAndSign.keyDecoder.decode_enc]
  rw [heq]
  exact hbase

private theorem eval_run_parselSymHandler (M : MACScheme)
    (hmsgLen : ∀ n, M.msgLen n = n)
    {H : List Bool → List Bool → List Bool}
    (hlen : ∀ s msg, (H s msg).length = s.length)
    {n : ℕ} {sk s : List Bool} (hs : s.length = n) {bound : ℕ}
    (hbound : ∀ msg : List Bool, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ bound)
    {α : Type} (program : WordOracleComp Unit α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
        (fun q state => ProbComp.eval (M.signingOracle n sk q state)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (HashAndSign.hashSigningHandler (parselAttestHash H) s bound))
        program).run ())).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          (parselSymOracle M H sk s))
        program).run [])).map (fun r => ((r.1, ()), r.2.map (parselAttestHash H s))) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : Unit × List Bool) (queried : List (List Bool)) =>
      ProbComp.eval (parselSymOracle M H sk s q queried))
    (oracle' := fun (q : Unit × List Bool) (state : Unit × List (List Bool)) =>
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
          (fun q state => ProbComp.eval (M.signingOracle n sk q state)))
        ((HashAndSign.hashSigningHandler (parselAttestHash H) s bound q).run state.1)).run
          state.2).map (fun result => (result.1.1, result.1.2, result.2)))
    (represent := fun queried => ((), queried.map (parselAttestHash H s)))
    (step := by
      rintro ⟨⟨⟩, msg⟩ queried
      have hmsg : (parselAttestHash H s msg).length = M.msgLen n := by
        rw [parselAttestHash_length_eq hlen, hs, hmsgLen n]
      have hmsgN : (parselAttestHash H s msg).length = n := by
        rw [parselAttestHash_length_eq hlen, hs]
      change PMF.map (fun x => (x.1, (), List.map (parselAttestHash H s) x.2))
          (ProbComp.eval (parselSymOracle M H sk s ((), msg) queried)) =
        PMF.map (fun result => (result.1.1, result.1.2, result.2))
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
              (fun q state => ProbComp.eval (M.signingOracle n sk q state)))
            (do
              let sig ← List.take bound <$> ProbOracleComp.query ((), parselAttestHash H s msg)
              return (sig, ()))).run (List.map (parselAttestHash H s) queried))
      simp only [OracleComp.interpret_bind, OracleComp.interpret_map,
        ProbOracleComp.interpret_query, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_map, StateT.run_pure]
      simp only [StateT.run, parselSymOracle, MACScheme.signingOracle,
        SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, hmsg, beq_self_eq_true,
        ↓reduceIte, List.map_cons, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
      rw [List.take_of_length_le (hbound (parselAttestHash H s msg) hmsgN tag htag)])
    program []
  rw [show ((), ([] : List (List Bool)).map (parselAttestHash H s)) = ((), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-- **Pointwise Reduction Bound for Symmetric PARseL (`HMAC` mode)**:
for every adversary and security parameter `n`, the winning probability in `parselSymGame M H` is
at most the sum of the MAC-forging probability of `parselSymBaseForger` against `M` and the
collision-finding probability of `parselSymCollisionFinder` against `parselAttestHash H`. -/
theorem succProbability_parselSymGame_le (M : MACScheme) (hmsgLen : ∀ n, M.msgLen n = n)
    {H : List Bool → List Bool → List Bool} (hlen : ∀ s msg, (H s msg).length = s.length)
    {bound : ℕ → ℕ}
    (hbound : ∀ n : ℕ, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ bound n)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (parselSymGame M H adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (M.eufCmaGame (parselSymBaseForger H bound adversary) n)) +
      Game.succProbability
        (ProbComp.eval (collisionGame (parselAttestHash H) (fun _ _ => true)
          (parselSymCollisionFinder M H adversary) n)) := by
  let runDist (sk s : List Bool) :=
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (parselSymOracle M H sk s)) (adversary n s)).run [])
  have hbase : ProbComp.eval (M.eufCmaGame (parselSymBaseForger H bound adversary) n) =
      (ProbComp.eval (M.keyGen n)).bind fun sk =>
        (BitString.uniformList n).bind fun s =>
          (runDist sk s).bind fun out =>
            PMF.pure (((parselAttestHash H s out.1.1).length == M.msgLen n) &&
              !(out.2.map (parselAttestHash H s)).contains (parselAttestHash H s out.1.1) &&
              M.verify sk (parselAttestHash H s out.1.1) out.1.2) := by
    simp only [MACScheme.eufCmaGame, parselSymBaseForger, ProbOracleComp.eval_run_interpret,
      OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.run_interpret_sample,
      OracleComp.interpret_pure, StateT.run_pure, BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
    refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    have hlen_s : s.length = n := BitString.length_of_mem_support_uniformList hs
    rw [eval_run_parselSymHandler M hmsgLen hlen hlen_s (hbound n sk hsk), PMF.bind_map]
    rfl
  have hcol : ProbComp.eval (collisionGame (parselAttestHash H) (fun _ _ => true)
        (parselSymCollisionFinder M H adversary) n) =
      (ProbComp.eval (M.keyGen n)).bind fun sk =>
        (BitString.uniformList n).bind fun s =>
          (runDist sk s).bind fun out =>
            PMF.pure (isCollision (parselAttestHash H) (fun _ _ => true) n s
              (HashAndSign.collisionOf (parselAttestHash H) s out).1
              (HashAndSign.collisionOf (parselAttestHash H) s out).2) := by
    simp only [collisionGame, parselSymCollisionFinder, BitString.eval_sampleList, pmf_norm]
    rw [PMF.bind_comm]
  have hgame : ProbComp.eval (parselSymGame M H adversary n) =
      (ProbComp.eval (M.keyGen n)).bind fun sk =>
        (BitString.uniformList n).bind fun s =>
          (runDist sk s).bind fun out =>
            PMF.pure (!out.2.contains out.1.1 &&
              M.verify sk (parselAttestHash H s out.1.1) out.1.2) := by
    simp only [parselSymGame, BitString.eval_sampleList, pmf_norm]
    rfl
  have key : ProbComp.eval (parselSymGame M H adversary n) true ≤
      ProbComp.eval (M.eufCmaGame (parselSymBaseForger H bound adversary) n) true +
        ProbComp.eval (collisionGame (parselAttestHash H) (fun _ _ => true)
          (parselSymCollisionFinder M H adversary) n) true := by
    rw [hgame, hbase, hcol]
    refine PMF.bind_apply_le_add_on_support _ true fun sk _ => ?_
    refine PMF.bind_apply_le_add_on_support _ true fun s hs => ?_
    have hlen_s : s.length = n := BitString.length_of_mem_support_uniformList hs
    refine PMF.bind_apply_le_add_on_support _ true fun out _ => ?_
    obtain ⟨⟨mStar, tag⟩, queried⟩ := out
    dsimp only
    cases hwin : (!queried.contains mStar && M.verify sk (parselAttestHash H s mStar) tag)
    · simp
    · obtain ⟨hfresh, hver⟩ := Bool.and_eq_true_iff.mp hwin
      cases hfind : (queried.find? fun m =>
          parselAttestHash H s m == parselAttestHash H s mStar).isSome
      · have hnotmem : (queried.map (parselAttestHash H s)).contains
            (parselAttestHash H s mStar) = false :=
          Bool.eq_false_iff.mpr fun hmem => by
            obtain ⟨m, hm, hcoll⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
            exact Bool.false_ne_true
              (hfind.symm.trans (List.find?_isSome.mpr ⟨m, hm, beq_iff_eq.mpr hcoll⟩))
        have hlen_d : ((parselAttestHash H s mStar).length == M.msgLen n) = true := by
          rw [parselAttestHash_length_eq hlen, hlen_s, hmsgLen n, beq_self_eq_true]
        rw [hlen_d, hnotmem, hver]
        exact le_add_right le_rfl
      · rw [HashAndSign.isCollision_collisionOf_of_isSome (parselAttestHash H) hfresh hfind]
        exact le_add_left le_rfl
  unfold Game.succProbability
  refine (ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) key).trans_eq ?_
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]

/-- **Symmetric PARseL Computational Security Theorem (`HMAC` mode, Section 6)**:
If `M` is an `EUFCMA`-secure `MACScheme` on `n`-bit digests (`∀ n, M.msgLen n = n`) and `H` is a
`HashFamily`, then every oracle-PPT adversary has negligible winning probability in
`parselSymGame M H`. -/
theorem parselSym_eufCma {M : MACScheme} (hM : M.EUFCMA) (hmsgLen : ∀ n, M.msgLen n = n)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    (adversary : Forger) (hadversary : IsOraclePPT (encPair encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (parselSymGame M H adversary n))) := by
  obtain ⟨bound, hboundPoly, hbound_le⟩ := M.exists_tag_length_bound_of_length_eq
  have hboundN : ∀ n : ℕ, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ bound n := by
    intro n sk hsk msg hlen tag htag
    exact hbound_le n sk hsk msg (by rw [hlen, hmsgLen n]) tag htag
  have hbase := hM.negligible (parselSymBaseForger H bound adversary)
    (isOraclePPT_parselSymBaseForger hH.polyTime hboundPoly hadversary)
  have hcrP := parselAttestHash_collisionResistant hH.collisionResistant hH.polyTime
  have hcol := hcrP.negligible (parselSymCollisionFinder M H adversary)
    (isPPT_parselSymCollisionFinder M hH.polyTime hadversary)
  exact negligible_of_le (hbase.add hcol)
    (succProbability_parselSymGame_le M hmsgLen hH.length_eq hboundN adversary)

end Papers.arxiv_2308_11921
