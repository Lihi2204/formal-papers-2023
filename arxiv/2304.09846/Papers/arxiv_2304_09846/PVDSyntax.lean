module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Dakshita Khurana, Giulio
   Malavolta, Alexander Poremba, Michael Walter, "Weakening Assumptions for Publicly-Verifiable
   Deletion", arXiv:2304.09846, https://arxiv.org/abs/2304.09846. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09846.CryptoGadgets
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Publicly-Verifiable Deletion Syntax, Standard Post-Quantum PKE, and Shared Routing

This module defines the shared cryptographic interfaces and wire-routing lemmas used by Sections 4
and 5 of Bartusek–Khurana–Malavolta–Poremba–Walter (`arXiv:2304.09846`,
`main.tex`, lines 1013–1048 and 1130–1154):

1. Unified syntax `PKEWithPVD` supporting both classical verification keys (`const:PKE-PVD-OWF`)
   and quantum verification keys (`const:PVD-OWSG`), together with `CorrectnessOfDecryption`,
   `CorrectnessOfDeletion` (`def:correctness-deletion`, `L1023-1025`), `SemanticSecurePKEWithPVD`,
   `EvPKE`, `EverlastingDeletionSecurity`, and `CertifiedDeletionSecurity`
   (`def:security-deletion`, `L1027-1035`).
2. Standard post-quantum public-key encryption (`PQPKE`) and its explicit QPT key-generation-and-
   encryption circuit `PQPKE.genEncOp`.
3. Shared Hadamard-basis decryption circuit `pvdDecCircuit` (`main.tex:1044, 1136`) and five-block
   wire permutation `pvdToOwfPerm`.

## Main definitions

* `Papers.arxiv_2304_09846.PKEWithPVD`: PKE scheme with publicly-verifiable deletion.
* `Papers.arxiv_2304_09846.CorrectnessOfDecryption`, `CorrectnessOfDeletion`: decryption and
  deletion correctness (`def:correctness-deletion`).
* `Papers.arxiv_2304_09846.CertifiedDeletionSecurity`: semantic security and everlasting
  certified deletion security (`def:security-deletion`).
* `Papers.arxiv_2304_09846.PQPKE`: standard post-quantum public-key encryption scheme.
* `Papers.arxiv_2304_09846.pvdDecCircuit`: shared decryption circuit for `const:PKE-PVD-OWF`
  and `const:PVD-OWSG`.

## Main results

* `Papers.arxiv_2304_09846.PQPKE.evalChannel_genEncOp`: exact action of `PQPKE.genEncOp`.
* `Papers.arxiv_2304_09846.outcomeProb_pvdDecCircuit_ge`: Hadamard-basis decryption lower bound.
* `Papers.arxiv_2304_09846.matrix_of_pvdToOwfPerm`: five-block tensor permutation law.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Crypto Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal

/-! ### Wire-reassociation helpers -/

/-- Reassociating `(a + b) + c` to `a + (b + c)` preserves `tensorBits`. -/
theorem matrix_of_reassocRight {a b c : ℕ}
    (ρ₁ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (ρ₂ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
    (ρ₃ : Matrix (Fin c → Bool) (Fin c → Bool) ℂ) :
    Matrix.of (fun u v ↦
        tensorBits (tensorBits ρ₁ ρ₂) ρ₃
          (u ∘ finCongr (Nat.add_assoc a b c))
          (v ∘ finCongr (Nat.add_assoc a b c))) =
      tensorBits ρ₁ (tensorBits ρ₂ ρ₃) := by
  ext u v
  simp only [Matrix.of_apply, tensorBits_apply]
  have hblocks (w : Fin (a + (b + c)) → Bool) :
      (splitBits a b (splitBits (a + b) c (w ∘ finCongr (Nat.add_assoc a b c))).1).1 =
        (splitBits a (b + c) w).1 ∧
      (splitBits a b (splitBits (a + b) c (w ∘ finCongr (Nat.add_assoc a b c))).1).2 =
        (splitBits b c (splitBits a (b + c) w).2).1 ∧
      (splitBits (a + b) c (w ∘ finCongr (Nat.add_assoc a b c))).2 =
        (splitBits b c (splitBits a (b + c) w).2).2 := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · exact congrArg w (Fin.ext (by simp [finCongr]))
    · exact congrArg w (Fin.ext (by simp [finCongr]))
    · exact congrArg w (Fin.ext (by simp [finCongr]; omega))
  rcases hblocks u with ⟨hu1, hu2, hu3⟩
  rcases hblocks v with ⟨hv1, hv2, hv3⟩
  rw [hu1, hu2, hu3, hv1, hv2, hv3]
  ring

/-- Reassociating `a + (b + c)` to `(a + b) + c` preserves `tensorBits`. -/
theorem matrix_of_reassocLeft {a b c : ℕ}
    (ρ₁ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (ρ₂ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
    (ρ₃ : Matrix (Fin c → Bool) (Fin c → Bool) ℂ) :
    Matrix.of (fun u v ↦
        tensorBits ρ₁ (tensorBits ρ₂ ρ₃)
          (u ∘ finCongr (Nat.add_assoc a b c).symm)
          (v ∘ finCongr (Nat.add_assoc a b c).symm)) =
      tensorBits (tensorBits ρ₁ ρ₂) ρ₃ := by
  ext u v
  simp only [Matrix.of_apply, tensorBits_apply]
  have hblocks (w : Fin ((a + b) + c) → Bool) :
      (splitBits a (b + c) (w ∘ finCongr (Nat.add_assoc a b c).symm)).1 =
        (splitBits a b (splitBits (a + b) c w).1).1 ∧
      (splitBits b c (splitBits a (b + c) (w ∘ finCongr (Nat.add_assoc a b c).symm)).2).1 =
        (splitBits a b (splitBits (a + b) c w).1).2 ∧
      (splitBits b c (splitBits a (b + c) (w ∘ finCongr (Nat.add_assoc a b c).symm)).2).2 =
        (splitBits (a + b) c w).2 := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · exact congrArg w (Fin.ext (by simp [finCongr]))
    · exact congrArg w (Fin.ext (by simp [finCongr]))
    · exact congrArg w (Fin.ext (by simp [finCongr]; omega))
  rcases hblocks u with ⟨hu1, hu2, hu3⟩
  rcases hblocks v with ⟨hv1, hv2, hv3⟩
  rw [hu1, hu2, hu3, hv1, hv2, hv3]
  ring

/-! ### PKE with Publicly-Verifiable Deletion (`main.tex:1013-1035`) -/

/-- A **public-key encryption scheme with publicly-verifiable deletion** (`main.tex:1013-1021`),
allowing either classical verification keys (`const:PKE-PVD-OWF`) or quantum verification keys
(`const:PVD-OWSG`). -/
structure PKEWithPVD (pkLen skLen vkLen ctLen certLen : ℕ → ℕ) where
  /-- Polynomial bound on public-key bitlength. -/
  poly_pk : PolynomiallyBounded pkLen
  /-- Polynomial bound on secret-key bitlength. -/
  poly_sk : PolynomiallyBounded skLen
  /-- Polynomial bound on verification-key qubit count. -/
  poly_vk : PolynomiallyBounded vkLen
  /-- Polynomial bound on ciphertext qubit count. -/
  poly_ct : PolynomiallyBounded ctLen
  /-- Polynomial bound on deletion-certificate bitlength. -/
  poly_cert : PolynomiallyBounded certLen
  /-- `PV.Gen(1^λ) → (pk, sk)` outputting classical key pair `(pk, sk)`. -/
  gen : QPTFamily (fun _ ↦ 0) (fun k ↦ pkLen k + skLen k) (fun _ ↦ 0)
  /-- Classical encryption-coin type at security parameter `λ`. -/
  Seed : ℕ → Type
  /-- Finiteness of the encryption-coin type. -/
  instFintype : ∀ k, Fintype (Seed k)
  /-- Decidable equality on encryption coins. -/
  instDecEq : ∀ k, DecidableEq (Seed k)
  /-- Uniformly sampled coin space at security parameter `λ`. -/
  encSample : ∀ k, Finset (Seed k)
  /-- The encryption-coin sample space is nonempty. -/
  encSample_nonempty : ∀ k, (encSample k).Nonempty
  /-- Verification key state `vk` produced for coin `r` (may be quantum). -/
  encVk : ∀ k, Seed k → Matrix (Fin (vkLen k) → Bool) (Fin (vkLen k) → Bool) ℂ
  /-- Every generated verification key is a density matrix. -/
  encVk_dm : ∀ k r, r ∈ encSample k → IsDensityMatrix (encVk k r)
  /-- Quantum ciphertext state `|ct⟩` produced for `(pk, b)` and coin `r`. -/
  encCt : ∀ k, (Fin (pkLen k) → Bool) → Bool → Seed k →
    Matrix (Fin (ctLen k) → Bool) (Fin (ctLen k) → Bool) ℂ
  /-- Every generated ciphertext is a density matrix. -/
  encCt_dm : ∀ k pk b r, r ∈ encSample k → IsDensityMatrix (encCt k pk b r)
  /-- `PV.Dec(sk, |ct⟩) → b` recovering the encrypted bit. -/
  dec : QPTFamily (fun k ↦ skLen k + ctLen k) (fun _ ↦ 1) (fun _ ↦ 0)
  /-- `PV.Del(|ct⟩) → π` producing a classical deletion certificate. -/
  del : QPTFamily ctLen certLen (fun _ ↦ 0)
  /-- `PV.Vrfy(vk, π) → {⊤, ⊥}` publicly verifying the deletion certificate. -/
  vrfy : QPTFamily (fun k ↦ vkLen k + certLen k) (fun _ ↦ 1) (fun _ ↦ 0)

namespace PKEWithPVD

attribute [instance] instFintype instDecEq

/-- Probability that `PV.Gen(1^k)` outputs `(pk, sk)`. -/
@[expose]
noncomputable def genProb {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) (k : ℕ)
    (pk : Fin (pkLen k) → Bool) (sk : Fin (skLen k) → Bool) : ℝ :=
  (S.gen.circuit k).outcomeProb 1 ((splitBits (pkLen k) (skLen k)).symm (pk, sk))

theorem genProb_nonneg {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) (k : ℕ)
    (pk : Fin (pkLen k) → Bool) (sk : Fin (skLen k) → Bool) : 0 ≤ S.genProb k pk sk :=
  (S.gen.circuit k).outcomeProb_nonneg Matrix.PosSemidef.one _

theorem sum_genProb {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) (k : ℕ) :
    ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, S.genProb k pk sk = 1 := by
  have h1 : IsDensityMatrix (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) :=
    ⟨Matrix.PosSemidef.one, by simp [Matrix.trace]⟩
  rw [← Fintype.sum_prod_type']
  unfold genProb
  rw [Equiv.sum_comp (splitBits (pkLen k) (skLen k)).symm]
  exact (S.gen.circuit k).sum_outcomeProb h1

/-- Decryption success probability on bit `b` at security parameter `k`. -/
@[expose]
noncomputable def decSuccessProb {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) (k : ℕ) (b : Bool) : ℝ :=
  ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, S.genProb k pk sk *
    (((S.encSample k).card : ℝ)⁻¹ *
      ∑ r ∈ S.encSample k,
        (S.dec.circuit k).outcomeProb (tensorBits (pureState (ket sk)) (S.encCt k pk b r))
          (fun _ ↦ b))

/-- Deletion-verification success probability on bit `b` at security parameter `k`
(`def:correctness-deletion`, `main.tex:1023-1025`). -/
@[expose]
noncomputable def delSuccessProb {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) (k : ℕ) (b : Bool) : ℝ :=
  ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, S.genProb k pk sk *
    (((S.encSample k).card : ℝ)⁻¹ *
      ∑ r ∈ S.encSample k,
        ∑ π : Fin (certLen k) → Bool,
          (S.del.circuit k).outcomeProb (S.encCt k pk b r) π *
            (S.vrfy.circuit k).acceptProb (tensorBits (S.encVk k r) (pureState (ket π))))

/-- Challenge distribution `(pk, vk, |ct⟩_b)` handed to an adversary in semantic security. -/
@[expose]
noncomputable def encDist {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) (k : ℕ) (b : Bool) :
    Matrix (Fin ((pkLen k + vkLen k) + ctLen k) → Bool)
      (Fin ((pkLen k + vkLen k) + ctLen k) → Bool) ℂ :=
  ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (S.genProb k pk sk : ℂ) •
    ((((S.encSample k).card : ℝ)⁻¹ : ℂ) •
      ∑ r ∈ S.encSample k,
        tensorBits (tensorBits (pureState (ket pk)) (S.encVk k r)) (S.encCt k pk b r))

/-- Non-aborting block of the everlasting certified-deletion experiment `EvPKE_{A, λ}(b)`
(`def:security-deletion`, `main.tex:1029-1035`). -/
@[expose]
noncomputable def evPKEMain {pkLen skLen vkLen ctLen certLen resW : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen)
    (A : QPTFamily (fun k ↦ (pkLen k + vkLen k) + ctLen k) certLen resW)
    (k : ℕ) (b : Bool) : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ :=
  ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (S.genProb k pk sk : ℂ) •
    ((((S.encSample k).card : ℝ)⁻¹ : ℂ) •
      ∑ r ∈ S.encSample k,
        ∑ π : Fin (certLen k) → Bool,
          (((S.vrfy.circuit k).acceptProb (tensorBits (S.encVk k r) (pureState (ket π))) : ℝ) : ℂ) •
            (A.circuit k).evalBranch
              (tensorBits (tensorBits (pureState (ket pk)) (S.encVk k r)) (S.encCt k pk b r)) π)

/-- Full output density matrix of `EvPKE_{A, λ}(b)` on `Option (Fin (resW k) → Bool)`
(`def:security-deletion`, `main.tex:1029-1035`). -/
@[expose]
noncomputable def evPKE {pkLen skLen vkLen ctLen certLen resW : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen)
    (A : QPTFamily (fun k ↦ (pkLen k + vkLen k) + ctLen k) certLen resW)
    (k : ℕ) (b : Bool) :
    Matrix (Option (Fin (resW k) → Bool)) (Option (Fin (resW k) → Bool)) ℂ :=
  optionBlock (S.evPKEMain A k b) ((1 - (S.evPKEMain A k b).trace.re : ℝ) : ℂ)

theorem decSuccessProb_eq_sum {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) (k : ℕ) (b : Bool) :
    S.decSuccessProb k b =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, S.genProb k pk sk *
        (((S.encSample k).card : ℝ)⁻¹ *
          ∑ r ∈ S.encSample k,
            (S.dec.circuit k).outcomeProb (tensorBits (pureState (ket sk)) (S.encCt k pk b r))
              (fun _ ↦ b)) := rfl

theorem delSuccessProb_eq_sum {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) (k : ℕ) (b : Bool) :
    S.delSuccessProb k b =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, S.genProb k pk sk *
        (((S.encSample k).card : ℝ)⁻¹ *
          ∑ r ∈ S.encSample k,
            ∑ π : Fin (certLen k) → Bool,
              (S.del.circuit k).outcomeProb (S.encCt k pk b r) π *
                (S.vrfy.circuit k).acceptProb
                  (tensorBits (S.encVk k r) (pureState (ket π)))) := rfl

theorem encDist_eq_sum {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) (k : ℕ) (b : Bool) :
    S.encDist k b =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (S.genProb k pk sk : ℂ) •
        ((((S.encSample k).card : ℝ)⁻¹ : ℂ) •
          ∑ r ∈ S.encSample k,
            tensorBits (tensorBits (pureState (ket pk)) (S.encVk k r)) (S.encCt k pk b r)) := rfl

theorem evPKEMain_eq_sum {pkLen skLen vkLen ctLen certLen resW : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen)
    (A : QPTFamily (fun k ↦ (pkLen k + vkLen k) + ctLen k) certLen resW)
    (k : ℕ) (b : Bool) :
    S.evPKEMain A k b =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (S.genProb k pk sk : ℂ) •
        ((((S.encSample k).card : ℝ)⁻¹ : ℂ) •
          ∑ r ∈ S.encSample k,
            ∑ π : Fin (certLen k) → Bool,
              (((S.vrfy.circuit k).acceptProb
                  (tensorBits (S.encVk k r) (pureState (ket π))) : ℝ) : ℂ) •
                (A.circuit k).evalBranch
                  (tensorBits (tensorBits (pureState (ket pk)) (S.encVk k r))
                    (S.encCt k pk b r)) π) := rfl

theorem evPKE_eq_optionBlock {pkLen skLen vkLen ctLen certLen resW : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen)
    (A : QPTFamily (fun k ↦ (pkLen k + vkLen k) + ctLen k) certLen resW)
    (k : ℕ) (b : Bool) :
    S.evPKE A k b =
      optionBlock (S.evPKEMain A k b) ((1 - (S.evPKEMain A k b).trace.re : ℝ) : ℂ) := rfl

end PKEWithPVD

/-- Decryption correctness of a PKE scheme with PVD: decryption succeeds with probability
`1 - negl(λ)` for every plaintext bit `b`. -/
@[expose]
def CorrectnessOfDecryption {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) : Prop :=
  ∀ b : Bool, Negligible fun k ↦ Real.toNNReal (1 - S.decSuccessProb k b)

/-- **Correctness of deletion** (`def:correctness-deletion`, `main.tex:1023-1025`): honest deletion
passes public verification with probability `1 - negl(λ)` for every plaintext bit `b`. -/
@[expose]
def CorrectnessOfDeletion {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) : Prop :=
  ∀ b : Bool, Negligible fun k ↦ Real.toNNReal (1 - S.delSuccessProb k b)

/-- Standard semantic security (IND-CPA) for a PKE scheme with PVD. -/
@[expose]
def SemanticSecurePKEWithPVD {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) : Prop :=
  ∀ (A : QPTFamily (fun k ↦ (pkLen k + vkLen k) + ctLen k) (fun _ ↦ 1) (fun _ ↦ 0)),
    Negligible fun k ↦ Real.toNNReal
      |(A.circuit k).acceptProb (S.encDist k false) - (A.circuit k).acceptProb (S.encDist k true)|

/-- Everlasting certified-deletion security (`def:security-deletion`, `main.tex:1029`):
`TD(EvPKE_{A, λ}(0), EvPKE_{A, λ}(1)) = negl(λ)` for every QPT adversary `A`. -/
@[expose]
def EverlastingDeletionSecurity {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) : Prop :=
  ∀ {resW : ℕ → ℕ} (A : QPTFamily (fun k ↦ (pkLen k + vkLen k) + ctLen k) certLen resW),
    Negligible fun k ↦ Real.toNNReal (traceDistance (S.evPKE A k false) (S.evPKE A k true))

/-- **Certified deletion security** (`def:security-deletion`, `main.tex:1027-1035`): standard
semantic security together with everlasting certified-deletion security. -/
@[expose]
def CertifiedDeletionSecurity {pkLen skLen vkLen ctLen certLen : ℕ → ℕ}
    (S : PKEWithPVD pkLen skLen vkLen ctLen certLen) : Prop :=
  SemanticSecurePKEWithPVD S ∧ EverlastingDeletionSecurity S

/-! ### Standard Post-Quantum Public-Key Encryption (`PQPKE`) -/

/-- A standard (post-quantum) public-key encryption scheme `(Gen, Enc, Dec)` encrypting
`msgLen(λ)`-bit messages into `ctLen(λ)`-bit classical ciphertexts. -/
structure PQPKE (pkLen skLen msgLen ctLen : ℕ → ℕ) where
  /-- Polynomial bound on public-key length. -/
  poly_pk : PolynomiallyBounded pkLen
  /-- Polynomial bound on secret-key length. -/
  poly_sk : PolynomiallyBounded skLen
  /-- Polynomial bound on message length. -/
  poly_msg : PolynomiallyBounded msgLen
  /-- Polynomial bound on ciphertext length. -/
  poly_ct : PolynomiallyBounded ctLen
  /-- Key generation `Gen(1^λ) → (pk, sk)`. -/
  gen : QPTFamily (fun _ ↦ 0) (fun k ↦ pkLen k + skLen k) (fun _ ↦ 0)
  /-- Encryption `Enc(pk, z) → ct'`. -/
  enc : QPTFamily (fun k ↦ pkLen k + msgLen k) ctLen (fun _ ↦ 0)
  /-- Decryption `Dec(sk, ct') → z`. -/
  dec : QPTFamily (fun k ↦ skLen k + ctLen k) msgLen (fun _ ↦ 0)

namespace PQPKE

/-- Key-generation probability `Pr[(pk, sk) ← Gen(1^k)]`. -/
@[expose]
noncomputable def genProb {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ)
    (pk : Fin (pkLen k) → Bool) (sk : Fin (skLen k) → Bool) : ℝ :=
  (P.gen.circuit k).outcomeProb 1 ((splitBits (pkLen k) (skLen k)).symm (pk, sk))

theorem genProb_nonneg {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ)
    (pk : Fin (pkLen k) → Bool) (sk : Fin (skLen k) → Bool) : 0 ≤ P.genProb k pk sk :=
  (P.gen.circuit k).outcomeProb_nonneg Matrix.PosSemidef.one _

theorem sum_genProb {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ) :
    ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, P.genProb k pk sk = 1 := by
  have h1 : IsDensityMatrix (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) :=
    ⟨Matrix.PosSemidef.one, by simp [Matrix.trace]⟩
  rw [← Fintype.sum_prod_type']
  unfold genProb
  rw [Equiv.sum_comp (splitBits (pkLen k) (skLen k)).symm]
  exact (P.gen.circuit k).sum_outcomeProb h1

/-- Classical ciphertext mixture `Enc(pk, z)` as a diagonal density matrix on `ctLen k` qubits. -/
@[expose]
noncomputable def encMix {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ)
    (pk : Fin (pkLen k) → Bool) (z : Fin (msgLen k) → Bool) :
    Matrix (Fin (ctLen k) → Bool) (Fin (ctLen k) → Bool) ℂ :=
  (P.enc.circuit k).decohClassical.evalChannel
    (tensorBits (pureState (ket pk)) (pureState (ket z)))

theorem isDensityMatrix_encMix {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ)
    (pk : Fin (pkLen k) → Bool) (z : Fin (msgLen k) → Bool) :
    IsDensityMatrix (P.encMix k pk z) :=
  QCircuit.isDensityMatrix_evalChannel _
    (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket pk))
      (isDensityMatrix_pureState (norm_ket z)))

/-- Joint public-key and ciphertext distribution `(pk, Enc(pk, z))` on `pkLen k + ctLen k`
qubits. -/
@[expose]
noncomputable def genEncState {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ) (z : Fin (msgLen k) → Bool) :
    Matrix (Fin (pkLen k + ctLen k) → Bool) (Fin (pkLen k + ctLen k) → Bool) ℂ :=
  ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) •
    tensorBits (pureState (ket pk)) (P.encMix k pk z)

/-- Explicit QPT circuit family realizing `|z⟩ ↦ (pk, Enc(pk, z))` on input `z`. -/
noncomputable def genEncOp {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) :
    QPTFamily msgLen (fun _ ↦ 0) (fun k ↦ pkLen k + ctLen k) :=
  let genPk : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) pkLen :=
    (P.gen.decohClassical (P.poly_pk.add P.poly_sk)).comp
      (QPTFamily.dropRight P.poly_pk P.poly_sk)
  let genTwoPk : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ pkLen k + pkLen k) :=
    genPk.comp (QPTFamily.copyClassical P.poly_pk)
  let prep : QPTFamily msgLen (fun _ ↦ 0) (fun k ↦ (pkLen k + pkLen k) + msgLen k) :=
    (genTwoPk.tensor (QPTFamily.id P.poly_msg)).relabelIn
      (fun k ↦ finCongr (Nat.zero_add (msgLen k)).symm)
  let encOnSecond : QPTFamily (fun k ↦ (pkLen k + pkLen k) + msgLen k) (fun _ ↦ 0)
      (fun k ↦ pkLen k + ctLen k) :=
    ((QPTFamily.id P.poly_pk).tensor (P.enc.decohClassical P.poly_ct)).relabelIn
      (fun k ↦ finCongr (Nat.add_assoc (pkLen k) (pkLen k) (msgLen k)))
  prep.comp encOnSecond

/-- Exact channel action of `P.genEncOp` on any computational basis message `|z⟩⟨z|`. -/
theorem evalChannel_genEncOp {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ) (z : Fin (msgLen k) → Bool) :
    (P.genEncOp.circuit k).evalChannel (pureState (ket z)) = P.genEncState k z := by
  have h1_psd : (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ).PosSemidef := Matrix.PosSemidef.one
  have hgen :
      (((P.gen.circuit k).decohClassical.comp (QCircuit.dropRight (pkLen k) (skLen k))).comp
          (QCircuit.copyClassical (pkLen k))).evalChannel
        (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) •
        tensorBits (pureState (ket pk)) (pureState (ket pk)) := by
    rw [QCircuit.evalChannel_comp, QCircuit.evalChannel_comp,
      QCircuit.evalChannel_decohClassical _ h1_psd]
    rw [← Equiv.sum_comp (splitBits (pkLen k) (skLen k)).symm, Fintype.sum_prod_type]
    simp_rw [← tensorBits_pureState_ket]
    rw [QCircuit.evalChannel_sum, QCircuit.evalChannel_sum]
    refine Finset.sum_congr rfl fun pk _ ↦ ?_
    rw [QCircuit.evalChannel_sum, QCircuit.evalChannel_sum]
    refine Finset.sum_congr rfl fun sk _ ↦ ?_
    rw [QCircuit.evalChannel_smul, QCircuit.evalChannel_dropRight _
        (isDensityMatrix_pureState (norm_ket sk)),
      QCircuit.evalChannel_smul, QCircuit.evalChannel_copyClassical]
    rfl
  have hprep :
      ((((((P.gen.circuit k).decohClassical.comp
          (QCircuit.dropRight (pkLen k) (skLen k))).comp
          (QCircuit.copyClassical (pkLen k))).tensor (QCircuit.id (msgLen k))).relabelIn
          (finCongr (Nat.zero_add (msgLen k)).symm)).evalChannel (pureState (ket z))) =
        tensorBits
          (∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) •
            tensorBits (pureState (ket pk)) (pureState (ket pk)))
          (pureState (ket z)) := by
    rw [evalChannel_relabelIn]
    have h0 : Matrix.of (fun u v ↦ (pureState (ket z))
          (u ∘ finCongr (Nat.zero_add (msgLen k)).symm)
          (v ∘ finCongr (Nat.zero_add (msgLen k)).symm)) =
        tensorBits (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) (pureState (ket z)) :=
      (tensorBits_one_left (pureState (ket z))).symm
    rw [h0, QCircuit.evalChannel_tensor_tensorBits, hgen, QCircuit.evalChannel_id]
  unfold genEncOp
  simp only [QPTFamily.comp_circuit, QPTFamily.relabelIn_circuit, QPTFamily.tensor_circuit,
    QPTFamily.id_circuit, QPTFamily.decohClassical_circuit, QPTFamily.dropRight_circuit,
    QPTFamily.copyClassical_circuit]
  rw [QCircuit.evalChannel_comp, hprep, evalChannel_relabelIn]
  have hreassoc :
      Matrix.of (fun u v ↦
        tensorBits (∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool,
            (P.genProb k pk sk : ℂ) • tensorBits (pureState (ket pk)) (pureState (ket pk)))
          (pureState (ket z))
          (u ∘ finCongr (Nat.add_assoc (pkLen k) (pkLen k) (msgLen k)))
          (v ∘ finCongr (Nat.add_assoc (pkLen k) (pkLen k) (msgLen k)))) =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) •
        tensorBits (pureState (ket pk)) (tensorBits (pureState (ket pk)) (pureState (ket z))) := by
    rw [tensorBits_sum_left]
    simp_rw [tensorBits_sum_left, tensorBits_smul_left]
    ext u v
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun pk _ ↦ Finset.sum_congr rfl fun sk _ ↦ ?_
    congr 1
    have hrev := congrFun (congrFun (matrix_of_reassocRight (pureState (ket pk))
      (pureState (ket pk)) (pureState (ket z))) u) v
    simpa [Matrix.of_apply] using hrev
  rw [hreassoc, QCircuit.evalChannel_sum]
  unfold genEncState
  refine Finset.sum_congr rfl fun pk _ ↦ ?_
  rw [QCircuit.evalChannel_sum]
  refine Finset.sum_congr rfl fun sk _ ↦ ?_
  rw [QCircuit.evalChannel_smul, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_id]
  rfl

/-- `P.genEncState k z` is a genuine density matrix. -/
theorem isDensityMatrix_genEncState {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ) (z : Fin (msgLen k) → Bool) :
    IsDensityMatrix (P.genEncState k z) := by
  rw [← P.evalChannel_genEncOp k z]
  exact QCircuit.isDensityMatrix_evalChannel _ (isDensityMatrix_pureState (norm_ket z))

/-- Decryption success probability of `P` on message `z`. -/
@[expose]
noncomputable def decSuccessProb {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ) (z : Fin (msgLen k) → Bool) : ℝ :=
  ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, P.genProb k pk sk *
    (P.dec.circuit k).outcomeProb (tensorBits (pureState (ket sk)) (P.encMix k pk z)) z

theorem encMix_eq_evalChannel {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ)
    (pk : Fin (pkLen k) → Bool) (z : Fin (msgLen k) → Bool) :
    P.encMix k pk z =
      (P.enc.circuit k).decohClassical.evalChannel
        (tensorBits (pureState (ket pk)) (pureState (ket z))) := rfl

theorem genEncState_eq_sum {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ) (z : Fin (msgLen k) → Bool) :
    P.genEncState k z =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) •
        tensorBits (pureState (ket pk)) (P.encMix k pk z) := rfl

theorem decSuccessProb_eq_sum {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ) (z : Fin (msgLen k) → Bool) :
    P.decSuccessProb k z =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, P.genProb k pk sk *
        (P.dec.circuit k).outcomeProb (tensorBits (pureState (ket sk)) (P.encMix k pk z)) z := rfl

/-- Standard decryption correctness of a PKE scheme: `Pr[Dec(sk, Enc(pk, z)) = z] ≥ 1 - negl(λ)`
for every message family `z`. -/
@[expose]
def Correctness {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) : Prop :=
  ∀ (z : ∀ k, Fin (msgLen k) → Bool),
    Negligible fun k ↦ Real.toNNReal (1 - P.decSuccessProb k (z k))

/-- Standard post-quantum IND-CPA semantic security of a PKE scheme. -/
@[expose]
def SemanticSecure {pkLen skLen msgLen ctLen : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) : Prop :=
  ∀ (B : QPTFamily (fun k ↦ pkLen k + ctLen k) (fun _ ↦ 1) (fun _ ↦ 0))
    (z₀ z₁ : ∀ k, Fin (msgLen k) → Bool),
    Negligible fun k ↦ Real.toNNReal
      |(B.circuit k).acceptProb (P.genEncState k (z₀ k)) -
       (B.circuit k).acceptProb (P.genEncState k (z₁ k))|

end PQPKE

/-! ### Shared Hadamard-basis decryption circuit (`main.tex:1044, 1136`) -/

/-- Decryption circuit of `const:PKE-PVD-OWF` and `const:PVD-OWSG` (`main.tex:1044, 1136`):
given `(sk, (ct', |ψ⟩))`, runs `Dec(sk, ct') → z`, measures `|ψ⟩` in the Hadamard basis to get `w`,
and outputs `z · w mod 2`. -/
noncomputable def pvdDecCircuit {skLen n ctLen : ℕ → ℕ}
    (P_dec : QPTFamily (fun k ↦ skLen k + ctLen k) n (fun _ ↦ 0))
    (hn : PolynomiallyBounded n) :
    QPTFamily (fun k ↦ skLen k + (ctLen k + n k)) (fun _ ↦ 1) (fun _ ↦ 0) :=
  let hadMeas : QPTFamily n (fun _ ↦ 0) n :=
    ((QPTFamily.hadamardCircuit hn).measureQuantum).decohClassical hn
  let body : QPTFamily (fun k ↦ (skLen k + ctLen k) + n k) (fun _ ↦ 1) (fun _ ↦ 0) :=
    ((P_dec.decohClassical hn).tensor hadMeas).comp (QPTFamily.bitInnerProdCircuit hn)
  body.relabelIn (fun k ↦ finCongr (Nat.add_assoc (skLen k) (ctLen k) (n k)).symm)

/-- Exact decryption probability of `pvdDecCircuit` on `(sk, (ct', |ψ_{x₀,x₁,b}⟩))` whenever
`x₀ ≠ x₁`: it is at least the underlying PKE decryption probability of `x₀ ⊕ x₁`. -/
theorem outcomeProb_pvdDecCircuit_ge {skLen n ctLen : ℕ → ℕ}
    (P_dec : QPTFamily (fun k ↦ skLen k + ctLen k) n (fun _ ↦ 0))
    (hn : PolynomiallyBounded n) (k : ℕ) (sk : Fin (skLen k) → Bool)
    {ρct : Matrix (Fin (ctLen k) → Bool) (Fin (ctLen k) → Bool) ℂ} (hρct : IsDensityMatrix ρct)
    {x₀ x₁ : Fin (n k) → Bool} (hne : x₀ ≠ x₁) (b : Bool) :
    (P_dec.circuit k).outcomeProb (tensorBits (pureState (ket sk)) ρct) (bitXor x₀ x₁) ≤
      ((pvdDecCircuit P_dec hn).circuit k).outcomeProb
        (tensorBits (pureState (ket sk))
          (tensorBits ρct (pureState (deletionState x₀ x₁ b)))) (fun _ ↦ b) := by
  unfold pvdDecCircuit
  simp only [QPTFamily.relabelIn_circuit, QPTFamily.comp_circuit, QPTFamily.tensor_circuit,
    QPTFamily.decohClassical_circuit, QPTFamily.measureQuantum_circuit,
    QPTFamily.hadamardCircuit_circuit, QPTFamily.bitInnerProdCircuit_circuit]
  rw [outcomeProb_relabelIn, matrix_of_reassocLeft, QCircuit.outcomeProb_comp,
    QCircuit.evalChannel_tensor_tensorBits]
  have hdm1 : (tensorBits (pureState (ket sk)) ρct).PosSemidef :=
    (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket sk)) hρct).posSemidef
  have hdm2 : (pureState (deletionState x₀ x₁ b)).PosSemidef :=
    (isDensityMatrix_pureState (norm_deletionState hne b)).posSemidef
  rw [QCircuit.evalChannel_decohClassical _ hdm1, QCircuit.evalChannel_decohClassical _ hdm2]
  rw [tensorBits_sum_left]
  simp_rw [tensorBits_smul_left, tensorBits_sum_right, tensorBits_smul_right]
  rw [QCircuit.outcomeProb_sum]
  have hterm (z : Fin (n k) → Bool) :
      (QCircuit.bitInnerProdCircuit (n k)).outcomeProb
          (∑ w : Fin (n k) → Bool,
            (((QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
                (pureState (deletionState x₀ x₁ b)) w : ℝ) : ℂ) •
              tensorBits (pureState (ket z)) (pureState (ket w))) (fun _ ↦ b) =
        ∑ w : Fin (n k) → Bool,
          (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
              (pureState (deletionState x₀ x₁ b)) w *
            (if bitInnerProd z w = b then 1 else 0) := by
    rw [QCircuit.outcomeProb_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [QCircuit.outcomeProb_bitInnerProdCircuit]
  simp_rw [hterm]
  have hhad (w : Fin (n k) → Bool) :
      (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
          (pureState (deletionState x₀ x₁ b)) w =
        ‖((hadamardAllMatrix (n k)).toEuclideanLin (deletionState x₀ x₁ b)).ofLp w‖ ^ 2 := by
    rw [QCircuit.outcomeProb_measureQuantum, QCircuit.evalChannel_hadamardCircuit]
    have hlin :
        ((hadamardAllMatrix (n k)).toEuclideanLin (deletionState x₀ x₁ b)).ofLp w =
          ∑ i, hadamardAllMatrix (n k) w i * (deletionState x₀ x₁ b).ofLp i := by
      simp [Matrix.mulVec, dotProduct]
    have hdiag :
        (hadamardAllMatrix (n k) * pureState (deletionState x₀ x₁ b) *
            (hadamardAllMatrix (n k))ᴴ) w w =
          ((hadamardAllMatrix (n k)).toEuclideanLin (deletionState x₀ x₁ b)).ofLp w *
            star (((hadamardAllMatrix (n k)).toEuclideanLin (deletionState x₀ x₁ b)).ofLp w) := by
      rw [hlin]
      simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply]
      calc
        ∑ j, (∑ i, hadamardAllMatrix (n k) w i *
            ((deletionState x₀ x₁ b).ofLp i * star ((deletionState x₀ x₁ b).ofLp j))) *
            star (hadamardAllMatrix (n k) w j)
          = ∑ j, (∑ i, hadamardAllMatrix (n k) w i * (deletionState x₀ x₁ b).ofLp i) *
              (star ((deletionState x₀ x₁ b).ofLp j) * star (hadamardAllMatrix (n k) w j)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i, hadamardAllMatrix (n k) w i * (deletionState x₀ x₁ b).ofLp i) *
              ∑ j, star ((deletionState x₀ x₁ b).ofLp j) * star (hadamardAllMatrix (n k) w j) := by
              rw [Finset.mul_sum]
        _ = _ := by
              congr 1
              rw [star_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by rw [star_mul]
    rw [hdiag, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hgood :
      ∑ w : Fin (n k) → Bool,
        (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
            (pureState (deletionState x₀ x₁ b)) w *
          (if bitInnerProd (bitXor x₀ x₁) w = b then 1 else 0) = 1 := by
    simp_rw [hhad, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact hadamard_measure_deletionState hne b
  have hnn (z : Fin (n k) → Bool) :
      0 ≤ (P_dec.circuit k).outcomeProb (tensorBits (pureState (ket sk)) ρct) z *
        ∑ w : Fin (n k) → Bool,
          (QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb
              (pureState (deletionState x₀ x₁ b)) w *
            (if bitInnerProd z w = b then 1 else 0) := by
    refine mul_nonneg ((P_dec.circuit k).outcomeProb_nonneg hdm1 z)
      (Finset.sum_nonneg fun w _ ↦ mul_nonneg
        ((QCircuit.hadamardCircuit (n k)).measureQuantum.outcomeProb_nonneg hdm2 w)
        (by split_ifs <;> norm_num))
  have hsingle := Finset.single_le_sum (fun z _ ↦ hnn z) (Finset.mem_univ (bitXor x₀ x₁))
  rw [hgood, mul_one] at hsingle
  exact hsingle

/-! ### Shared five-block wire routing (`pvdToOwfPerm`) -/

/-- Wire permutation sending `((pk, (vk₀, vk₁)), (ct', ψ))` to `((((pk, ct'), vk₀), vk₁), ψ)`. -/
def pvdToOwfPerm (pkLen ctLen m n : ℕ) :
    Fin (((pkLen + (m + m)) + (ctLen + n))) ≃ Fin ((((pkLen + ctLen) + m) + m) + n) where
  toFun i :=
    if h1 : i.val < pkLen then ⟨i.val, by omega⟩
    else if h2 : i.val < pkLen + m then ⟨(pkLen + ctLen) + (i.val - pkLen), by omega⟩
    else if h3 : i.val < pkLen + (m + m) then
      ⟨((pkLen + ctLen) + m) + (i.val - (pkLen + m)), by omega⟩
    else if h4 : i.val < (pkLen + (m + m)) + ctLen then
      ⟨pkLen + (i.val - (pkLen + (m + m))), by omega⟩
    else ⟨(((pkLen + ctLen) + m) + m) + (i.val - ((pkLen + (m + m)) + ctLen)), by omega⟩
  invFun j :=
    if h1 : j.val < pkLen then ⟨j.val, by omega⟩
    else if h2 : j.val < pkLen + ctLen then ⟨(pkLen + (m + m)) + (j.val - pkLen), by omega⟩
    else if h3 : j.val < (pkLen + ctLen) + m then
      ⟨pkLen + (j.val - (pkLen + ctLen)), by omega⟩
    else if h4 : j.val < ((pkLen + ctLen) + m) + m then
      ⟨(pkLen + m) + (j.val - ((pkLen + ctLen) + m)), by omega⟩
    else ⟨((pkLen + (m + m)) + ctLen) + (j.val - (((pkLen + ctLen) + m) + m)), by omega⟩
  left_inv i := by
    ext
    by_cases h1 : i.val < pkLen
    · simp [h1]
    · by_cases h2 : i.val < pkLen + m
      · have a1 : ¬((pkLen + ctLen) + (i.val - pkLen) < pkLen) := by omega
        have a2 : ¬((pkLen + ctLen) + (i.val - pkLen) < pkLen + ctLen) := by omega
        have a3 : (pkLen + ctLen) + (i.val - pkLen) < (pkLen + ctLen) + m := by omega
        simp [h1, h2, a1, a2, a3]; omega
      · by_cases h3 : i.val < pkLen + (m + m)
        · have a1 : ¬(((pkLen + ctLen) + m) + (i.val - (pkLen + m)) < pkLen) := by omega
          have a2 : ¬(((pkLen + ctLen) + m) + (i.val - (pkLen + m)) < pkLen + ctLen) := by omega
          have a3 : ¬(((pkLen + ctLen) + m) + (i.val - (pkLen + m)) < (pkLen + ctLen) + m) := by
            omega
          have a4 : ((pkLen + ctLen) + m) + (i.val - (pkLen + m)) <
              ((pkLen + ctLen) + m) + m := by omega
          simp [h1, h2, h3, a1, a2, a3, a4]; omega
        · by_cases h4 : i.val < (pkLen + (m + m)) + ctLen
          · have a1 : ¬(pkLen + (i.val - (pkLen + (m + m))) < pkLen) := by omega
            have a2 : pkLen + (i.val - (pkLen + (m + m))) < pkLen + ctLen := by omega
            simp [h1, h2, h3, h4, a1, a2]; omega
          · have a1 : ¬((((pkLen + ctLen) + m) + m) +
                (i.val - ((pkLen + (m + m)) + ctLen)) < pkLen) := by omega
            have a2 : ¬((((pkLen + ctLen) + m) + m) +
                (i.val - ((pkLen + (m + m)) + ctLen)) < pkLen + ctLen) := by omega
            have a3 : ¬((((pkLen + ctLen) + m) + m) +
                (i.val - ((pkLen + (m + m)) + ctLen)) < (pkLen + ctLen) + m) := by omega
            have a4 : ¬((((pkLen + ctLen) + m) + m) +
                (i.val - ((pkLen + (m + m)) + ctLen)) < ((pkLen + ctLen) + m) + m) := by omega
            simp [h1, h2, h3, h4, a1, a2, a3, a4]; omega
  right_inv j := by
    ext
    by_cases h1 : j.val < pkLen
    · simp [h1]
    · by_cases h2 : j.val < pkLen + ctLen
      · have a1 : ¬((pkLen + (m + m)) + (j.val - pkLen) < pkLen) := by omega
        have a2 : ¬((pkLen + (m + m)) + (j.val - pkLen) < pkLen + m) := by omega
        have a3 : ¬((pkLen + (m + m)) + (j.val - pkLen) < pkLen + (m + m)) := by omega
        have a4 : (pkLen + (m + m)) + (j.val - pkLen) < (pkLen + (m + m)) + ctLen := by omega
        simp [h1, h2, a1, a2, a3, a4]; omega
      · by_cases h3 : j.val < (pkLen + ctLen) + m
        · have a1 : ¬(pkLen + (j.val - (pkLen + ctLen)) < pkLen) := by omega
          have a2 : pkLen + (j.val - (pkLen + ctLen)) < pkLen + m := by omega
          simp [h1, h2, h3, a1, a2]; omega
        · by_cases h4 : j.val < ((pkLen + ctLen) + m) + m
          · have a1 : ¬((pkLen + m) + (j.val - ((pkLen + ctLen) + m)) < pkLen) := by omega
            have a2 : ¬((pkLen + m) + (j.val - ((pkLen + ctLen) + m)) < pkLen + m) := by omega
            have a3 : (pkLen + m) + (j.val - ((pkLen + ctLen) + m)) < pkLen + (m + m) := by omega
            simp [h1, h2, h3, h4, a1, a2, a3]; omega
          · have a1 : ¬(((pkLen + (m + m)) + ctLen) +
                (j.val - (((pkLen + ctLen) + m) + m)) < pkLen) := by omega
            have a2 : ¬(((pkLen + (m + m)) + ctLen) +
                (j.val - (((pkLen + ctLen) + m) + m)) < pkLen + m) := by omega
            have a3 : ¬(((pkLen + (m + m)) + ctLen) +
                (j.val - (((pkLen + ctLen) + m) + m)) < pkLen + (m + m)) := by omega
            have a4 : ¬(((pkLen + (m + m)) + ctLen) +
                (j.val - (((pkLen + ctLen) + m) + m)) < (pkLen + (m + m)) + ctLen) := by omega
            simp [h1, h2, h3, h4, a1, a2, a3, a4]; omega

/-- Effect of `(pvdToOwfPerm ...).symm` on a five-block tensor product. -/
theorem matrix_of_pvdToOwfPerm {pkLen ctLen m n : ℕ}
    (ρpk : Matrix (Fin pkLen → Bool) (Fin pkLen → Bool) ℂ)
    (ρct : Matrix (Fin ctLen → Bool) (Fin ctLen → Bool) ℂ)
    (ρy0 ρy1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (ρpsi : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix.of (fun u v ↦
        tensorBits (tensorBits (tensorBits (tensorBits ρpk ρct) ρy0) ρy1) ρpsi
          (u ∘ (pvdToOwfPerm pkLen ctLen m n).symm)
          (v ∘ (pvdToOwfPerm pkLen ctLen m n).symm)) =
      tensorBits (tensorBits ρpk (tensorBits ρy0 ρy1)) (tensorBits ρct ρpsi) := by
  ext u v
  simp only [Matrix.of_apply, tensorBits_apply]
  have hblocks (w : Fin ((pkLen + (m + m)) + (ctLen + n)) → Bool) :
      (splitBits pkLen ctLen (splitBits (pkLen + ctLen) m
          (splitBits ((pkLen + ctLen) + m) m
            (splitBits (((pkLen + ctLen) + m) + m) n
              (w ∘ (pvdToOwfPerm pkLen ctLen m n).symm)).1).1).1).1 =
        (splitBits pkLen (m + m) (splitBits (pkLen + (m + m)) (ctLen + n) w).1).1 ∧
      (splitBits pkLen ctLen (splitBits (pkLen + ctLen) m
          (splitBits ((pkLen + ctLen) + m) m
            (splitBits (((pkLen + ctLen) + m) + m) n
              (w ∘ (pvdToOwfPerm pkLen ctLen m n).symm)).1).1).1).2 =
        (splitBits ctLen n (splitBits (pkLen + (m + m)) (ctLen + n) w).2).1 ∧
      (splitBits (pkLen + ctLen) m
          (splitBits ((pkLen + ctLen) + m) m
            (splitBits (((pkLen + ctLen) + m) + m) n
              (w ∘ (pvdToOwfPerm pkLen ctLen m n).symm)).1).1).2 =
        (splitBits m m (splitBits pkLen (m + m)
          (splitBits (pkLen + (m + m)) (ctLen + n) w).1).2).1 ∧
      (splitBits ((pkLen + ctLen) + m) m
          (splitBits (((pkLen + ctLen) + m) + m) n
            (w ∘ (pvdToOwfPerm pkLen ctLen m n).symm)).1).2 =
        (splitBits m m (splitBits pkLen (m + m)
          (splitBits (pkLen + (m + m)) (ctLen + n) w).1).2).2 ∧
      (splitBits (((pkLen + ctLen) + m) + m) n
          (w ∘ (pvdToOwfPerm pkLen ctLen m n).symm)).2 =
        (splitBits ctLen n (splitBits (pkLen + (m + m)) (ctLen + n) w).2).2 := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_,
      funext fun i ↦ ?_⟩
    · simp only [splitBits_fst_apply, Function.comp_apply, pvdToOwfPerm,
        Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
    · have a1 : ¬(pkLen + i.val < pkLen) := by omega
      have a2 : pkLen + i.val < pkLen + ctLen := by omega
      simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, pvdToOwfPerm,
        Equiv.coe_fn_symm_mk, a1, a2, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · have a1 : ¬(pkLen + ctLen + i.val < pkLen) := by omega
      have a2 : ¬(pkLen + ctLen + i.val < pkLen + ctLen) := by omega
      have a3 : pkLen + ctLen + i.val < (pkLen + ctLen) + m := by omega
      simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, pvdToOwfPerm,
        Equiv.coe_fn_symm_mk, a1, a2, a3, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · have a1 : ¬(pkLen + ctLen + m + i.val < pkLen) := by omega
      have a2 : ¬(pkLen + ctLen + m + i.val < pkLen + ctLen) := by omega
      have a3 : ¬(pkLen + ctLen + m + i.val < (pkLen + ctLen) + m) := by omega
      have a4 : pkLen + ctLen + m + i.val < ((pkLen + ctLen) + m) + m := by omega
      simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, pvdToOwfPerm,
        Equiv.coe_fn_symm_mk, a1, a2, a3, a4, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · have a1 : ¬(pkLen + ctLen + m + m + i.val < pkLen) := by omega
      have a2 : ¬(pkLen + ctLen + m + m + i.val < pkLen + ctLen) := by omega
      have a3 : ¬(pkLen + ctLen + m + m + i.val < (pkLen + ctLen) + m) := by omega
      have a4 : ¬(pkLen + ctLen + m + m + i.val < ((pkLen + ctLen) + m) + m) := by omega
      simp only [splitBits_snd_apply, Function.comp_apply, pvdToOwfPerm,
        Equiv.coe_fn_symm_mk, a1, a2, a3, a4, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
  rcases hblocks u with ⟨hu1, hu2, hu3, hu4, hu5⟩
  rcases hblocks v with ⟨hv1, hv2, hv3, hv4, hv5⟩
  rw [hu1, hu2, hu3, hu4, hu5, hv1, hv2, hv3, hv4, hv5]
  ring

/-- Reindexing `((P.genEncState k z ⊗ φ₀) ⊗ φ₁) ⊗ ρ` along `pvdToOwfPerm` expands cleanly into
the key-generation mixture `∑ pk, sk, genProb · ((|pk⟩⟨pk| ⊗ (φ₀ ⊗ φ₁)) ⊗ (encMix ⊗ ρ))`. -/
theorem matrix_of_pvdToOwfPerm_genEncState {pkLen skLen msgLen ctLen vkW : ℕ → ℕ}
    (P : PQPKE pkLen skLen msgLen ctLen) (k : ℕ) (z : Fin (msgLen k) → Bool)
    (φ₀ φ₁ : Matrix (Fin (vkW k) → Bool) (Fin (vkW k) → Bool) ℂ)
    (ρ : Matrix (Fin (msgLen k) → Bool) (Fin (msgLen k) → Bool) ℂ) :
    Matrix.of (fun u v ↦
        tensorBits (tensorBits (tensorBits (P.genEncState k z) φ₀) φ₁) ρ
          (u ∘ (pvdToOwfPerm (pkLen k) (ctLen k) (vkW k) (msgLen k)).symm)
          (v ∘ (pvdToOwfPerm (pkLen k) (ctLen k) (vkW k) (msgLen k)).symm)) =
      ∑ pk : Fin (pkLen k) → Bool, ∑ sk : Fin (skLen k) → Bool, (P.genProb k pk sk : ℂ) •
        tensorBits (tensorBits (pureState (ket pk)) (tensorBits φ₀ φ₁))
          (tensorBits (P.encMix k pk z) ρ) := by
  unfold PQPKE.genEncState
  rw [tensorBits_sum_left, tensorBits_sum_left, tensorBits_sum_left]
  ext u v
  simp only [Matrix.of_apply, Matrix.sum_apply, tensorBits_sum_left, tensorBits_smul_left,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun pk _ ↦ Finset.sum_congr rfl fun sk _ ↦ ?_
  congr 1
  have h := congrFun (congrFun (matrix_of_pvdToOwfPerm (pureState (ket pk)) (P.encMix k pk z)
    φ₀ φ₁ ρ) u) v
  simpa [Matrix.of_apply] using h

end Papers.arxiv_2304_09846
