module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengfa Liu, Hongbo Li, "Large-Plaintext
   Functional Bootstrapping in FHE with Small Bootstrapping Keys", arXiv:2310.12441 (v1),
   https://arxiv.org/abs/2310.12441. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12441.LookupVector
public import Papers.arxiv_2310_12441.SubgaussianError

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `BootMMPM` Functional Bootstrapping Algorithm and Deterministic Correctness

Complete formalization of the `BootMMPM` functional bootstrapping scheme (`\label{alg:LSB1}`,
`Large-Plaintext.tex:1435-1498`), exact algebraic phase propagation, modulus-switch phase
transfer, `IsFunctionalBootstrapping` instantiation (`Large-Plaintext.tex:632-638`), and
genuine-carrier counterexamples to literal discrepancies in Theorem 2 for `arXiv:2310.12441v1`.
The repaired subgaussian variance-proxy theorem (`Large-Plaintext.tex:1605-1656`) and concrete
intended-domain joint witness are formalized in `Papers.arxiv_2310_12441.BootMMPMNoise`. All
proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12441.bootMMPMModSwitchIn`, `Papers.arxiv_2310_12441.bootMMPMInitAcc`,
  `Papers.arxiv_2310_12441.bootMMPMAccumulatePrefix`,
  `Papers.arxiv_2310_12441.bootMMPMAccumulate`,
  `Papers.arxiv_2310_12441.bootMMPMAccumulateErrorPrefix`,
  `Papers.arxiv_2310_12441.bootMMPMAccumulateError`,
  `Papers.arxiv_2310_12441.bootMMPMSampleExtract`,
  `Papers.arxiv_2310_12441.bootMMPMPreModSwitch`,
  `Papers.arxiv_2310_12441.bootMMPMPreModSwitchError`,
  `Papers.arxiv_2310_12441.bootMMPM`: step-by-step construction of `BootMMPM`.
- `Papers.arxiv_2310_12441.scaleRLWEPlaintext_stdTestRingVec_eq`,
  `Papers.arxiv_2310_12441.rlweVecPhase_bootMMPMAccumulatePrefix`,
  `Papers.arxiv_2310_12441.rlweVecPhase_bootMMPMAccumulate`,
  `Papers.arxiv_2310_12441.isLWEEncryption_bootMMPMPreModSwitch`,
  `Papers.arxiv_2310_12441.exists_isLWEEncryption_modulusSwitch`,
  `Papers.arxiv_2310_12441.bootMMPM_decryptable_of_error_bound`,
  `Papers.arxiv_2310_12441.canonicalNegacyclicExt`,
  `Papers.arxiv_2310_12441.isNegacyclicExtension_canonicalNegacyclicExt`,
  `Papers.arxiv_2310_12441.isFunctionalBootstrapping_bootMMPM`: exact algebraic phase
  propagation, modulus-switch phase transfer, and functional bootstrapping instantiation.
- `Papers.arxiv_2310_12441.not_hasSubgaussianMGF_const_ne_zero`,
  `Papers.arxiv_2310_12441.counterexample_bootMMPM_tPrime_not_dvd_Q`,
  `Papers.arxiv_2310_12441.counterexample_bootMMPM_deterministic_rounding_not_subgaussian`:
  genuine-carrier counterexamples when `t' ∤ Q` or under deterministic nearest-integer rounding.

## Source correspondence

- `Large-Plaintext.tex:632-638` (Definition 1, functional bootstrapping).
- `Large-Plaintext.tex:1435-1498` (Algorithm 1 `\label{alg:LSB1}`, `BootMMPM`).

## Formalization Notes

- `Large-Plaintext.tex:1605-1618` (Theorem 2): (1) scaling `v_test` by `⌊Q / t'⌋` breaks
  nega-cyclicity mod `Q` unless `t' ∣ Q` (`counterexample_bootMMPM_tPrime_not_dvd_Q`), and
  (2) deterministic nearest-integer rounding `⌊·⌉` in `ModulusSwitch_{Q → q}` produces a
  deterministic nonzero bias on fixed inputs that cannot be centered `HasSubgaussianMGF`
  (`counterexample_bootMMPM_deterministic_rounding_not_subgaussian`). The sharp repaired
  variance-proxy theorems appear in `Papers.arxiv_2310_12441.BootMMPMNoise`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12441

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Step-by-Step Construction of `BootMMPM` (Algorithm 1) -/

/-- Input modulus switch from `q` to `2 * N * r` in the first stage of `BootMMPM`. -/
def bootMMPMModSwitchIn {n : ℕ} (q N r : ℕ) (ct : LWECiphertext n q) :
    LWECiphertext n (2 * N * r) := modulusSwitch q (2 * N * r) ct

theorem bootMMPMModSwitchIn_def {n : ℕ} (q N r : ℕ) (ct : LWECiphertext n q) :
    bootMMPMModSwitchIn q N r ct = modulusSwitch q (2 * N * r) ct := by rfl

/-- Initial `RLWE` accumulator `P(b) (0, v_test * ⌊Q / t'⌋)` in `BootMMPM`. -/
noncomputable def bootMMPMInitAcc {N r : ℕ} (hN : 0 < N) (Q : ℕ) {t' : ℕ}
    (vTest : Fin r → NegacyclicModRing N t') (b : ZMod (2 * N * r)) : RLWEVec r N Q :=
  rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ b.val)
    (fun i ↦ trivialRLWE hN Q (vTest i))

theorem bootMMPMInitAcc_def {N r : ℕ} (hN : 0 < N) (Q : ℕ) {t' : ℕ}
    (vTest : Fin r → NegacyclicModRing N t') (b : ZMod (2 * N * r)) :
    bootMMPMInitAcc hN Q vTest b =
      rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ b.val)
        (fun i ↦ trivialRLWE hN Q (vTest i)) := by rfl

@[simp] theorem bootMMPMInitAcc_apply {N r : ℕ} (hN : 0 < N) (Q : ℕ) {t' : ℕ}
    (vTest : Fin r → NegacyclicModRing N t') (b : ZMod (2 * N * r)) (i : Fin r) :
    bootMMPMInitAcc hN Q vTest b i = rlweVecMulPlainMatrix
      (stdBootRingMatrix (ZMod Q) N r ^ b.val) (fun j ↦ trivialRLWE hN Q (vTest j)) i := by rfl

/-- Prefix `k` (`0 ≤ k ≤ n`) of the homomorphic `CMux` phase-accumulation loop in `BootMMPM`. -/
noncomputable def bootMMPMAccumulatePrefix {n N r : ℕ} (hN : 0 < N) {Q : ℕ} (B l_B : ℕ)
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B) (a : Fin n → ZMod (2 * N * r))
    (acc₀ : RLWEVec r N Q) : (k : ℕ) → k ≤ n → RLWEVec r N Q
  | 0, _ => acc₀
  | k + 1, hk =>
    let acc := bootMMPMAccumulatePrefix hN B l_B bkPos bkNeg a acc₀ k (Nat.le_of_succ_le hk)
    let idx : Fin n := ⟨k, hk⟩
    rlweVecCMux hN B l_B (bkPos idx) (bkNeg idx)
      (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (-a idx).val) acc) acc
      (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (a idx).val) acc)

@[simp] theorem bootMMPMAccumulatePrefix_zero {n N r : ℕ} (hN : 0 < N) {Q : ℕ} (B l_B : ℕ)
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B) (a : Fin n → ZMod (2 * N * r))
    (acc₀ : RLWEVec r N Q) (h0 : 0 ≤ n) :
    bootMMPMAccumulatePrefix hN B l_B bkPos bkNeg a acc₀ 0 h0 = acc₀ := by rfl

theorem bootMMPMAccumulatePrefix_succ {n N r : ℕ} (hN : 0 < N) {Q : ℕ} (B l_B : ℕ)
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B) (a : Fin n → ZMod (2 * N * r))
    (acc₀ : RLWEVec r N Q) (k : ℕ) (hk : k + 1 ≤ n) :
    bootMMPMAccumulatePrefix hN B l_B bkPos bkNeg a acc₀ (k + 1) hk =
      let acc := bootMMPMAccumulatePrefix hN B l_B bkPos bkNeg a acc₀ k (Nat.le_of_succ_le hk)
      let idx : Fin n := ⟨k, hk⟩
      rlweVecCMux hN B l_B (bkPos idx) (bkNeg idx)
        (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (-a idx).val) acc) acc
        (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (a idx).val) acc) := by rfl

/-- Full `n`-round homomorphic `CMux` phase-accumulation loop of `BootMMPM`. -/
noncomputable def bootMMPMAccumulate {n N r : ℕ} (hN : 0 < N) {Q : ℕ} (B l_B : ℕ)
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B) (a : Fin n → ZMod (2 * N * r))
    (acc₀ : RLWEVec r N Q) : RLWEVec r N Q :=
  bootMMPMAccumulatePrefix hN B l_B bkPos bkNeg a acc₀ n le_rfl

theorem bootMMPMAccumulate_def {n N r : ℕ} (hN : 0 < N) {Q : ℕ} (B l_B : ℕ)
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B) (a : Fin n → ZMod (2 * N * r))
    (acc₀ : RLWEVec r N Q) :
    bootMMPMAccumulate hN B l_B bkPos bkNeg a acc₀ =
      bootMMPMAccumulatePrefix hN B l_B bkPos bkNeg a acc₀ n le_rfl := by rfl

/-- Lifted integer error vector in `ℛ_N^r` after `k` rounds (`0 ≤ k ≤ n`) of `BootMMPM` phase
accumulation, starting at `0` for `k = 0`. -/
noncomputable def bootMMPMAccumulateErrorPrefix {n N r : ℕ} (hN : 0 < N) {Q : ℕ} (B l_B : ℕ)
    (s : Fin n → ℤ) (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N) (a : Fin n → ZMod (2 * N * r))
    (acc₀ : RLWEVec r N Q) : (k : ℕ) → k ≤ n → Fin r → NegacyclicIntRing N
  | 0, _ => 0
  | k + 1, hk =>
    let acc := bootMMPMAccumulatePrefix hN B l_B bkPos bkNeg a acc₀ k (Nat.le_of_succ_le hk)
    let E := bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg a acc₀ k
      (Nat.le_of_succ_le hk)
    let idx : Fin n := ⟨k, hk⟩
    rlweVecCMuxError hN B l_B (s idx)
      (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (-a idx).val) acc) acc
      (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (a idx).val) acc)
      ((stdBootRingMatrix ℤ N r ^ (-a idx).val).mulVec E) E
      ((stdBootRingMatrix ℤ N r ^ (a idx).val).mulVec E) (ePos idx) (eNeg idx)

@[simp] theorem bootMMPMAccumulateErrorPrefix_zero {n N r : ℕ} (hN : 0 < N) {Q : ℕ} (B l_B : ℕ)
    (s : Fin n → ℤ) (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N) (a : Fin n → ZMod (2 * N * r))
    (acc₀ : RLWEVec r N Q) (h0 : 0 ≤ n) :
    bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg a acc₀ 0 h0 = 0 := by rfl

theorem bootMMPMAccumulateErrorPrefix_succ {n N r : ℕ} (hN : 0 < N) {Q : ℕ} (B l_B : ℕ)
    (s : Fin n → ℤ) (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N) (a : Fin n → ZMod (2 * N * r))
    (acc₀ : RLWEVec r N Q) (k : ℕ) (hk : k + 1 ≤ n) :
    bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg a acc₀ (k + 1) hk =
      let acc := bootMMPMAccumulatePrefix hN B l_B bkPos bkNeg a acc₀ k (Nat.le_of_succ_le hk)
      let E := bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg a acc₀ k
        (Nat.le_of_succ_le hk)
      let idx : Fin n := ⟨k, hk⟩
      rlweVecCMuxError hN B l_B (s idx)
        (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (-a idx).val) acc) acc
        (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (a idx).val) acc)
        ((stdBootRingMatrix ℤ N r ^ (-a idx).val).mulVec E) E
        ((stdBootRingMatrix ℤ N r ^ (a idx).val).mulVec E) (ePos idx) (eNeg idx) := by rfl

/-- Lifted integer error vector in `ℛ_N^r` after all `n` rounds of `BootMMPM` accumulation. -/
noncomputable def bootMMPMAccumulateError {n N r : ℕ} (hN : 0 < N) {Q : ℕ} (B l_B : ℕ)
    (s : Fin n → ℤ) (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N) (a : Fin n → ZMod (2 * N * r))
    (acc₀ : RLWEVec r N Q) : Fin r → NegacyclicIntRing N :=
  bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg a acc₀ n le_rfl

theorem bootMMPMAccumulateError_def {n N r : ℕ} (hN : 0 < N) {Q : ℕ} (B l_B : ℕ)
    (s : Fin n → ℤ) (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N) (a : Fin n → ZMod (2 * N * r))
    (acc₀ : RLWEVec r N Q) :
    bootMMPMAccumulateError hN B l_B s bkPos bkNeg ePos eNeg a acc₀ =
      bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg a acc₀ n le_rfl := by rfl

/-- Constant-term sample extraction from the first entry `acc ⟨0, hr⟩` of the `RLWE`
accumulator. -/
noncomputable def bootMMPMSampleExtract {N r : ℕ} (hN : 0 < N) (hr : 0 < r) {Q : ℕ}
    (acc : RLWEVec r N Q) : LWECiphertext N Q := sampleExtract hN (acc ⟨0, hr⟩)

theorem bootMMPMSampleExtract_def {N r : ℕ} (hN : 0 < N) (hr : 0 < r) {Q : ℕ}
    (acc : RLWEVec r N Q) :
    bootMMPMSampleExtract hN hr acc = sampleExtract hN (acc ⟨0, hr⟩) := by rfl

/-- Pre-modulus-switch `LWE_{n, Q}` output of `BootMMPM` after key switching from `z⃗` to `s`. -/
noncomputable def bootMMPMPreModSwitch {n N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (q Q B l_B B_KS l_KS : ℕ) {t' : ℕ} (vTest : Fin r → NegacyclicModRing N t')
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ksk : Fin N → Fin l_KS → Fin B_KS → LWECiphertext n Q)
    (ct : LWECiphertext n q) : LWECiphertext n Q :=
  let ctMS := bootMMPMModSwitchIn q N r ct
  let acc₀ := bootMMPMInitAcc hN Q vTest ctMS.2
  let acc := bootMMPMAccumulate hN B l_B bkPos bkNeg ctMS.1 acc₀
  lweKeySwitch B_KS l_KS ksk (bootMMPMSampleExtract hN hr acc)

theorem bootMMPMPreModSwitch_def {n N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (q Q B l_B B_KS l_KS : ℕ) {t' : ℕ} (vTest : Fin r → NegacyclicModRing N t')
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ksk : Fin N → Fin l_KS → Fin B_KS → LWECiphertext n Q) (ct : LWECiphertext n q) :
    bootMMPMPreModSwitch hN hr q Q B l_B B_KS l_KS vTest bkPos bkNeg ksk ct =
      let ctMS := bootMMPMModSwitchIn q N r ct
      let acc₀ := bootMMPMInitAcc hN Q vTest ctMS.2
      let acc := bootMMPMAccumulate hN B l_B bkPos bkNeg ctMS.1 acc₀
      lweKeySwitch B_KS l_KS ksk (bootMMPMSampleExtract hN hr acc) := by rfl

/-- Exact lifted integer error of `bootMMPMPreModSwitch` prior to final modulus switching. -/
noncomputable def bootMMPMPreModSwitchError {n N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (q Q B l_B B_KS l_KS : ℕ) (hB_KS : 0 < B_KS) {t' : ℕ} (s : Fin n → ℤ)
    (vTest : Fin r → NegacyclicModRing N t') (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N)
    (eKS : Fin N → Fin l_KS → Fin B_KS → ℤ) (ct : LWECiphertext n q) : ℤ :=
  let ctMS := bootMMPMModSwitchIn q N r ct
  let acc₀ := bootMMPMInitAcc hN Q vTest ctMS.2
  let acc := bootMMPMAccumulate hN B l_B bkPos bkNeg ctMS.1 acc₀
  let ctExt := bootMMPMSampleExtract hN hr acc
  let errAcc := bootMMPMAccumulateError hN B l_B s bkPos bkNeg ePos eNeg ctMS.1 acc₀
  negacyclicCoeff hN (errAcc ⟨0, hr⟩) ⟨0, hN⟩ - ∑ ij : Fin N × Fin l_KS,
    eKS ij.1 ij.2 ⟨digitDecomp B_KS l_KS (ctExt.1 ij.1) ij.2,
      digitDecomp_lt hB_KS (ctExt.1 ij.1) ij.2⟩

theorem bootMMPMPreModSwitchError_def {n N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (q Q B l_B B_KS l_KS : ℕ) (hB_KS : 0 < B_KS) {t' : ℕ} (s : Fin n → ℤ)
    (vTest : Fin r → NegacyclicModRing N t') (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N)
    (eKS : Fin N → Fin l_KS → Fin B_KS → ℤ) (ct : LWECiphertext n q) :
    bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s vTest bkPos bkNeg ePos eNeg eKS
        ct =
      let ctMS := bootMMPMModSwitchIn q N r ct
      let acc₀ := bootMMPMInitAcc hN Q vTest ctMS.2
      let acc := bootMMPMAccumulate hN B l_B bkPos bkNeg ctMS.1 acc₀
      let ctExt := bootMMPMSampleExtract hN hr acc
      let errAcc := bootMMPMAccumulateError hN B l_B s bkPos bkNeg ePos eNeg ctMS.1 acc₀
      negacyclicCoeff hN (errAcc ⟨0, hr⟩) ⟨0, hN⟩ - ∑ ij : Fin N × Fin l_KS,
        eKS ij.1 ij.2 ⟨digitDecomp B_KS l_KS (ctExt.1 ij.1) ij.2,
          digitDecomp_lt hB_KS (ctExt.1 ij.1) ij.2⟩ := by rfl

/-- Full `BootMMPM` functional bootstrapping procedure outputting an `LWE_{n, q}` ciphertext via
final `ModulusSwitch_{Q → q}`. -/
noncomputable def bootMMPM {n N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (q Q B l_B B_KS l_KS : ℕ) {t' : ℕ} (vTest : Fin r → NegacyclicModRing N t')
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ksk : Fin N → Fin l_KS → Fin B_KS → LWECiphertext n Q)
    (ct : LWECiphertext n q) : LWECiphertext n q :=
  modulusSwitch Q q (bootMMPMPreModSwitch hN hr q Q B l_B B_KS l_KS vTest bkPos bkNeg ksk ct)

theorem bootMMPM_def {n N r : ℕ} (hN : 0 < N) (hr : 0 < r) (q Q B l_B B_KS l_KS : ℕ) {t' : ℕ}
    (vTest : Fin r → NegacyclicModRing N t') (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ksk : Fin N → Fin l_KS → Fin B_KS → LWECiphertext n Q) (ct : LWECiphertext n q) :
    bootMMPM hN hr q Q B l_B B_KS l_KS vTest bkPos bkNeg ksk ct =
      modulusSwitch Q q
        (bootMMPMPreModSwitch hN hr q Q B l_B B_KS l_KS vTest bkPos bkNeg ksk ct) := by rfl

/-! ### 2. Exact Algebraic Phase Propagation and Deterministic Correctness -/

private lemma stdBootRingMatrix_pow_val_mul (R : Type*) [CommRing R] {N r : ℕ} (hN : 0 < N)
    (u v : ZMod (2 * N * r)) :
    stdBootRingMatrix R N r ^ u.val * stdBootRingMatrix R N r ^ v.val =
      stdBootRingMatrix R N r ^ (u + v).val := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Matrix.ext fun i _ ↦ Fin.elim0 i
  · have : NeZero (2 * N * r) := ⟨(by positivity : 0 < 2 * N * r).ne'⟩
    rw [← pow_add, ZMod.val_add]
    conv_lhs => rw [← Nat.div_add_mod (u.val + v.val) (2 * N * r)]
    rw [pow_add, pow_mul, stdBootRingMatrix_pow_two_mul_dim, one_pow, one_mul]

/-- When `0 < N`, `0 < t'`, `t' ∣ Q`, and `IsNegacyclic f'`, scaling `stdTestRingVec` by
`Q / t'` yields `stdTestRingVec (ZMod Q) N r g` for a nega-cyclic table `g` modulo `Q`. -/
theorem scaleRLWEPlaintext_stdTestRingVec_eq {N r t' Q : ℕ} (hN : 0 < N) (ht' : 0 < t')
    (hdvd : t' ∣ Q) {f' : ZMod (2 * N * r) → ZMod t'} (hf' : IsNegacyclic f') :
    let g : ZMod (2 * N * r) → ZMod Q := fun u ↦ (((f' u).val * (Q / t') : ℕ) : ZMod Q)
    (fun i ↦ scaleRLWEPlaintext hN Q (stdTestRingVec (ZMod t') N r f' i)) =
      stdTestRingVec (ZMod Q) N r g ∧
      ∀ l : Fin (N * r), g ((N * r : ℕ) + (l : ℕ)) = -g (l : ℕ) := by
  have : NeZero t' := ⟨ht'.ne'⟩
  refine ⟨?_, ?_⟩
  · funext b; rw [scaleRLWEPlaintext_def, stdTestRingVec_apply (ZMod Q)]
    refine Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ ?_
    have hcoeff : negacyclicCoeff hN (stdTestRingVec (ZMod t') N r f' b) j =
        f' (-(((j : ℕ) * r + (b : ℕ) : ℕ) : ZMod (2 * N * r))) := by
      rw [stdTestRingVec_apply, negacyclicCoeff_sum, Finset.sum_eq_single j]
      · rw [negacyclicCoeff_smul, negacyclicCoeff_gen_pow hN]; simp
      · intro a _ haj; rw [negacyclicCoeff_smul, negacyclicCoeff_gen_pow hN]; simp [haj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hcoeff]
  · intro l
    have hdiv : 2 * N * r / 2 = N * r := by
      rw [mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
    let l' : Fin (2 * N * r / 2) := ⟨(l : ℕ), by rw [hdiv]; exact l.isLt⟩
    have hneg : f' ((N * r : ℕ) + (l : ℕ)) = -f' (l : ℕ) := by
      have h := isNegacyclic_iff.mp hf' l'; dsimp [l'] at h; rwa [hdiv, add_comm] at h
    dsimp only; rw [hneg]
    set x : ZMod t' := f' (l : ℕ)
    by_cases hx : x = 0
    · simp [hx]
    · set vx : ℕ := x.val
      have hx_pos : 0 < vx := Nat.pos_of_ne_zero fun h0 ↦ hx <| by
        rw [← ZMod.natCast_zmod_val x]; change ((vx : ℕ) : ZMod t') = 0; simp [h0]
      have hx_lt : vx < t' := ZMod.val_lt x
      have hneg_cast : -x = ((t' - vx : ℕ) : ZMod t') := by
        symm; apply eq_neg_of_add_eq_zero_right
        have hadd : (vx : ZMod t') + ((t' - vx : ℕ) : ZMod t') = 0 := by
          rw [← Nat.cast_add, show vx + (t' - vx) = t' by omega, ZMod.natCast_self]
        rwa [ZMod.natCast_zmod_val x] at hadd
      have hneg_val : (-x).val = t' - vx := by
        rw [hneg_cast, ZMod.val_natCast_of_lt (by omega)]
      apply eq_neg_of_add_eq_zero_left
      rw [hneg_val, ← Nat.cast_add,
        show (t' - vx) * (Q / t') + vx * (Q / t') = t' * (Q / t') by
          rw [← Nat.add_mul, show t' - vx + vx = t' by omega],
        Nat.mul_div_cancel' hdvd, ZMod.natCast_self]

/-- Exact `RLWE` phase identity after `k` rounds (`0 ≤ k ≤ n`) of `BootMMPM` accumulation. -/
theorem rlweVecPhase_bootMMPMAccumulatePrefix {n N r B l_B Q t' : ℕ} (hN : 0 < N) (hB : 0 < B)
    (hQ : 0 < Q) (hlen : Q ≤ B ^ l_B) (z : NegacyclicModRing N Q) (s : Fin n → ℤ)
    (hs : ∀ idx : Fin n, s idx = 1 ∨ s idx = 0 ∨ s idx = -1)
    (vTest : Fin r → NegacyclicModRing N t') (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N)
    (hbkPos : ∀ idx : Fin n, IsRGSWEncryption B l_B z (bkPos idx)
      (posPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (ePos idx row)))
    (hbkNeg : ∀ idx : Fin n, IsRGSWEncryption B l_B z (bkNeg idx)
      (negPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (eNeg idx row)))
    (a : Fin n → ZMod (2 * N * r)) (b : ZMod (2 * N * r)) (k : ℕ) (hk : k ≤ n) (i : Fin r) :
    let acc₀ := bootMMPMInitAcc hN Q vTest b
    let phasePrefix : ZMod (2 * N * r) := b - ∑ j : Fin k,
      a ⟨j, lt_of_lt_of_le j.isLt hk⟩ * (s ⟨j, lt_of_lt_of_le j.isLt hk⟩ : ZMod (2 * N * r))
    rlweVecPhase z (bootMMPMAccumulatePrefix hN B l_B bkPos bkNeg a acc₀ k hk) i =
      ((stdBootRingMatrix (ZMod Q) N r ^ phasePrefix.val).mulVec
        (fun u ↦ scaleRLWEPlaintext hN Q (vTest u))) i +
      negacyclicModHom N Q
        (bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg a acc₀ k hk i) := by
  dsimp only
  induction k generalizing i with
  | zero =>
    rw [bootMMPMAccumulatePrefix_zero, bootMMPMAccumulateErrorPrefix_zero, Pi.zero_apply,
      map_zero, add_zero, bootMMPMInitAcc_def, rlweVecPhase_rlweVecMulPlainMatrix]
    simp [rlweVecPhase_def]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let idx : Fin n := ⟨k, hk⟩
    rw [bootMMPMAccumulatePrefix_succ, bootMMPMAccumulateErrorPrefix_succ]
    dsimp only
    rw [rlweVecPhase_rlweVecCMux_stdBootRingMatrix hN hB hQ hlen z (a idx) (hs idx)
      (bkPos idx) (bkNeg idx) _ _ _ (fun j ↦ ih hk' j) (ePos idx) (eNeg idx) (hbkPos idx)
      (hbkNeg idx) i]
    congr 1; rw [Matrix.mulVec_mulVec, stdBootRingMatrix_pow_val_mul (ZMod Q) hN]
    have hsum : (-(a idx * (s idx : ZMod (2 * N * r)))) +
        (b - ∑ j : Fin k, a ⟨j, lt_of_lt_of_le j.isLt hk'⟩ *
          (s ⟨j, lt_of_lt_of_le j.isLt hk'⟩ : ZMod (2 * N * r))) =
        b - ∑ j : Fin (k + 1), a ⟨j, lt_of_lt_of_le j.isLt hk⟩ *
          (s ⟨j, lt_of_lt_of_le j.isLt hk⟩ : ZMod (2 * N * r)) := by
      rw [Fin.sum_univ_castSucc]; dsimp [idx]; ring
    rw [hsum]

/-- Exact `RLWE` phase identity after all `n` rounds of `BootMMPM` phase accumulation. -/
theorem rlweVecPhase_bootMMPMAccumulate {n N r q B l_B Q t' : ℕ} (hN : 0 < N) (hB : 0 < B)
    (hQ : 0 < Q) (hlen : Q ≤ B ^ l_B) (z : NegacyclicModRing N Q) (s : Fin n → ℤ)
    (hs : ∀ idx : Fin n, s idx = 1 ∨ s idx = 0 ∨ s idx = -1)
    (vTest : Fin r → NegacyclicModRing N t') (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N)
    (hbkPos : ∀ idx : Fin n, IsRGSWEncryption B l_B z (bkPos idx)
      (posPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (ePos idx row)))
    (hbkNeg : ∀ idx : Fin n, IsRGSWEncryption B l_B z (bkNeg idx)
      (negPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (eNeg idx row)))
    (ct : LWECiphertext n q) (i : Fin r) :
    let ctMS := bootMMPMModSwitchIn q N r ct
    let acc₀ := bootMMPMInitAcc hN Q vTest ctMS.2
    rlweVecPhase z (bootMMPMAccumulate hN B l_B bkPos bkNeg ctMS.1 acc₀) i =
      ((stdBootRingMatrix (ZMod Q) N r ^
          (lwePhase (fun j ↦ (s j : ZMod (2 * N * r))) ctMS).val).mulVec
        (fun u ↦ scaleRLWEPlaintext hN Q (vTest u))) i +
      negacyclicModHom N Q
        (bootMMPMAccumulateError hN B l_B s bkPos bkNeg ePos eNeg ctMS.1 acc₀ i) := by
  dsimp only
  rw [bootMMPMAccumulate_def, bootMMPMAccumulateError_def,
    rlweVecPhase_bootMMPMAccumulatePrefix hN hB hQ hlen z s hs vTest bkPos bkNeg ePos eNeg
      hbkPos hbkNeg _ _ n le_rfl i, lwePhase_def, dotProduct]

/-- Exact pre-modulus-switch `LWE_{n, Q}` correctness of `BootMMPM`: whenever `t' ∣ Q`, `f'` is a
nega-cyclic extension of `f`, and `bootMMPMModSwitchIn q N r ct` is decryptable to `m`,
`bootMMPMPreModSwitch` encrypts `f m` with lifted integer error `bootMMPMPreModSwitchError`. -/
theorem isLWEEncryption_bootMMPMPreModSwitch {n N r q Q B l_B B_KS l_KS t t' : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hB : 0 < B) (hB_KS : 0 < B_KS) (hQ : 0 < Q)
    (hlen_B : Q ≤ B ^ l_B) (hlen_KS : Q ≤ B_KS ^ l_KS) (ht' : 0 < t') (hdvd_Q : t' ∣ Q)
    {f : ZMod t → ZMod t'} {f' : ZMod (2 * N * r) → ZMod t'} (hf_ext : IsNegacyclicExtension f f')
    (z : NegacyclicModRing N Q) (s : Fin n → ℤ)
    (hs : ∀ idx : Fin n, s idx = 1 ∨ s idx = 0 ∨ s idx = -1)
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N)
    (hbkPos : ∀ idx : Fin n, IsRGSWEncryption B l_B z (bkPos idx)
      (posPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (ePos idx row)))
    (hbkNeg : ∀ idx : Fin n, IsRGSWEncryption B l_B z (bkNeg idx)
      (negPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (eNeg idx row)))
    (ksk : Fin N → Fin l_KS → Fin B_KS → LWECiphertext n Q)
    (eKS : Fin N → Fin l_KS → Fin B_KS → ℤ)
    (hksk : ∀ i j v, lwePhase (fun u ↦ (s u : ZMod Q)) (ksk i j v) =
      (v.val : ZMod Q) * (B_KS : ZMod Q) ^ (j : ℕ) * negacyclicCoeff hN z i +
        (eKS i j v : ZMod Q))
    (ct : LWECiphertext n q) (m : ZMod t)
    (hdec : IsDecryptableLWE t (fun u ↦ (s u : ZMod (2 * N * r)))
      (bootMMPMModSwitchIn q N r ct) m) :
    let vTest := stdTestRingVec (ZMod t') N r f'
    IsLWEEncryption t' (fun u ↦ (s u : ZMod Q))
      (bootMMPMPreModSwitch hN hr q Q B l_B B_KS l_KS vTest bkPos bkNeg ksk ct) (f m)
      (bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s vTest bkPos bkNeg ePos eNeg
        eKS ct) := by
  dsimp only
  rcases isNegacyclicExtension_iff.mp hf_ext with ⟨hf'_neg, hf'_rec⟩
  rcases isDecryptableLWE_iff.mp hdec with ⟨eIn, heIn_enc, heIn_lt⟩
  let vTest := stdTestRingVec (ZMod t') N r f'
  have hscaled := scaleRLWEPlaintext_stdTestRingVec_eq hN ht' hdvd_Q hf'_neg
  rw [isLWEEncryption_iff, bootMMPMPreModSwitch_def, bootMMPMPreModSwitchError_def]
  dsimp only
  rw [lwePhase_lweKeySwitch hB_KS hQ hlen_KS (negacyclicCoeff hN z) (fun u ↦ (s u : ZMod Q))
      ksk (fun i j v ↦ (eKS i j v : ZMod Q)) hksk,
    bootMMPMSampleExtract_def, lwePhase_sampleExtract hN, ← rlweVecPhase_apply,
    rlweVecPhase_bootMMPMAccumulate hN hB hQ hlen_B z s hs vTest bkPos bkNeg ePos eNeg
      hbkPos hbkNeg ct ⟨0, hr⟩,
    negacyclicCoeff_add, negacyclicCoeff_modHom, hscaled.1,
    negacyclicCoeff_stdBootRingMatrix_pow_mulVec_stdTestRingVec (ZMod Q) hN hr hscaled.2]
  have hfm : f' (lwePhase (fun u ↦ (s u : ZMod (2 * N * r))) (bootMMPMModSwitchIn q N r ct)) =
      f m := by
    rw [isLWEEncryption_iff.mp heIn_enc]; exact hf'_rec m eIn heIn_lt
  rw [hfm, Int.cast_sub, Int.cast_sum]; ring

/-- Deterministic modulus-switch phase transfer (`q₁ → q₂`): whenever `t ∣ q₁` and `t ∣ q₂`,
any `LWE_{n, q₁}` encryption of `m` with error `e₁` maps under `modulusSwitch q₁ q₂` to an
`LWE_{n, q₂}` encryption of `m` with an integer error `e₂` whose real value equals `(q₂ / q₁) e₁`
plus the nearest-integer rounding discrepancies (with no `< q₁ / 2` no-wrap restriction). -/
theorem exists_isLWEEncryption_modulusSwitch {n q₁ q₂ t : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (ht : 0 < t) (hdvd₁ : t ∣ q₁) (hdvd₂ : t ∣ q₂) (s : Fin n → ℤ) (ct : LWECiphertext n q₁)
    (m : ZMod t) (e₁ : ℤ) (hct : IsLWEEncryption t (fun i ↦ (s i : ZMod q₁)) ct m e₁) :
    let Ub : ℝ := (roundNearestRat ((ct.2.val * q₂ : ℕ) / (q₁ : ℚ)) : ℝ) -
      (((ct.2.val * q₂ : ℕ) / (q₁ : ℚ) : ℚ) : ℝ)
    let Ua : Fin n → ℝ := fun i ↦
      (roundNearestRat (((ct.1 i).val * q₂ : ℕ) / (q₁ : ℚ)) : ℝ) -
        ((((ct.1 i).val * q₂ : ℕ) / (q₁ : ℚ) : ℚ) : ℝ)
    ∃ e₂ : ℤ,
      IsLWEEncryption t (fun i ↦ (s i : ZMod q₂)) (modulusSwitch q₁ q₂ ct) m e₂ ∧
      (e₂ : ℝ) = ((q₂ : ℝ) / (q₁ : ℝ)) * (e₁ : ℝ) + (Ub - ∑ i : Fin n, (s i : ℝ) * Ua i) ∧
      |(e₂ : ℝ)| ≤ ((q₂ : ℝ) / (q₁ : ℝ)) * |(e₁ : ℝ)| +
        (1 + ∑ i : Fin n, |(s i : ℝ)|) / 2 := by
  have : NeZero q₁ := ⟨hq₁.ne'⟩; have : NeZero q₂ := ⟨hq₂.ne'⟩
  dsimp only
  set Δ₁ : ℕ := q₁ / t; set Δ₂ : ℕ := q₂ / t
  set b' : ℤ := roundNearestRat ((ct.2.val * q₂ : ℕ) / (q₁ : ℚ))
  set a' : Fin n → ℤ := fun i ↦ roundNearestRat (((ct.1 i).val * q₂ : ℕ) / (q₁ : ℚ))
  set Ub : ℝ := (b' : ℝ) - (((ct.2.val * q₂ : ℕ) / (q₁ : ℚ) : ℚ) : ℝ)
  set Ua : Fin n → ℝ := fun i ↦ (a' i : ℝ) - ((((ct.1 i).val * q₂ : ℕ) / (q₁ : ℚ) : ℚ) : ℝ)
  let D : ℤ := (ct.2.val : ℤ) - (∑ i : Fin n, ((ct.1 i).val : ℤ) * s i) -
    (m.val : ℤ) * (Δ₁ : ℤ) - e₁
  have hD_cast : (D : ZMod q₁) = 0 := by
    have hphase := isLWEEncryption_iff.mp hct
    rw [lwePhase_def, dotProduct, show q₁ / t = Δ₁ from rfl, Nat.cast_mul] at hphase
    dsimp [D]; push_cast; simp only [ZMod.natCast_zmod_val]; linear_combination hphase
  rcases ZMod.intCast_zmod_eq_zero_iff_dvd D q₁ |>.mp hD_cast with ⟨w, hw⟩
  let e₂ : ℤ := (b' - ∑ i : Fin n, a' i * s i) - w * (q₂ : ℤ) - (m.val : ℤ) * (Δ₂ : ℤ)
  have henc₂ : IsLWEEncryption t (fun i ↦ (s i : ZMod q₂)) (modulusSwitch q₁ q₂ ct) m e₂ := by
    rw [isLWEEncryption_iff, modulusSwitch_def, lwePhase_apply, dotProduct,
      show q₂ / t = Δ₂ from rfl, Nat.cast_mul (α := ZMod q₂)]
    have hrel : (b' - ∑ i : Fin n, a' i * s i : ℤ) =
        w * (q₂ : ℤ) + (m.val : ℤ) * (Δ₂ : ℤ) + e₂ := by dsimp [e₂]; ring
    have hmod := congrArg (Int.cast (R := ZMod q₂)) hrel
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
      ZMod.natCast_self, mul_zero, zero_add] at hmod
    exact hmod
  have heq₂ : (e₂ : ℝ) = ((q₂ : ℝ) / (q₁ : ℝ)) * (e₁ : ℝ) +
      (Ub - ∑ i : Fin n, (s i : ℝ) * Ua i) := by
    have hq₁_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne'
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have hdiv₁ : (Δ₁ : ℝ) = (q₁ : ℝ) / (t : ℝ) := by
      rw [eq_div_iff ht_ne]; exact_mod_cast Nat.div_mul_cancel hdvd₁
    have hdiv₂ : (Δ₂ : ℝ) = (q₂ : ℝ) / (t : ℝ) := by
      rw [eq_div_iff ht_ne]; exact_mod_cast Nat.div_mul_cancel hdvd₂
    have hw_int : (ct.2.val : ℤ) - ∑ i : Fin n, ((ct.1 i).val : ℤ) * s i =
        w * (q₁ : ℤ) + (m.val : ℤ) * (Δ₁ : ℤ) + e₁ := by dsimp [D] at hw; linarith
    have hw_real : (ct.2.val : ℝ) - ∑ i : Fin n, ((ct.1 i).val : ℝ) * (s i : ℝ) =
        (w : ℝ) * (q₁ : ℝ) + (m.val : ℝ) * (Δ₁ : ℝ) + (e₁ : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) hw_int; push_cast at h; exact h
    have hmul := congrArg (fun x : ℝ ↦ x * ((q₂ : ℝ) / (q₁ : ℝ))) hw_real
    have he₂_real : (e₂ : ℝ) = ((b' : ℝ) - ∑ i : Fin n, (a' i : ℝ) * (s i : ℝ)) -
        (w : ℝ) * (q₂ : ℝ) - (m.val : ℝ) * (Δ₂ : ℝ) := by dsimp [e₂]; push_cast; ring
    have hUb_eq : Ub = (b' : ℝ) - (ct.2.val : ℝ) * (q₂ : ℝ) / (q₁ : ℝ) := by
      dsimp [Ub]; push_cast; rfl
    have hUa_eq : ∀ i : Fin n,
        Ua i = (a' i : ℝ) - ((ct.1 i).val : ℝ) * (q₂ : ℝ) / (q₁ : ℝ) := fun i ↦ by
      dsimp [Ua]; push_cast; rfl
    have hsum_Ua : ∑ i : Fin n, (s i : ℝ) * Ua i = (∑ i : Fin n, (a' i : ℝ) * (s i : ℝ)) -
        ∑ i : Fin n, (s i : ℝ) * (((ct.1 i).val : ℝ) * (q₂ : ℝ) / (q₁ : ℝ)) := by
      simp_rw [hUa_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hscale_lhs : ((ct.2.val : ℝ) - ∑ i : Fin n, ((ct.1 i).val : ℝ) * (s i : ℝ)) *
        ((q₂ : ℝ) / (q₁ : ℝ)) = (ct.2.val : ℝ) * (q₂ : ℝ) / (q₁ : ℝ) -
        ∑ i : Fin n, (s i : ℝ) * (((ct.1 i).val : ℝ) * (q₂ : ℝ) / (q₁ : ℝ)) := by
      rw [sub_mul, Finset.sum_mul]; congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hscale_rhs : ((w : ℝ) * (q₁ : ℝ) + (m.val : ℝ) * (Δ₁ : ℝ) + (e₁ : ℝ)) *
        ((q₂ : ℝ) / (q₁ : ℝ)) =
        (w : ℝ) * (q₂ : ℝ) + (m.val : ℝ) * (Δ₂ : ℝ) + ((q₂ : ℝ) / (q₁ : ℝ)) * (e₁ : ℝ) := by
      rw [hdiv₁, hdiv₂]; field_simp [hq₁_ne, ht_ne]
    rw [hscale_lhs, hscale_rhs] at hmul; rw [he₂_real, hUb_eq, hsum_Ua]; linarith
  refine ⟨e₂, henc₂, heq₂, ?_⟩
  rw [heq₂]
  have hUb_le : |Ub| ≤ 1 / 2 := abs_roundNearestRat_sub_le _
  have hUa_sum_le : |∑ i : Fin n, (s i : ℝ) * Ua i| ≤ (∑ i : Fin n, |(s i : ℝ)|) / 2 := by
    calc |∑ i : Fin n, (s i : ℝ) * Ua i|
        ≤ ∑ i : Fin n, |(s i : ℝ) * Ua i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, |(s i : ℝ)| * (1 / 2) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_roundNearestRat_sub_le _) (abs_nonneg _)
      _ = (∑ i : Fin n, |(s i : ℝ)|) / 2 := by rw [← Finset.sum_mul]; ring
  have hq_nn : 0 ≤ (q₂ : ℝ) / (q₁ : ℝ) := by positivity
  calc |((q₂ : ℝ) / (q₁ : ℝ)) * (e₁ : ℝ) + (Ub - ∑ i : Fin n, (s i : ℝ) * Ua i)|
      ≤ |((q₂ : ℝ) / (q₁ : ℝ)) * (e₁ : ℝ)| + |Ub - ∑ i : Fin n, (s i : ℝ) * Ua i| :=
        abs_add_le _ _
    _ ≤ ((q₂ : ℝ) / (q₁ : ℝ)) * |(e₁ : ℝ)| +
          (|Ub| + |∑ i : Fin n, (s i : ℝ) * Ua i|) := by
        rw [abs_mul, abs_of_nonneg hq_nn]; exact add_le_add le_rfl (abs_sub _ _)
    _ ≤ ((q₂ : ℝ) / (q₁ : ℝ)) * |(e₁ : ℝ)| + (1 + ∑ i : Fin n, |(s i : ℝ)|) / 2 := by linarith

/-- Deterministic output decryptability of `bootMMPM`: whenever `t' ∣ q`, `t' ∣ Q`, the
modulus-switched input is decryptable to `m`, and the scaled pre-modulus-switch error plus
rounding slack is strictly below `(q / t') / 2`, `bootMMPM` is decryptable to `f m`. -/
theorem bootMMPM_decryptable_of_error_bound {n N r q Q B l_B B_KS l_KS t t' : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hq : 0 < q) (hQ : 0 < Q) (hB : 0 < B) (hB_KS : 0 < B_KS)
    (hlen_B : Q ≤ B ^ l_B) (hlen_KS : Q ≤ B_KS ^ l_KS) (ht' : 0 < t')
    (hdvd_q : t' ∣ q) (hdvd_Q : t' ∣ Q) {f : ZMod t → ZMod t'}
    {f' : ZMod (2 * N * r) → ZMod t'} (hf_ext : IsNegacyclicExtension f f')
    (z : NegacyclicModRing N Q) (s : Fin n → ℤ)
    (hs : ∀ idx : Fin n, s idx = 1 ∨ s idx = 0 ∨ s idx = -1)
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N)
    (hbkPos : ∀ idx : Fin n, IsRGSWEncryption B l_B z (bkPos idx)
      (posPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (ePos idx row)))
    (hbkNeg : ∀ idx : Fin n, IsRGSWEncryption B l_B z (bkNeg idx)
      (negPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (eNeg idx row)))
    (ksk : Fin N → Fin l_KS → Fin B_KS → LWECiphertext n Q)
    (eKS : Fin N → Fin l_KS → Fin B_KS → ℤ)
    (hksk : ∀ i j v, lwePhase (fun u ↦ (s u : ZMod Q)) (ksk i j v) =
      (v.val : ZMod Q) * (B_KS : ZMod Q) ^ (j : ℕ) * negacyclicCoeff hN z i +
        (eKS i j v : ZMod Q))
    (ct : LWECiphertext n q) (m : ZMod t)
    (hdec : IsDecryptableLWE t (fun u ↦ (s u : ZMod (2 * N * r)))
      (bootMMPMModSwitchIn q N r ct) m)
    (herr : 2 * (((q : ℝ) / (Q : ℝ)) *
        |(bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s
            (stdTestRingVec (ZMod t') N r f') bkPos bkNeg ePos eNeg eKS ct : ℝ)| +
        (1 + ∑ i : Fin n, |(s i : ℝ)|) / 2) < ((q / t' : ℕ) : ℝ)) :
    IsDecryptableLWE t' (fun u ↦ (s u : ZMod q))
      (bootMMPM hN hr q Q B l_B B_KS l_KS (stdTestRingVec (ZMod t') N r f') bkPos bkNeg ksk ct)
      (f m) := by
  have hpre := isLWEEncryption_bootMMPMPreModSwitch hN hr hB hB_KS hQ hlen_B hlen_KS ht' hdvd_Q
    hf_ext z s hs bkPos bkNeg ePos eNeg hbkPos hbkNeg ksk eKS hksk ct m hdec
  rcases exists_isLWEEncryption_modulusSwitch hQ hq ht' hdvd_Q hdvd_q s _ (f m) _ hpre with
    ⟨e₂, henc₂, _, hle₂⟩
  rw [isDecryptableLWE_iff, bootMMPM_def]; refine ⟨e₂, henc₂, ?_⟩
  have hlt_real : ((2 * |e₂| : ℤ) : ℝ) < (((q / t' : ℕ) : ℤ) : ℝ) := by
    have hcast : ((2 * |e₂| : ℤ) : ℝ) = 2 * |(e₂ : ℝ)| := by push_cast; rfl
    rw [Int.cast_natCast]; linarith
  have hlt_int : 2 * |e₂| < ((q / t' : ℕ) : ℤ) := Int.cast_lt (R := ℝ).mp hlt_real
  omega

/-- Canonical nearest-integer nega-cyclic extension from `ZMod t` to `ZMod M2`. -/
def canonicalNegacyclicExt (M2 : ℕ) {t t' : ℕ} (f : ZMod t → ZMod t') (x : ZMod M2) : ZMod t' :=
  f (roundNearestRat ((x.val : ℚ) / ((M2 / t : ℕ) : ℚ)) : ZMod t)

theorem canonicalNegacyclicExt_def (M2 : ℕ) {t t' : ℕ} (f : ZMod t → ZMod t') (x : ZMod M2) :
    canonicalNegacyclicExt M2 f x =
      f (roundNearestRat ((x.val : ℚ) / ((M2 / t : ℕ) : ℚ)) : ZMod t) := by rfl

/-- When `0 < t`, `2 ∣ t`, `0 < M2`, `t ∣ M2`, and `IsNegacyclic f`, `canonicalNegacyclicExt M2 f`
is a genuine `IsNegacyclicExtension` of `f`. -/
theorem isNegacyclicExtension_canonicalNegacyclicExt {M2 t t' : ℕ} (ht : 0 < t) (heven : 2 ∣ t)
    (hM2 : 0 < M2) (hdvd : t ∣ M2) {f : ZMod t → ZMod t'} (hf : IsNegacyclic f) :
    IsNegacyclicExtension f (canonicalNegacyclicExt M2 f) := by
  have : NeZero t := ⟨ht.ne'⟩; have : NeZero M2 := ⟨hM2.ne'⟩
  set Δ : ℕ := M2 / t; set th : ℕ := t / 2
  have hM2_eq : t * Δ = M2 := Nat.mul_div_cancel' hdvd
  have ht2 : 2 * th = t := Nat.mul_div_cancel' heven
  have hΔ_pos : 0 < Δ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM2_eq; omega
  have hΔ_ne : (Δ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hΔ_pos.ne'
  have hf_shift : ∀ z : ZMod t, f (z + (th : ZMod t)) = -f z := fun z ↦ by
    have hlt := z.val_lt
    by_cases hz : z.val < th
    · conv_lhs => rw [← ZMod.natCast_zmod_val z]
      conv_rhs => rw [← ZMod.natCast_zmod_val z]
      exact isNegacyclic_iff.mp hf ⟨z.val, hz⟩
    · let k : Fin (t / 2) := ⟨z.val - th, by omega⟩
      have hzeq : z = ((k : ℕ) : ZMod t) + (th : ZMod t) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        dsimp [k]; rw [← Nat.cast_add, show z.val - th + th = z.val by omega]
      have hz2 : (th : ZMod t) + (th : ZMod t) = 0 := by
        rw [← Nat.cast_add, show th + th = t by omega, ZMod.natCast_self]
      rw [show z + (th : ZMod t) = ((k : ℕ) : ZMod t) by rw [hzeq]; linear_combination hz2,
        hzeq, isNegacyclic_iff.mp hf k, neg_neg]
  rw [isNegacyclicExtension_iff]; refine ⟨isNegacyclic_iff.mpr fun k ↦ ?_, fun m e he ↦ ?_⟩
  · have hhalf : M2 / 2 = th * Δ := by
      have hmul2 : M2 = 2 * (th * Δ) := by rw [← hM2_eq, ← ht2]; ring
      rw [hmul2, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hk_lt := k.isLt
    have hadd_lt : (k : ℕ) + M2 / 2 < M2 := by have := Nat.mul_div_le M2 2; omega
    have hval1 : (((k : ℕ) : ZMod M2)).val = (k : ℕ) := ZMod.val_natCast_of_lt (by omega)
    have hval2 : ((((k : ℕ) : ZMod M2) + ((M2 / 2 : ℕ) : ZMod M2))).val = (k : ℕ) + th * Δ := by
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt hadd_lt]
      exact congrArg ((k : ℕ) + ·) hhalf
    rw [canonicalNegacyclicExt_def, canonicalNegacyclicExt_def, show M2 / t = Δ from rfl,
      hval1, hval2, roundNearestRat_def, roundNearestRat_def]
    have hrat : (((k : ℕ) + th * Δ : ℕ) : ℚ) / (Δ : ℚ) + 1 / 2 =
        (((k : ℕ) : ℚ) / (Δ : ℚ) + 1 / 2) + ((th : ℤ) : ℚ) := by
      push_cast; field_simp [hΔ_ne]; ring
    rw [hrat, Int.floor_add_intCast, Int.cast_add, Int.cast_natCast, hf_shift]
  · rw [canonicalNegacyclicExt_def, show M2 / t = Δ from rfl]
    set y : ZMod M2 := ((m.val * Δ : ℕ) : ZMod M2) + (e : ZMod M2)
    have hdiff : (((y.val : ℤ) - (m.val : ℤ) * (Δ : ℤ) - e : ℤ) : ZMod M2) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ← Nat.cast_mul]; dsimp [y]; ring
    rcases ZMod.intCast_zmod_eq_zero_iff_dvd _ M2 |>.mp hdiff with ⟨w, hw⟩
    let z : ℤ := w * (t : ℤ) + (m.val : ℤ)
    have hy_eq : (y.val : ℤ) = z * (Δ : ℤ) + e := by
      have hM2_int : (M2 : ℤ) = (t : ℤ) * (Δ : ℤ) := by exact_mod_cast hM2_eq.symm
      rw [hM2_int] at hw; dsimp [z]; linear_combination hw
    have hrat : (y.val : ℚ) / (Δ : ℚ) + 1 / 2 = ((e : ℚ) / (Δ : ℚ) + 1 / 2) + (z : ℚ) := by
      have hy_rat : (y.val : ℚ) = (z : ℚ) * (Δ : ℚ) + (e : ℚ) := by exact_mod_cast hy_eq
      rw [hy_rat]; field_simp [hΔ_ne]; ring
    have hfloor_e : ⌊(e : ℚ) / (Δ : ℚ) + 1 / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]
      have he_bd : 2 * |e| < (Δ : ℤ) := he
      have hlo_q : -(Δ : ℚ) < 2 * (e : ℚ) := by
        exact_mod_cast (show -(Δ : ℤ) < 2 * e by
          rcases abs_nonneg e with _
          exact neg_lt_of_neg_lt (by linarith [neg_abs_le e]))
      have hhi_q : 2 * (e : ℚ) < (Δ : ℚ) := by
        exact_mod_cast (show 2 * e < (Δ : ℤ) by linarith [le_abs_self e])
      constructor <;> (push_cast; rw [div_add_div _ _ hΔ_ne two_ne_zero])
      · rw [le_div_iff₀ (by positivity)]; linarith
      · rw [div_lt_iff₀ (by positivity)]; linarith
    rw [roundNearestRat_def, hrat, Int.floor_add_intCast, hfloor_e, zero_add]
    congr 1; dsimp [z]; push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]

private lemma abs_negacyclicCoeff_stdBootRingMatrix_pow_mulVec_le {N r : ℕ} (hN : 0 < N)
    (c : ℕ) {E : Fin r → NegacyclicIntRing N} {M : ℤ}
    (hE : ∀ (j : Fin r) (k : Fin N), |negacyclicCoeff hN (E j) k| ≤ M) :
    ∀ (i : Fin r) (m : Fin N),
      |negacyclicCoeff hN (((stdBootRingMatrix ℤ N r ^ c).mulVec E) i) m| ≤ M := by
  induction c with
  | zero => intro i m; simpa using hE i m
  | succ c ih =>
    intro i m; rw [pow_succ', ← Matrix.mulVec_mulVec, stdBootRingMatrix_mulVec_apply]
    by_cases hi0 : (i : ℕ) = 0
    · simp only [hi0, ↓reduceIte, negacyclicCoeff_gen_mul hN]
      split_ifs <;> [rw [abs_neg]; skip] <;> exact ih _ _
    · simp only [hi0, ↓reduceIte, one_mul]; exact ih _ _

private lemma abs_negacyclicCoeff_bootMMPMAccumulateErrorPrefix_le {n N r B l_B Q : ℕ}
    (hN : 0 < N) (hB : 0 < B) (s : Fin n → ℤ)
    (hs : ∀ idx : Fin n, s idx = 1 ∨ s idx = 0 ∨ s idx = -1)
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    {ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N} {E_B : ℕ}
    (hePos : ∀ idx row m, |negacyclicCoeff hN (ePos idx row) m| ≤ (E_B : ℤ))
    (heNeg : ∀ idx row m, |negacyclicCoeff hN (eNeg idx row) m| ≤ (E_B : ℤ))
    (a : Fin n → ZMod (2 * N * r)) (acc₀ : RLWEVec r N Q) (k : ℕ) (hk : k ≤ n)
    (i : Fin r) (m : Fin N) :
    |negacyclicCoeff hN
        (bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg a acc₀ k hk i) m| ≤
      (4 * k * N * l_B * B * E_B : ℤ) := by
  induction k generalizing i m with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let idx : Fin n := ⟨k, hk⟩
    let acc := bootMMPMAccumulatePrefix hN B l_B bkPos bkNeg a acc₀ k hk'
    let E := bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg a acc₀ k hk'
    let cPos := (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (-a idx).val) acc - acc) i
    let cNeg := (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (a idx).val) acc - acc) i
    change |negacyclicCoeff hN (rlweVecCMuxError hN B l_B (s idx)
      (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (-a idx).val) acc) acc
      (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (a idx).val) acc)
      ((stdBootRingMatrix ℤ N r ^ (-a idx).val).mulVec E) E
      ((stdBootRingMatrix ℤ N r ^ (a idx).val).mulVec E) (ePos idx) (eNeg idx) i) m| ≤ _
    rw [rlweVecCMuxError_apply, negacyclicCoeff_add, negacyclicCoeff_add]
    have hcmux : |negacyclicCoeff hN (cmux (posPartTernary (s idx)) (negPartTernary (s idx))
        (((stdBootRingMatrix ℤ N r ^ (-a idx).val).mulVec E) i) (E i)
        (((stdBootRingMatrix ℤ N r ^ (a idx).val).mulVec E) i)) m| ≤
        (4 * k * N * l_B * B * E_B : ℤ) := by
      rcases hs idx with h1 | h0 | hn1
      · rw [h1]; simpa [cmux_def] using
          abs_negacyclicCoeff_stdBootRingMatrix_pow_mulVec_le hN _ (ih hk') i m
      · rw [h0]; simpa [cmux_def] using ih hk' i m
      · rw [hn1]; simpa [cmux_def] using
          abs_negacyclicCoeff_stdBootRingMatrix_pow_mulVec_le hN _ (ih hk') i m
    have hprod : ∀ (ct : RLWECiphertext N Q) (eC : Fin (2 * l_B) → NegacyclicIntRing N),
        (∀ row u, |negacyclicCoeff hN (eC row) u| ≤ (E_B : ℤ)) →
        |negacyclicCoeff hN (∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B ct row * eC row) m| ≤
          (2 * N * l_B * B * E_B : ℤ) := fun ct eC heC ↦ by
      rw [negacyclicCoeff_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (N * B * E_B : ℤ)) fun row _ ↦ ?_).trans ?_)
      · rw [negacyclicCoeff_mul_eq_sum_weight hN]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ (B * E_B : ℤ)) fun u _ ↦ ?_).trans ?_)
        · rw [abs_mul]
          exact mul_le_mul (abs_negacyclicMulWeight_le hN
            (abs_negacyclicCoeff_rlweDigitDecomp_le hN hB _ _) m u)
            (heC row u) (abs_nonneg _) (by positivity)
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring_nf; rfl
    have hp1 := hprod cPos (ePos idx) (hePos idx); have hp2 := hprod cNeg (eNeg idx) (heNeg idx)
    have htri1 := abs_add_le
      (negacyclicCoeff hN (cmux (posPartTernary (s idx)) (negPartTernary (s idx))
        (((stdBootRingMatrix ℤ N r ^ (-a idx).val).mulVec E) i) (E i)
        (((stdBootRingMatrix ℤ N r ^ (a idx).val).mulVec E) i)) m)
      (negacyclicCoeff hN
          (∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B cPos row * ePos idx row) m +
        negacyclicCoeff hN
          (∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B cNeg row * eNeg idx row) m)
    have htri2 := abs_add_le
      (negacyclicCoeff hN
        (∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B cPos row * ePos idx row) m)
      (negacyclicCoeff hN
        (∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B cNeg row * eNeg idx row) m)
    push_cast at hcmux ⊢; linarith

/-- Concrete instantiation of `IsFunctionalBootstrapping`: under bounded key errors `E_B, E_KS`
and sufficient modulus ratios `q → 2Nr` and `Q → q`, `bootMMPM` using `canonicalNegacyclicExt`
satisfies `IsFunctionalBootstrapping` for every nega-cyclic `f : ZMod t → ZMod t'`. -/
theorem isFunctionalBootstrapping_bootMMPM {n N r q Q B l_B B_KS l_KS t t' E_B E_KS : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hq : 0 < q) (hQ : 0 < Q) (hB : 0 < B) (hB_KS : 0 < B_KS)
    (hlen_B : Q ≤ B ^ l_B) (hlen_KS : Q ≤ B_KS ^ l_KS)
    (ht : 0 < t) (heven_t : 2 ∣ t) (ht' : 0 < t')
    (hdvd_tq : t ∣ q) (hdvd_tM : t ∣ 2 * N * r) (hdvd_t'q : t' ∣ q) (hdvd_t'Q : t' ∣ Q)
    (z : NegacyclicModRing N Q) (s : Fin n → ℤ)
    (hs : ∀ idx : Fin n, s idx = 1 ∨ s idx = 0 ∨ s idx = -1)
    (bkPos bkNeg : Fin n → RGSWCiphertext N Q l_B)
    (ePos eNeg : Fin n → Fin (2 * l_B) → NegacyclicIntRing N)
    (hbkPos : ∀ idx : Fin n, IsRGSWEncryption B l_B z (bkPos idx)
      (posPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (ePos idx row)))
    (hbkNeg : ∀ idx : Fin n, IsRGSWEncryption B l_B z (bkNeg idx)
      (negPartTernary (s idx) : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (eNeg idx row)))
    (hePos : ∀ idx row m, |negacyclicCoeff hN (ePos idx row) m| ≤ (E_B : ℤ))
    (heNeg : ∀ idx row m, |negacyclicCoeff hN (eNeg idx row) m| ≤ (E_B : ℤ))
    (ksk : Fin N → Fin l_KS → Fin B_KS → LWECiphertext n Q)
    (eKS : Fin N → Fin l_KS → Fin B_KS → ℤ)
    (hksk : ∀ i j v, lwePhase (fun u ↦ (s u : ZMod Q)) (ksk i j v) =
      (v.val : ZMod Q) * (B_KS : ZMod Q) ^ (j : ℕ) * negacyclicCoeff hN z i +
        (eKS i j v : ZMod Q))
    (heKS : ∀ i j v, |eKS i j v| ≤ (E_KS : ℤ))
    (hms_in : q * (1 + ∑ i : Fin n, (s i).natAbs) < 2 * N * r)
    (hms_out : 2 * q * (4 * n * N * l_B * B * E_B + N * l_KS * E_KS) +
      Q * (1 + ∑ i : Fin n, (s i).natAbs) < Q * (q / t')) (f : ZMod t → ZMod t') :
    IsFunctionalBootstrapping (fun u ↦ (s u : ZMod q)) f
      (bootMMPM hN hr q Q B l_B B_KS l_KS
        (stdTestRingVec (ZMod t') N r (canonicalNegacyclicExt (2 * N * r) f))
        bkPos bkNeg ksk) := by
  rw [isFunctionalBootstrapping_def]; intro hf ct m hdec_in
  have h2Nr : 0 < 2 * N * r := by positivity
  have hf_ext := isNegacyclicExtension_canonicalNegacyclicExt ht heven_t h2Nr hdvd_tM hf
  have hsum_abs : (∑ i : Fin n, |(s i : ℝ)|) = ((∑ i : Fin n, (s i).natAbs : ℕ) : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hdec_ms : IsDecryptableLWE t (fun u ↦ (s u : ZMod (2 * N * r)))
      (bootMMPMModSwitchIn q N r ct) m := by
    rcases isDecryptableLWE_iff.mp hdec_in with ⟨e₁, henc₁, hlt₁⟩
    rcases exists_isLWEEncryption_modulusSwitch hq h2Nr ht hdvd_tq hdvd_tM s ct m e₁ henc₁ with
      ⟨e₂, henc₂, _, hle₂⟩
    rw [isDecryptableLWE_iff, bootMMPMModSwitchIn_def]; refine ⟨e₂, henc₂, ?_⟩
    have hle₁_real : 2 * |(e₁ : ℝ)| ≤ ((q / t : ℕ) : ℝ) - 1 := by
      exact_mod_cast (show 2 * |e₁| ≤ ((q / t : ℕ) : ℤ) - 1 by omega)
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hdiv_q : ((q / t : ℕ) : ℝ) = (q : ℝ) / (t : ℝ) := by
      rw [eq_div_iff ht_ne]; exact_mod_cast Nat.div_mul_cancel hdvd_tq
    have hdiv_M : ((2 * N * r / t : ℕ) : ℝ) = ((2 * N * r : ℕ) : ℝ) / (t : ℝ) := by
      rw [eq_div_iff ht_ne]; exact_mod_cast Nat.div_mul_cancel hdvd_tM
    have hms_in_real : (q : ℝ) * (1 + ∑ i : Fin n, |(s i : ℝ)|) < ((2 * N * r : ℕ) : ℝ) := by
      rw [hsum_abs]; exact_mod_cast hms_in
    have hslack : 1 + ∑ i : Fin n, |(s i : ℝ)| < ((2 * N * r : ℕ) : ℝ) / (q : ℝ) := by
      rwa [lt_div_iff₀ (by positivity), mul_comm]
    have hprod_eq : (((2 * N * r : ℕ) : ℝ) / (q : ℝ)) * ((q : ℝ) / (t : ℝ)) =
        ((2 * N * r : ℕ) : ℝ) / (t : ℝ) := by field_simp [hq_ne, ht_ne]
    have hlt_real : ((2 * |e₂| : ℤ) : ℝ) < (((2 * N * r / t : ℕ) : ℤ) : ℝ) := by
      have hcast : ((2 * |e₂| : ℤ) : ℝ) = 2 * |(e₂ : ℝ)| := by push_cast; rfl
      have hratio_pos : 0 < ((2 * N * r : ℕ) : ℝ) / (q : ℝ) := by positivity
      have hmul_le := mul_le_mul_of_nonneg_left hle₁_real hratio_pos.le
      rw [hdiv_q, mul_sub, mul_one, hprod_eq] at hmul_le
      rw [Int.cast_natCast, hcast, hdiv_M]
      have h2le := mul_le_mul_of_nonneg_left hle₂ (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hlt_int : 2 * |e₂| < ((2 * N * r / t : ℕ) : ℤ) := Int.cast_lt (R := ℝ).mp hlt_real
    omega
  refine bootMMPM_decryptable_of_error_bound hN hr hq hQ hB hB_KS hlen_B hlen_KS ht' hdvd_t'q
    hdvd_t'Q hf_ext z s hs bkPos bkNeg ePos eNeg hbkPos hbkNeg ksk eKS hksk ct m hdec_ms ?_
  let vT := stdTestRingVec (ZMod t') N r (canonicalNegacyclicExt (2 * N * r) f)
  let ctMS := bootMMPMModSwitchIn q N r ct
  let acc₀ := bootMMPMInitAcc hN Q vT ctMS.2
  let ctExt := bootMMPMSampleExtract hN hr (bootMMPMAccumulate hN B l_B bkPos bkNeg ctMS.1 acc₀)
  have herr_pre : |bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s vT bkPos bkNeg
      ePos eNeg eKS ct| ≤ (4 * n * N * l_B * B * E_B + N * l_KS * E_KS : ℤ) := by
    change |negacyclicCoeff hN (bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg
        ctMS.1 acc₀ n le_rfl ⟨0, hr⟩) ⟨0, hN⟩ -
      ∑ ij : Fin N × Fin l_KS, eKS ij.1 ij.2 ⟨digitDecomp B_KS l_KS (ctExt.1 ij.1) ij.2,
        digitDecomp_lt hB_KS (ctExt.1 ij.1) ij.2⟩| ≤ _
    have hacc := abs_negacyclicCoeff_bootMMPMAccumulateErrorPrefix_le hN hB s hs bkPos bkNeg
      hePos heNeg ctMS.1 acc₀ n le_rfl ⟨0, hr⟩ ⟨0, hN⟩
    have hks : |∑ ij : Fin N × Fin l_KS, eKS ij.1 ij.2 ⟨digitDecomp B_KS l_KS (ctExt.1 ij.1) ij.2,
        digitDecomp_lt hB_KS (ctExt.1 ij.1) ij.2⟩| ≤ (N * l_KS * E_KS : ℤ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ heKS _ _ _).trans (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl))
    have hsub := abs_sub
      (negacyclicCoeff hN (bootMMPMAccumulateErrorPrefix hN B l_B s bkPos bkNeg ePos eNeg
        ctMS.1 acc₀ n le_rfl ⟨0, hr⟩) ⟨0, hN⟩)
      (∑ ij : Fin N × Fin l_KS, eKS ij.1 ij.2 ⟨digitDecomp B_KS l_KS (ctExt.1 ij.1) ij.2,
        digitDecomp_lt hB_KS (ctExt.1 ij.1) ij.2⟩)
    linarith
  have herr_pre_real : |(bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s vT bkPos
      bkNeg ePos eNeg eKS ct : ℝ)| ≤
      ((4 * n * N * l_B * B * E_B + N * l_KS * E_KS : ℕ) : ℝ) := by exact_mod_cast herr_pre
  have hms_out_real : (2 : ℝ) * (q : ℝ) *
      ((4 * n * N * l_B * B * E_B + N * l_KS * E_KS : ℕ) : ℝ) +
      (Q : ℝ) * (1 + ∑ i : Fin n, |(s i : ℝ)|) < (Q : ℝ) * ((q / t' : ℕ) : ℝ) := by
    rw [hsum_abs]; exact_mod_cast hms_out
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQ_ne : (Q : ℝ) ≠ 0 := hQ_pos.ne'
  rw [show 2 * (((q : ℝ) / (Q : ℝ)) * |(bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s
      vT bkPos bkNeg ePos eNeg eKS ct : ℝ)| + (1 + ∑ i : Fin n, |(s i : ℝ)|) / 2) =
      (2 * (q : ℝ) * |(bootMMPMPreModSwitchError hN hr q Q B l_B B_KS l_KS hB_KS s
        vT bkPos bkNeg ePos eNeg eKS ct : ℝ)| +
        (Q : ℝ) * (1 + ∑ i : Fin n, |(s i : ℝ)|)) / (Q : ℝ) by field_simp [hQ_ne],
    div_lt_iff₀ hQ_pos, mul_comm ((q / t' : ℕ) : ℝ) (Q : ℝ)]
  linarith [mul_le_mul_of_nonneg_left herr_pre_real (show (0 : ℝ) ≤ 2 * (q : ℝ) by positivity)]

/-! ### 3. Counterexamples to Literal Theorem 2 Discrepancies -/

/-- No nonzero constant random variable on a probability space can satisfy `HasSubgaussianMGF`
for any variance proxy `c`. -/
theorem not_hasSubgaussianMGF_const_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ≠ 0) (c : ℝ≥0) :
    ¬ HasSubgaussianMGF (fun _ : Ω ↦ δ) c μ := by
  have hpos_case : ∀ {d : ℝ}, 0 < d → ¬ HasSubgaussianMGF (fun _ : Ω ↦ d) c μ := by
    intro d hd hsub
    let t : ℝ := d / ((c : ℝ) + 1)
    have hc1 : 0 < (c : ℝ) + 1 := by positivity
    have ht_pos : 0 < t := div_pos hd hc1
    have hmgf := hsub.mgf_le t
    have huni : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [mgf, integral_const, huni, one_smul] at hmgf
    have hexp := Real.exp_le_exp.mp hmgf
    have hd_eq : d = t * ((c : ℝ) + 1) := (div_mul_cancel₀ d hc1.ne').symm
    have hc_nn : (0 : ℝ) ≤ c := c.coe_nonneg
    rw [hd_eq] at hexp; nlinarith [sq_pos_of_pos ht_pos]
  rcases lt_trichotomy δ 0 with hlt | rfl | hgt
  · exact fun hsub ↦ hpos_case (neg_pos.mpr hlt) hsub.neg
  · exact absurd rfl hδ
  · exact hpos_case hgt

/-- Genuine-carrier counterexample when `t' ∤ Q` (`n = 1`, `N = 2`, `r = 2`, `q = 8`, `Q = 11`,
`t = 2`, `t' = 4`, zero key errors): scaling `v_test` by `⌊11 / 4⌋ = 2` breaks nega-cyclicity
mod `11`, leaving nonzero pre-modulus-switch error `3` mod `11` and an undecryptable output
`(0, 7) ∈ LWE_{1, 8}` for `f 1 = 3`. -/
theorem counterexample_bootMMPM_tPrime_not_dvd_Q :
    let hN : 0 < 2 := by decide
    let hr : 0 < 2 := by decide
    let f : ZMod 2 → ZMod 4 := fun m ↦ if m = 0 then 1 else 3
    let f' : ZMod 8 → ZMod 4 := fun x ↦
      if x = 7 ∨ x = 0 ∨ x = 1 then 1 else if x = 3 ∨ x = 4 ∨ x = 5 then 3 else 0
    let s : Fin 1 → ℤ := fun _ ↦ 0
    let z : NegacyclicModRing 2 11 := 0
    let bkPos : Fin 1 → RGSWCiphertext 2 11 2 := fun _ ↦ 0
    let bkNeg : Fin 1 → RGSWCiphertext 2 11 2 := fun _ ↦ 0
    let ePos : Fin 1 → Fin 4 → NegacyclicIntRing 2 := fun _ _ ↦ 0
    let eNeg : Fin 1 → Fin 4 → NegacyclicIntRing 2 := fun _ _ ↦ 0
    let ksk : Fin 2 → Fin 2 → Fin 4 → LWECiphertext 1 11 := fun _ _ _ ↦ (0, 0)
    let eKS : Fin 2 → Fin 2 → Fin 4 → ℤ := fun _ _ _ ↦ 0
    let ct : LWECiphertext 1 8 := (0, 4)
    let vTest := stdTestRingVec (ZMod 4) 2 2 f'
    IsPowerOfTwo 1 ∧ IsPowerOfTwo 2 ∧ 1 < 2 ∧ 8 ≤ 2 * 2 * 2 ∧ 2 * 2 * 2 < 11 ∧ Even 2 ∧
      ¬ (4 ∣ 11) ∧ IsNegacyclic f ∧ IsNegacyclicExtension f f' ∧
      (∀ idx, IsRGSWEncryption 4 2 z (bkPos idx) (posPartTernary (s idx) : NegacyclicModRing 2 11)
        (fun row ↦ negacyclicModHom 2 11 (ePos idx row))) ∧
      (∀ idx, IsRGSWEncryption 4 2 z (bkNeg idx) (negPartTernary (s idx) : NegacyclicModRing 2 11)
        (fun row ↦ negacyclicModHom 2 11 (eNeg idx row))) ∧
      (∀ i j v, lwePhase (fun u ↦ (s u : ZMod 11)) (ksk i j v) =
        (v.val : ZMod 11) * (4 : ZMod 11) ^ (j : ℕ) * negacyclicCoeff hN z i +
          (eKS i j v : ZMod 11)) ∧
      IsDecryptableLWE 2 (fun u ↦ (s u : ZMod 8)) ct 1 ∧
      IsDecryptableLWE 2 (fun u ↦ (s u : ZMod 8)) (bootMMPMModSwitchIn 8 2 2 ct) 1 ∧
      bootMMPMPreModSwitch hN hr 8 11 4 2 4 2 vTest bkPos bkNeg ksk ct = (0, 9) ∧
      ¬ IsLWEEncryption 4 (fun u ↦ (s u : ZMod 11))
        (bootMMPMPreModSwitch hN hr 8 11 4 2 4 2 vTest bkPos bkNeg ksk ct) (f 1) 0 ∧
      bootMMPM hN hr 8 11 4 2 4 2 vTest bkPos bkNeg ksk ct = (0, 7) ∧
      ¬ IsDecryptableLWE 4 (fun u ↦ (s u : ZMod 8))
        (bootMMPM hN hr 8 11 4 2 4 2 vTest bkPos bkNeg ksk ct) (f 1) := by
  dsimp only
  have hN : 0 < 2 := by decide
  have hr : 0 < 2 := by decide
  let f : ZMod 2 → ZMod 4 := fun m ↦ if m = 0 then 1 else 3
  let f' : ZMod 8 → ZMod 4 := fun x ↦
    if x = 7 ∨ x = 0 ∨ x = 1 then 1 else if x = 3 ∨ x = 4 ∨ x = 5 then 3 else 0
  let ct : LWECiphertext 1 8 := (0, 4)
  let vTest := stdTestRingVec (ZMod 4) 2 2 f'
  have hct_ms : bootMMPMModSwitchIn 8 2 2 ct = (0, 4) := by
    rw [bootMMPMModSwitchIn_def, modulusSwitch_def]
    ext i
    · change (roundNearestRat (((0 : ZMod 8).val * 8 : ℕ) / (8 : ℚ)) : ZMod 8) = 0
      norm_num [roundNearestRat_def]
    · simp only [ct, roundNearestRat_def]
      rw [show ((4 : ZMod 8)).val = 4 by decide]
      norm_num
  have hv0 : vTest 0 = 1 := by
    change stdTestRingVec (ZMod 4) 2 2 f' 0 = 1
    rw [stdTestRingVec_apply, Fin.sum_univ_two]
    have h0 : f' (-(((0 : ℕ) * 2 + 0 : ℕ) : ZMod 8)) = 1 := by decide
    have h1 : f' (-(((1 : ℕ) * 2 + 0 : ℕ) : ZMod 8)) = 0 := by decide
    simp only [Fin.val_zero, Fin.val_one]
    rw [h0, h1, one_smul, zero_smul, add_zero, pow_zero]
  have hscale0 : scaleRLWEPlaintext hN 11 (vTest 0) = (2 : NegacyclicModRing 2 11) := by
    rw [hv0, scaleRLWEPlaintext_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, negacyclicCoeff_one hN, ↓reduceIte, one_ne_zero,
      ZMod.val_zero, zero_mul, Nat.cast_zero, zero_smul, add_zero, pow_zero]
    rw [show ((1 : ZMod 4)).val = 1 by decide, show (11 / 4 : ℕ) = 2 by decide, one_mul,
      Algebra.smul_def, mul_one]; rfl
  have hmat4 : stdBootRingMatrix (ZMod 11) 2 2 ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, stdBootRingMatrix_pow_dim,
      show ((negacyclicGen (ZMod 11) 2 • (1 : Matrix (Fin 2) (Fin 2) (NegacyclicModRing 2 11))) ^ 2)
        = ((negacyclicGen (ZMod 11) 2) ^ 2) • 1 by
        rw [sq, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← sq],
      negacyclicGen_pow_eq_neg_one, neg_one_smul]
  have hpre_eq : bootMMPMPreModSwitch hN hr 8 11 4 2 4 2 vTest
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ (0, 0)) ct = (0, 9) := by
    rw [bootMMPMPreModSwitch_def, hct_ms]; dsimp only
    have hval4 : ((4 : ZMod 8)).val = 4 := by decide
    have hacc0_0 : bootMMPMInitAcc hN 11 vTest 4 ⟨0, hr⟩ = (0, 9) := by
      rw [bootMMPMInitAcc_apply, hval4, hmat4, rlweVecMulPlainMatrix_apply, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have hm0 : ((-1 : Matrix (Fin 2) (Fin 2) (NegacyclicModRing 2 11)) 0 0) = -1 := by simp
      have hm1 : ((-1 : Matrix (Fin 2) (Fin 2) (NegacyclicModRing 2 11)) 0 1) = 0 := by simp
      have htriv0_1 : (trivialRLWE hN 11 (vTest 0)).1 = 0 := by rw [trivialRLWE_def]
      have htriv0_2 : (trivialRLWE hN 11 (vTest 0)).2 = 2 := by
        rw [trivialRLWE_def, hscale0]
      change (((-1 : Matrix (Fin 2) (Fin 2) (NegacyclicModRing 2 11)) 0 0 *
          (trivialRLWE hN 11 (vTest 0)).1 +
          (-1 : Matrix (Fin 2) (Fin 2) (NegacyclicModRing 2 11)) 0 1 *
            (trivialRLWE hN 11 (vTest 1)).1),
        ((-1 : Matrix (Fin 2) (Fin 2) (NegacyclicModRing 2 11)) 0 0 *
          (trivialRLWE hN 11 (vTest 0)).2 +
          (-1 : Matrix (Fin 2) (Fin 2) (NegacyclicModRing 2 11)) 0 1 *
            (trivialRLWE hN 11 (vTest 1)).2)) = (0, 9)
      rw [hm0, hm1, htriv0_1, htriv0_2]
      ext1 <;> simp only [mul_zero, zero_mul, add_zero]
      have h29 : (-2 : ZMod 11) = 9 := by decide
      calc (-1 : NegacyclicModRing 2 11) * 2 = -(2 : NegacyclicModRing 2 11) := by ring
        _ = (algebraMap (ZMod 11) (NegacyclicModRing 2 11)) (-2) := by
          rw [map_neg, map_ofNat]
        _ = (algebraMap (ZMod 11) (NegacyclicModRing 2 11)) 9 := by rw [h29]
        _ = 9 := by rw [map_ofNat]
    have hacc_eq : bootMMPMAccumulate hN 4 2 (fun _ : Fin 1 ↦ (0 : RGSWCiphertext 2 11 2))
        (fun _ ↦ 0) (0 : Fin 1 → ZMod 8) (bootMMPMInitAcc hN 11 vTest 4) =
        bootMMPMInitAcc hN 11 vTest 4 := by
      rw [bootMMPMAccumulate_def, show (1 : ℕ) = 0 + 1 by rfl, bootMMPMAccumulatePrefix_succ,
        bootMMPMAccumulatePrefix_zero]
      funext j; simp [rlweVecCMux_apply, rlweMulRGSW_def]
    rw [hacc_eq, bootMMPMSampleExtract_def, hacc0_0]
    ext u
    · simp [lweKeySwitch_def]
    · simp only [lweKeySwitch_def, digitDecomp_lt (by decide : 0 < 4), ↓reduceDIte,
        Finset.sum_const_zero, sub_zero, sampleExtract_def]
      have h9 : (9 : NegacyclicModRing 2 11) = (9 : ZMod 11) • (1 : NegacyclicModRing 2 11) := by
        simp [Algebra.smul_def, map_ofNat]
      rw [h9, negacyclicCoeff_smul, negacyclicCoeff_one hN]; simp
  have hboot_eq : bootMMPM hN hr 8 11 4 2 4 2 vTest
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ (0, 0)) ct = (0, 7) := by
    rw [bootMMPM_def, hpre_eq, modulusSwitch_def]
    ext u
    · change (roundNearestRat (((0 : ZMod 11).val * 8 : ℕ) / (11 : ℚ)) : ZMod 8) = 0
      norm_num [roundNearestRat_def]
    · simp only [roundNearestRat_def]
      rw [show ((9 : ZMod 11)).val = 9 by decide]
      norm_num
  refine ⟨isPowerOfTwo_one, isPowerOfTwo_two, by decide, by decide, by decide, ⟨1, rfl⟩,
    by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre_eq, ?_, hboot_eq, ?_⟩
  · rw [isNegacyclic_iff]; intro k; fin_cases k; decide
  · rw [isNegacyclicExtension_iff]
    refine ⟨isNegacyclic_iff.mpr fun k ↦ by fin_cases k <;> decide, fun m e he ↦ ?_⟩
    have he_cases : e = -1 ∨ e = 0 ∨ e = 1 := by
      have : 2 * |e| < 4 := he
      have h1 : -1 ≤ e := by linarith [neg_abs_le e]
      have h2 : e ≤ 1 := by linarith [le_abs_self e]
      omega
    fin_cases m <;> rcases he_cases with rfl | rfl | rfl <;> decide
  · intro idx; rw [isRGSWEncryption_def]; intro row; simp [rgswPhase_def]
  · intro idx; rw [isRGSWEncryption_def]; intro row; simp [rgswPhase_def]
  · intro i j v; simp [lwePhase_def]
  · rw [isDecryptableLWE_iff]; refine ⟨0, ?_, by decide⟩
    rw [isLWEEncryption_iff, lwePhase_apply]; decide
  · rw [hct_ms, isDecryptableLWE_iff]; refine ⟨0, ?_, by decide⟩
    rw [isLWEEncryption_iff, lwePhase_apply]; decide
  · rw [hpre_eq, isLWEEncryption_iff, lwePhase_apply]; decide
  · rw [hboot_eq, isDecryptableLWE_iff]; rintro ⟨e, henc, hlt⟩
    have he0 : e = 0 := by
      have : 2 * |e| < 2 := hlt
      have h1 : 0 ≤ e := by linarith [neg_abs_le e]
      have h2 : e ≤ 0 := by linarith [le_abs_self e]
      omega
    subst he0; rw [isLWEEncryption_iff, lwePhase_apply] at henc; exact absurd henc (by decide)

/-- Genuine-carrier counterexample showing that even when `t' ∣ q` and `t' ∣ Q` (`n = 2`, `N = 4`,
`r = 1`, `q = 8`, `Q = 24`, `t = t' = 2`, `s = ![1, 1]`, zero key errors), deterministic
`ModulusSwitch_{24 → 8}` rounds `(![1, 1], 2)` to `(0, 1)` with deterministic nonzero error
`e_out ≡ 1 (mod 8)`, which cannot satisfy `HasSubgaussianMGF` for any variance proxy `c` on any
probability space. -/
theorem counterexample_bootMMPM_deterministic_rounding_not_subgaussian :
    let hN : 0 < 4 := by decide
    let hr : 0 < 1 := by decide
    let hB_KS : 0 < 2 := by decide
    let s : Fin 2 → ℤ := ![1, 1]
    let z : NegacyclicModRing 4 24 := 0
    let f : ZMod 2 → ZMod 2 := 0
    let f' : ZMod 8 → ZMod 2 := 0
    let vTest := stdTestRingVec (ZMod 2) 4 1 f'
    let bkPos : Fin 2 → RGSWCiphertext 4 24 5 :=
      fun idx ↦ (posPartTernary (s idx) : NegacyclicModRing 4 24) • gadgetMatrix 4 24 2 5
    let bkNeg : Fin 2 → RGSWCiphertext 4 24 5 := fun _ ↦ 0
    let ePos : Fin 2 → Fin 10 → NegacyclicIntRing 4 := fun _ _ ↦ 0
    let eNeg : Fin 2 → Fin 10 → NegacyclicIntRing 4 := fun _ _ ↦ 0
    let ksk : Fin 4 → Fin 5 → Fin 2 → LWECiphertext 2 24 :=
      fun i j v ↦ if i = 0 ∧ j = 0 ∧ v = 0 then (![-1, -1], -2) else (0, 0)
    let eKS : Fin 4 → Fin 5 → Fin 2 → ℤ := fun _ _ _ ↦ 0
    let ct : LWECiphertext 2 8 := (0, 0)
    IsPowerOfTwo 2 ∧ IsPowerOfTwo 4 ∧ 2 < 4 ∧ 2 ∣ 8 ∧ 2 ∣ 24 ∧
      IsNegacyclic f ∧ IsNegacyclicExtension f f' ∧
      (∀ idx, IsRGSWEncryption 2 5 z (bkPos idx) (posPartTernary (s idx) : NegacyclicModRing 4 24)
        (fun row ↦ negacyclicModHom 4 24 (ePos idx row))) ∧
      (∀ idx, IsRGSWEncryption 2 5 z (bkNeg idx) (negPartTernary (s idx) : NegacyclicModRing 4 24)
        (fun row ↦ negacyclicModHom 4 24 (eNeg idx row))) ∧
      (∀ i j v, lwePhase (fun u ↦ (s u : ZMod 24)) (ksk i j v) =
        (v.val : ZMod 24) * (2 : ZMod 24) ^ (j : ℕ) * negacyclicCoeff hN z i +
          (eKS i j v : ZMod 24)) ∧
      IsDecryptableLWE 2 (fun u ↦ (s u : ZMod 8)) (bootMMPMModSwitchIn 8 4 1 ct) 0 ∧
      bootMMPMPreModSwitchError hN hr 8 24 2 5 2 5 hB_KS s vTest bkPos bkNeg ePos eNeg eKS ct = 0 ∧
      bootMMPMPreModSwitch hN hr 8 24 2 5 2 5 vTest bkPos bkNeg ksk ct = (![1, 1], 2) ∧
      bootMMPM hN hr 8 24 2 5 2 5 vTest bkPos bkNeg ksk ct = (0, 1) ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (e_out : ℤ) (c : ℝ≥0),
        IsLWEEncryption 2 (fun u ↦ (s u : ZMod 8))
          (bootMMPM hN hr 8 24 2 5 2 5 vTest bkPos bkNeg ksk ct) (f 0) e_out →
        ¬ HasSubgaussianMGF (fun _ : Ω ↦ (e_out : ℝ)) c μ := by
  dsimp only
  have hN : 0 < 4 := by decide
  have hr : 0 < 1 := by decide
  have hB_KS : 0 < 2 := by decide
  let s : Fin 2 → ℤ := ![1, 1]; let f : ZMod 2 → ZMod 2 := 0; let f' : ZMod 8 → ZMod 2 := 0
  let vTest := stdTestRingVec (ZMod 2) 4 1 f'
  let bkPos : Fin 2 → RGSWCiphertext 4 24 5 :=
    fun idx ↦ (posPartTernary (s idx) : NegacyclicModRing 4 24) • gadgetMatrix 4 24 2 5
  let bkNeg : Fin 2 → RGSWCiphertext 4 24 5 := fun _ ↦ 0
  let ksk : Fin 4 → Fin 5 → Fin 2 → LWECiphertext 2 24 :=
    fun i j v ↦ if i = 0 ∧ j = 0 ∧ v = 0 then (![-1, -1], -2) else (0, 0)
  let ct : LWECiphertext 2 8 := (0, 0)
  have hv0 : vTest = 0 := by ext b; simp [vTest, f']
  have hscale_zero : ∀ u : Fin 1, scaleRLWEPlaintext hN 24 (vTest u) = 0 := fun u ↦ by
    rw [hv0]; simp [scaleRLWEPlaintext_def]
  have hacc0_zero : bootMMPMInitAcc hN 24 vTest 0 = 0 := by
    ext i : 1; rw [bootMMPMInitAcc_apply, rlweVecMulPlainMatrix_apply]
    have htriv : ∀ u : Fin 1, trivialRLWE hN 24 (vTest u) = (0, 0) := fun u ↦ by
      rw [trivialRLWE_def, hscale_zero u]
    simp [htriv]
  have hct_ms : bootMMPMModSwitchIn 8 4 1 ct = (0, 0) := by
    rw [bootMMPMModSwitchIn_def, modulusSwitch_def]
    ext u
    · change (roundNearestRat (((0 : ZMod 8).val * 8 : ℕ) / (8 : ℚ)) : ZMod 8) = 0
      norm_num [roundNearestRat_def]
    · change (roundNearestRat (((0 : ZMod 8).val * 8 : ℕ) / (8 : ℚ)) : ZMod 8) = 0
      norm_num [roundNearestRat_def]
  have hdigit0 : ∀ row : Fin 10, rlweDigitDecomp hN 2 5 (0 : RLWECiphertext 4 24) row = 0 := by
    intro row; rw [rlweDigitDecomp_def]; split_ifs <;> simp [polyDigitDecomp_def, digitDecomp_def]
  have hcmux0 : ∀ (idx : Fin 2) (a0 : ZMod 8),
      rlweVecCMux hN 2 5 (bkPos idx) (bkNeg idx)
        (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod 24) 4 1 ^ a0.val) 0) 0
        (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod 24) 4 1 ^ (-a0).val) 0) = 0 := by
    intro idx a0; funext i
    have hmul0 : ∀ c : ℕ, rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod 24) 4 1 ^ c)
        (0 : RLWEVec 1 4 24) = 0 := fun c ↦ by ext j <;> simp
    rw [hmul0, hmul0, rlweVecCMux_apply]; simp [rlweMulRGSW_def, hdigit0]
  have hacc_zero : bootMMPMAccumulate hN 2 5 bkPos bkNeg 0 (bootMMPMInitAcc hN 24 vTest 0) = 0 := by
    rw [hacc0_zero, bootMMPMAccumulate_def]
    change bootMMPMAccumulatePrefix hN 2 5 bkPos bkNeg 0 0 (1 + 1) _ = 0
    rw [bootMMPMAccumulatePrefix_succ, bootMMPMAccumulatePrefix_succ,
      bootMMPMAccumulatePrefix_zero]
    dsimp only
    have h0z : ∀ i : Fin 2, (-((0 : Fin 2 → ZMod 8) i)).val = 0 := fun _ ↦ by simp
    have h0p : ∀ i : Fin 2, ((0 : Fin 2 → ZMod 8) i).val = 0 := fun _ ↦ by simp
    have hcmux0' : ∀ (idx : Fin 2),
        rlweVecCMux hN 2 5 (bkPos idx) (bkNeg idx)
          (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod 24) 4 1 ^ (0 : ℕ)) 0) 0
          (rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod 24) 4 1 ^ (0 : ℕ)) 0) = 0 :=
      fun idx ↦ by simpa [ZMod.val_zero, show (-(0 : ZMod 8)).val = 0 by decide] using hcmux0 idx 0
    rw [h0z ⟨0, by decide⟩, h0p ⟨0, by decide⟩, hcmux0' ⟨0, by decide⟩,
      h0z ⟨1, by decide⟩, h0p ⟨1, by decide⟩, hcmux0' ⟨1, by decide⟩]
  have hext_zero : bootMMPMSampleExtract hN hr (0 : RLWEVec 1 4 24) = (0, 0) := by
    ext u <;> simp [bootMMPMSampleExtract_def, sampleExtract_def]
  have hpre_eq : bootMMPMPreModSwitch hN hr 8 24 2 5 2 5 vTest bkPos bkNeg ksk ct =
      (![1, 1], 2) := by
    rw [bootMMPMPreModSwitch_def, hct_ms]; dsimp only; rw [hacc_zero, hext_zero]
    have hd0 : ∀ j : Fin 5, digitDecomp 2 5 (0 : ZMod 24) j = 0 := fun j ↦ by
      simp [digitDecomp_def]
    ext u
    · simp only [lweKeySwitch_def]
      rw [Finset.sum_eq_single (⟨0, by decide⟩, ⟨0, by decide⟩)]
      · simp only [hd0, Pi.zero_apply, Fin.zero_eta, Fin.isValue, Order.lt_two_iff,
          Nat.succ_eq_add_one, Nat.reduceAdd, ksk, and_self, ↓reduceIte]
        fin_cases u <;> decide
      · intro ij _ hij
        have hne : ¬ (ij.1 = 0 ∧ ij.2 = 0) := fun ⟨h1, h2⟩ ↦ hij (Prod.ext h1 h2)
        have hlt := digitDecomp_lt hB_KS ((0 : Fin 4 → ZMod 24) ij.1) ij.2
        simp only [hlt, ↓reduceDIte, ksk]
        rw [ite_eq_right (fun h ↦ hne ⟨h.1, h.2.1⟩)]; rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [lweKeySwitch_def]
      rw [Finset.sum_eq_single (⟨0, by decide⟩, ⟨0, by decide⟩)]
      · simp [ksk, hd0]
      · intro ij _ hij
        have hne : ¬ (ij.1 = 0 ∧ ij.2 = 0) := fun ⟨h1, h2⟩ ↦ hij (Prod.ext h1 h2)
        have hlt := digitDecomp_lt hB_KS ((0 : Fin 4 → ZMod 24) ij.1) ij.2
        simp only [hlt, ↓reduceDIte, ksk]
        rw [ite_eq_right (fun h ↦ hne ⟨h.1, h.2.1⟩)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hboot_eq : bootMMPM hN hr 8 24 2 5 2 5 vTest bkPos bkNeg ksk ct = (0, 1) := by
    rw [bootMMPM_def, hpre_eq, modulusSwitch_def]
    ext u
    · fin_cases u
      · change (roundNearestRat (((1 : ZMod 24).val * 8 : ℕ) / (24 : ℚ)) : ZMod 8) = 0
        rw [show ((1 : ZMod 24)).val = 1 by decide]; norm_num [roundNearestRat_def]
      · change (roundNearestRat (((1 : ZMod 24).val * 8 : ℕ) / (24 : ℚ)) : ZMod 8) = 0
        rw [show ((1 : ZMod 24)).val = 1 by decide]; norm_num [roundNearestRat_def]
    · simp only [roundNearestRat_def]
      rw [show ((2 : ZMod 24)).val = 2 by decide]; norm_num
  refine ⟨isPowerOfTwo_two, isPowerOfTwo_pow_two 2, by decide, by decide, by decide, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hpre_eq, hboot_eq, ?_⟩
  · rw [isNegacyclic_iff]; intro k; simp
  · rw [isNegacyclicExtension_iff]
    exact ⟨isNegacyclic_iff.mpr fun k ↦ by simp, fun m e _ ↦ rfl⟩
  · intro idx; rw [isRGSWEncryption_def]; intro row
    simp [rgswPhase_def]
  · intro idx; rw [isRGSWEncryption_def]; intro row
    fin_cases idx <;> simp [rgswPhase_def]
  · intro i j v
    by_cases h0 : i = 0 ∧ j = 0 ∧ v = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      simp only [Fin.isValue, and_self, ↓reduceIte, lwePhase_apply, cons_dotProduct, neg_mul,
        one_mul, dotProduct_of_isEmpty, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        Nat.cast_zero, pow_zero, mul_one, negacyclicCoeff_zero, mul_zero, Int.cast_zero]
      decide
    · rw [ite_eq_right h0]; simp [lwePhase_apply, dotProduct]
  · rw [hct_ms, isDecryptableLWE_iff]; refine ⟨0, ?_, by decide⟩
    rw [isLWEEncryption_iff, lwePhase_apply]; decide
  · change negacyclicCoeff hN (bootMMPMAccumulateErrorPrefix hN 2 5 s bkPos bkNeg (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (bootMMPMModSwitchIn 8 4 1 ct).1 (bootMMPMInitAcc hN 24 vTest
          (bootMMPMModSwitchIn 8 4 1 ct).2) (1 + 1) le_rfl ⟨0, hr⟩) ⟨0, hN⟩ -
        ∑ ij : Fin 4 × Fin 5, 0 = 0
    rw [bootMMPMAccumulateErrorPrefix_succ, bootMMPMAccumulateErrorPrefix_succ,
      bootMMPMAccumulateErrorPrefix_zero]
    dsimp only
    rw [hct_ms, hacc0_zero]
    simp [rlweVecCMuxError_apply, cmux_def, rlweVecMulPlainMatrix_apply, hdigit0]
  · intro Ω _ μ _ e_out c henc
    rw [hboot_eq, isLWEEncryption_iff, lwePhase_apply] at henc
    have he_ne : (e_out : ℝ) ≠ 0 := by
      intro h0; have hz : e_out = 0 := Int.cast_eq_zero.mp h0; subst hz
      exact absurd henc (by decide)
    exact not_hasSubgaussianMGF_const_ne_zero he_ne c

end Papers.arxiv_2310_12441
