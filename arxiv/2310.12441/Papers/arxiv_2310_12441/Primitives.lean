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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2310_12441.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BFV-Style FHEW/TFHE Cryptographic Primitives and Functional Bootstrapping

Section 2 cryptographic primitives for `arXiv:2310.12441v1`: BFV-format LWE, RLWE, and RGSW
ciphertexts and phases, modulus switching, `B`-digit gadget decomposition, LWE key switching and
its phase identity, constant-term sample extraction and its phase identity, external product
(`RLWE × RGSW`) and RGSW multiplication, ternary `CMux`, and the functional bootstrapping
specification (Definition 1). Also records the column-order convention mismatch between
`\label{def:phase2}` (`b - a s`) and `\label{def:phase3}` (`C (1, -s)^T`) together with its
repaired `(-s, 1)^T` phase identity. All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12441.LWECiphertext`, `Papers.arxiv_2310_12441.lwePhase`,
  `Papers.arxiv_2310_12441.IsLWEEncryption`, `Papers.arxiv_2310_12441.IsDecryptableLWE`,
  `Papers.arxiv_2310_12441.trivialLWE`, `Papers.arxiv_2310_12441.modulusSwitch`:
  LWE ciphertexts, decryption condition, trivial encryption, and modulus switching.
- `Papers.arxiv_2310_12441.digitLength`, `Papers.arxiv_2310_12441.digitDecomp`,
  `Papers.arxiv_2310_12441.sum_digitDecomp_mul_pow`, `Papers.arxiv_2310_12441.lweKeySwitch`,
  `Papers.arxiv_2310_12441.lwePhase_lweKeySwitch`: base-`B` gadget decomposition and LWE key
  switching phase propagation.
- `Papers.arxiv_2310_12441.RLWECiphertext`, `Papers.arxiv_2310_12441.rlwePhase`,
  `Papers.arxiv_2310_12441.IsRLWEEncryption`, `Papers.arxiv_2310_12441.IsDecryptableRLWE`,
  `Papers.arxiv_2310_12441.sampleExtract`, `Papers.arxiv_2310_12441.lwePhase_sampleExtract`:
  RLWE ciphertexts and constant-term extraction.
- `Papers.arxiv_2310_12441.RGSWCiphertext`, `Papers.arxiv_2310_12441.gadgetMatrix`,
  `Papers.arxiv_2310_12441.rgswPhase`, `Papers.arxiv_2310_12441.rlweMulRGSW`,
  `Papers.arxiv_2310_12441.rlwePhase_rlweMulRGSW`,
  `Papers.arxiv_2310_12441.counterexample_rgswPhaseLiteral_external_product`: RGSW phase,
  external product phase propagation, and compiled `(1, -s)^T` vs `(-s, 1)^T` witness.
- `Papers.arxiv_2310_12441.cmux`, `Papers.arxiv_2310_12441.zpow_neg_mul_eq_cmux`,
  `Papers.arxiv_2310_12441.IsFunctionalBootstrapping`: ternary `CMux` and Definition 1.

## Source correspondence

- `Large-Plaintext.tex:467-638, 755-764` (Section 2 items (8)-(15), and functional
  bootstrapping Definition 1 at `Large-Plaintext.tex:632-638`).

## Formalization Notes

- `Large-Plaintext.tex:568-579`: writes `C (1, -s)^T = m (g_B, -s g_B)^T + e`
  while `\label{def:phase2}` sets `phase(a, b) = b - a s` (`(a, b) (-s, 1)^T`); at `s = 0` this
  leaves column `1` of `C` unconstrained so `g_B⁻¹(a, b) C` fails to encrypt `m` times the RLWE
  plaintext (`counterexample_rgswPhaseLiteral_external_product`). Defining `rgswPhase` via
  `C (-s, 1)^T = m (-s g_B, g_B)^T + e` restores exact external-product phase propagation
  (`rlwePhase_rlweMulRGSW`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12441

open Matrix

/-! ### 1. LWE Ciphertexts, Modulus Switch, Gadget Decomposition, and Key Switch -/

/-- An `LWE_{n, q}` ciphertext `(a, b) ∈ (ZMod q)^n × ZMod q` (`Large-Plaintext.tex:467-470`). -/
abbrev LWECiphertext (n q : ℕ) : Type :=
  (Fin n → ZMod q) × ZMod q

/-- Phase `b - a · s ∈ ZMod q` of an `LWE_{n, q}` ciphertext. -/
def lwePhase {n q : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext n q) : ZMod q :=
  ct.2 - dotProduct ct.1 s

theorem lwePhase_def {n q : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext n q) :
    lwePhase s ct = ct.2 - dotProduct ct.1 s := by rfl

@[simp]
theorem lwePhase_apply {n q : ℕ} (s : Fin n → ZMod q) (a : Fin n → ZMod q) (b : ZMod q) :
    lwePhase s (a, b) = b - dotProduct a s := by rfl

/-- Predicate stating that `ct` is an `LWE_{n, q}` encryption of `m ∈ ZMod t` under secret `s`
with lifted integer error `e : ℤ`. -/
def IsLWEEncryption {n q : ℕ} (t : ℕ) (s : Fin n → ZMod q) (ct : LWECiphertext n q)
    (m : ZMod t) (e : ℤ) : Prop :=
  lwePhase s ct = ((m.val * (q / t) : ℕ) : ZMod q) + (e : ZMod q)

theorem isLWEEncryption_def {n q t : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext n q)
    (m : ZMod t) (e : ℤ) :
    IsLWEEncryption t s ct m e =
      (lwePhase s ct = ((m.val * (q / t) : ℕ) : ZMod q) + (e : ZMod q)) := by rfl

@[simp]
theorem isLWEEncryption_iff {n q t : ℕ} {s : Fin n → ZMod q} {ct : LWECiphertext n q}
    {m : ZMod t} {e : ℤ} :
    IsLWEEncryption t s ct m e ↔
      lwePhase s ct = ((m.val * (q / t) : ℕ) : ZMod q) + (e : ZMod q) := by rfl

/-- An `LWE_{n, q}` ciphertext is decryptable to `m ∈ ZMod t` if its error `e` satisfies
`2 * |e| < ⌊q / t⌋` (`Large-Plaintext.tex:477-478`). -/
def IsDecryptableLWE {n q : ℕ} (t : ℕ) (s : Fin n → ZMod q) (ct : LWECiphertext n q)
    (m : ZMod t) : Prop :=
  ∃ e : ℤ, IsLWEEncryption t s ct m e ∧ 2 * |e| < (q / t : ℤ)

theorem isDecryptableLWE_def {n q t : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext n q)
    (m : ZMod t) :
    IsDecryptableLWE t s ct m =
      ∃ e : ℤ, IsLWEEncryption t s ct m e ∧ 2 * |e| < (q / t : ℤ) := by rfl

@[simp]
theorem isDecryptableLWE_iff {n q t : ℕ} {s : Fin n → ZMod q} {ct : LWECiphertext n q}
    {m : ZMod t} :
    IsDecryptableLWE t s ct m ↔
      ∃ e : ℤ, IsLWEEncryption t s ct m e ∧ 2 * |e| < (q / t : ℤ) := by rfl

/-- Trivial `LWE_{n, q}` encryption `(0^n, m ⌊q / t⌋)` (`Large-Plaintext.tex:480-482`). -/
def trivialLWE (n q : ℕ) {t : ℕ} (m : ZMod t) : LWECiphertext n q :=
  (0, ((m.val * (q / t) : ℕ) : ZMod q))

@[simp]
theorem lwePhase_trivialLWE {n q t : ℕ} (s : Fin n → ZMod q) (m : ZMod t) :
    lwePhase s (trivialLWE n q m) = ((m.val * (q / t) : ℕ) : ZMod q) := by
  simp [trivialLWE, lwePhase_def]

/-- Nearest-integer rounding `⌊x⌉ := ⌊x + 1 / 2⌋` on `ℚ`. -/
def roundNearestRat (x : ℚ) : ℤ :=
  ⌊x + 1 / 2⌋

theorem roundNearestRat_def (x : ℚ) : roundNearestRat x = ⌊x + 1 / 2⌋ := by rfl

/-- Deterministic `ModulusSwitch_{q → q'}` (`Large-Plaintext.tex:484-489`). -/
def modulusSwitch {n : ℕ} (q q' : ℕ) (ct : LWECiphertext n q) : LWECiphertext n q' :=
  (fun i ↦ (roundNearestRat (((ct.1 i).val * q' : ℕ) / (q : ℚ)) : ZMod q'),
    (roundNearestRat ((ct.2.val * q' : ℕ) / (q : ℚ)) : ZMod q'))

theorem modulusSwitch_def {n : ℕ} (q q' : ℕ) (ct : LWECiphertext n q) :
    modulusSwitch q q' ct =
      (fun i ↦ (roundNearestRat (((ct.1 i).val * q' : ℕ) / (q : ℚ)) : ZMod q'),
        (roundNearestRat ((ct.2.val * q' : ℕ) / (q : ℚ)) : ZMod q')) := by rfl

/-- Gadget digit length `l_B := ⌈log_B q⌉` (`Nat.clog B q`, `Large-Plaintext.tex:494`). -/
def digitLength (B q : ℕ) : ℕ :=
  Nat.clog B q

theorem digitLength_def (B q : ℕ) : digitLength B q = Nat.clog B q := by rfl

/-- `B`-digit gadget decomposition `g_B⁻¹(x)_j ∈ [0, B)` (`Large-Plaintext.tex:491-498`). -/
def digitDecomp (B l_B : ℕ) {q : ℕ} (x : ZMod q) (j : Fin l_B) : ℕ :=
  (x.val / B ^ (j : ℕ)) % B

theorem digitDecomp_def (B l_B : ℕ) {q : ℕ} (x : ZMod q) (j : Fin l_B) :
    digitDecomp B l_B x j = (x.val / B ^ (j : ℕ)) % B := by rfl

/-- Each digit of `digitDecomp B l_B x` is strictly less than `B` when `B > 0`. -/
theorem digitDecomp_lt {B l_B q : ℕ} (hB : 0 < B) (x : ZMod q) (j : Fin l_B) :
    digitDecomp B l_B x j < B := by
  rw [digitDecomp_def]
  exact Nat.mod_lt _ hB

private lemma sum_digits_range (B : ℕ) (hB : 0 < B) (v : ℕ) :
    ∀ l : ℕ, ∑ j ∈ Finset.range l, ((v / B ^ j) % B) * B ^ j = v % B ^ l
  | 0 => by simp [Nat.mod_one]
  | l + 1 => by
    rw [Finset.sum_range_succ, sum_digits_range B hB v l]
    have hpow : 0 < B ^ l := pow_pos hB l
    have hdiv_mod : v = (B ^ l * B) * (v / (B ^ l * B)) + v % (B ^ l * B) :=
      (Nat.div_add_mod v (B ^ l * B)).symm
    have h1 : (v / B ^ l) % B = (v % (B ^ l * B)) / B ^ l := by
      conv_lhs => rw [hdiv_mod]
      have hmul : B ^ l * B * (v / (B ^ l * B)) = B ^ l * (B * (v / (B ^ l * B))) := by ring
      rw [hmul, Nat.mul_add_div hpow, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mod_lt v (mul_pos hpow hB)))]
    have h2 : v % B ^ l = (v % (B ^ l * B)) % B ^ l := by
      conv_lhs => rw [hdiv_mod]
      have hmul : B ^ l * B * (v / (B ^ l * B)) = B ^ l * (B * (v / (B ^ l * B))) := by ring
      rw [hmul, Nat.mul_add_mod]
    have h3 := Nat.div_add_mod (v % (B ^ l * B)) (B ^ l)
    rw [pow_succ, h1, h2]
    linarith [mul_comm ((v % (B ^ l * B)) / B ^ l) (B ^ l)]

/-- Exact base-`B` reconstruction `∑_{j ∈ Fin l_B} g_B⁻¹(x)_j B^j = x.val` whenever
`q ≤ B ^ l_B` and `0 < q`. -/
theorem sum_digitDecomp_mul_pow {B l_B q : ℕ} (hB : 0 < B) (hq : 0 < q)
    (hlen : q ≤ B ^ l_B) (x : ZMod q) :
    ∑ j : Fin l_B, digitDecomp B l_B x j * B ^ (j : ℕ) = x.val := by
  have : NeZero q := ⟨hq.ne'⟩
  have hfn : (∑ j : Fin l_B, digitDecomp B l_B x j * B ^ (j : ℕ)) =
      ∑ j ∈ Finset.range l_B, ((x.val / B ^ j) % B) * B ^ j := by
    simp only [digitDecomp_def]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ ((x.val / B ^ j) % B) * B ^ j) l_B
  rw [hfn, sum_digits_range B hB x.val l_B]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt x) hlen)

/-- `LWE` key switching from dimension `N` to `n`. -/
def lweKeySwitch {N n q : ℕ} (B_KS l_KS : ℕ)
    (ksk : Fin N → Fin l_KS → Fin B_KS → LWECiphertext n q)
    (ct : LWECiphertext N q) : LWECiphertext n q :=
  (fun u ↦ -∑ ij : Fin N × Fin l_KS,
      if h : digitDecomp B_KS l_KS (ct.1 ij.1) ij.2 < B_KS then
        (ksk ij.1 ij.2 ⟨digitDecomp B_KS l_KS (ct.1 ij.1) ij.2, h⟩).1 u
      else 0,
    ct.2 - ∑ ij : Fin N × Fin l_KS,
      if h : digitDecomp B_KS l_KS (ct.1 ij.1) ij.2 < B_KS then
        (ksk ij.1 ij.2 ⟨digitDecomp B_KS l_KS (ct.1 ij.1) ij.2, h⟩).2
      else 0)

theorem lweKeySwitch_def {N n q : ℕ} (B_KS l_KS : ℕ)
    (ksk : Fin N → Fin l_KS → Fin B_KS → LWECiphertext n q)
    (ct : LWECiphertext N q) :
    lweKeySwitch B_KS l_KS ksk ct =
      (fun u ↦ -∑ ij : Fin N × Fin l_KS,
          if h : digitDecomp B_KS l_KS (ct.1 ij.1) ij.2 < B_KS then
            (ksk ij.1 ij.2 ⟨digitDecomp B_KS l_KS (ct.1 ij.1) ij.2, h⟩).1 u
          else 0,
        ct.2 - ∑ ij : Fin N × Fin l_KS,
          if h : digitDecomp B_KS l_KS (ct.1 ij.1) ij.2 < B_KS then
            (ksk ij.1 ij.2 ⟨digitDecomp B_KS l_KS (ct.1 ij.1) ij.2, h⟩).2
          else 0) := by rfl

/-- Exact phase propagation of `lweKeySwitch` (`\label{equ-key-swi}`,
`Large-Plaintext.tex:506-528`): when `ksk i j v` has phase `v * B_KS ^ j * z_i + e_KS(i, j, v)`
under `s`, the key-switched ciphertext has phase
`lwePhase z ct - ∑_{i, j} e_KS(i, j, g_{B_KS}⁻¹(ct.1 i)_j)` under `s`. -/
theorem lwePhase_lweKeySwitch {N n q B_KS l_KS : ℕ} (hB : 0 < B_KS) (hq : 0 < q)
    (hlen : q ≤ B_KS ^ l_KS)
    (z : Fin N → ZMod q) (s : Fin n → ZMod q)
    (ksk : Fin N → Fin l_KS → Fin B_KS → LWECiphertext n q)
    (eKS : Fin N → Fin l_KS → Fin B_KS → ZMod q)
    (hksk : ∀ i j v, lwePhase s (ksk i j v) =
      (v.val : ZMod q) * (B_KS : ZMod q) ^ (j : ℕ) * z i + eKS i j v)
    (ct : LWECiphertext N q) :
    lwePhase s (lweKeySwitch B_KS l_KS ksk ct) =
      lwePhase z ct -
        ∑ ij : Fin N × Fin l_KS,
          eKS ij.1 ij.2 ⟨digitDecomp B_KS l_KS (ct.1 ij.1) ij.2,
            digitDecomp_lt hB (ct.1 ij.1) ij.2⟩ := by
  have : NeZero q := ⟨hq.ne'⟩
  let d : Fin N → Fin l_KS → Fin B_KS :=
    fun i j ↦ ⟨digitDecomp B_KS l_KS (ct.1 i) j, digitDecomp_lt hB (ct.1 i) j⟩
  have h1 : lwePhase s (lweKeySwitch B_KS l_KS ksk ct) =
      ct.2 - ∑ ij : Fin N × Fin l_KS, lwePhase s (ksk ij.1 ij.2 (d ij.1 ij.2)) := by
    simp only [lweKeySwitch_def, lwePhase_def, dotProduct, digitDecomp_lt hB, ↓reduceDIte]
    change ct.2 - (∑ ij : Fin N × Fin l_KS, (ksk ij.1 ij.2 (d ij.1 ij.2)).2) -
        ∑ u : Fin n, (-∑ ij : Fin N × Fin l_KS, (ksk ij.1 ij.2 (d ij.1 ij.2)).1 u) * s u =
      ct.2 - ∑ ij : Fin N × Fin l_KS,
        ((ksk ij.1 ij.2 (d ij.1 ij.2)).2 - ∑ u : Fin n, (ksk ij.1 ij.2 (d ij.1 ij.2)).1 u * s u)
    have hswap : (∑ u : Fin n, (-∑ ij : Fin N × Fin l_KS,
        (ksk ij.1 ij.2 (d ij.1 ij.2)).1 u) * s u) =
        -∑ ij : Fin N × Fin l_KS, ∑ u : Fin n, (ksk ij.1 ij.2 (d ij.1 ij.2)).1 u * s u := by
      simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hswap, Finset.sum_sub_distrib]
    ring
  rw [h1]
  simp only [hksk, Finset.sum_add_distrib]
  have hrecon : (∑ ij : Fin N × Fin l_KS,
      ((d ij.1 ij.2).val : ZMod q) * (B_KS : ZMod q) ^ (ij.2 : ℕ) * z ij.1) =
      dotProduct ct.1 z := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    have hnat := congrArg (Nat.cast (R := ZMod q))
      (sum_digitDecomp_mul_pow hB hq hlen (ct.1 i))
    simpa [d, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using hnat
  rw [hrecon, lwePhase_def]
  ring

/-! ### 2. RLWE Ciphertexts and Constant-Term Sample Extraction -/

/-- An `RLWE_{n, q}` ciphertext `(a, b) ∈ ℛ_{n, q}^2` (`Large-Plaintext.tex:530-539`). -/
abbrev RLWECiphertext (n q : ℕ) : Type :=
  NegacyclicModRing n q × NegacyclicModRing n q

/-- Phase `b - a * s ∈ ℛ_{n, q}` of an `RLWE_{n, q}` ciphertext. -/
noncomputable def rlwePhase {n q : ℕ} (s : NegacyclicModRing n q)
    (ct : RLWECiphertext n q) : NegacyclicModRing n q :=
  ct.2 - ct.1 * s

theorem rlwePhase_def {n q : ℕ} (s : NegacyclicModRing n q) (ct : RLWECiphertext n q) :
    rlwePhase s ct = ct.2 - ct.1 * s := by rfl

@[simp]
theorem rlwePhase_apply {n q : ℕ} (s a b : NegacyclicModRing n q) :
    rlwePhase s (a, b) = b - a * s := by rfl

/-- Scaled plaintext polynomial `m ⌊q / t⌋ ∈ ℛ_{n, q}` for `m ∈ ℛ_{n, t}`. -/
noncomputable def scaleRLWEPlaintext {n : ℕ} (hn : 0 < n) (q : ℕ) {t : ℕ}
    (m : NegacyclicModRing n t) : NegacyclicModRing n q :=
  ∑ j : Fin n, (((negacyclicCoeff hn m j).val * (q / t) : ℕ) : ZMod q) •
    (negacyclicGen (ZMod q) n) ^ (j : ℕ)

theorem scaleRLWEPlaintext_def {n : ℕ} (hn : 0 < n) (q : ℕ) {t : ℕ}
    (m : NegacyclicModRing n t) :
    scaleRLWEPlaintext hn q m =
      ∑ j : Fin n, (((negacyclicCoeff hn m j).val * (q / t) : ℕ) : ZMod q) •
        (negacyclicGen (ZMod q) n) ^ (j : ℕ) := by rfl

/-- Predicate stating that `ct` is an `RLWE_{n, q}` encryption of `m ∈ ℛ_{n, t}` under secret `s`
with error polynomial `e ∈ ℛ_{n, q}` (`\label{def:phase2}`, `Large-Plaintext.tex:534-539`). -/
def IsRLWEEncryption {n : ℕ} (hn : 0 < n) {q t : ℕ} (s : NegacyclicModRing n q)
    (ct : RLWECiphertext n q) (m : NegacyclicModRing n t) (e : NegacyclicModRing n q) : Prop :=
  rlwePhase s ct = scaleRLWEPlaintext hn q m + e

theorem isRLWEEncryption_def {n : ℕ} (hn : 0 < n) {q t : ℕ} (s : NegacyclicModRing n q)
    (ct : RLWECiphertext n q) (m : NegacyclicModRing n t) (e : NegacyclicModRing n q) :
    IsRLWEEncryption hn s ct m e = (rlwePhase s ct = scaleRLWEPlaintext hn q m + e) := by rfl

/-- Decryptability of an `RLWE_{n, q}` ciphertext (`2 ‖e‖_∞ < ⌊q / t⌋`,
`Large-Plaintext.tex:541-544`). -/
def IsDecryptableRLWE {n : ℕ} (hn : 0 < n) {q : ℕ} (t : ℕ) (s : NegacyclicModRing n q)
    (ct : RLWECiphertext n q) (m : NegacyclicModRing n t) : Prop :=
  ∃ e : NegacyclicModRing n q, IsRLWEEncryption hn s ct m e ∧
    2 * negacyclicInfNorm hn e < q / t

theorem isDecryptableRLWE_def {n : ℕ} (hn : 0 < n) {q : ℕ} (t : ℕ) (s : NegacyclicModRing n q)
    (ct : RLWECiphertext n q) (m : NegacyclicModRing n t) :
    IsDecryptableRLWE hn t s ct m =
      ∃ e : NegacyclicModRing n q, IsRLWEEncryption hn s ct m e ∧
        2 * negacyclicInfNorm hn e < q / t := by rfl

/-- Trivial `RLWE_{n, q}` encryption `(0, m ⌊q / t⌋)` (`Large-Plaintext.tex:545-548`). -/
noncomputable def trivialRLWE {n : ℕ} (hn : 0 < n) (q : ℕ) {t : ℕ}
    (m : NegacyclicModRing n t) : RLWECiphertext n q :=
  (0, scaleRLWEPlaintext hn q m)

theorem trivialRLWE_def {n : ℕ} (hn : 0 < n) (q : ℕ) {t : ℕ} (m : NegacyclicModRing n t) :
    trivialRLWE hn q m = (0, scaleRLWEPlaintext hn q m) := by rfl

@[simp]
theorem rlwePhase_trivialRLWE {n : ℕ} (hn : 0 < n) {q t : ℕ}
    (s : NegacyclicModRing n q) (m : NegacyclicModRing n t) :
    rlwePhase s (trivialRLWE hn q m) = scaleRLWEPlaintext hn q m := by
  simp [trivialRLWE, rlwePhase_def]

/-- Constant-term sample extraction (`\label{equ-sam-extr}`, `Large-Plaintext.tex:549-561`):
maps `(a, b) ∈ RLWE_{n, q}` to `((a_0, -a_{n-1}, ..., -a_1), b_0) ∈ LWE_{n, q}`. -/
noncomputable def sampleExtract {n : ℕ} (hn : 0 < n) {q : ℕ}
    (ct : RLWECiphertext n q) : LWECiphertext n q :=
  (fun l : Fin n ↦
      if (l : ℕ) = 0 then
        negacyclicCoeff hn ct.1 ⟨0, hn⟩
      else
        -negacyclicCoeff hn ct.1 ⟨(n - (l : ℕ)) % n, Nat.mod_lt _ hn⟩,
    negacyclicCoeff hn ct.2 ⟨0, hn⟩)

theorem sampleExtract_def {n : ℕ} (hn : 0 < n) {q : ℕ} (ct : RLWECiphertext n q) :
    sampleExtract hn ct =
      (fun l : Fin n ↦
          if (l : ℕ) = 0 then
            negacyclicCoeff hn ct.1 ⟨0, hn⟩
          else
            -negacyclicCoeff hn ct.1 ⟨(n - (l : ℕ)) % n, Nat.mod_lt _ hn⟩,
        negacyclicCoeff hn ct.2 ⟨0, hn⟩) := by rfl

/-- Constant-term formula for negacyclic multiplication
`(a * s)_0 = a_0 s_0 - ∑_{l > 0} a_{n-l} s_l`. -/
theorem negacyclicCoeff_mul_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (a s : NegacyclicRing R n) :
    negacyclicCoeff hn (a * s) ⟨0, hn⟩ =
      ∑ l : Fin n,
        (if (l : ℕ) = 0 then negacyclicCoeff hn a ⟨0, hn⟩
          else -negacyclicCoeff hn a ⟨(n - (l : ℕ)) % n, Nat.mod_lt _ hn⟩) *
          negacyclicCoeff hn s l := by
  have hprod : a * s = ∑ l : Fin n, ∑ i : Fin n,
      (negacyclicCoeff hn a i * negacyclicCoeff hn s l) •
        (negacyclicGen R n) ^ ((i : ℕ) + (l : ℕ)) := by
    conv_lhs =>
      rw [← sum_negacyclicCoeff_smul_gen_pow hn a, ← sum_negacyclicCoeff_smul_gen_pow hn s]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
  rw [hprod, negacyclicCoeff_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [negacyclicCoeff_sum]
  have hl_lt : (l : ℕ) < n := l.isLt
  by_cases hl : (l : ℕ) = 0
  · simp only [hl, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hl, ↓reduceIte]
    let i₀ : Fin n := ⟨(n - (l : ℕ)) % n, Nat.mod_lt _ hn⟩
    have hi₀_val : (i₀ : ℕ) = n - (l : ℕ) := Nat.mod_eq_of_lt (by omega)
    rw [Finset.sum_eq_single i₀]
    · rw [negacyclicCoeff_smul]
      have hsum : (i₀ : ℕ) + (l : ℕ) = 0 + n := by omega
      rw [hsum, negacyclicGen_pow_add_dim, negacyclicCoeff_neg,
        show (negacyclicGen R n) ^ 0 =
          (negacyclicGen R n) ^ ((⟨0, hn⟩ : Fin n) : ℕ) from rfl,
        negacyclicCoeff_gen_pow hn]
      simp only [↓reduceIte]
      ring
    · intro i _ hi
      rw [negacyclicCoeff_smul]
      have hi_lt : (i : ℕ) < n := i.isLt
      have hne_sum : (i : ℕ) + (l : ℕ) ≠ n := by
        intro heq
        apply hi
        ext
        omega
      by_cases hlt : (i : ℕ) + (l : ℕ) < n
      · have hpos : (⟨(i : ℕ) + (l : ℕ), hlt⟩ : Fin n) ≠ ⟨0, hn⟩ := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        rw [show (negacyclicGen R n) ^ ((i : ℕ) + (l : ℕ)) =
            (negacyclicGen R n) ^ ((⟨(i : ℕ) + (l : ℕ), hlt⟩ : Fin n) : ℕ) from rfl,
          negacyclicCoeff_gen_pow hn]
        simp [hpos]
      · have hlt2 : (i : ℕ) + (l : ℕ) - n < n := by omega
        have hsplit : (i : ℕ) + (l : ℕ) = ((i : ℕ) + (l : ℕ) - n) + n := by omega
        have hpos : (⟨(i : ℕ) + (l : ℕ) - n, hlt2⟩ : Fin n) ≠ ⟨0, hn⟩ := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        rw [hsplit, negacyclicGen_pow_add_dim, negacyclicCoeff_neg,
          show (negacyclicGen R n) ^ ((i : ℕ) + (l : ℕ) - n) =
            (negacyclicGen R n) ^ ((⟨(i : ℕ) + (l : ℕ) - n, hlt2⟩ : Fin n) : ℕ) from rfl,
          negacyclicCoeff_gen_pow hn]
        simp [hpos]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Algebraic correctness of constant-term sample extraction:
the LWE phase under `s⃗` equals the constant term `(b - a * s)_0` of the RLWE phase. -/
theorem lwePhase_sampleExtract {n : ℕ} (hn : 0 < n) {q : ℕ}
    (s : NegacyclicModRing n q) (ct : RLWECiphertext n q) :
    lwePhase (negacyclicCoeff hn s) (sampleExtract hn ct) =
      negacyclicCoeff hn (rlwePhase s ct) ⟨0, hn⟩ := by
  simp [sampleExtract_def, lwePhase_def, rlwePhase_def, dotProduct,
    negacyclicCoeff_mul_zero hn]

/-! ### 3. RGSW Ciphertexts, External Product, and Ternary CMux -/

/-- An `RGSW_{n, q}` ciphertext is a `2 l_B × 2` matrix over `ℛ_{n, q}`
(`Large-Plaintext.tex:563-567`). -/
abbrev RGSWCiphertext (n q l_B : ℕ) : Type :=
  Matrix (Fin (2 * l_B)) (Fin 2) (NegacyclicModRing n q)

/-- Gadget matrix `G_B = diag(g_B, g_B)` of size `2 l_B × 2` (`Large-Plaintext.tex:589-593`). -/
noncomputable def gadgetMatrix (n q B l_B : ℕ) : RGSWCiphertext n q l_B :=
  Matrix.of fun (row : Fin (2 * l_B)) (col : Fin 2) ↦
    if (row : ℕ) < l_B then
      if col = 0 then ((B ^ (row : ℕ) : ℕ) : NegacyclicModRing n q) else 0
    else
      if col = 1 then ((B ^ ((row : ℕ) - l_B) : ℕ) : NegacyclicModRing n q) else 0

theorem gadgetMatrix_def (n q B l_B : ℕ) :
    gadgetMatrix n q B l_B =
      Matrix.of fun (row : Fin (2 * l_B)) (col : Fin 2) ↦
        if (row : ℕ) < l_B then
          if col = 0 then ((B ^ (row : ℕ) : ℕ) : NegacyclicModRing n q) else 0
        else
          if col = 1 then ((B ^ ((row : ℕ) - l_B) : ℕ) : NegacyclicModRing n q) else 0 := by rfl

/-- Trivial `RGSW_{n, q}` encryption `m • G_B` (`Large-Plaintext.tex:588-593`). -/
noncomputable def trivialRGSW {n q : ℕ} (B l_B : ℕ) (m : NegacyclicModRing n q) :
    RGSWCiphertext n q l_B :=
  m • gadgetMatrix n q B l_B

/-- Row-wise `(-s, 1)^T` phase `C · (-s, 1)^T` of an `RGSW_{n, q}` matrix, consistent with
`rlwePhase s (a, b) = b - a * s` and `g_B⁻¹(a, b) C`. -/
noncomputable def rgswPhase {n q l_B : ℕ} (s : NegacyclicModRing n q)
    (C : RGSWCiphertext n q l_B) (row : Fin (2 * l_B)) : NegacyclicModRing n q :=
  C row 1 - C row 0 * s

theorem rgswPhase_def {n q l_B : ℕ} (s : NegacyclicModRing n q)
    (C : RGSWCiphertext n q l_B) (row : Fin (2 * l_B)) :
    rgswPhase s C row = C row 1 - C row 0 * s := by rfl

/-- Literal `(1, -s)^T` expression `C · (1, -s)^T` written in `\label{def:phase3}`
(`Large-Plaintext.tex:568-579`). -/
noncomputable def rgswPhaseLiteral {n q l_B : ℕ} (s : NegacyclicModRing n q)
    (C : RGSWCiphertext n q l_B) (row : Fin (2 * l_B)) : NegacyclicModRing n q :=
  C row 0 - C row 1 * s

/-- Predicate stating that `C` is an `RGSW_{n, q}` encryption of `m ∈ ℛ_{n, q}` under secret `s`
with error vector `eC : Fin (2 * l_B) → ℛ_{n, q}` (`C · (-s, 1)^T = m G_B (-s, 1)^T + eC`). -/
def IsRGSWEncryption {n q : ℕ} (B l_B : ℕ) (s : NegacyclicModRing n q)
    (C : RGSWCiphertext n q l_B) (m : NegacyclicModRing n q)
    (eC : Fin (2 * l_B) → NegacyclicModRing n q) : Prop :=
  ∀ row : Fin (2 * l_B),
    rgswPhase s C row = m * rgswPhase s (gadgetMatrix n q B l_B) row + eC row

theorem isRGSWEncryption_def {n q : ℕ} (B l_B : ℕ) (s : NegacyclicModRing n q)
    (C : RGSWCiphertext n q l_B) (m : NegacyclicModRing n q)
    (eC : Fin (2 * l_B) → NegacyclicModRing n q) :
    IsRGSWEncryption B l_B s C m eC =
      ∀ row : Fin (2 * l_B),
        rgswPhase s C row = m * rgswPhase s (gadgetMatrix n q B l_B) row + eC row := by rfl

/-- Polynomial `B`-digit decomposition of `a ∈ ℛ_{n, q}` into `l_B` integer polynomials in
`ℛ_n` with coefficients in `[0, B)` (`Large-Plaintext.tex:595-605`). -/
noncomputable def polyDigitDecomp {n : ℕ} (hn : 0 < n) (B l_B : ℕ) {q : ℕ}
    (a : NegacyclicModRing n q) (j : Fin l_B) : NegacyclicIntRing n :=
  ∑ i : Fin n, (digitDecomp B l_B (negacyclicCoeff hn a i) j : ℤ) •
    (negacyclicGen ℤ n) ^ (i : ℕ)

theorem polyDigitDecomp_def {n : ℕ} (hn : 0 < n) (B l_B : ℕ) {q : ℕ}
    (a : NegacyclicModRing n q) (j : Fin l_B) :
    polyDigitDecomp hn B l_B a j =
      ∑ i : Fin n, (digitDecomp B l_B (negacyclicCoeff hn a i) j : ℤ) •
        (negacyclicGen ℤ n) ^ (i : ℕ) := by rfl

/-- Row-vector `B`-digit decomposition `g_B⁻¹(a, b) ∈ ℛ_n^{2 l_B}` of an `RLWE` pair. -/
noncomputable def rlweDigitDecomp {n : ℕ} (hn : 0 < n) (B l_B : ℕ) {q : ℕ}
    (ct : RLWECiphertext n q) (row : Fin (2 * l_B)) : NegacyclicIntRing n :=
  if h : (row : ℕ) < l_B then
    polyDigitDecomp hn B l_B ct.1 ⟨(row : ℕ), h⟩
  else
    polyDigitDecomp hn B l_B ct.2 ⟨(row : ℕ) - l_B, by have := row.isLt; omega⟩

theorem rlweDigitDecomp_def {n : ℕ} (hn : 0 < n) (B l_B : ℕ) {q : ℕ}
    (ct : RLWECiphertext n q) (row : Fin (2 * l_B)) :
    rlweDigitDecomp hn B l_B ct row =
      if h : (row : ℕ) < l_B then
        polyDigitDecomp hn B l_B ct.1 ⟨(row : ℕ), h⟩
      else
        polyDigitDecomp hn B l_B ct.2 ⟨(row : ℕ) - l_B, by have := row.isLt; omega⟩ := by rfl

/-- External product `g_B⁻¹(a, b) · C` of an `RLWE_{n, q}` ciphertext with an `RGSW_{n, q}`
ciphertext (`\label{def:gsw}`, `Large-Plaintext.tex:595-606`). -/
noncomputable def rlweMulRGSW {n : ℕ} (hn : 0 < n) (B l_B : ℕ) {q : ℕ}
    (ct : RLWECiphertext n q) (C : RGSWCiphertext n q l_B) : RLWECiphertext n q :=
  (∑ row : Fin (2 * l_B), negacyclicModHom n q (rlweDigitDecomp hn B l_B ct row) * C row 0,
    ∑ row : Fin (2 * l_B), negacyclicModHom n q (rlweDigitDecomp hn B l_B ct row) * C row 1)

theorem rlweMulRGSW_def {n : ℕ} (hn : 0 < n) (B l_B : ℕ) {q : ℕ}
    (ct : RLWECiphertext n q) (C : RGSWCiphertext n q l_B) :
    rlweMulRGSW hn B l_B ct C =
      (∑ row : Fin (2 * l_B),
          negacyclicModHom n q (rlweDigitDecomp hn B l_B ct row) * C row 0,
        ∑ row : Fin (2 * l_B),
          negacyclicModHom n q (rlweDigitDecomp hn B l_B ct row) * C row 1) := by rfl

/-- Product `(g_B⁻¹(C₁)) C₂` of two `RGSW_{n, q}` ciphertexts (`Large-Plaintext.tex:607-608`). -/
noncomputable def rgswMulRGSW {n : ℕ} (hn : 0 < n) (B l_B : ℕ) {q : ℕ}
    (C₁ C₂ : RGSWCiphertext n q l_B) : RGSWCiphertext n q l_B :=
  Matrix.of fun row col ↦
    let p := rlweMulRGSW hn B l_B (C₁ row 0, C₁ row 1) C₂
    if col = 0 then p.1 else p.2

theorem rgswMulRGSW_def {n : ℕ} (hn : 0 < n) (B l_B : ℕ) {q : ℕ}
    (C₁ C₂ : RGSWCiphertext n q l_B) :
    rgswMulRGSW hn B l_B C₁ C₂ = Matrix.of fun row col ↦
      let p := rlweMulRGSW hn B l_B (C₁ row 0, C₁ row 1) C₂
      if col = 0 then p.1 else p.2 := by rfl

private lemma sum_polyDigitDecomp_mul_pow {n B l_B q : ℕ} (hn : 0 < n) (hB : 0 < B)
    (hq : 0 < q) (hlen : q ≤ B ^ l_B) (a : NegacyclicModRing n q) :
    ∑ j : Fin l_B,
        negacyclicModHom n q (polyDigitDecomp hn B l_B a j) *
          ((B ^ (j : ℕ) : ℕ) : NegacyclicModRing n q) = a := by
  have : NeZero q := ⟨hq.ne'⟩
  apply negacyclicRing_ext hn
  intro k
  rw [negacyclicCoeff_sum]
  have hterm : ∀ j : Fin l_B,
      negacyclicCoeff hn
        (negacyclicModHom n q (polyDigitDecomp hn B l_B a j) *
          ((B ^ (j : ℕ) : ℕ) : NegacyclicModRing n q)) k =
      ((digitDecomp B l_B (negacyclicCoeff hn a k) j * B ^ (j : ℕ) : ℕ) : ZMod q) := by
    intro j
    have hcast : ((B ^ (j : ℕ) : ℕ) : NegacyclicModRing n q) =
        ((B ^ (j : ℕ) : ℕ) : ZMod q) • (1 : NegacyclicModRing n q) := by
      simp [Algebra.smul_def]
    rw [hcast, mul_smul_comm, mul_one, negacyclicCoeff_smul, negacyclicCoeff_modHom,
      polyDigitDecomp_def, negacyclicCoeff_sum]
    rw [Finset.sum_eq_single k]
    · rw [negacyclicCoeff_smul, negacyclicCoeff_gen_pow]
      simp [mul_comm]
    · intro i _ hik
      rw [negacyclicCoeff_smul, negacyclicCoeff_gen_pow]
      simp [hik]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp only [hterm, ← Nat.cast_sum, sum_digitDecomp_mul_pow hB hq hlen, ZMod.natCast_zmod_val]

/-- Exact gadget reconstruction `g_B⁻¹(a, b) · G_B = (a, b)`. -/
theorem rlweMulRGSW_gadgetMatrix {n B l_B q : ℕ} (hn : 0 < n) (hB : 0 < B) (hq : 0 < q)
    (hlen : q ≤ B ^ l_B) (ct : RLWECiphertext n q) :
    rlweMulRGSW hn B l_B ct (gadgetMatrix n q B l_B) = ct := by
  let e : Fin l_B ⊕ Fin l_B ≃ Fin (2 * l_B) :=
    finSumFinEquiv.trans (finCongr (by ring))
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  ext1
  · simp only [rlweMulRGSW_def, gadgetMatrix_def, Matrix.of_apply, h01, ↓reduceIte]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hleft : (∑ j : Fin l_B,
        negacyclicModHom n q (rlweDigitDecomp hn B l_B ct (e (Sum.inl j))) *
          if (e (Sum.inl j) : ℕ) < l_B then ((B ^ (e (Sum.inl j) : ℕ) : ℕ) : NegacyclicModRing n q)
          else 0) = ct.1 := by
      have he : ∀ j : Fin l_B, (e (Sum.inl j) : ℕ) = (j : ℕ) := fun _ ↦ rfl
      simp only [rlweDigitDecomp_def, he, Fin.is_lt, ↓reduceDIte, ↓reduceIte]
      exact sum_polyDigitDecomp_mul_pow hn hB hq hlen ct.1
    have hright : (∑ j : Fin l_B,
        negacyclicModHom n q (rlweDigitDecomp hn B l_B ct (e (Sum.inr j))) *
          if (e (Sum.inr j) : ℕ) < l_B then ((B ^ (e (Sum.inr j) : ℕ) : ℕ) : NegacyclicModRing n q)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have he : ¬ ((e (Sum.inr j) : ℕ) < l_B) := by
        change ¬ (l_B + (j : ℕ) < l_B)
        omega
      simp [he]
    rw [hleft, hright, add_zero]
  · simp only [rlweMulRGSW_def, gadgetMatrix_def, Matrix.of_apply, h10, ↓reduceIte]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hleft : (∑ j : Fin l_B,
        negacyclicModHom n q (rlweDigitDecomp hn B l_B ct (e (Sum.inl j))) *
          if (e (Sum.inl j) : ℕ) < l_B then 0
          else ((B ^ ((e (Sum.inl j) : ℕ) - l_B) : ℕ) : NegacyclicModRing n q)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have he : (e (Sum.inl j) : ℕ) < l_B := j.isLt
      simp [he]
    have hright : (∑ j : Fin l_B,
        negacyclicModHom n q (rlweDigitDecomp hn B l_B ct (e (Sum.inr j))) *
          if (e (Sum.inr j) : ℕ) < l_B then 0
          else ((B ^ ((e (Sum.inr j) : ℕ) - l_B) : ℕ) : NegacyclicModRing n q)) = ct.2 := by
      have he : ∀ j : Fin l_B, (e (Sum.inr j) : ℕ) = l_B + (j : ℕ) := fun _ ↦ rfl
      have hnot : ∀ j : Fin l_B, ¬ ((e (Sum.inr j) : ℕ) < l_B) := fun j ↦ by rw [he]; omega
      have hsub : ∀ j : Fin l_B, (e (Sum.inr j) : ℕ) - l_B = (j : ℕ) := fun j ↦ by rw [he]; omega
      simp only [rlweDigitDecomp_def, hnot, ↓reduceDIte, ↓reduceIte, hsub]
      exact sum_polyDigitDecomp_mul_pow hn hB hq hlen ct.2
    rw [hleft, hright, zero_add]

/-- Exact external-product phase propagation:
if `IsRGSWEncryption B l_B s C m eC`, then `rlweMulRGSW hn B l_B ct C` has RLWE phase
`m * rlwePhase s ct + ∑ row, negacyclicModHom n q (rlweDigitDecomp hn B l_B ct row) * eC row`. -/
theorem rlwePhase_rlweMulRGSW {n B l_B q : ℕ} (hn : 0 < n) (hB : 0 < B) (hq : 0 < q)
    (hlen : q ≤ B ^ l_B) (s m : NegacyclicModRing n q)
    (ct : RLWECiphertext n q) (C : RGSWCiphertext n q l_B)
    (eC : Fin (2 * l_B) → NegacyclicModRing n q)
    (hC : IsRGSWEncryption B l_B s C m eC) :
    rlwePhase s (rlweMulRGSW hn B l_B ct C) =
      m * rlwePhase s ct +
        ∑ row : Fin (2 * l_B),
          negacyclicModHom n q (rlweDigitDecomp hn B l_B ct row) * eC row := by
  rw [isRGSWEncryption_def] at hC
  have h1 : rlwePhase s (rlweMulRGSW hn B l_B ct C) =
      ∑ row : Fin (2 * l_B),
        negacyclicModHom n q (rlweDigitDecomp hn B l_B ct row) * rgswPhase s C row := by
    simp only [rlwePhase_def, rlweMulRGSW_def, rgswPhase_def, Finset.sum_mul,
      ← Finset.sum_sub_distrib, mul_sub, mul_assoc]
  have hgad : rlwePhase s ct =
      ∑ row : Fin (2 * l_B),
        negacyclicModHom n q (rlweDigitDecomp hn B l_B ct row) *
          rgswPhase s (gadgetMatrix n q B l_B) row := by
    conv_lhs => rw [← rlweMulRGSW_gadgetMatrix hn hB hq hlen ct]
    simp only [rlwePhase_def, rlweMulRGSW_def, rgswPhase_def, Finset.sum_mul,
      ← Finset.sum_sub_distrib, mul_sub, mul_assoc]
  rw [h1]
  simp_rw [hC, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [hgad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  ring

/-- Exact `RGSW × RGSW` phase propagation (`Large-Plaintext.tex:607-608, 691-694`): if
`IsRGSWEncryption B l_B s C₁ m₁ e₁` and `IsRGSWEncryption B l_B s C₂ m₂ e₂`, then `rgswMulRGSW`
encrypts `m₁ * m₂` with error `m₂ * e₁ row + ∑ k, rlweDigitDecomp (C₁ row) k * e₂ k` (additive in
`e₂` when `C₁` is noiseless or bounded by `B`). -/
theorem isRGSWEncryption_rgswMulRGSW {n B l_B q : ℕ} (hn : 0 < n) (hB : 0 < B) (hq : 0 < q)
    (hlen : q ≤ B ^ l_B) (s m₁ m₂ : NegacyclicModRing n q)
    (C₁ C₂ : RGSWCiphertext n q l_B) (e₁ e₂ : Fin (2 * l_B) → NegacyclicModRing n q)
    (hC₁ : IsRGSWEncryption B l_B s C₁ m₁ e₁) (hC₂ : IsRGSWEncryption B l_B s C₂ m₂ e₂) :
    IsRGSWEncryption B l_B s (rgswMulRGSW hn B l_B C₁ C₂) (m₁ * m₂)
      (fun row ↦ m₂ * e₁ row + ∑ k : Fin (2 * l_B),
        negacyclicModHom n q (rlweDigitDecomp hn B l_B (C₁ row 0, C₁ row 1) k) * e₂ k) := by
  rw [isRGSWEncryption_def] at hC₁ ⊢
  intro row
  have hrgsw : rgswPhase s (rgswMulRGSW hn B l_B C₁ C₂) row =
      rlwePhase s (rlweMulRGSW hn B l_B (C₁ row 0, C₁ row 1) C₂) := by
    simp [rgswPhase_def, rgswMulRGSW_def, rlwePhase_def]
  have hrow1 : rlwePhase s (C₁ row 0, C₁ row 1) = rgswPhase s C₁ row := by
    simp [rlwePhase_def, rgswPhase_def]
  rw [hrgsw, rlwePhase_rlweMulRGSW hn hB hq hlen s m₂ _ C₂ e₂ hC₂, hrow1, hC₁ row]
  ring

/-- Counterexample witnessing that the literal `(1, -s)^T` column order in `\label{def:phase3}`
(`Large-Plaintext.tex:568-579`) is incompatible with `rlwePhase s (a, b) = b - a * s` and
`g_B⁻¹(a, b) C`: for `n = 1`, `q = 4`, `t = 2`,
`B = 2`, `l_B = 2`, `s = 0`, `C` with column `1` equal to `0` satisfies
`C · (1, -s)^T = 1 • (g_2, -s g_2)^T + 0` with zero error, yet `g_2⁻¹(0, 2) C = (0, 0)` has phase
`0 ≠ 2 = 1 * rlwePhase 0 (0, 2)`. -/
theorem counterexample_rgswPhaseLiteral_external_product :
    let hn : 0 < 1 := by decide
    let ct : RLWECiphertext 1 4 := trivialRLWE hn 4 (1 : NegacyclicModRing 1 2)
    let C : RGSWCiphertext 1 4 2 :=
      Matrix.of fun (row : Fin 4) (col : Fin 2) ↦
        if (row : ℕ) < 2 ∧ col = 0 then ((2 ^ (row : ℕ) : ℕ) : NegacyclicModRing 1 4) else 0
    (∀ row : Fin 4,
      rgswPhaseLiteral 0 C row =
        if (row : ℕ) < 2 then ((2 ^ (row : ℕ) : ℕ) : NegacyclicModRing 1 4) else 0) ∧
      rlwePhase 0 (rlweMulRGSW hn 2 2 ct C) = 0 ∧
      rlwePhase 0 ct ≠ 0 := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro row
    fin_cases row <;> simp [rgswPhaseLiteral]
  · simp [rlwePhase_def, rlweMulRGSW_def]
  · intro h0
    have hcoeff := congrArg (fun x ↦ negacyclicCoeff (by decide : 0 < 1) x ⟨0, by decide⟩) h0
    have h2 : (ZMod.cast (1 : ZMod 2) : ZMod 4) * 2 = 0 := by
      simpa [trivialRLWE, scaleRLWEPlaintext_def, rlwePhase_def] using hcoeff
    exact absurd h2 (by decide)

/-- Positive part `d_+ = max(d, 0)` of a ternary integer `d`. -/
def posPartTernary (d : ℤ) : ℤ :=
  max d 0

/-- Negative part `d_- = max(-d, 0)` of a ternary integer `d`. -/
def negPartTernary (d : ℤ) : ℤ :=
  max (-d) 0

theorem posPartTernary_def (d : ℤ) : posPartTernary d = max d 0 := by rfl
theorem negPartTernary_def (d : ℤ) : negPartTernary d = max (-d) 0 := by rfl

@[simp] theorem posPartTernary_one : posPartTernary 1 = 1 := by decide
@[simp] theorem posPartTernary_zero : posPartTernary 0 = 0 := by decide
@[simp] theorem posPartTernary_neg_one : posPartTernary (-1) = 0 := by decide

@[simp] theorem negPartTernary_one : negPartTernary 1 = 0 := by decide
@[simp] theorem negPartTernary_zero : negPartTernary 0 = 0 := by decide
@[simp] theorem negPartTernary_neg_one : negPartTernary (-1) = 1 := by decide

/-- Ternary `CMux` operator `E_0 + (E_1 - E_0) d_+ + (E_{-1} - E_0) d_-`
(`\label{equ-exten-cmux}`, `Large-Plaintext.tex:610-630`). -/
def cmux {M : Type*} [AddCommGroup M] (dPos dNeg : ℤ) (E₁ E₀ Eneg₁ : M) : M :=
  E₀ + dPos • (E₁ - E₀) + dNeg • (Eneg₁ - E₀)

theorem cmux_def {M : Type*} [AddCommGroup M] (dPos dNeg : ℤ) (E₁ E₀ Eneg₁ : M) :
    cmux dPos dNeg E₁ E₀ Eneg₁ = E₀ + dPos • (E₁ - E₀) + dNeg • (Eneg₁ - E₀) := by rfl

/-- Exact ternary selection law for `cmux`. -/
theorem cmux_ternary_eq {M : Type*} [AddCommGroup M] (d : ℤ) (E₁ E₀ Eneg₁ : M) :
    (d = 1 → cmux (posPartTernary d) (negPartTernary d) E₁ E₀ Eneg₁ = E₁) ∧
      (d = 0 → cmux (posPartTernary d) (negPartTernary d) E₁ E₀ Eneg₁ = E₀) ∧
      (d = -1 → cmux (posPartTernary d) (negPartTernary d) E₁ E₀ Eneg₁ = Eneg₁) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rintro rfl; simp [cmux_def])

/-- Monomial ternary `CMux` identity `g ^ (-a * s) = cmux s_+ s_- (g ^ (-a)) 1 (g ^ a)` in any
ring for `g : Rˣ` and `s ∈ {1, 0, -1}` (`\label{CMux:s}`, `Large-Plaintext.tex:757-764`). -/
theorem zpow_neg_mul_eq_cmux {R : Type*} [Ring R] (g : Rˣ) (a s : ℤ)
    (hs : s = 1 ∨ s = 0 ∨ s = -1) :
    ((g ^ (-(a * s)) : Rˣ) : R) =
      cmux (posPartTernary s) (negPartTernary s) ((g ^ (-a) : Rˣ) : R) 1 ((g ^ a : Rˣ) : R) := by
  rcases hs with rfl | rfl | rfl <;> simp [cmux_def]

/-- Functional bootstrapping specification (`Large-Plaintext.tex:632-638`, Definition 1):
maps any decryptable `LWE_{n, q}` ciphertext of `m ∈ ZMod t` under secret `s` to a decryptable
`LWE_{n, q}` ciphertext of `f m ∈ ZMod t'` under the same secret `s`. -/
def IsFunctionalBootstrapping {n q t t' : ℕ} (s : Fin n → ZMod q)
    (f : ZMod t → ZMod t') (boot : LWECiphertext n q → LWECiphertext n q) : Prop :=
  IsNegacyclic f →
    ∀ (ct : LWECiphertext n q) (m : ZMod t),
      IsDecryptableLWE t s ct m → IsDecryptableLWE t' s (boot ct) (f m)

theorem isFunctionalBootstrapping_def {n q t t' : ℕ} (s : Fin n → ZMod q)
    (f : ZMod t → ZMod t') (boot : LWECiphertext n q → LWECiphertext n q) :
    IsFunctionalBootstrapping s f boot =
      (IsNegacyclic f →
        ∀ (ct : LWECiphertext n q) (m : ZMod t),
          IsDecryptableLWE t s ct m → IsDecryptableLWE t' s (boot ct) (f m)) := by rfl

end Papers.arxiv_2310_12441
