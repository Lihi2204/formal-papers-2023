module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Grierson, Konstantinos Chalkias,
   William J Buchanan, Leandros Maglaras, "Double Public Key Signing Function Oracle Attack on
   EdDSA Software Implementations", arXiv:2308.15009, https://arxiv.org/abs/2308.15009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15009.GroupStructure
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# EdDSA Signing (Algorithm 1) and Signature Verification (Algorithm 2)

This module formalizes Section 2.1 (`main.tex:121-141`, Algorithm 1 `alg:sign`) and Section 2.2
(`main.tex:143-164`, Algorithm 2 `alg:vrfy`) of Grierson, Chalkias, Buchanan, and Maglaras,
*Double Public Key Signing Function Oracle Attack on EdDSA Software Implementations*
(`arXiv:2308.15009`).

## Main definitions

* `clampScalar`, `upperHalfBits`: bit-level scalar clamping `s = 2^(b-1) + ∑_{3 ≤ i ≤ b-3} 2^i h_i`
  and nonce prefix extraction `(h_b, ..., h_{2b-1})` (`main.tex:123, 131-133`).
* `EdDSAConfig`: algebraic parameters of an EdDSA instantiation over an `AddCommGroup E`.
* `EdDSASignature`: signature pair `(R, S)` with `R : E` and `S : ℕ`.
* `EdDSAConfig.sign`: EdDSA signing (Algorithm 1, `alg:sign`, `main.tex:125-137`).
* `EdDSAConfig.verifyEqCofactored`, `EdDSAConfig.verify`: cofactored EdDSA verification
  (Algorithm 2, `alg:vrfy`, `main.tex:149-160`).
* `EdDSAConfig.verifyEqCofactorlessRaw`, `EdDSAConfig.verifyEqCofactorlessReduced`,
  `EdDSAConfig.verifyEqCofactoredBadOrder`: verification variants analyzed in `main.tex:164`.

## Main results

* `EdDSAConfig.sign_R_independent_of_pk`: the commitment `R` produced by Algorithm 1 depends only
  on `(m, sk)` and is independent of the supplied `pk` (`main.tex:173`).
* `EdDSAConfig.verify_sign_eq_true`: completeness of Algorithm 1 and Algorithm 2 for honest keys
  (`main.tex:145-160`).
* `EdDSAConfig.verifyEqCofactored_add_mul_order`, `EdDSAConfig.verify_S_unique`: malleability of
  `S + n * ℓ` without the range check `S < ℓ`, and uniqueness of `S < ℓ` with the check
  (`main.tex:147`).
* `EdDSAConfig.smallOrder_verifyEqCofactored_any_message`,
  `EdDSAConfig.verify_eq_false_of_smallOrder`: small-order public key SBS attack without Step 3,
  and rejection by Algorithm 2 (`main.tex:162`).
* `EdDSAConfig.verifyEqCofactorless_agree_of_order_smul`,
  `EdDSAConfig.verifyEqCofactorless_disagree_of_mixedOrder`,
  `EdDSAConfig.verifyEqCofactored_add_torsion`,
  `EdDSAConfig.verifyEqCofactoredBadOrder_fails_clear`: cofactored vs. cofactorless analysis and
  necessity of separate cofactor multiplication (`main.tex:164`).
* `not_literal_alg2_smallOrder_check` (`main.tex:157`) and `ed25519Order_le_basePointY`
  (`main.tex:156`): formalization notes documenting Algorithm 2's literal quantifier and canonical
  point-encoding bound.
-/

public section

namespace Papers.arxiv_2308_15009

/-- Scalar clamping formula from `main.tex:123` and Algorithm 1 (`main.tex:132`):
`s = 2^(b - 1) + ∑_{3 ≤ i ≤ b - 3} 2^i * h_i`. -/
def clampScalar (b : ℕ) (h : Fin (2 * b) → Bool) : ℕ :=
  2 ^ (b - 1) +
    ∑ i ∈ Finset.Icc 3 (b - 3),
      if hi : i < 2 * b then if h ⟨i, hi⟩ then 2 ^ i else 0 else 0

/-- Upper `b` bits `(h_b, ..., h_{2b - 1})` of a `2b`-bit hash output (`main.tex:133`). -/
def upperHalfBits {b : ℕ} (h : Fin (2 * b) → Bool) : Fin b → Bool :=
  fun i ↦ h ⟨b + i.val, by omega⟩

/-- Clamping the all-zero bitstring yields `2^(b - 1)`. -/
theorem clampScalar_const_false (b : ℕ) :
    clampScalar b (fun _ ↦ false) = 2 ^ (b - 1) := by
  unfold clampScalar
  have hsum : (∑ i ∈ Finset.Icc 3 (b - 3),
      if hi : i < 2 * b then if (false : Bool) then 2 ^ i else 0 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp
  rw [hsum, add_zero]

/-- Clamping a bitstring with a single `true` bit at index `k ∈ [3, b - 3]` yields
`2^(b - 1) + 2^k`. -/
theorem clampScalar_single_bit {b k : ℕ} (hk3 : 3 ≤ k) (hkb : k ≤ b - 3) :
    clampScalar b (fun i ↦ decide (i.val = k)) = 2 ^ (b - 1) + 2 ^ k := by
  unfold clampScalar
  have hmem : k ∈ Finset.Icc 3 (b - 3) := Finset.mem_Icc.mpr ⟨hk3, hkb⟩
  have hklt : k < 2 * b := by omega
  have hsum : (∑ i ∈ Finset.Icc 3 (b - 3),
      if hi : i < 2 * b then if decide (i = k) then 2 ^ i else 0 else 0) = 2 ^ k := by
    rw [Finset.sum_eq_single k]
    · simp [hklt]
    · intro i _ hik
      split_ifs with h1 h2
      · exact absurd (of_decide_eq_true h2) hik
      · rfl
      · rfl
    · intro hnot
      exact absurd hmem hnot
  exact congrArg (2 ^ (b - 1) + ·) hsum

/-- For any key bit-length `b ≥ 4`, the clamped scalar `clampScalar b h` is a multiple of `8`. -/
theorem eight_dvd_clampScalar {b : ℕ} (hb : 4 ≤ b) (h : Fin (2 * b) → Bool) :
    8 ∣ clampScalar b h := by
  unfold clampScalar
  apply dvd_add
  · have h3 : 3 ≤ b - 1 := by omega
    calc 8 = 2 ^ 3 := by norm_num
      _ ∣ 2 ^ (b - 1) := Nat.pow_dvd_pow 2 h3
  · apply Finset.dvd_sum
    intro i hi
    have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
    split_ifs
    · calc 8 = 2 ^ 3 := by norm_num
        _ ∣ 2 ^ i := Nat.pow_dvd_pow 2 hi3
    · exact dvd_zero 8
    · exact dvd_zero 8

/-- An EdDSA signature `(R, S)` consisting of a curve point `R` and scalar `S : ℕ`
(`main.tex:129`). -/
@[ext]
structure EdDSASignature (E : Type*) where
  /-- The commitment curve point `R = r • G`. -/
  R : E
  /-- The response scalar `S`. -/
  S : ℕ
  deriving DecidableEq

/-- Canonical `Inhabited` instance on `EdDSASignature E` using `(0, 0)`. -/
instance instInhabitedEdDSASignature {E : Type*} [Zero E] : Inhabited (EdDSASignature E) :=
  ⟨⟨0, 0⟩⟩

/-- Parameters of an EdDSA instantiation over an additive abelian curve group `E`
(`main.tex:121-164`). -/
structure EdDSAConfig (E : Type*) [AddCommGroup E] (SK M : Type*) where
  /-- Prime (or positive) order `ℓ` of the base-point subgroup. -/
  ℓ : ℕ
  /-- Positivity of `ℓ`. -/
  order_pos : 0 < ℓ
  /-- Cofactor `c` of the curve group (`|E| = c * ℓ`). -/
  c : ℕ
  /-- Positivity of `c`. -/
  cofactor_pos : 0 < c
  /-- Base point `G ∈ E`. -/
  basePoint : E
  /-- The base point satisfies `ℓ • G = 0`. -/
  order_smul_basePoint : ℓ • basePoint = 0
  /-- Key bit-length `b` (e.g., `256` for Ed25519, `456` for Ed448). -/
  keyBits : ℕ
  /-- Hash evaluation `H(sk)` producing a `2b`-bit digest `(h_0, ..., h_{2b - 1})`. -/
  hashKey : SK → Fin (2 * keyBits) → Bool
  /-- Hash evaluation `H(h_b, ..., h_{2b - 1} || m)` interpreted as a natural number. -/
  hashNonce : (Fin keyBits → Bool) → M → ℕ
  /-- Hash evaluation `H(R || pk || m)` interpreted as a natural number before reduction mod `ℓ`. -/
  hashChal : E → E → M → ℕ

namespace EdDSAConfig

variable {E : Type*} [AddCommGroup E] {SK M : Type*} (cfg : EdDSAConfig E SK M)

/-- `NeZero cfg.ℓ` derived from `cfg.order_pos`. -/
instance instNeZeroOrder : NeZero cfg.ℓ := ⟨Nat.ne_of_gt cfg.order_pos⟩

/-- `NeZero cfg.c` derived from `cfg.cofactor_pos`. -/
instance instNeZeroCofactor : NeZero cfg.c := ⟨Nat.ne_of_gt cfg.cofactor_pos⟩

/-- Secret signing scalar `s = clampScalar b (H(sk))` (`main.tex:123, 132`). -/
def secretScalar (sk : SK) : ℕ :=
  clampScalar cfg.keyBits (cfg.hashKey sk)

/-- Evaluation of `secretScalar` via `clampScalar` (`main.tex:123, 132`). -/
theorem secretScalar_eq_clampScalar (sk : SK) :
    cfg.secretScalar sk = clampScalar cfg.keyBits (cfg.hashKey sk) := by rfl

/-- Public key derivation `pk = s • G` (`main.tex:123`). -/
def derivePublicKey (sk : SK) : E :=
  cfg.secretScalar sk • cfg.basePoint

/-- The derived public key equals `cfg.secretScalar sk • cfg.basePoint` (`main.tex:123`). -/
theorem derivePublicKey_eq_smul (sk : SK) :
    cfg.derivePublicKey sk = cfg.secretScalar sk • cfg.basePoint := by rfl

/-- Deterministic nonce scalar `r = H(h_b, ..., h_{2b - 1} || m) mod ℓ` (`main.tex:133`). -/
def nonceScalar (sk : SK) (m : M) : ℕ :=
  cfg.hashNonce (upperHalfBits (cfg.hashKey sk)) m % cfg.ℓ

/-- Evaluation of `nonceScalar` via `hashNonce` (`main.tex:133`). -/
theorem nonceScalar_eq_mod (sk : SK) (m : M) :
    cfg.nonceScalar sk m = cfg.hashNonce (upperHalfBits (cfg.hashKey sk)) m % cfg.ℓ := by rfl

/-- Raw challenge digest `H(R || pk || m)` (`main.tex:135, 158`). -/
def challenge (R pk : E) (m : M) : ℕ :=
  cfg.hashChal R pk m

/-- Evaluation of `challenge` via `hashChal` (`main.tex:135, 158`). -/
theorem challenge_eq_hashChal (R pk : E) (m : M) :
    cfg.challenge R pk m = cfg.hashChal R pk m := by rfl

/-- Scalar multiplication of `cfg.basePoint` depends only on the scalar modulo `cfg.ℓ`. -/
theorem mod_order_smul_basePoint (n : ℕ) : (n % cfg.ℓ) • cfg.basePoint = n • cfg.basePoint := by
  have hdiv : n = cfg.ℓ * (n / cfg.ℓ) + n % cfg.ℓ := (Nat.div_add_mod n cfg.ℓ).symm
  conv_rhs => rw [hdiv, add_nsmul, mul_comm, mul_nsmul', cfg.order_smul_basePoint, smul_zero,
    zero_add]

/-- Scalar multiplication of `cfg.basePoint` agrees for congruent scalars modulo `cfg.ℓ`. -/
theorem smul_basePoint_eq_of_zmod_eq {a b : ℕ} (h : (a : ZMod cfg.ℓ) = (b : ZMod cfg.ℓ)) :
    a • cfg.basePoint = b • cfg.basePoint := by
  have hmod : a % cfg.ℓ = b % cfg.ℓ := by
    have ha : (a : ZMod cfg.ℓ).val = a % cfg.ℓ := ZMod.val_natCast (n := cfg.ℓ) a
    have hb : (b : ZMod cfg.ℓ).val = b % cfg.ℓ := ZMod.val_natCast (n := cfg.ℓ) b
    rw [← ha, ← hb, h]
  rw [← cfg.mod_order_smul_basePoint a, ← cfg.mod_order_smul_basePoint b, hmod]

/-! ### Algorithm 1: EdDSA Signing (`alg:sign`, `main.tex:125-137`) -/

/-- **Algorithm 1 (`alg:sign`, `main.tex:125-137`)**: EdDSA signing taking `(m, sk, pk)` and
returning `(R, S)` with `R = r • G` and `S = (r + H(R || pk || m) * s) mod ℓ`. -/
def sign (m : M) (sk : SK) (pk : E) : EdDSASignature E :=
  let r := cfg.nonceScalar sk m
  let R := r • cfg.basePoint
  let s := cfg.secretScalar sk
  ⟨R, (r + cfg.challenge R pk m * s) % cfg.ℓ⟩

/-- The `R`-component of `cfg.sign m sk pk` equals `cfg.nonceScalar sk m • cfg.basePoint`. -/
@[simp] theorem sign_R (m : M) (sk : SK) (pk : E) :
    (cfg.sign m sk pk).R = cfg.nonceScalar sk m • cfg.basePoint := by rfl

/-- The `S`-component of `cfg.sign m sk pk`. -/
@[simp] theorem sign_S (m : M) (sk : SK) (pk : E) :
    (cfg.sign m sk pk).S =
      (cfg.nonceScalar sk m + cfg.challenge (cfg.sign m sk pk).R pk m * cfg.secretScalar sk) %
        cfg.ℓ := by rfl

/-- **Same-`R` invariance (`main.tex:173, 181`)**: the curve point `R` produced by Algorithm 1
depends only on `(m, sk)` and is independent of the supplied public key `pk`. -/
theorem sign_R_independent_of_pk (m : M) (sk : SK) (pk₁ pk₂ : E) :
    (cfg.sign m sk pk₁).R = (cfg.sign m sk pk₂).R := by
  simp only [sign_R]

/-- **Determinism (`main.tex:139`)**: Algorithm 1 always produces the same signature on equal
inputs. -/
theorem sign_deterministic {m₁ m₂ : M} {sk₁ sk₂ : SK} {pk₁ pk₂ : E}
    (hm : m₁ = m₂) (hsk : sk₁ = sk₂) (hpk : pk₁ = pk₂) :
    cfg.sign m₁ sk₁ pk₁ = cfg.sign m₂ sk₂ pk₂ := by
  subst hm; subst hsk; subst hpk; rfl

/-- Algorithm 1 always returns `S < ℓ` (canonical scalar range `{0, ..., ℓ - 1}`). -/
theorem sign_S_lt (m : M) (sk : SK) (pk : E) : (cfg.sign m sk pk).S < cfg.ℓ :=
  Nat.mod_lt _ cfg.order_pos

/-- Modular equation for `S` in `ZMod ℓ` (`main.tex:135, 184`). -/
theorem sign_S_cast_zmod (m : M) (sk : SK) (pk : E) :
    ((cfg.sign m sk pk).S : ZMod cfg.ℓ) =
      (cfg.nonceScalar sk m : ZMod cfg.ℓ) +
        (cfg.challenge (cfg.sign m sk pk).R pk m : ZMod cfg.ℓ) *
          (cfg.secretScalar sk : ZMod cfg.ℓ) := by
  simp only [sign_S, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]

/-! ### Algorithm 2: EdDSA Verification (`alg:vrfy`, `main.tex:149-160`) -/

/-- Cofactored EdDSA verification equation (`main.tex:158`):
`c • (S • G) = c • R + c • (H(R || pk || m) • pk)` with separate cofactor multiplication
(`main.tex:164`). -/
@[expose] def verifyEqCofactored (m : M) (sig : EdDSASignature E) (pk : E) : Prop :=
  cfg.c • (sig.S • cfg.basePoint) =
    cfg.c • sig.R + cfg.c • (cfg.challenge sig.R pk m • pk)

/-- Characterization of `cfg.verifyEqCofactored m sig pk` (`main.tex:158`). -/
theorem verifyEqCofactored_iff (m : M) (sig : EdDSASignature E) (pk : E) :
    cfg.verifyEqCofactored m sig pk ↔
      cfg.c • (sig.S • cfg.basePoint) =
        cfg.c • sig.R + cfg.c • (cfg.challenge sig.R pk m • pk) :=
  Iff.rfl

/-- Decidability of `cfg.verifyEqCofactored m sig pk` when `E` has decidable equality. -/
instance instDecidableVerifyEqCofactored [DecidableEq E] (m : M) (sig : EdDSASignature E) (pk : E) :
    Decidable (cfg.verifyEqCofactored m sig pk) :=
  inferInstanceAs (Decidable (_ = _))

/-- **Algorithm 2 (`alg:vrfy`, `main.tex:149-160`)**: cofactored EdDSA signature verification
checking canonical scalar range `S < ℓ`, the non-small-order check `c • pk ≠ 0` (excluding
`c`-torsion public keys for SBS security), and the cofactored verification equation. -/
def verify [DecidableEq E] (m : M) (sig : EdDSASignature E) (pk : E) : Bool :=
  decide (sig.S < cfg.ℓ ∧ cfg.c • pk ≠ 0 ∧ cfg.verifyEqCofactored m sig pk)

/-- Characterization of `cfg.verify m sig pk = true`. -/
theorem verify_eq_true_iff [DecidableEq E] (m : M) (sig : EdDSASignature E) (pk : E) :
    cfg.verify m sig pk = true ↔
      sig.S < cfg.ℓ ∧ cfg.c • pk ≠ 0 ∧ cfg.verifyEqCofactored m sig pk := by
  simp only [verify, decide_eq_true_eq]

/-- Honest signatures from Algorithm 1 satisfy the cofactored verification equation
(`main.tex:158`). -/
theorem verifyEqCofactored_sign (m : M) (sk : SK) :
    cfg.verifyEqCofactored m (cfg.sign m sk (cfg.derivePublicKey sk)) (cfg.derivePublicKey sk) := by
  unfold verifyEqCofactored
  simp only [sign_S, sign_R, derivePublicKey]
  rw [cfg.mod_order_smul_basePoint, add_nsmul, mul_nsmul', smul_add]

/-- **Completeness of Algorithm 1 and Algorithm 2 (`main.tex:145-160`)**: an honest signature under
a non-small-order derived public key `pk = s • G` always passes verification. -/
theorem verify_sign_eq_true [DecidableEq E] (m : M) (sk : SK)
    (hpk : cfg.c • cfg.derivePublicKey sk ≠ 0) :
    cfg.verify m (cfg.sign m sk (cfg.derivePublicKey sk)) (cfg.derivePublicKey sk) = true :=
  (cfg.verify_eq_true_iff _ _ _).mpr ⟨cfg.sign_S_lt m sk _, hpk, cfg.verifyEqCofactored_sign m sk⟩

/-- When `addOrderOf G = ℓ` and `gcd(c, ℓ) = 1`, a derived public key `pk = s • G` passes the
non-small-order check `c • pk ≠ 0` iff `¬ (ℓ ∣ s)`. -/
theorem cofactor_smul_derivePublicKey_ne_zero_iff
    (hord : addOrderOf cfg.basePoint = cfg.ℓ) (hcop : Nat.Coprime cfg.c cfg.ℓ) (sk : SK) :
    cfg.c • cfg.derivePublicKey sk ≠ 0 ↔ ¬ (cfg.ℓ ∣ cfg.secretScalar sk) := by
  unfold derivePublicKey
  rw [← mul_nsmul', ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord]
  exact not_congr hcop.symm.dvd_mul_left

/-! ### Malleability Without `S < ℓ` (`main.tex:147`) and Uniqueness With `S < ℓ` -/

/-- **Scalar malleability without range check (`main.tex:147`)**: shifting `S` by any multiple
`n * ℓ` preserves the cofactored verification equation, violating SUF-CMA unless `S < ℓ` is
checked. -/
theorem verifyEqCofactored_add_mul_order (m : M) (sig : EdDSASignature E) (pk : E) (n : ℕ) :
    cfg.verifyEqCofactored m ⟨sig.R, sig.S + n * cfg.ℓ⟩ pk ↔
      cfg.verifyEqCofactored m sig pk := by
  unfold verifyEqCofactored
  have hshift : (sig.S + n * cfg.ℓ) • cfg.basePoint = sig.S • cfg.basePoint := by
    rw [add_nsmul, mul_nsmul', cfg.order_smul_basePoint, smul_zero, add_zero]
  simp only [hshift]

/-- With the range check `S < ℓ` enforced, under `addOrderOf G = ℓ` and `gcd(c, ℓ) = 1`, a
verified signature's scalar `S` is uniquely determined by `(m, R, pk)`. -/
theorem verify_S_unique [DecidableEq E]
    (hord : addOrderOf cfg.basePoint = cfg.ℓ) (hcop : Nat.Coprime cfg.c cfg.ℓ)
    {m : M} {R pk : E} {S₁ S₂ : ℕ}
    (h₁ : cfg.verify m ⟨R, S₁⟩ pk = true) (h₂ : cfg.verify m ⟨R, S₂⟩ pk = true) :
    S₁ = S₂ := by
  obtain ⟨hS₁, _, heq₁⟩ := (cfg.verify_eq_true_iff _ _ _).mp h₁
  obtain ⟨hS₂, _, heq₂⟩ := (cfg.verify_eq_true_iff _ _ _).mp h₂
  have hstep : ∀ {a b : ℕ}, a < cfg.ℓ → b ≤ a →
      cfg.c • (a • cfg.basePoint) = cfg.c • (b • cfg.basePoint) → a = b := by
    intro a b ha hba hab
    have hsum : (cfg.c * (a - b)) • cfg.basePoint + (cfg.c * b) • cfg.basePoint =
        (cfg.c * b) • cfg.basePoint := by
      rw [← add_nsmul, ← mul_add, Nat.sub_add_cancel hba, mul_nsmul', mul_nsmul', hab]
    have hzero : (cfg.c * (a - b)) • cfg.basePoint = 0 :=
      add_right_cancel (by simpa only [zero_add] using hsum)
    have hdvd : cfg.ℓ ∣ cfg.c * (a - b) := by
      rw [← hord, addOrderOf_dvd_iff_nsmul_eq_zero]
      exact hzero
    have hdvd' : cfg.ℓ ∣ a - b := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hsub0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
    omega
  rcases le_total S₁ S₂ with hle | hle
  · exact (hstep hS₂ hle (heq₂.trans heq₁.symm)).symm
  · exact hstep hS₁ hle (heq₁.trans heq₂.symm)

/-! ### Small-Order Public Key Vulnerability and SBS Protection (`main.tex:162`) -/

/-- **Small-order public key attack without Step 3 (`main.tex:162`)**: if `pk` is a `c`-torsion
point (`c • pk = 0`), then any signature `(R, S)` with `R = S • G` satisfies the cofactored
verification equation for *every* message `m`, breaking Strongly Binding Signatures (SBS). -/
theorem smallOrder_verifyEqCofactored_any_message {pk : E} (hsmall : cfg.c • pk = 0)
    (S : ℕ) (m : M) :
    cfg.verifyEqCofactored m ⟨S • cfg.basePoint, S⟩ pk := by
  unfold verifyEqCofactored
  have hterm : cfg.c • (cfg.challenge (S • cfg.basePoint) pk m • pk) = 0 := by
    rw [← mul_nsmul', mul_comm, mul_nsmul', hsmall, smul_zero]
  rw [hterm, add_zero]

/-- **SBS protection in Algorithm 2 (`main.tex:157, 162`)**: Algorithm 2 rejects every small-order
public key (`c • pk = 0`), blocking the small-order multi-message forgery. -/
theorem verify_eq_false_of_smallOrder [DecidableEq E] {pk : E} (hsmall : cfg.c • pk = 0)
    (m : M) (sig : EdDSASignature E) :
    cfg.verify m sig pk = false := by
  simp only [verify, decide_eq_false_iff_not]
  rintro ⟨_, hne, _⟩
  exact hne hsmall

/-! ### Cofactored vs. Cofactorless Verification (`main.tex:164`) -/

/-- Cofactorless verification equation without reducing `H(R || pk || m)` modulo `ℓ`
(`main.tex:164`). -/
def verifyEqCofactorlessRaw (m : M) (sig : EdDSASignature E) (pk : E) : Prop :=
  sig.S • cfg.basePoint = sig.R + cfg.challenge sig.R pk m • pk

/-- Cofactorless verification equation reducing `H(R || pk || m)` to `[0, ℓ)` before scalar
multiplication (`main.tex:164`). -/
def verifyEqCofactorlessReduced (m : M) (sig : EdDSASignature E) (pk : E) : Prop :=
  sig.S • cfg.basePoint = sig.R + (cfg.challenge sig.R pk m % cfg.ℓ) • pk

/-- Faulty cofactored verification that reduces `c * H(R || pk || m)` modulo `ℓ` before
multiplying `pk` instead of multiplying by `c` separately (`main.tex:164`). -/
def verifyEqCofactoredBadOrder (m : M) (sig : EdDSASignature E) (pk : E) : Prop :=
  cfg.c • (sig.S • cfg.basePoint) =
    cfg.c • sig.R + ((cfg.c * cfg.challenge sig.R pk m) % cfg.ℓ) • pk

/-- On prime-order (or `ℓ`-torsion) public keys (`ℓ • pk = 0`), raw and reduced cofactorless
verification always agree (`main.tex:164`). -/
theorem verifyEqCofactorless_agree_of_order_smul {pk : E} (hpk : cfg.ℓ • pk = 0)
    (m : M) (sig : EdDSASignature E) :
    cfg.verifyEqCofactorlessRaw m sig pk ↔ cfg.verifyEqCofactorlessReduced m sig pk := by
  unfold verifyEqCofactorlessRaw verifyEqCofactorlessReduced
  have hmod : (cfg.challenge sig.R pk m % cfg.ℓ) • pk = cfg.challenge sig.R pk m • pk := by
    have hdiv := (Nat.div_add_mod (cfg.challenge sig.R pk m) cfg.ℓ).symm
    conv_rhs => rw [hdiv, add_nsmul, mul_comm, mul_nsmul', hpk, smul_zero, zero_add]
  rw [hmod]

/-- On a mixed-order public key `pk` (in `E ≃+ ZMod ℓ × ZMod c`), raw and reduced cofactorless
verification disagree whenever `((H : ZMod c) - ((H % ℓ : ℕ) : ZMod c)) * D.torsionCoord pk ≠ 0`
(`main.tex:164`). -/
theorem verifyEqCofactorless_disagree_of_mixedOrder
    (D : GroupDecomposition E cfg.ℓ cfg.c)
    {m : M} {sig : EdDSASignature E} {pk : E}
    (hne : ((cfg.challenge sig.R pk m : ZMod cfg.c) -
        ((cfg.challenge sig.R pk m % cfg.ℓ : ℕ) : ZMod cfg.c)) * D.torsionCoord pk ≠ 0) :
    ¬ (cfg.verifyEqCofactorlessRaw m sig pk ∧ cfg.verifyEqCofactorlessReduced m sig pk) := by
  rintro ⟨hraw, hred⟩
  have heq : cfg.challenge sig.R pk m • pk = (cfg.challenge sig.R pk m % cfg.ℓ) • pk :=
    add_left_cancel (hraw.symm.trans hred)
  have ht : (cfg.challenge sig.R pk m : ZMod cfg.c) * D.torsionCoord pk =
      ((cfg.challenge sig.R pk m % cfg.ℓ : ℕ) : ZMod cfg.c) * D.torsionCoord pk := by
    have h := congrArg D.torsionCoord heq
    simpa only [GroupDecomposition.torsionCoord_nsmul] using h
  apply hne
  rw [sub_mul, ht, sub_self]

/-- Proper cofactored verification (with separate multiplication by `c`) clears any `c`-torsion
component `T` added to `pk` (`main.tex:164`). -/
theorem verifyEqCofactored_add_torsion {T : E} (hT : cfg.c • T = 0)
    (k : ℕ) (pk : E) :
    cfg.c • (k • (pk + T)) = cfg.c • (k • pk) := by
  have h1 : cfg.c • (k • T) = 0 := by
    rw [← mul_nsmul', mul_comm, mul_nsmul', hT, smul_zero]
  rw [smul_add, smul_add, h1, add_zero]

/-- Faulty cofactored verification (reducing `c * H` modulo `ℓ` before multiplying `pk`) fails to
clear a torsion perturbation `T` whenever `((c * H) % ℓ) • T ≠ 0` (`main.tex:164`). -/
theorem verifyEqCofactoredBadOrder_fails_clear
    {T : E} {m : M} {sig : EdDSASignature E} {pk : E}
    (hne : ((cfg.c * cfg.challenge sig.R pk m) % cfg.ℓ) • T ≠ 0) :
    ((cfg.c * cfg.challenge sig.R pk m) % cfg.ℓ) • (pk + T) ≠
      ((cfg.c * cfg.challenge sig.R pk m) % cfg.ℓ) • pk := by
  intro heq
  rw [smul_add] at heq
  exact hne (add_left_cancel (by simpa only [add_zero] using heq))

end EdDSAConfig

/-! ### Formalization Notes on Algorithm 2 (`main.tex:156, 157`) -/

/-- Formalization Note (`main.tex:157`): Algorithm 2 line 3 literally writes
`if pk = t · T_c for ∀ t ∈ {0, ..., c - 1} and ∀ T_c ∈ E_{a,d} return 0`. Whenever `2 ≤ c` and
`E` has any nonzero point, that universally quantified condition is false for *every* `pk : E`
(since `0 • T ≠ 1 • T` for `T ≠ 0`), so it would never reject any small-order key. The intended
condition (`main.tex:162`) is the existential check `∃ t : Fin c, pk = t.val • T_c` (equivalent
to `c • pk = 0` when `gcd(c, ℓ) = 1`; see
`GroupDecomposition.isSmallOrder_iff_cofactor_smul_eq_zero`). -/
theorem not_literal_alg2_smallOrder_check {E : Type*} [AddCommGroup E] {c : ℕ}
    (hc : 2 ≤ c) {T : E} (hT : T ≠ 0) (pk : E) :
    ¬ (∀ t : Fin c, ∀ Q : E, pk = t.val • Q) := by
  intro h
  have h0 : pk = (0 : ℕ) • T := h ⟨0, by omega⟩ T
  have h1 : pk = (1 : ℕ) • T := h ⟨1, by omega⟩ T
  rw [zero_nsmul] at h0
  rw [one_nsmul] at h1
  exact hT (h1.symm.trans h0)

/-- RFC 8032 Ed25519 subgroup prime order
`ℓ = 2^252 + 27742317777372353535851937790883648493`. -/
def ed25519Order : ℕ := 2 ^ 252 + 27742317777372353535851937790883648493

/-- Canonical `y`-coordinate `4 / 5 mod (2^255 - 19)` of the RFC 8032 Ed25519 base point `G`. -/
def ed25519BasePointY : ZMod ed25519Prime :=
  4 * (5 : ZMod ed25519Prime)⁻¹

/-- Formalization Note (`main.tex:156` vs. `main.tex:141`): Algorithm 2 line 2 checks
`|pk| ≥ ℓ` and `|R| ≥ ℓ`, whereas canonical point encoding reduces the `y`-coordinate modulo the
field prime `p` (`main.tex:141`), not modulo the subgroup order `ℓ`. For Ed25519
(`p = 2^255 - 19`, `ℓ ≈ 2^252`), the canonical RFC 8032 base point `G` itself has
`y_G = 4 / 5 mod p ≥ ℓ` and would be rejected by the literal `≥ ℓ` check. -/
theorem ed25519Order_le_basePointY :
    ed25519Order ≤ ed25519BasePointY.val := by
  have hp_eq : ed25519Prime = 2 ^ 255 - 19 := ed25519Prime_eq
  have hp_pos : 0 < ed25519Prime := by
    rw [hp_eq]
    have : 19 < 2 ^ 255 := lt_of_lt_of_le (by norm_num : 19 < 2 ^ 5)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    omega
  have : NeZero ed25519Prime := ⟨Nat.ne_of_gt hp_pos⟩
  have h5_dvd : 5 ∣ ed25519Prime + 1 := by
    have h19 : 19 ≤ 2 ^ 255 := le_trans (by norm_num : 19 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    have hsub : ed25519Prime + 1 = 2 ^ 255 - 18 := by omega
    rw [hsub, ← ZMod.natCast_eq_zero_iff]
    have h18 : 18 ≤ 2 ^ 255 := by omega
    rw [Nat.cast_sub h18, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    have h2_4 : (2 : ZMod 5) ^ 4 = 1 := by decide
    rw [show (255 : ℕ) = 4 * 63 + 3 by rfl, pow_add, pow_mul, h2_4, one_pow, one_mul]
    decide
  set q : ℕ := (ed25519Prime + 1) / 5
  have h5q : 5 * q = ed25519Prime + 1 := Nat.mul_div_cancel' h5_dvd
  have h5_inv : (5 : ZMod ed25519Prime)⁻¹ = (q : ZMod ed25519Prime) := by
    have hmul : (5 : ZMod ed25519Prime) * (q : ZMod ed25519Prime) = 1 := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, h5q, Nat.cast_add, ZMod.natCast_self, zero_add,
        Nat.cast_one]
    have hu : IsUnit (5 : ZMod ed25519Prime) := isUnit_iff_exists_inv.mpr ⟨q, hmul⟩
    exact hu.mul_left_cancel (by rw [ZMod.mul_inv_of_unit _ hu, hmul])
  have hy_eq : ed25519BasePointY = ((4 * q : ℕ) : ZMod ed25519Prime) := by
    unfold ed25519BasePointY
    rw [h5_inv, Nat.cast_mul, Nat.cast_ofNat]
  have h4q_lt : 4 * q < ed25519Prime := by
    have hp4 : 4 < ed25519Prime := by
      rw [hp_eq]
      have : 23 < 2 ^ 255 := lt_of_lt_of_le (by norm_num : 23 < 2 ^ 5)
        (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      omega
    omega
  rw [hy_eq, ZMod.val_natCast_of_lt h4q_lt]
  have hord_lt : ed25519Order < 2 ^ 253 := by
    unfold ed25519Order
    have htail : 27742317777372353535851937790883648493 < 2 ^ 252 := by norm_num
    have h253 : 2 ^ 252 + 2 ^ 252 = 2 ^ 253 := by rw [← two_mul, ← pow_succ']
    omega
  have h5ord_lt : 5 * ed25519Order < 4 * ed25519Prime + 4 := by
    have h255 : 2 ^ 255 = 4 * 2 ^ 253 := by
      rw [show (255 : ℕ) = 2 + 253 by rfl, pow_add]; norm_num
    have h19 : 19 ≤ 4 * 2 ^ 253 := by
      have : 19 ≤ 2 ^ 253 := le_trans (by norm_num : 19 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      omega
    have h253_gt : 100 < 2 ^ 253 := lt_of_lt_of_le (by norm_num : 100 < 2 ^ 7)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    omega
  omega

end Papers.arxiv_2308_15009
