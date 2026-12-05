module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Huang, "Privacy-Preserving Online
   Sharing Charging Pile Scheme with Different Needs Matching", arXiv:2301.13511,
   https://arxiv.org/abs/2301.13511, DOI: https://doi.org/10.5121/csit.2023.130212. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_13511.Paillier
import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Foundations.Data.ZMod.CRTUnits
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CRT-Accelerated Paillier Decryption (Sections 2.3, 3.4, 4.2)

Formalizes the Chinese Remainder Theorem (CRT) optimization of Paillier decryption in
Sections 2.3, 3.4 (Equations (10)–(18)), and 4.2 (Equation (25)) of Zhiyu Huang,
*Privacy-Preserving Online Sharing Charging Pile Scheme with Different Needs Matching*
(`arXiv:2301.13511`), built on `Mathlib`'s `ZMod.chineseRemainder`,
`CslibFrontier.Foundations.Data.ZMod.CRTUnits`, and `Papers.arxiv_2301_13511.Paillier`
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2301_13511.PaillierKey.hp`, `Papers.arxiv_2301_13511.PaillierKey.hq`:
  CRT decryption precomputation constants `h_p, h_q` (Eqs. (10)–(11)).
* `Papers.arxiv_2301_13511.PaillierKey.decryptModP`,
  `Papers.arxiv_2301_13511.PaillierKey.decryptModQ`: prime-modulus partial decryptions
  `m_p, m_q` (Eqs. (12)–(13)).
* `Papers.arxiv_2301_13511.crtDirect`, `Papers.arxiv_2301_13511.crtGarner`,
  `Papers.arxiv_2301_13511.crtGarnerNat`: CRT reconstruction formulas (Eqs. (15)–(16), (25))
  and canonical natural-number Garner lift in `[0, p * q)`.
* `Papers.arxiv_2301_13511.PaillierKey.crtDecrypt`: full CRT-accelerated Paillier decryption
  (Eqs. (14)–(16)).

## Main results

* `Papers.arxiv_2301_13511.PaillierKey.isUnit_lp_g`,
  `Papers.arxiv_2301_13511.PaillierKey.isUnit_lq_g`: Section 2.1 `KeyGen` validity guarantees
  invertibility of `L_p(g ^ (p - 1) mod p ^ 2)` modulo `p` and `L_q(g ^ (q - 1) mod q ^ 2)`
  modulo `q`.
* `Papers.arxiv_2301_13511.crt_bezout_mod_mul`,
  `Papers.arxiv_2301_13511.crtDirect_eq_crtGarner`,
  `Papers.arxiv_2301_13511.crtGarner_eq_chineseRemainder_symm`: equivalence of Equations (15),
  (16), (25), and Mathlib's `ZMod.chineseRemainder`.
* `Papers.arxiv_2301_13511.PaillierKey.crtDecrypt_eq_decrypt`: pointwise equivalence of CRT
  decryption and standard Paillier decryption on all units `(ZMod (n ^ 2))ˣ`.
* `Papers.arxiv_2301_13511.PaillierKey.crtDecrypt_encrypt`,
  `Papers.arxiv_2301_13511.PaillierKey.crtDecrypt_encrypt_mul`,
  `Papers.arxiv_2301_13511.PaillierKey.crtDecrypt_encrypt_div`: correctness of CRT decryption
  and homomorphic addition/subtraction (Eqs. (17)–(18), (25)).
* `Papers.arxiv_2301_13511.crt_naive_sum_counterexample`,
  `Papers.arxiv_2301_13511.crt_bezout_nat_counterexample`: public counterexamples documenting
  the prose remarks at Section 2.3 (line 92) and Section 3.4 (line 159).
-/

public section

namespace Papers.arxiv_2301_13511

open Cslib.Crypto.Paillier

/-! ### Prime-Modulus `L_p`, `L_q` and CRT Decryption Components (Eqs. (10)–(13)) -/

namespace PaillierKey

/-- Reduction homomorphism `(ZMod (n ^ 2))ˣ →* (ZMod (p ^ 2))ˣ` (Section 3.4). -/
@[expose] def modPSq (k : PaillierKey) : (ZMod (k.modulus ^ 2))ˣ →* (ZMod (k.p ^ 2))ˣ :=
  ZMod.unitsMap (pow_dvd_pow_of_dvd (dvd_mul_right k.p k.q) 2)

/-- Reduction homomorphism `(ZMod (n ^ 2))ˣ →* (ZMod (q ^ 2))ˣ` (Section 3.4). -/
@[expose] def modQSq (k : PaillierKey) : (ZMod (k.modulus ^ 2))ˣ →* (ZMod (k.q ^ 2))ˣ :=
  ZMod.unitsMap (pow_dvd_pow_of_dvd (dvd_mul_left k.q k.p) 2)

/-- The prime-modulus function `L_p(x) = (x - 1) / p` on `ZMod (p ^ 2)` (Section 3.4). -/
abbrev lp (k : PaillierKey) (x : ZMod (k.p ^ 2)) : ZMod k.p :=
  logOneAdd k.p x

/-- The prime-modulus function `L_q(x) = (x - 1) / q` on `ZMod (q ^ 2)` (Section 3.4). -/
abbrev lq (k : PaillierKey) (x : ZMod (k.q ^ 2)) : ZMod k.q :=
  logOneAdd k.q x

/-- Equation (10): `h_p = L_p(g ^ (p - 1) mod p ^ 2)⁻¹ mod p`. -/
@[expose] def hp (k : PaillierKey) : ZMod k.p :=
  (k.lp (((k.modPSq k.g) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)))⁻¹

/-- Equation (11): `h_q = L_q(g ^ (q - 1) mod q ^ 2)⁻¹ mod q`. -/
@[expose] def hq (k : PaillierKey) : ZMod k.q :=
  (k.lq (((k.modQSq k.g) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)))⁻¹

/-- Equation (12): `m_p = L_p(c ^ (p - 1) mod p ^ 2) * h_p mod p`. -/
@[expose] def decryptModP (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) : ZMod k.p :=
  k.lp (((k.modPSq c) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)) * k.hp

/-- Equation (13): `m_q = L_q(c ^ (q - 1) mod q ^ 2) * h_q mod q`. -/
@[expose] def decryptModQ (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) : ZMod k.q :=
  k.lq (((k.modQSq c) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)) * k.hq

/-- For any prime `r` and unit `u ∈ (ZMod (r ^ 2))ˣ`, `u ^ (r - 1)` lies in the `(1 + r)`-subgroup
and equals `oneAddPowHom r (.ofAdd (logOneAdd r (u ^ (r - 1))))`. -/
private theorem prime_pow_sub_one_eq_oneAddPowHom {r : ℕ} (hr : r.Prime)
    (u : (ZMod (r ^ 2))ˣ) :
    let : NeZero r := ⟨hr.ne_zero⟩
    u ^ (r - 1) = oneAddPowHom r
      (.ofAdd (logOneAdd r ((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)))) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  have hred : ZMod.unitsMap (dvd_pow_self r two_ne_zero) (u ^ (r - 1)) = 1 := by
    rw [map_pow, ← Nat.totient_prime hr]
    exact ZMod.pow_totient _
  have hcast : (((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)).val : ZMod r) = 1 := by
    have hval := congrArg Units.val hred
    rw [ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val] at hval
    exact hval
  have hmod : ((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)).val % r = 1 := by
    have h1 := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr.one_lt] at h1
    exact h1
  have hv_lt : ((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)).val < r ^ 2 := ZMod.val_lt _
  have hdiv : ((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)).val =
      1 + (((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)).val - 1) / r * r := by
    set v := ((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)).val
    have hdm := Nat.div_add_mod v r
    have hv_sub : v - 1 = r * (v / r) := by omega
    have hquot : (v - 1) / r = v / r := by
      rw [hv_sub, Nat.mul_div_right _ hr.pos]
    rw [hquot, mul_comm]
    omega
  have hquot_lt : (((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)).val - 1) / r < r := by
    have hmul : (((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)).val - 1) / r * r < r * r := by
      rw [← sq]; omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  ext
  simp only [oneAddPowHom_apply, toAdd_ofAdd, Units.val_pow_eq_pow_val, coe_oneAddUnit,
    ZMod.one_add_natCast_pow, logOneAdd]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa [Units.val_pow_eq_pow_val] using hquot_lt)]
  have hv_cast : ((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)) =
      (((u ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)).val : ZMod _) :=
    (ZMod.natCast_zmod_val _).symm
  conv_lhs => rw [← Units.val_pow_eq_pow_val, hv_cast, hdiv]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Units.val_pow_eq_pow_val]

/-- Compatibility between `L(c ^ λ)` modulo `n` and `L_r(c ^ (r - 1))` modulo a prime factor `r`
of `n = r * s`. -/
private theorem logL_cast_mul_factor_eq {n r s lam : ℕ} (hr : r.Prime) (hn : n = r * s)
    (h1lt : 1 < n) (hdvd_lam : r - 1 ∣ lam)
    (hpow_lam : ∀ u : (ZMod (n ^ 2))ˣ,
      let : NeZero n := ⟨by omega⟩
      u ^ lam = oneAddPowHom n (.ofAdd (logOneAdd n ((u ^ lam : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)))))
    (c : (ZMod (n ^ 2))ˣ) :
    let : NeZero r := ⟨hr.ne_zero⟩
    let hdvd_n : r ∣ n := hn ▸ dvd_mul_right r s
    let hdvd_sq : r ^ 2 ∣ n ^ 2 := pow_dvd_pow_of_dvd hdvd_n 2
    let cr : (ZMod (r ^ 2))ˣ := ZMod.unitsMap hdvd_sq c
    ZMod.castHom hdvd_n (ZMod r)
        (logOneAdd n ((c ^ lam : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2))) * (s : ZMod r) =
      logOneAdd r ((cr ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)) *
        ((lam / (r - 1) : ℕ) : ZMod r) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (n ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne n)⟩
  have : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  intro _ hdvd_n hdvd_sq cr
  set w : ZMod n := logOneAdd n ((c ^ lam : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2))
  set ur : ZMod r := logOneAdd r ((cr ^ (r - 1) : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2))
  set tr : ℕ := lam / (r - 1)
  have htr : (r - 1) * tr = lam := Nat.mul_div_cancel' hdvd_lam
  -- Express `cr ^ lam` in two ways inside `ZMod (r ^ 2)`.
  have h1 : ((cr ^ lam : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)) =
      1 + ((w.val * s : ℕ) : ZMod (r ^ 2)) * r := by
    have hc_lam : ((c ^ lam : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)) =
        1 + (w.val : ZMod (n ^ 2)) * n := by
      conv_lhs => rw [hpow_lam c]
      rw [oneAddPowHom_apply, toAdd_ofAdd, Units.val_pow_eq_pow_val, coe_oneAddUnit,
        ZMod.one_add_natCast_pow]
    have hmap := congrArg (ZMod.castHom hdvd_sq (ZMod (r ^ 2))) hc_lam
    have hlhs : ZMod.castHom hdvd_sq (ZMod (r ^ 2)) ((c ^ lam : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)) =
        ((cr ^ lam : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)) := by
      rw [← map_pow, ZMod.unitsMap_val, ZMod.castHom_apply]
    have hn_cast : (n : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) * (s : ZMod (r ^ 2)) := by
      rw [hn, Nat.cast_mul]
    rw [hlhs, map_add, map_one, map_mul, map_natCast, map_natCast, hn_cast] at hmap
    rw [hmap]
    push_cast
    ring
  have h2 : ((cr ^ lam : (ZMod (r ^ 2))ˣ) : ZMod (r ^ 2)) =
      1 + ((ur.val * tr : ℕ) : ZMod (r ^ 2)) * r := by
    have hcr := prime_pow_sub_one_eq_oneAddPowHom hr cr
    have hpow : cr ^ lam = oneAddPowHom r (.ofAdd ur) ^ tr := by
      rw [← htr, pow_mul, hcr]
    have hval := congrArg Units.val hpow
    rw [hval, Units.val_pow_eq_pow_val, oneAddPowHom_apply, toAdd_ofAdd,
      Units.val_pow_eq_pow_val, coe_oneAddUnit, ← pow_mul, ZMod.one_add_natCast_pow]
  have hlog := congrArg (logOneAdd r) (h1.symm.trans h2)
  rw [logOneAdd_one_add_natCast_mul hr.one_lt, logOneAdd_one_add_natCast_mul hr.one_lt,
    Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val] at hlog
  have hw_cast : (w.val : ZMod r) = ZMod.castHom hdvd_n (ZMod r) w := by
    conv_rhs => rw [← ZMod.natCast_zmod_val w]
    rw [map_natCast]
  rwa [hw_cast] at hlog

/-- Compatibility identity at prime factor `p`:
`(k.logL (c ^ λ) mod p) * q = k.lp (c ^ (p - 1)) * (λ / (p - 1))` in `ZMod p`. -/
theorem logL_cast_mul_q_eq_lp (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) :
    ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
        (k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
        (k.q : ZMod k.p) =
      k.lp (((k.modPSq c) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)) *
        ((k.lambda / (k.p - 1) : ℕ) : ZMod k.p) :=
  logL_cast_mul_factor_eq k.p_prime rfl k.one_lt_modulus
    (Nat.dvd_lcm_left (k.p - 1) (k.q - 1)) k.pow_lambda_eq_oneAddPowHom c

/-- Compatibility identity at prime factor `q`:
`(k.logL (c ^ λ) mod q) * p = k.lq (c ^ (q - 1)) * (λ / (q - 1))` in `ZMod q`. -/
theorem logL_cast_mul_p_eq_lq (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) :
    ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
        (k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
        (k.p : ZMod k.q) =
      k.lq (((k.modQSq c) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)) *
        ((k.lambda / (k.q - 1) : ℕ) : ZMod k.q) :=
  logL_cast_mul_factor_eq k.q_prime (mul_comm k.p k.q) k.one_lt_modulus
    (Nat.dvd_lcm_right (k.p - 1) (k.q - 1)) k.pow_lambda_eq_oneAddPowHom c

/-- The Section 2.1 `KeyGen` condition implies that `L_p(g ^ (p - 1) mod p ^ 2)` is a unit in
`ZMod p`, so `h_p` in Equation (10) is well-defined and invertible. -/
theorem isUnit_lp_g (k : PaillierKey) :
    IsUnit (k.lp (((k.modPSq k.g) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2))) := by
  have hcompat := k.logL_cast_mul_q_eq_lp k.g
  have hu1 : IsUnit (ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
      (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)))) :=
    k.g_valid.map (ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p))
  have hu2 : IsUnit (k.q : ZMod k.p) := (ZMod.isUnit_iff_coprime k.q k.p).mpr k.coprime_p_q.symm
  have hprod : IsUnit (k.lp (((k.modPSq k.g) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)) *
      ((k.lambda / (k.p - 1) : ℕ) : ZMod k.p)) := hcompat ▸ hu1.mul hu2
  exact isUnit_of_mul_isUnit_left hprod

/-- The Section 2.1 `KeyGen` condition implies that `L_q(g ^ (q - 1) mod q ^ 2)` is a unit in
`ZMod q`, so `h_q` in Equation (11) is well-defined and invertible. -/
theorem isUnit_lq_g (k : PaillierKey) :
    IsUnit (k.lq (((k.modQSq k.g) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2))) := by
  have hcompat := k.logL_cast_mul_p_eq_lq k.g
  have hu1 : IsUnit (ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
      (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2)))) :=
    k.g_valid.map (ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q))
  have hu2 : IsUnit (k.p : ZMod k.q) := (ZMod.isUnit_iff_coprime k.p k.q).mpr k.coprime_p_q
  have hprod : IsUnit (k.lq (((k.modQSq k.g) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)) *
      ((k.lambda / (k.q - 1) : ℕ) : ZMod k.q)) := hcompat ▸ hu1.mul hu2
  exact isUnit_of_mul_isUnit_left hprod

/-- **Equation (12) agrees with standard decryption modulo `p`** for every unit ciphertext
`c ∈ (ZMod (n ^ 2))ˣ`. -/
theorem decryptModP_eq_cast_decrypt (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) :
    k.decryptModP c = ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p) (k.decrypt c) := by
  have : Fact k.p.Prime := ⟨k.p_prime⟩
  have hc := k.logL_cast_mul_q_eq_lp c
  have hg := k.logL_cast_mul_q_eq_lp k.g
  have hq_ne : (k.q : ZMod k.p) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime k.q k.p).mpr k.coprime_p_q.symm).ne_zero
  have htp_ne : ((k.lambda / (k.p - 1) : ℕ) : ZMod k.p) ≠ 0 := by
    have hcop_tp : (k.lambda / (k.p - 1)).Coprime k.p :=
      (k.coprime_modulus_lambda.coprime_dvd_left (dvd_mul_right k.p k.q)).symm.coprime_dvd_left
        (Nat.div_dvd_of_dvd (Nat.dvd_lcm_left (k.p - 1) (k.q - 1)))
    exact ((ZMod.isUnit_iff_coprime _ _).mpr hcop_tp).ne_zero
  have hkp_ne : k.lp (((k.modPSq k.g) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)) ≠ 0 :=
    k.isUnit_lp_g.ne_zero
  have hwg_ne : ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
      (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) ≠ 0 :=
    (k.g_valid.map (ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p))).ne_zero
  have hmu_cast : ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p) k.mu =
      (ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
        (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))))⁻¹ := by
    have h1 := congrArg (ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)) k.logL_g_pow_lambda_mul_mu
    rw [map_mul, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  unfold decryptModP hp
  rw [k.decrypt_eq_logL_mul_mu, map_mul, hmu_cast]
  -- Clear denominators in the field `ZMod k.p`.
  apply mul_right_cancel₀ hkp_ne
  apply mul_right_cancel₀ hwg_ne
  apply mul_right_cancel₀ hq_ne
  apply mul_right_cancel₀ htp_ne
  calc k.lp (((k.modPSq c) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)) *
        (k.lp (((k.modPSq k.g) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)))⁻¹ *
        k.lp (((k.modPSq k.g) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)) *
        ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
          (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
        (k.q : ZMod k.p) * ((k.lambda / (k.p - 1) : ℕ) : ZMod k.p)
      = (k.lp (((k.modPSq c) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)) *
          ((k.lambda / (k.p - 1) : ℕ) : ZMod k.p)) *
        (ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
          (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
          (k.q : ZMod k.p)) := by
          rw [inv_mul_cancel_right₀ hkp_ne]; ring
    _ = (ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
          (k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
          (k.q : ZMod k.p)) *
        (k.lp (((k.modPSq k.g) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)) *
          ((k.lambda / (k.p - 1) : ℕ) : ZMod k.p)) := by rw [← hc, hg]
    _ = ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
          (k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
        (ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
          (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))))⁻¹ *
        k.lp (((k.modPSq k.g) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)) *
        ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
          (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
        (k.q : ZMod k.p) * ((k.lambda / (k.p - 1) : ℕ) : ZMod k.p) := by
          have hinv : (ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
              (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))))⁻¹ *
              ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
              (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) = 1 :=
            inv_mul_cancel₀ hwg_ne
          linear_combination -(ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p)
            (k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
            k.lp (((k.modPSq k.g) ^ (k.p - 1) : (ZMod (k.p ^ 2))ˣ) : ZMod (k.p ^ 2)) *
            (k.q : ZMod k.p) * ((k.lambda / (k.p - 1) : ℕ) : ZMod k.p)) * hinv

/-- **Equation (13) agrees with standard decryption modulo `q`** for every unit ciphertext
`c ∈ (ZMod (n ^ 2))ˣ`. -/
theorem decryptModQ_eq_cast_decrypt (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) :
    k.decryptModQ c = ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q) (k.decrypt c) := by
  have : Fact k.q.Prime := ⟨k.q_prime⟩
  have hc := k.logL_cast_mul_p_eq_lq c
  have hg := k.logL_cast_mul_p_eq_lq k.g
  have hp_ne : (k.p : ZMod k.q) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime k.p k.q).mpr k.coprime_p_q).ne_zero
  have htq_ne : ((k.lambda / (k.q - 1) : ℕ) : ZMod k.q) ≠ 0 := by
    have hcop_tq : (k.lambda / (k.q - 1)).Coprime k.q :=
      (k.coprime_modulus_lambda.coprime_dvd_left (dvd_mul_left k.q k.p)).symm.coprime_dvd_left
        (Nat.div_dvd_of_dvd (Nat.dvd_lcm_right (k.p - 1) (k.q - 1)))
    exact ((ZMod.isUnit_iff_coprime _ _).mpr hcop_tq).ne_zero
  have hkq_ne : k.lq (((k.modQSq k.g) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)) ≠ 0 :=
    k.isUnit_lq_g.ne_zero
  have hwg_ne : ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
      (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) ≠ 0 :=
    (k.g_valid.map (ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q))).ne_zero
  have hmu_cast : ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q) k.mu =
      (ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
        (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))))⁻¹ := by
    have h1 := congrArg (ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)) k.logL_g_pow_lambda_mul_mu
    rw [map_mul, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  unfold decryptModQ hq
  rw [k.decrypt_eq_logL_mul_mu, map_mul, hmu_cast]
  apply mul_right_cancel₀ hkq_ne
  apply mul_right_cancel₀ hwg_ne
  apply mul_right_cancel₀ hp_ne
  apply mul_right_cancel₀ htq_ne
  calc k.lq (((k.modQSq c) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)) *
        (k.lq (((k.modQSq k.g) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)))⁻¹ *
        k.lq (((k.modQSq k.g) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)) *
        ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
          (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
        (k.p : ZMod k.q) * ((k.lambda / (k.q - 1) : ℕ) : ZMod k.q)
      = (k.lq (((k.modQSq c) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)) *
          ((k.lambda / (k.q - 1) : ℕ) : ZMod k.q)) *
        (ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
          (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
          (k.p : ZMod k.q)) := by
          rw [inv_mul_cancel_right₀ hkq_ne]; ring
    _ = (ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
          (k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
          (k.p : ZMod k.q)) *
        (k.lq (((k.modQSq k.g) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)) *
          ((k.lambda / (k.q - 1) : ℕ) : ZMod k.q)) := by rw [← hc, hg]
    _ = ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
          (k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
        (ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
          (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))))⁻¹ *
        k.lq (((k.modQSq k.g) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)) *
        ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
          (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
        (k.p : ZMod k.q) * ((k.lambda / (k.q - 1) : ℕ) : ZMod k.q) := by
          have hinv : (ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
              (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))))⁻¹ *
              ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
              (k.logL ((k.g ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) = 1 :=
            inv_mul_cancel₀ hwg_ne
          linear_combination -(ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q)
            (k.logL ((c ^ k.lambda : (ZMod (k.modulus ^ 2))ˣ) : ZMod (k.modulus ^ 2))) *
            k.lq (((k.modQSq k.g) ^ (k.q - 1) : (ZMod (k.q ^ 2))ˣ) : ZMod (k.q ^ 2)) *
            (k.p : ZMod k.q) * ((k.lambda / (k.q - 1) : ℕ) : ZMod k.q)) * hinv

/-- Equation (12) on an honest ciphertext: `m_p = m mod p`. -/
theorem decryptModP_encrypt (k : PaillierKey) (m : ZMod k.modulus) (r : (ZMod k.modulus)ˣ) :
    k.decryptModP (k.encrypt m r) = ZMod.castHom (dvd_mul_right k.p k.q) (ZMod k.p) m := by
  rw [k.decryptModP_eq_cast_decrypt, k.decrypt_encrypt]

/-- Equation (13) on an honest ciphertext: `m_q = m mod q`. -/
theorem decryptModQ_encrypt (k : PaillierKey) (m : ZMod k.modulus) (r : (ZMod k.modulus)ˣ) :
    k.decryptModQ (k.encrypt m r) = ZMod.castHom (dvd_mul_left k.q k.p) (ZMod k.q) m := by
  rw [k.decryptModQ_eq_cast_decrypt, k.decrypt_encrypt]

end PaillierKey

/-! ### CRT Reconstruction Formulas (Eqs. (14)–(16), (25)) -/

/-- Direct CRT reconstruction formula (Eq. (15), taken modulo `p * q`):
`m_p * (q⁻¹ mod p) * q + m_q * (p⁻¹ mod q) * p` in `ZMod (p * q)`. -/
@[expose] def crtDirect (p q : ℕ) (mp : ZMod p) (mq : ZMod q) : ZMod (p * q) :=
  (mp.val : ZMod (p * q)) * ((q : ZMod p)⁻¹.val : ZMod (p * q)) * q +
    (mq.val : ZMod (p * q)) * ((p : ZMod q)⁻¹.val : ZMod (p * q)) * p

/-- Garner's CRT reconstruction formula (Eq. (16) and Eq. (25), taken modulo `p * q`):
`m_p + (m_q - m_p) * (p⁻¹ mod q) * p` in `ZMod (p * q)`. -/
@[expose] def crtGarner (p q : ℕ) (mp : ZMod p) (mq : ZMod q) : ZMod (p * q) :=
  (mp.val : ZMod (p * q)) +
    ((mq.val : ZMod (p * q)) - (mp.val : ZMod (p * q))) *
      ((p : ZMod q)⁻¹.val : ZMod (p * q)) * p

/-- Canonical natural-number Garner reconstruction landing directly in `[0, p * q)`:
`m_p + ((m_q - m_p) * p⁻¹ mod q) * p`. -/
@[expose] def crtGarnerNat (p q : ℕ) (mp : ZMod p) (mq : ZMod q) : ℕ :=
  mp.val + ((mq - (mp.val : ZMod q)) * (p : ZMod q)⁻¹).val * p

/-- Auxiliary bridge: `ZMod.chineseRemainder` acts by the two canonical reduction homomorphisms. -/
private theorem chineseRemainder_eq_pair {p q : ℕ} [NeZero p] [NeZero q]
    (hcop : p.Coprime q) (z : ZMod (p * q)) :
    ZMod.chineseRemainder hcop z =
      (ZMod.castHom (dvd_mul_right p q) (ZMod p) z,
        ZMod.castHom (dvd_mul_left q p) (ZMod q) z) := by
  have : NeZero (p * q) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
  have hz : z = (z.val : ZMod (p * q)) := (ZMod.natCast_zmod_val z).symm
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  simp only [map_natCast]
  rfl

/-- **Modular Bézout identity (Section 3.4, line 159, stated modulo `p * q`)**: for coprime
positive `p, q`, `(q⁻¹ mod p) * q + (p⁻¹ mod q) * p = 1` in `ZMod (p * q)`. -/
theorem crt_bezout_mod_mul {p q : ℕ} [NeZero p] [NeZero q] (hcop : p.Coprime q) :
    ((q : ZMod p)⁻¹.val : ZMod (p * q)) * q + ((p : ZMod q)⁻¹.val : ZMod (p * q)) * p = 1 := by
  apply (ZMod.chineseRemainder hcop).injective
  rw [map_one, chineseRemainder_eq_pair]
  refine Prod.ext ?_ ?_
  · have hq_inv : (q : ZMod p)⁻¹ * (q : ZMod p) = 1 := by
      rw [mul_comm]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime q p).mpr hcop.symm)
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero,
      add_zero, hq_inv]
    rfl
  · have hp_inv : (p : ZMod q)⁻¹ * (p : ZMod q) = 1 := by
      rw [mul_comm]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p q).mpr hcop)
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero,
      zero_add, hp_inv]
    rfl

/-- **Section 4.2, Equation (25)**: the direct CRT sum (Eq. (15)) equals Garner's formula
(Eq. (16)) in `ZMod (p * q)`. -/
theorem crtDirect_eq_crtGarner {p q : ℕ} [NeZero p] [NeZero q] (hcop : p.Coprime q)
    (mp : ZMod p) (mq : ZMod q) :
    crtDirect p q mp mq = crtGarner p q mp mq := by
  have hbez := crt_bezout_mod_mul hcop
  have hsub : ((q : ZMod p)⁻¹.val : ZMod (p * q)) * q =
      1 - ((p : ZMod q)⁻¹.val : ZMod (p * q)) * p :=
    eq_sub_of_add_eq hbez
  unfold crtDirect crtGarner
  rw [mul_assoc, hsub]
  ring

/-- The direct CRT formula (Eq. (15)) equals `(ZMod.chineseRemainder hcop).symm (mp, mq)`. -/
theorem crtDirect_eq_chineseRemainder_symm {p q : ℕ} [NeZero p] [NeZero q] (hcop : p.Coprime q)
    (mp : ZMod p) (mq : ZMod q) :
    crtDirect p q mp mq = (ZMod.chineseRemainder hcop).symm (mp, mq) := by
  apply (ZMod.chineseRemainder hcop).injective
  rw [RingEquiv.apply_symm_apply, chineseRemainder_eq_pair]
  refine Prod.ext ?_ ?_
  · have hq_inv : (q : ZMod p)⁻¹ * (q : ZMod p) = 1 := by
      rw [mul_comm]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime q p).mpr hcop.symm)
    unfold crtDirect
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero,
      add_zero, mul_assoc, hq_inv, mul_one]
  · have hp_inv : (p : ZMod q)⁻¹ * (p : ZMod q) = 1 := by
      rw [mul_comm]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p q).mpr hcop)
    unfold crtDirect
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero,
      zero_add, mul_assoc, hp_inv, mul_one]

/-- Garner's formula (Eq. (16) / (25)) equals `(ZMod.chineseRemainder hcop).symm (mp, mq)`. -/
theorem crtGarner_eq_chineseRemainder_symm {p q : ℕ} [NeZero p] [NeZero q] (hcop : p.Coprime q)
    (mp : ZMod p) (mq : ZMod q) :
    crtGarner p q mp mq = (ZMod.chineseRemainder hcop).symm (mp, mq) := by
  rw [← crtDirect_eq_crtGarner hcop, crtDirect_eq_chineseRemainder_symm hcop]

/-- Canonical range bound: `crtGarnerNat p q mp mq < p * q` for positive `p, q`. -/
theorem crtGarnerNat_lt {p q : ℕ} [NeZero p] [NeZero q] (mp : ZMod p) (mq : ZMod q) :
    crtGarnerNat p q mp mq < p * q := by
  have hp : mp.val < p := ZMod.val_lt mp
  have hu : ((mq - (mp.val : ZMod q)) * (p : ZMod q)⁻¹).val < q := ZMod.val_lt _
  unfold crtGarnerNat
  nlinarith

/-- Casting `crtGarnerNat p q mp mq` into `ZMod (p * q)` equals `crtGarner p q mp mq`. -/
theorem natCast_crtGarnerNat {p q : ℕ} [NeZero p] [NeZero q] (hcop : p.Coprime q)
    (mp : ZMod p) (mq : ZMod q) :
    (crtGarnerNat p q mp mq : ZMod (p * q)) = crtGarner p q mp mq := by
  rw [crtGarner_eq_chineseRemainder_symm hcop]
  apply (ZMod.chineseRemainder hcop).injective
  rw [RingEquiv.apply_symm_apply, chineseRemainder_eq_pair]
  refine Prod.ext ?_ ?_
  · unfold crtGarnerNat
    simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, mul_zero, add_zero]
  · have hp_inv : (p : ZMod q)⁻¹ * (p : ZMod q) = 1 := by
      rw [mul_comm]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p q).mpr hcop)
    unfold crtGarnerNat
    simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val]
    rw [mul_assoc, hp_inv, mul_one, add_sub_cancel]

/-! ### Full CRT-Accelerated Paillier Decryption (Eqs. (14)–(18), (25)) -/

namespace PaillierKey

/-- **CRT-accelerated Paillier decryption (Section 3.4, Equations (10)–(16))**: compute `m_p`
modulo `p`, `m_q` modulo `q`, and recombine via Garner's formula `crtGarner`. -/
@[expose] def crtDecrypt (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) : ZMod k.modulus :=
  crtGarner k.p k.q (k.decryptModP c) (k.decryptModQ c)

/-- **Pointwise equivalence of CRT decryption and standard Paillier decryption**: for every unit
ciphertext `c ∈ (ZMod (n ^ 2))ˣ`, `k.crtDecrypt c = k.decrypt c`. -/
theorem crtDecrypt_eq_decrypt (k : PaillierKey) (c : (ZMod (k.modulus ^ 2))ˣ) :
    k.crtDecrypt c = k.decrypt c := by
  unfold crtDecrypt
  rw [crtGarner_eq_chineseRemainder_symm k.coprime_p_q]
  apply (ZMod.chineseRemainder k.coprime_p_q).injective
  rw [RingEquiv.apply_symm_apply, chineseRemainder_eq_pair]
  exact Prod.ext (k.decryptModP_eq_cast_decrypt c) (k.decryptModQ_eq_cast_decrypt c)

/-- **Section 4.2, Equation (25) (correctness of CRT decryption)**: decrypting an encryption of
`m` using the CRT scheme returns `m`. -/
theorem crtDecrypt_encrypt (k : PaillierKey) (m : ZMod k.modulus) (r : (ZMod k.modulus)ˣ) :
    k.crtDecrypt (k.encrypt m r) = m := by
  rw [k.crtDecrypt_eq_decrypt, k.decrypt_encrypt]

/-- **Equation (17) (CRT decryption of homomorphic sum)**:
`Dec_CRT(Enc(m₁) * Enc(m₂)) = m₁ + m₂`. -/
theorem crtDecrypt_encrypt_mul (k : PaillierKey) (m₁ m₂ : ZMod k.modulus)
    (r₁ r₂ : (ZMod k.modulus)ˣ) :
    k.crtDecrypt (k.encrypt m₁ r₁ * k.encrypt m₂ r₂) = m₁ + m₂ := by
  rw [k.crtDecrypt_eq_decrypt, k.decrypt_encrypt_mul]

/-- **Equation (18) (CRT decryption of homomorphic difference)**:
`Dec_CRT(Enc(m₁) / Enc(m₂)) = m₁ - m₂`. -/
theorem crtDecrypt_encrypt_div (k : PaillierKey) (m₁ m₂ : ZMod k.modulus)
    (r₁ r₂ : (ZMod k.modulus)ˣ) :
    k.crtDecrypt (k.encrypt m₁ r₁ / k.encrypt m₂ r₂) = m₁ - m₂ := by
  rw [k.crtDecrypt_eq_decrypt, k.decrypt_encrypt_div]

/-- Exact natural-number CRT decryption via `crtGarnerNat` recovers `m < n` without an extra
final reduction modulo `n`. -/
theorem crtGarnerNat_decrypt_encrypt (k : PaillierKey) {m : ℕ} (hm : m < k.modulus)
    (r : (ZMod k.modulus)ˣ) :
    crtGarnerNat k.p k.q (k.decryptModP (k.encrypt m r)) (k.decryptModQ (k.encrypt m r)) = m := by
  have hcast : (crtGarnerNat k.p k.q (k.decryptModP (k.encrypt m r))
      (k.decryptModQ (k.encrypt m r)) : ZMod k.modulus) = (m : ZMod k.modulus) := by
    rw [natCast_crtGarnerNat k.coprime_p_q]
    exact k.crtDecrypt_encrypt m r
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (crtGarnerNat_lt _ _), Nat.mod_eq_of_lt hm] at hval

end PaillierKey

/-! ### Formalization Note Counterexamples (Sections 2.3 and 3.4) -/

/-- **Counterexample to literal integer sum in Section 2.3 (line 92)**: the prose writes
`a mod n = a mod p + a mod q` for coprime `p, q` with `n = p * q`, which fails as an equality of
integer remainders (for `p = 11`, `q = 13`, `a = 1`, `1 % 143 = 1 ≠ 2 = 1 % 11 + 1 % 13`). The
valid isomorphism is `ZMod.chineseRemainder`. -/
theorem crt_naive_sum_counterexample :
    Nat.Coprime 11 13 ∧ 1 % (11 * 13) ≠ 1 % 11 + 1 % 13 := by
  decide

/-- **Counterexample to integer equality in Section 3.4 (line 159)**: with canonical positive
modular inverses `(q⁻¹ mod p) ∈ {1, ..., p - 1}` and `(p⁻¹ mod q) ∈ {1, ..., q - 1}`, the
natural-number sum `(q⁻¹ mod p) * q + (p⁻¹ mod q) * p` equals `1 + p * q > 1` rather than `1`
(it equals `1` modulo `p * q`, as proved in `crt_bezout_mod_mul`). -/
theorem crt_bezout_nat_counterexample {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : p.Coprime q) :
    ((q : ZMod p)⁻¹.val) * q + ((p : ZMod q)⁻¹.val) * p = 1 + p * q ∧
      ((q : ZMod p)⁻¹.val) * q + ((p : ZMod q)⁻¹.val) * p ≠ 1 := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  set a := (q : ZMod p)⁻¹.val
  set b := (p : ZMod q)⁻¹.val
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hinv0 : (q : ZMod p)⁻¹ = 0 := (ZMod.val_eq_zero _).mp ha0
    have hmul : (q : ZMod p) * (q : ZMod p)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime q p).mpr hcop.symm)
    rw [hinv0, mul_zero] at hmul
    have h1 : (0 : ZMod p).val = (1 : ZMod p).val := congrArg ZMod.val hmul
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at h1
    omega
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    have hinv0 : (p : ZMod q)⁻¹ = 0 := (ZMod.val_eq_zero _).mp hb0
    have hmul : (p : ZMod q) * (p : ZMod q)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p q).mpr hcop)
    rw [hinv0, mul_zero] at hmul
    have h1 : (0 : ZMod q).val = (1 : ZMod q).val := congrArg ZMod.val hmul
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hq] at h1
    omega
  have ha_lt : a < p := ZMod.val_lt _
  have hb_lt : b < q := ZMod.val_lt _
  have hmod : (a * q + b * p) % (p * q) = 1 := by
    have hcast : ((a * q + b * p : ℕ) : ZMod (p * q)) = 1 := by
      simpa only [Nat.cast_add, Nat.cast_mul] using crt_bezout_mod_mul hcop
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by nlinarith : 1 < p * q)] at hval
    exact hval
  have hupper : a * q + b * p < 2 * (p * q) := by nlinarith
  have hlower : 1 < a * q + b * p := by nlinarith
  have hdiv : (a * q + b * p) / (p * q) = 1 := by
    have hq_eq := Nat.div_add_mod (a * q + b * p) (p * q)
    rw [hmod] at hq_eq
    have hle1 : (a * q + b * p) / (p * q) ≤ 1 := by nlinarith
    have hge1 : 1 ≤ (a * q + b * p) / (p * q) := by nlinarith
    omega
  have heq : a * q + b * p = 1 + p * q := by
    have hq_eq := Nat.div_add_mod (a * q + b * p) (p * q)
    rw [hdiv, hmod] at hq_eq
    nlinarith
  exact ⟨heq, by nlinarith⟩

end Papers.arxiv_2301_13511
