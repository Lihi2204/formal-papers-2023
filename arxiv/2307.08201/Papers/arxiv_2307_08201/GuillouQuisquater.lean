module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Newman, "Reducing Trust in
   Automated Certificate Authorities via Proofs-of-Authentication", arXiv:2307.08201,
   https://arxiv.org/abs/2307.08201. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units

/-!
# Guillou–Quisquater Identification Scheme and Parallel Repetition

This module formalizes the Guillou–Quisquater (GQ) identification scheme for proving knowledge of
an RSA `e`-th root (signature) in `(ZMod N)ˣ` and its `k`-fold parallel repetition, as used in
Zachary Newman, *Reducing Trust in Automated Certificate Authorities via Proofs-of-Authentication*
(`arXiv:2307.08201`, Section 4.1 `main.tex:419-422`, Section 5 `main.tex:487-497`, Appendix A
`main.tex:772-787`).

## Main definitions

* `Papers.arxiv_2307_08201.gqRelation`: the RSA `e`-th root relation `σ ^ e = y` on
  `(ZMod N)ˣ`.
* `Papers.arxiv_2307_08201.gqSigma`: the single-round Guillou–Quisquater `SigmaProtocol`.
* `Papers.arxiv_2307_08201.gqExtract`, `Papers.arxiv_2307_08201.gqExtractNat`: the Bézout
  witness extractor on `(ZMod N)ˣ` and its natural-number modular-arithmetic realization.
* `Papers.arxiv_2307_08201.gqSimulate`: the perfect special-HVZK transcript simulator.
* `Papers.arxiv_2307_08201.gqParallel`: `k`-fold parallel repetition via
  `SigmaProtocol.parallelRepetition`.

## Main results

* `Papers.arxiv_2307_08201.gqRelation_rsaTrapdoor`: RSA trapdoor signatures satisfy
  `gqRelation`.
* `Papers.arxiv_2307_08201.gqSigma_complete`,
  `Papers.arxiv_2307_08201.gqSigma_specialSoundness`,
  `Papers.arxiv_2307_08201.gqSigma_specialHVZK`: completeness, special soundness (for prime
  `e`), and perfect special HVZK of single-round GQ.
* `Papers.arxiv_2307_08201.gqExtractNat_eq_gqExtract_val` and
  `Papers.arxiv_2307_08201.computableInPolyTime_gqExtractNat`: polynomial-time realization of
  the GQ witness extractor.
* `Papers.arxiv_2307_08201.gqSigma_commit_map_fst_le` and
  `Papers.arxiv_2307_08201.gqParallel_commit_map_fst_le`: exact commitment min-entropy bounds
  for `RSADesc` keys.
* `Papers.arxiv_2307_08201.gqParallel_complete`,
  `Papers.arxiv_2307_08201.gqParallel_specialSoundness`,
  `Papers.arxiv_2307_08201.gqParallel_specialHVZK`: completeness, special soundness, and special
  HVZK of `k`-fold parallel GQ.
* `Papers.arxiv_2307_08201.gqSigma_directAttack_le`,
  `Papers.arxiv_2307_08201.gqParallel_directAttack_le`,
  `Papers.arxiv_2307_08201.two_pow_le_pow_of_log_le`,
  `Papers.arxiv_2307_08201.negligible_gqParallel_soundness_error`: `1 / e` and `1 / e ^ k`
  knowledge soundness bounds and `λ / lg(e)` repetition amplification (`main.tex:421`).
-/

public section

namespace Papers.arxiv_2307_08201

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### RSA `e`-th root relation -/

/-- The Guillou–Quisquater / RSA signature relation on `(ZMod N)ˣ`: `σ` is an `e`-th root of
`y`, i.e., `σ ^ e = y`. -/
def gqRelation (N e : ℕ) (σ y : (ZMod N)ˣ) : Prop :=
  σ ^ e = y

/-- Characterization of `gqRelation`. -/
theorem gqRelation_iff (N e : ℕ) (σ y : (ZMod N)ˣ) :
    gqRelation N e σ y ↔ σ ^ e = y :=
  Iff.rfl

/-- Decidability of `gqRelation` on finite unit groups `(ZMod N)ˣ`. -/
instance instDecidableGqRelation (N e : ℕ) (σ y : (ZMod N)ˣ) :
    Decidable (gqRelation N e σ y) :=
  inferInstanceAs (Decidable (σ ^ e = y))

/-- For any `RSADesc` keypair, trapdoor signing `y ^ desc.d` produces a valid RSA `e`-th root of
`y` in `(ZMod desc.modulus)ˣ`. -/
theorem gqRelation_rsaTrapdoor (desc : RSADesc) (y : (ZMod desc.modulus)ˣ) :
    gqRelation desc.modulus desc.e (y ^ desc.d) y := by
  rw [gqRelation_iff]
  have hmod := rsa_pow_mul_modEq desc (y : ZMod desc.modulus).val
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val] at hmod
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm desc.d desc.e] using hmod

/-! ### Single-round Guillou–Quisquater Sigma protocol -/

/-- The single-round Guillou–Quisquater (GQ) identification Sigma protocol over `(ZMod N)ˣ` with
public RSA exponent `e` and challenge space `Fin e` (`main.tex:419-422`).
- Commit: sample uniform `r ← (ZMod N)ˣ`, output commitment `t = r ^ e` and private state `r`.
- Respond: on challenge `c : Fin e`, output `z = r * σ ^ (c : ℕ)`.
- Verify: accept iff `z ^ e = t * y ^ (c : ℕ)`. -/
@[expose] noncomputable def gqSigma (N e : ℕ) [NeZero N] :
    SigmaProtocol (ZMod N)ˣ (ZMod N)ˣ (ZMod N)ˣ (Fin e) (ZMod N)ˣ where
  State := (ZMod N)ˣ
  commit _ _ := (PMF.uniformOfFintype (ZMod N)ˣ).map fun r => (r ^ e, r)
  respond σ _ r c := r * σ ^ (c : ℕ)
  verify y t c z := decide (z ^ e = t * y ^ (c : ℕ))

/-- Acceptance in `gqSigma` is the verification equation `z ^ e = t * y ^ (c : ℕ)`. -/
theorem gqSigma_accepts_iff {N e : ℕ} [NeZero N]
    {y t : (ZMod N)ˣ} {c : Fin e} {z : (ZMod N)ˣ} :
    (gqSigma N e).Accepts y t c z ↔ z ^ e = t * y ^ (c : ℕ) := by
  simp [SigmaProtocol.Accepts, gqSigma]

/-- **Completeness of Guillou–Quisquater**: if `σ ^ e = y`, every honest GQ transcript
accepts. -/
theorem gqSigma_complete (N e : ℕ) [NeZero N] :
    (gqSigma N e).Complete (gqRelation N e) := by
  intro σ y hxy c tz htz
  rw [gqRelation_iff] at hxy
  simp only [SigmaProtocol.transcript, gqSigma, PMF.map_comp, PMF.mem_support_map_iff] at htz
  obtain ⟨r, -, rfl⟩ := htz
  rw [gqSigma_accepts_iff]
  calc
    (r * σ ^ (c : ℕ)) ^ e = r ^ e * (σ ^ (c : ℕ)) ^ e := mul_pow _ _ _
    _ = r ^ e * (σ ^ e) ^ (c : ℕ) := by rw [← pow_mul, mul_comm (c : ℕ) e, pow_mul]
    _ = r ^ e * y ^ (c : ℕ) := by rw [hxy]

/-! ### Bézout witness extractor and polynomial-time realization -/

/-- The Guillou–Quisquater special-soundness witness extractor on `(ZMod N)ˣ`.
Given two accepting conversations `(t, c, z)` and `(t, c', z')` with distinct challenges
`c, c' : Fin e`, it sets `Δ = |c - c'|`, computes the modular inverse `b = Δ⁻¹ mod e` via
`BinaryGcd.modInv` and `a = (Δ * b - 1) / e`, returning `(z_hi * z_lo⁻¹) ^ b * (y⁻¹) ^ a`. -/
def gqExtract (N e : ℕ) (y _t : (ZMod N)ˣ) (c : Fin e) (z : (ZMod N)ˣ)
    (c' : Fin e) (z' : (ZMod N)ˣ) : (ZMod N)ˣ :=
  if c'.val < c.val then
    let Δ := c.val - c'.val
    let b := BinaryGcd.modInv Δ e
    let a := (Δ * b - 1) / e
    (z * z'⁻¹) ^ b * (y⁻¹) ^ a
  else
    let Δ := c'.val - c.val
    let b := BinaryGcd.modInv Δ e
    let a := (Δ * b - 1) / e
    (z' * z⁻¹) ^ b * (y⁻¹) ^ a

/-- Core algebraic extraction lemma: if `q ^ e = y ^ Δ` with `Nat.Coprime Δ e` and `1 < e`, then
`q ^ (modInv Δ e) * (y⁻¹) ^ ((Δ * modInv Δ e - 1) / e)` is an `e`-th root of `y`. -/
private theorem gqExtract_core_pow_eq {N e Δ : ℕ} {q y : (ZMod N)ˣ}
    (he : 1 < e) (hcop : Nat.Coprime Δ e) (hq : q ^ e = y ^ Δ) :
    (q ^ BinaryGcd.modInv Δ e * (y⁻¹) ^ ((Δ * BinaryGcd.modInv Δ e - 1) / e)) ^ e = y := by
  set b := BinaryGcd.modInv Δ e
  set a := (Δ * b - 1) / e
  have hmod : Δ * b ≡ 1 [MOD e] := BinaryGcd.mul_modInv_modEq_one (by omega) hcop
  have hpos : 1 ≤ Δ * b := by
    by_contra hlt
    have hzero : Δ * b = 0 := by omega
    rw [hzero, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt he] at hmod
    omega
  have hdvd : e ∣ Δ * b - 1 := (Nat.modEq_iff_dvd' hpos).mp hmod.symm
  have hbez : Δ * b = 1 + e * a := by
    have hmul : e * a = Δ * b - 1 := Nat.mul_div_cancel' hdvd
    omega
  calc
    (q ^ b * (y⁻¹) ^ a) ^ e = (q ^ b) ^ e * ((y⁻¹) ^ a) ^ e := mul_pow _ _ _
    _ = (q ^ e) ^ b * (y⁻¹) ^ (a * e) := by
        rw [← pow_mul q b e, mul_comm b e, pow_mul q e b, ← pow_mul y⁻¹ a e]
    _ = (y ^ Δ) ^ b * (y ^ (e * a))⁻¹ := by rw [hq, mul_comm a e, inv_pow]
    _ = y ^ (Δ * b) * (y ^ (e * a))⁻¹ := by rw [← pow_mul]
    _ = y ^ (1 + e * a) * (y ^ (e * a))⁻¹ := by rw [hbez]
    _ = (y * y ^ (e * a)) * (y ^ (e * a))⁻¹ := by rw [pow_add, pow_one]
    _ = y := mul_inv_cancel_right _ _

/-- **Special soundness of Guillou–Quisquater** for any prime RSA exponent `e`: any two accepting
conversations sharing a commitment `t` with distinct challenges `c ≠ c'` yield an `e`-th root of
`y` via `gqExtract`. -/
theorem gqSigma_specialSoundness {N e : ℕ} [NeZero N] (he : e.Prime) :
    (gqSigma N e).SpecialSoundness (gqRelation N e) (gqExtract N e) := by
  intro y t c z c' z' hne hz hz'
  rw [gqSigma_accepts_iff] at hz hz'
  rw [gqRelation_iff]
  have hneVal : c.val ≠ c'.val := fun h => hne (Fin.ext h)
  by_cases hlt : c'.val < c.val
  · simp only [gqExtract, hlt, ↓reduceIte]
    have hΔpos : 0 < c.val - c'.val := by omega
    have hΔlt : c.val - c'.val < e := by omega
    have hcop : Nat.Coprime (c.val - c'.val) e :=
      (he.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hΔpos hΔlt)).symm
    have hq : (z * z'⁻¹) ^ e = y ^ (c.val - c'.val) := by
      have hpow : y ^ c.val = y ^ (c.val - c'.val) * y ^ c'.val := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
      calc
        (z * z'⁻¹) ^ e = z ^ e * (z' ^ e)⁻¹ := by rw [mul_pow, inv_pow]
        _ = (t * y ^ c.val) * (t * y ^ c'.val)⁻¹ := by rw [hz, hz']
        _ = ((y ^ (c.val - c'.val) * y ^ c'.val) * t) * (t⁻¹ * (y ^ c'.val)⁻¹) := by
          rw [hpow, mul_inv_rev, mul_comm t, mul_comm (y ^ c'.val)⁻¹]
        _ = (y ^ (c.val - c'.val) * y ^ c'.val) * (t * (t⁻¹ * (y ^ c'.val)⁻¹)) :=
          mul_assoc _ _ _
        _ = y ^ (c.val - c'.val) := by rw [mul_inv_cancel_left, mul_inv_cancel_right]
    exact gqExtract_core_pow_eq he.one_lt hcop hq
  · simp only [gqExtract, hlt, ↓reduceIte]
    have hgt : c.val < c'.val := by omega
    have hΔpos : 0 < c'.val - c.val := by omega
    have hΔlt : c'.val - c.val < e := by omega
    have hcop : Nat.Coprime (c'.val - c.val) e :=
      (he.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hΔpos hΔlt)).symm
    have hq : (z' * z⁻¹) ^ e = y ^ (c'.val - c.val) := by
      have hpow : y ^ c'.val = y ^ (c'.val - c.val) * y ^ c.val := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
      calc
        (z' * z⁻¹) ^ e = z' ^ e * (z ^ e)⁻¹ := by rw [mul_pow, inv_pow]
        _ = (t * y ^ c'.val) * (t * y ^ c.val)⁻¹ := by rw [hz, hz']
        _ = ((y ^ (c'.val - c.val) * y ^ c.val) * t) * (t⁻¹ * (y ^ c.val)⁻¹) := by
          rw [hpow, mul_inv_rev, mul_comm t, mul_comm (y ^ c.val)⁻¹]
        _ = (y ^ (c'.val - c.val) * y ^ c.val) * (t * (t⁻¹ * (y ^ c.val)⁻¹)) :=
          mul_assoc _ _ _
        _ = y ^ (c'.val - c.val) := by rw [mul_inv_cancel_left, mul_inv_cancel_right]
    exact gqExtract_core_pow_eq he.one_lt hcop hq

/-- Explicit natural-number modular-arithmetic realization of the Guillou–Quisquater witness
extractor using `BinaryGcd.modInv` and `powMod`. -/
def gqExtractNat (N e y c z c' z' : ℕ) : ℕ :=
  let Δ := if c' < c then c - c' else c' - c
  let b := BinaryGcd.modInv Δ e
  let a := (Δ * b - 1) / e
  let q :=
    if c' < c then (z * BinaryGcd.modInv z' N) % N
    else (z' * BinaryGcd.modInv z N) % N
  let qPow := powMod N q b
  let yInvPow := powMod N (BinaryGcd.modInv y N) a
  (qPow * yInvPow) % N

/-- Helper relating unit inversion in `(ZMod N)ˣ` to `BinaryGcd.modInv`. -/
private theorem zmod_units_inv_val_eq_modInv {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val = BinaryGcd.modInv (u : ZMod N).val N := by
  have hNpos : 0 < N := NeZero.pos N
  have hcop : Nat.Coprime (u : ZMod N).val N := by
    have hunit : IsUnit ((u : ZMod N).val : ZMod N) := by
      simpa only [ZMod.natCast_zmod_val] using u.isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp hunit
  have hinv := BinaryGcd.modInv_eq_zmod_inv_val hNpos hcop
  rw [hinv]
  have hmul : (u : ZMod N) * (u : ZMod N)⁻¹ = 1 := ZMod.mul_inv_of_unit _ u.isUnit
  have hcast : ((u : ZMod N).val : ZMod N)⁻¹ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    rw [ZMod.natCast_zmod_val]
    calc
      (u : ZMod N)⁻¹ = 1 * (u : ZMod N)⁻¹ := (one_mul _).symm
      _ = (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N)) * (u : ZMod N)⁻¹ := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * (u : ZMod N)⁻¹) := mul_assoc _ _ _
      _ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [hmul, mul_one]
  rw [hcast]

/-- `gqExtractNat` computes the exact canonical residue
`((gqExtract ... : (ZMod N)ˣ) : ZMod N).val` for all units `y, z, z' : (ZMod N)ˣ`. -/
theorem gqExtractNat_eq_gqExtract_val {N e : ℕ} [NeZero N]
    (y t : (ZMod N)ˣ) (c : Fin e) (z : (ZMod N)ˣ) (c' : Fin e) (z' : (ZMod N)ˣ) :
    gqExtractNat N e (y : ZMod N).val c.val (z : ZMod N).val c'.val (z' : ZMod N).val =
      ((gqExtract N e y t c z c' z' : (ZMod N)ˣ) : ZMod N).val := by
  have hNne : N ≠ 0 := NeZero.ne N
  have step (u v : (ZMod N)ˣ) (b a : ℕ) :
      ((powMod N (((u : ZMod N).val * BinaryGcd.modInv (v : ZMod N).val N) % N) b *
        powMod N (BinaryGcd.modInv (y : ZMod N).val N) a) % N : ℕ) =
      ((((u * v⁻¹) ^ b * (y⁻¹) ^ a : (ZMod N)ˣ) : ZMod N)).val := by
    rw [powMod_of_ne_zero hNne, powMod_of_ne_zero hNne,
      ← zmod_units_inv_val_eq_modInv v, ← zmod_units_inv_val_eq_modInv y]
    rw [← ZMod.val_natCast N]
    simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val,
      Units.val_mul, Units.val_pow_eq_pow_val]
  by_cases hlt : c'.val < c.val
  · simp only [gqExtractNat, gqExtract, hlt, ↓reduceIte]
    exact step z z' _ _
  · simp only [gqExtractNat, gqExtract, hlt, ↓reduceIte]
    exact step z' z _ _

/-- **Polynomial-time computability of the Guillou–Quisquater witness extractor**: `gqExtractNat`
is computable in deterministic polynomial time in binary natural-number encoding. -/
theorem computableInPolyTime_gqExtractNat :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        gqExtractNat x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encPair (encPair encNat encNat)
        (encPair (encPair encNat encNat)
          (encPair encNat (encPair encNat encNat))))
      encNat := by
  let E := encPair (encPair encNat encNat)
    (encPair (encPair encNat encNat)
      (encPair encNat (encPair encNat encNat)))
  have hN : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.1) E encNat := by fun_prop
  have he : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2) E encNat := by fun_prop
  have hy : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.1.1) E encNat :=
    by fun_prop
  have hc : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.1.2) E encNat :=
    by fun_prop
  have hz : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.1) E encNat :=
    by fun_prop
  have hc' : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.2.1) E encNat :=
    by fun_prop
  have hz' : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.2.2) E encNat :=
    by fun_prop
  have hlt : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        decide (x.2.2.2.1 < x.2.1.2)) E encBool :=
    ComputableInPolyTime.binary_lt' hc' hc
  have hΔ : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        if x.2.2.2.1 < x.2.1.2 then x.2.1.2 - x.2.2.2.1 else x.2.2.2.1 - x.2.1.2) E encNat := by
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite hlt (ComputableInPolyTime.binary_sub' hc hc')
        (ComputableInPolyTime.binary_sub' hc' hc)
  have hb : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        BinaryGcd.modInv
          (if x.2.2.2.1 < x.2.1.2 then x.2.1.2 - x.2.2.2.1 else x.2.2.2.1 - x.2.1.2)
          x.1.2) E encNat :=
    ComputableInPolyTime.binary_modInv' hΔ he
  have h1 : ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) => (1 : ℕ)) E encNat :=
    ComputableInPolyTime.const (1 : ℕ)
  have ha : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        ((if x.2.2.2.1 < x.2.1.2 then x.2.1.2 - x.2.2.2.1 else x.2.2.2.1 - x.2.1.2) *
          BinaryGcd.modInv
            (if x.2.2.2.1 < x.2.1.2 then x.2.1.2 - x.2.2.2.1 else x.2.2.2.1 - x.2.1.2)
            x.1.2 - 1) / x.1.2) E encNat :=
    ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_mul' hΔ hb) h1) he
  have hq : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        if x.2.2.2.1 < x.2.1.2 then (x.2.2.1 * BinaryGcd.modInv x.2.2.2.2 x.1.1) % x.1.1
        else (x.2.2.2.2 * BinaryGcd.modInv x.2.2.1 x.1.1) % x.1.1) E encNat := by
    have hq1 := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hz (ComputableInPolyTime.binary_modInv' hz' hN)) hN
    have hq2 := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hz' (ComputableInPolyTime.binary_modInv' hz hN)) hN
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hlt hq1 hq2
  have hqPow := computableInPolyTime_powMod hN hq hb
  have hyInvPow := computableInPolyTime_powMod hN (ComputableInPolyTime.binary_modInv' hy hN) ha
  exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hqPow hyInvPow) hN

/-! ### Perfect Special HVZK Simulator -/

/-- The perfect special-HVZK simulator for Guillou–Quisquater: given statement `y` and challenge
`c : Fin e`, sample uniform `z ← (ZMod N)ˣ` and return `(z ^ e * (y ^ (c : ℕ))⁻¹, z)`. -/
@[expose] noncomputable def gqSimulate (N e : ℕ) [NeZero N] (y : (ZMod N)ˣ) (c : Fin e) :
    PMF ((ZMod N)ˣ × (ZMod N)ˣ) :=
  (PMF.uniformOfFintype (ZMod N)ˣ).map fun z => (z ^ e * (y ^ (c : ℕ))⁻¹, z)

/-- **Perfect special HVZK of Guillou–Quisquater**: `gqSimulate N e` outputs accepting transcripts
whose law equals the honest transcript distribution for every `σ ^ e = y` and every `c : Fin e`. -/
theorem gqSigma_specialHVZK (N e : ℕ) [NeZero N] :
    (gqSigma N e).SpecialHVZK (gqRelation N e) (gqSimulate N e) where
  accepts y c tz htz := by
    simp only [gqSimulate, PMF.mem_support_map_iff] at htz
    obtain ⟨z, -, rfl⟩ := htz
    rw [gqSigma_accepts_iff]
    exact (inv_mul_cancel_right (z ^ e) (y ^ (c : ℕ))).symm
  transcript_eq σ y hxy c := by
    rw [gqRelation_iff] at hxy
    simp only [gqSimulate, SigmaProtocol.transcript, gqSigma, PMF.map_comp]
    change (PMF.uniformOfFintype (ZMod N)ˣ).bind
        (fun z => PMF.pure (z ^ e * (y ^ (c : ℕ))⁻¹, z)) =
      (PMF.uniformOfFintype (ZMod N)ˣ).bind
        (fun r => PMF.pure (r ^ e, r * σ ^ (c : ℕ)))
    have hbi := PMF.uniformOfFintype_bind_equiv (Equiv.mulRight (σ ^ (c : ℕ)))
      (fun z : (ZMod N)ˣ => PMF.pure (z ^ e * (y ^ (c : ℕ))⁻¹, z))
    rw [← hbi]
    congr 1
    funext r
    simp only [Equiv.coe_mulRight]
    congr 2
    calc
      (r * σ ^ (c : ℕ)) ^ e * (y ^ (c : ℕ))⁻¹
          = r ^ e * (σ ^ (c : ℕ)) ^ e * (y ^ (c : ℕ))⁻¹ := by rw [mul_pow]
      _ = r ^ e * (σ ^ e) ^ (c : ℕ) * (y ^ (c : ℕ))⁻¹ := by
          rw [← pow_mul, mul_comm (c : ℕ) e, pow_mul]
      _ = r ^ e * y ^ (c : ℕ) * (y ^ (c : ℕ))⁻¹ := by rw [hxy]
      _ = r ^ e := mul_inv_cancel_right _ _

/-! ### Commitment min-entropy and direct-attack soundness -/

/-- For an `RSADesc` key, `r ↦ r ^ desc.e` is a bijection on `(ZMod desc.modulus)ˣ`, so the
first-move GQ commitment is uniform on `(ZMod desc.modulus)ˣ` with pointwise mass
`(Nat.totient desc.modulus : ℝ≥0∞)⁻¹`. -/
theorem gqSigma_commit_map_fst_eq_uniform (desc : RSADesc) (σ y : (ZMod desc.modulus)ˣ) :
    ((gqSigma desc.modulus desc.e).commit σ y).map Prod.fst =
      PMF.uniformOfFintype (ZMod desc.modulus)ˣ := by
  simp only [gqSigma, PMF.map_comp]
  have hbij : Function.Bijective (fun r : (ZMod desc.modulus)ˣ => r ^ desc.e) :=
    rsaEval_bijective_units desc
  change (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind (fun r => PMF.pure (r ^ desc.e)) =
    PMF.uniformOfFintype (ZMod desc.modulus)ˣ
  simpa only [PMF.bind_pure] using
    PMF.uniformOfFintype_bind_bijective hbij (k := PMF.pure)
      (k' := fun r => PMF.pure (r ^ desc.e)) (fun _ => rfl)

/-- Pointwise commitment min-entropy bound for single-round GQ under an `RSADesc` key:
each commitment occurs with probability `(Nat.totient desc.modulus : ℝ≥0∞)⁻¹`. -/
theorem gqSigma_commit_map_fst_le (desc : RSADesc) (σ y t : (ZMod desc.modulus)ˣ) :
    ((gqSigma desc.modulus desc.e).commit σ y).map Prod.fst t ≤
      (Nat.totient desc.modulus : ℝ≥0∞)⁻¹ := by
  rw [gqSigma_commit_map_fst_eq_uniform, PMF.uniformOfFintype_apply,
    ZMod.card_units_eq_totient]

/-- Interactive direct-attack soundness bound for single-round GQ (`main.tex:421`):
for prime `e`, the impersonation success probability is at most `1 / e + √ε'`, matching the
paper's `1 / e` knowledge soundness error. -/
theorem gqSigma_directAttack_le {N e : ℕ} [NeZero N] (he : e.Prime)
    (keyGen : PMF ((ZMod N)ˣ × (ZMod N)ˣ))
    (A : Impersonator (ZMod N)ˣ (ZMod N)ˣ (Fin e) (ZMod N)ˣ) :
    let _ : Nonempty (Fin e) := ⟨⟨0, he.pos⟩⟩
    (Game.succProbability ((gqSigma N e).directAttack keyGen A) : ℝ) ≤
      1 / (e : ℝ) +
        √(Game.succProbability
          (oneWayGame keyGen (gqRelation N e) (A.rewind (gqExtract N e)))) := by
  let _ : Nonempty (Fin e) := ⟨⟨0, he.pos⟩⟩
  have h := succProbability_directAttack_le
    ((gqSigma_specialSoundness (N := N) he).specialSoundOn keyGen) A
  simpa only [Fintype.card_fin] using h

/-! ### `k`-fold parallel repetition and `λ / lg(e)` soundness amplification -/

/-- `k`-fold parallel repetition of the Guillou–Quisquater Sigma protocol (`main.tex:421`),
instantiating `SigmaProtocol.parallelRepetition`. -/
noncomputable abbrev gqParallel (N e k : ℕ) [NeZero N] :
    SigmaProtocol (ZMod N)ˣ (ZMod N)ˣ (Fin k → (ZMod N)ˣ) (Fin k → Fin e)
      (Fin k → (ZMod N)ˣ) :=
  (gqSigma N e).parallelRepetition k

/-- Completeness of `k`-fold parallel Guillou–Quisquater. -/
theorem gqParallel_complete (N e k : ℕ) [NeZero N] :
    (gqParallel N e k).Complete (gqRelation N e) :=
  parallelRepetition_complete (gqSigma_complete N e)

/-- Special soundness of `k`-fold parallel Guillou–Quisquater for prime `e`. -/
theorem gqParallel_specialSoundness {N e k : ℕ} [NeZero N] (he : e.Prime) :
    (gqParallel N e k).SpecialSoundness (gqRelation N e) (parallelExtract (gqExtract N e) k) :=
  parallelRepetition_specialSoundness (gqSigma_specialSoundness he)

/-- Perfect special HVZK of `k`-fold parallel Guillou–Quisquater. -/
theorem gqParallel_specialHVZK (N e k : ℕ) [NeZero N] :
    (gqParallel N e k).SpecialHVZK (gqRelation N e) (parallelSimulate (gqSimulate N e) k) :=
  parallelRepetition_specialHVZK (gqSigma_specialHVZK N e)

/-- Congruence of the `gqParallel` commitment distribution along equal public exponents. -/
theorem gqParallel_commit_congr_e {N e₁ e₂ k : ℕ} [NeZero N] (he : e₁ = e₂)
    (σ y : (ZMod N)ˣ) :
    (gqParallel N e₁ k).commit σ y = (gqParallel N e₂ k).commit σ y := by
  subst he
  rfl

/-- For an `RSADesc` key, the first-move commitment of `k`-fold parallel GQ is uniform on
`Fin k → (ZMod desc.modulus)ˣ`, so each commitment tuple occurs with probability at most
`((Nat.totient desc.modulus : ℝ≥0∞) ^ k)⁻¹`. -/
theorem gqParallel_commit_map_fst_le (desc : RSADesc) (k : ℕ)
    (σ y : (ZMod desc.modulus)ˣ) (t : Fin k → (ZMod desc.modulus)ˣ) :
    ((gqParallel desc.modulus desc.e k).commit σ y).map Prod.fst t ≤
      ((Nat.totient desc.modulus : ℝ≥0∞) ^ k)⁻¹ := by
  have hfst : ((gqParallel desc.modulus desc.e k).commit σ y).map Prod.fst =
      PMF.iid (((gqSigma desc.modulus desc.e).commit σ y).map Prod.fst) k := by
    simp only [gqParallel, parallelRepetition, PMF.map_comp, PMF.iid_map]
    rfl
  rw [hfst, gqSigma_commit_map_fst_eq_uniform, PMF.iid_uniformOfFintype,
    PMF.uniformOfFintype_apply, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ZMod.card_units_eq_totient, Nat.cast_pow]

/-- Interactive direct-attack soundness bound for `k`-fold parallel GQ (`main.tex:421`):
the challenge space has size `e ^ k`, reducing knowledge soundness error from `1 / e` to
`1 / e ^ k`. -/
theorem gqParallel_directAttack_le {N e k : ℕ} [NeZero N] (he : e.Prime)
    (keyGen : PMF ((ZMod N)ˣ × (ZMod N)ˣ))
    (A : Impersonator (ZMod N)ˣ (Fin k → (ZMod N)ˣ) (Fin k → Fin e) (Fin k → (ZMod N)ˣ)) :
    let _ : Nonempty (Fin k → Fin e) := ⟨fun _ => ⟨0, he.pos⟩⟩
    (Game.succProbability ((gqParallel N e k).directAttack keyGen A) : ℝ) ≤
      1 / ((e ^ k : ℕ) : ℝ) +
        √(Game.succProbability (oneWayGame keyGen (gqRelation N e)
          (A.rewind (parallelExtract (gqExtract N e) k)))) := by
  let _ : Nonempty (Fin k → Fin e) := ⟨fun _ => ⟨0, he.pos⟩⟩
  have h := succProbability_directAttack_le
    ((gqParallel_specialSoundness (N := N) (k := k) he).specialSoundOn keyGen) A
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

/-- **Soundness amplification via `λ / lg(e)` repetitions** (`main.tex:421`): for any RSA exponent
`e ≥ 2`, repeating GQ `k ≥ λ / log₂(e)` times guarantees `2 ^ λ ≤ e ^ k`, so the knowledge
soundness error `1 / e ^ k` is at most `2 ^ (-λ)`. -/
theorem two_pow_le_pow_of_log_le {lam e k : ℕ} (he : 2 ≤ e)
    (hk : (lam : ℝ) / Real.logb 2 (e : ℝ) ≤ (k : ℝ)) :
    2 ^ lam ≤ e ^ k := by
  have he1 : (1 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 1 < e)
  have he0 : (0 : ℝ) < (e : ℝ) := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hloge : (0 : ℝ) < Real.log (e : ℝ) := Real.log_pos he1
  have hlogb : (0 : ℝ) < Real.logb 2 (e : ℝ) := by
    rw [Real.logb]
    exact div_pos hloge hlog2
  have hmul : (lam : ℝ) ≤ (k : ℝ) * Real.logb 2 (e : ℝ) := (div_le_iff₀ hlogb).mp hk
  have hmul_log : (lam : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log (e : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hmul hlog2.le
    rw [Real.logb, mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at h1
    exact h1
  have hexp : Real.exp ((lam : ℝ) * Real.log 2) ≤ Real.exp ((k : ℝ) * Real.log (e : ℝ)) :=
    Real.exp_le_exp.mpr hmul_log
  rw [mul_comm (lam : ℝ), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_comm (k : ℝ), ← Real.rpow_def_of_pos he0, Real.rpow_natCast, Real.rpow_natCast] at hexp
  exact_mod_cast hexp

/-- Whenever `2 ^ λ ≤ (e λ) ^ (k λ)` (e.g., `k(λ) ≥ λ / log₂(e(λ))`), the parallel GQ
soundness error `1 / (e λ) ^ (k λ)` is negligible in `λ`. -/
theorem negligible_gqParallel_soundness_error {e k : ℕ → ℕ}
    (hpow : ∀ lam, 2 ^ lam ≤ e lam ^ k lam) :
    Negligible (fun lam => ((e lam ^ k lam : ℕ) : ℝ≥0)⁻¹) := by
  have hgeo : Negligible (fun lam => ((1 / 2 : ℝ≥0) ^ lam)) :=
    negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
  refine negligible_of_le hgeo fun lam => ?_
  have hpos : (0 : ℝ≥0) < ((2 ^ lam : ℕ) : ℝ≥0) := by positivity
  have hle : ((2 ^ lam : ℕ) : ℝ≥0) ≤ ((e lam ^ k lam : ℕ) : ℝ≥0) := by
    exact_mod_cast hpow lam
  calc
    ((e lam ^ k lam : ℕ) : ℝ≥0)⁻¹ ≤ ((2 ^ lam : ℕ) : ℝ≥0)⁻¹ :=
      inv_anti₀ hpos hle
    _ = (1 / 2 : ℝ≥0) ^ lam := by
      rw [one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]

end Papers.arxiv_2307_08201
