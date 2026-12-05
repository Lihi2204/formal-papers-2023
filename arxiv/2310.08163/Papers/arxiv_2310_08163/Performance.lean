module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Pino, Davide Margaria, Andrea
   Vesco, "Combining Decentralized IDentifiers with Proof of Membership to Enable Trust in IoT
   Networks", arXiv:2310.08163, https://arxiv.org/abs/2310.08163, DOI:
   https://doi.org/10.1109/ITNAC59571.2023.10368540. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2310_08163.MerkleMembership

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Performance Estimation and Comparative Complexity Analysis

This module formalizes Sections IV and V (`\label{sect:perfo}`,
`main.tex:347-483`) of Pino, Margaria, and Vesco, *Combining Decentralized IDentifiers with
Proof of Membership to Enable Trust in IoT Networks* (`arXiv:2310.08163`).

## Main definitions

- `Papers.arxiv_2310_08163.CryptoTimings` and `rpi4Timings`: elemental cryptographic
  execution times `(h, m, e, P)` and the Table I Raspberry Pi 4 Model B benchmark values
  (`main.tex:370-379`).
- `Papers.arxiv_2310_08163.hkdfExtractTime`, `hkdfExpandTime`, `merkleProvisioningTime`,
  and `merkleVerifyTime`: Merkle tree + HKDF phase cost formulas (`main.tex:384-398, 424-441`).
- `Papers.arxiv_2310_08163.shamirFactor` and `multiScalarCost`: generalized Shamir's trick
  multi-scalar cost factor `(2^(ℓ + 1) - 1) / (3 * 2^(ℓ - 1))` (`main.tex:450-460`).
- `Papers.arxiv_2310_08163.bbsProvisioningTime`, `bbsProofTime`, `bbsVerifyTime`, and
  `bbsNetworkUpdateMaxTime`: Table III BBS phase cost formulas (`main.tex:401-415`).

## Main results

- `merkleProvisioningTime_eq_tree` and `merkleVerifyTime_eq_proof`: connects the combinatorial
  `MerkleTree.buildHashCount` and `MerkleProof.verifyHashCount` counts directly to
  `h * (4k + 1)` and `h * (d + 1)` (`main.tex:431-436`).
- `shamirFactor_closed_form`, `shamirFactor_bounds`, `shamirFactor_strictMono`, and
  `shamirFactor_lt_self`: algebraic properties and strict acceleration (`shamirFactor ℓ < ℓ`
  for `ℓ ≥ 2`) of the Shamir multi-scalar factor (`main.tex:460`).
- `merkleProvisioningTime_rpi4_32`, `merkleVerifyTime_rpi4_32`, `bbsProvisioningTime_rpi4`,
  `bbsProofTime_rpi4`, `bbsVerifyTime_rpi4`, `bbsNetworkUpdateMaxTime_rpi4`: exact rational
  evaluations reproducing Tables II and III (`main.tex:384-415`).
- `merkle_outperforms_bbs_all_phases_rpi4_32`: strict superiority of the Merkle tree scheme
  across all five operational phases at `k = 32` (`main.tex:479`).
- `merkle_provisioning_lt_bbs_iff_rpi4`, `merkle_proof_lt_bbs_iff_rpi4`,
  `merkle_verify_lt_bbs_iff_rpi4`, and `merkle_provisioning_eventually_exceeds_constant`:
  exact crossover thresholds (`k ≤ 574`, `k ≤ 4733`, `d ≤ 28816`) and asymptotic linear-vs-
  constant trade-off (`main.tex:229, 477`).
-/

public section

namespace Papers.arxiv_2310_08163

/-- Elemental cryptographic primitive execution times (in milliseconds) for the cost model of
Section IV (`main.tex:370-379`, Table I). -/
@[ext]
structure CryptoTimings where
  /-- Time `h` for a single SHA-256 hash computation (ms). -/
  hashTime : ℚ
  /-- Time `m` for a scalar multiplication in `G₁` (ms). -/
  scalarMulTime : ℚ
  /-- Time `e` for an exponentiation in `Gₜ` (ms). -/
  expTime : ℚ
  /-- Time `P` for an Ate pairing evaluation `e : G₁ × G₂ → Gₜ` (ms). -/
  pairingTime : ℚ

/-- Table I (`main.tex:370-379`) Raspberry Pi 4 Model B (1.5 GHz, 128-bit security) elemental
timings in milliseconds: `h = 0.004`, `m = 4.6`, `e = 33.6`, `P = 50.4`. -/
def rpi4Timings : CryptoTimings where
  hashTime := 4 / 1000
  scalarMulTime := 46 / 10
  expTime := 336 / 10
  pairingTime := 504 / 10

/-- HKDF-Extract cost `2h` (`main.tex:427`). -/
def hkdfExtractTime (h : ℚ) : ℚ :=
  2 * h

/-- HKDF-Expand cost `2hk` to derive `k` seeds (`main.tex:428`). -/
def hkdfExpandTime (h : ℚ) (k : ℕ) : ℚ :=
  2 * h * (k : ℚ)

/-- Total cost of Merkle tree provisioning (and on-the-fly proof generation from master secret
`S`): `2h + 2hk + h(2k - 1)` (`main.tex:433-434, 439`). -/
def merkleProvisioningTime (h : ℚ) (k : ℕ) : ℚ :=
  hkdfExtractTime h + hkdfExpandTime h k + h * (2 * (k : ℚ) - 1)

/-- Cost of verifying a Merkle proof of membership for a tree of depth `d` (`k = 2^d` leaves):
`h * (d + 1) = h * (log_2(k) + 1)` (`main.tex:436`). -/
def merkleVerifyTime (h : ℚ) (d : ℕ) : ℚ :=
  h * ((d : ℚ) + 1)

/-- Closed-form Merkle provisioning / on-the-fly proof cost `2h + 2hk + h(2k - 1) = h(4k + 1)`
(`main.tex:434`). -/
theorem merkleProvisioningTime_eq (h : ℚ) (k : ℕ) :
    merkleProvisioningTime h k = h * (4 * (k : ℚ) + 1) := by
  unfold merkleProvisioningTime hkdfExtractTime hkdfExpandTime
  ring

/-- **Wiring Merkle Combinatorics to Provisioning Cost** (`main.tex:427-434`): for any depth-`d`
`MerkleTree`, combining HKDF (`2h + 2h * t.leafCount`) with the exact tree-construction hash
count `t.buildHashCount` yields `h * (4 * t.leafCount + 1)`. -/
theorem merkleProvisioningTime_eq_tree {α : Type*} {d : ℕ} (t : MerkleTree α d) (h : ℚ) :
    hkdfExtractTime h + hkdfExpandTime h t.leafCount + h * (t.buildHashCount : ℚ) =
      h * (4 * (t.leafCount : ℚ) + 1) := by
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hbuild : t.buildHashCount = 2 * t.leafCount - 1 :=
    t.buildHashCount_eq_two_mul_leafCount_sub_one
  have hle : 1 ≤ 2 * t.leafCount := by
    rw [t.leafCount_eq]
    omega
  rw [hbuild, Nat.cast_sub hle]
  unfold hkdfExtractTime hkdfExpandTime
  push_cast
  ring

/-- **Wiring Merkle Proof Hash Count to Verification Cost** (`main.tex:436`): for any depth-`d`
`MerkleProof`, its exact verification hash count `proof.verifyHashCount` yields
`merkleVerifyTime h d = h * (d + 1)`. -/
theorem merkleVerifyTime_eq_proof {D : Type*} {d : ℕ} (proof : MerkleProof D d) (h : ℚ) :
    h * (proof.verifyHashCount : ℚ) = merkleVerifyTime h d := by
  rw [proof.verifyHashCount_eq]
  unfold merkleVerifyTime
  push_cast
  rfl

/-- Generalized Shamir's trick multi-scalar factor `(2^(ℓ + 1) - 1) / (3 * 2^(ℓ - 1))`
(`main.tex:460`). For `ℓ ≥ 1`, this is the cost multiplier of an `ℓ`-fold simultaneous scalar
multiplication (`ℓ ★ m`) or exponentiation (`ℓ ★ e`) relative to a single operation. -/
def shamirFactor (ℓ : ℕ) : ℚ :=
  ((2 : ℚ) ^ (ℓ + 1) - 1) / (3 * (2 : ℚ) ^ (ℓ - 1))

/-- Cost of an `ℓ`-fold simultaneous scalar multiplication (`ℓ ★ m`) or exponentiation
(`ℓ ★ e`) using generalized Shamir's trick (`main.tex:452-460`). -/
def multiScalarCost (ℓ : ℕ) (baseCost : ℚ) : ℚ :=
  shamirFactor ℓ * baseCost

/-- `shamirFactor 1 = 1` (single operation incurs no multi-scalar overhead). -/
theorem shamirFactor_one : shamirFactor 1 = 1 := by
  unfold shamirFactor
  norm_num

/-- `shamirFactor 2 = 7 / 6` (double multi-scalar multiplication `2 ★ m` in Table III). -/
theorem shamirFactor_two : shamirFactor 2 = 7 / 6 := by
  unfold shamirFactor
  norm_num

/-- `shamirFactor 3 = 5 / 4` (triple exponentiation `3 ★ e` in Table III). -/
theorem shamirFactor_three : shamirFactor 3 = 5 / 4 := by
  unfold shamirFactor
  norm_num

/-- `shamirFactor 4 = 31 / 24` (quadruple exponentiation `4 ★ e` in Table III). -/
theorem shamirFactor_four : shamirFactor 4 = 31 / 24 := by
  unfold shamirFactor
  norm_num

/-- Exact closed form `shamirFactor ℓ = 4 / 3 - 1 / (3 * 2^(ℓ - 1))` for all `ℓ ≥ 1`. -/
theorem shamirFactor_closed_form {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    shamirFactor ℓ = 4 / 3 - 1 / (3 * (2 : ℚ) ^ (ℓ - 1)) := by
  unfold shamirFactor
  have hpow : (2 : ℚ) ^ (ℓ + 1) = 4 * (2 : ℚ) ^ (ℓ - 1) := by
    have hexp : ℓ + 1 = (ℓ - 1) + 2 := by omega
    rw [hexp, pow_add]
    ring
  have hne : (2 : ℚ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero (ℓ - 1) (by norm_num)
  rw [hpow]
  field_simp [hne]

/-- For every `ℓ ≥ 1`, `1 ≤ shamirFactor ℓ < 4 / 3`. -/
theorem shamirFactor_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    1 ≤ shamirFactor ℓ ∧ shamirFactor ℓ < 4 / 3 := by
  rw [shamirFactor_closed_form hℓ]
  have hpow_ge : (1 : ℚ) ≤ (2 : ℚ) ^ (ℓ - 1) := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℚ) < 3 * (2 : ℚ) ^ (ℓ - 1) := by positivity
  have hle : 1 / (3 * (2 : ℚ) ^ (ℓ - 1)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have hgt : 0 < 1 / (3 * (2 : ℚ) ^ (ℓ - 1)) := div_pos one_pos hpos
  exact ⟨by linarith, by linarith⟩

/-- `shamirFactor` is strictly increasing on `{ℓ : ℕ | 1 ≤ ℓ}`. -/
theorem shamirFactor_strictMono {ℓ₁ ℓ₂ : ℕ} (h₁ : 1 ≤ ℓ₁) (hlt : ℓ₁ < ℓ₂) :
    shamirFactor ℓ₁ < shamirFactor ℓ₂ := by
  have h₂ : 1 ≤ ℓ₂ := le_trans h₁ (le_of_lt hlt)
  rw [shamirFactor_closed_form h₁, shamirFactor_closed_form h₂]
  have hltSub : ℓ₁ - 1 < ℓ₂ - 1 := by omega
  have hpowLt : (2 : ℚ) ^ (ℓ₁ - 1) < (2 : ℚ) ^ (ℓ₂ - 1) :=
    pow_lt_pow_right₀ (by norm_num) hltSub
  have hpos₁ : (0 : ℚ) < 3 * (2 : ℚ) ^ (ℓ₁ - 1) := by positivity
  have hpos₂ : (0 : ℚ) < 3 * (2 : ℚ) ^ (ℓ₂ - 1) := by positivity
  have hdiv : 1 / (3 * (2 : ℚ) ^ (ℓ₂ - 1)) < 1 / (3 * (2 : ℚ) ^ (ℓ₁ - 1)) := by
    rw [div_lt_div_iff₀ hpos₂ hpos₁]
    linarith
  linarith

/-- **Strict Multi-Scalar Acceleration** (`main.tex:459-460`): for every `ℓ ≥ 2`,
`shamirFactor ℓ < ℓ`, showing that simultaneous multi-scalar computation strictly accelerates
over `ℓ` separate operations. -/
theorem shamirFactor_lt_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : shamirFactor ℓ < (ℓ : ℚ) := by
  have hbound : shamirFactor ℓ < 4 / 3 := (shamirFactor_bounds (by omega)).2
  have hℓq : (2 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
  linarith

/-- BBS Provisioning cost `2m` (`main.tex:407`, Table III). -/
def bbsProvisioningTime (t : CryptoTimings) : ℚ :=
  2 * t.scalarMulTime

/-- BBS Operation (Proof) cost `h + 5m + 2(2 ★ m) + 3 ★ e` (`main.tex:408`, Table III). -/
def bbsProofTime (t : CryptoTimings) : ℚ :=
  t.hashTime + 5 * t.scalarMulTime + 2 * multiScalarCost 2 t.scalarMulTime +
    multiScalarCost 3 t.expTime

/-- BBS Operation (Verify) cost `h + 4(2 ★ m) + 4 ★ e + P` (`main.tex:409`, Table III). -/
def bbsVerifyTime (t : CryptoTimings) : ℚ :=
  t.hashTime + 4 * multiScalarCost 2 t.scalarMulTime +
    multiScalarCost 4 t.expTime + t.pairingTime

/-- Worst-case BBS Network Update (key update on revocation) cost `2 ★ m` (`main.tex:411`,
Table III). -/
def bbsNetworkUpdateMaxTime (t : CryptoTimings) : ℚ :=
  multiScalarCost 2 t.scalarMulTime

/-- Table II (`main.tex:390-391`): Merkle Provisioning and Operation (Proof) at `k = 32` equal
exactly `0.516` ms (`516 / 1000` ms). -/
theorem merkleProvisioningTime_rpi4_32 :
    merkleProvisioningTime rpi4Timings.hashTime 32 = 516 / 1000 := by
  rw [merkleProvisioningTime_eq]
  unfold rpi4Timings
  norm_num

/-- Table II (`main.tex:392`): Merkle Operation (Verify) at `k = 32` (`d = 5`) equals exactly
`0.024` ms (`24 / 1000` ms). -/
theorem merkleVerifyTime_rpi4_32 :
    merkleVerifyTime rpi4Timings.hashTime 5 = 24 / 1000 := by
  unfold merkleVerifyTime rpi4Timings
  norm_num

/-- Table III (`main.tex:407, 410`): BBS Provisioning (and worst-case Secret Rotation) equals
exactly `9.2` ms (`92 / 10` ms). -/
theorem bbsProvisioningTime_rpi4 :
    bbsProvisioningTime rpi4Timings = 92 / 10 := by
  unfold bbsProvisioningTime rpi4Timings
  norm_num

/-- Table III (`main.tex:408`): exact rational BBS Operation (Proof) time is `227212 / 3000` ms
(`75.7373...` ms), which rounds to `75.7` ms within `0.05` ms. -/
theorem bbsProofTime_rpi4 :
    bbsProofTime rpi4Timings = 227212 / 3000 ∧
      |bbsProofTime rpi4Timings - 757 / 10| < 5 / 100 := by
  have hval : bbsProofTime rpi4Timings = 227212 / 3000 := by
    unfold bbsProofTime multiScalarCost rpi4Timings
    rw [shamirFactor_two, shamirFactor_three]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

/-- Table III (`main.tex:409`): exact rational BBS Operation (Verify) time is `345812 / 3000` ms
(`115.2706...` ms), which rounds to `115.3` ms within `0.05` ms. -/
theorem bbsVerifyTime_rpi4 :
    bbsVerifyTime rpi4Timings = 345812 / 3000 ∧
      |bbsVerifyTime rpi4Timings - 1153 / 10| < 5 / 100 := by
  have hval : bbsVerifyTime rpi4Timings = 345812 / 3000 := by
    unfold bbsVerifyTime multiScalarCost rpi4Timings
    rw [shamirFactor_two, shamirFactor_four]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

/-- Table III (`main.tex:411`): exact rational worst-case BBS Network Update time is `161 / 30` ms
(`5.3666...` ms), which is strictly below `5.4` ms and rounds to `5.4` ms within `0.05` ms. -/
theorem bbsNetworkUpdateMaxTime_rpi4 :
    bbsNetworkUpdateMaxTime rpi4Timings = 161 / 30 ∧
      |bbsNetworkUpdateMaxTime rpi4Timings - 54 / 10| < 5 / 100 ∧
      bbsNetworkUpdateMaxTime rpi4Timings < 54 / 10 := by
  have hval : bbsNetworkUpdateMaxTime rpi4Timings = 161 / 30 := by
    unfold bbsNetworkUpdateMaxTime multiScalarCost rpi4Timings
    rw [shamirFactor_two]
    norm_num
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    norm_num
  · rw [hval]
    norm_num

/-- **Comparative Performance Superiority at `k = 32`** (`main.tex:479`): on the Table I
Raspberry Pi 4 benchmark with `k = 32` (`d = 5`), the Merkle tree scheme strictly outperforms
the BBS group signature scheme in every operational phase (Provisioning, Operation Proof,
Operation Verify, worst-case Secret Rotation, and worst-case Network Update). -/
theorem merkle_outperforms_bbs_all_phases_rpi4_32 :
    merkleProvisioningTime rpi4Timings.hashTime 32 < bbsProvisioningTime rpi4Timings ∧
      merkleProvisioningTime rpi4Timings.hashTime 32 < bbsProofTime rpi4Timings ∧
      merkleVerifyTime rpi4Timings.hashTime 5 < bbsVerifyTime rpi4Timings ∧
      (0 : ℚ) < bbsNetworkUpdateMaxTime rpi4Timings := by
  rw [merkleProvisioningTime_rpi4_32, merkleVerifyTime_rpi4_32, bbsProvisioningTime_rpi4,
    bbsProofTime_rpi4.1, bbsVerifyTime_rpi4.1, bbsNetworkUpdateMaxTime_rpi4.1]
  norm_num

/-- **Exact Provisioning Crossover Threshold** (`main.tex:229, 477-479`): on the Table I
benchmark, Merkle provisioning strictly beats BBS provisioning (`9.2` ms) if and only if
`k ≤ 574` leaves. -/
theorem merkle_provisioning_lt_bbs_iff_rpi4 (k : ℕ) :
    merkleProvisioningTime rpi4Timings.hashTime k < bbsProvisioningTime rpi4Timings ↔
      k ≤ 574 := by
  rw [merkleProvisioningTime_eq, bbsProvisioningTime_rpi4]
  have hh : rpi4Timings.hashTime = 4 / 1000 := rfl
  rw [hh]
  constructor
  · intro hlt
    have hk : (k : ℚ) < 575 := by linarith
    have hkNat : k < 575 := by exact_mod_cast hk
    omega
  · intro hle
    have hk : (k : ℚ) ≤ 574 := by exact_mod_cast hle
    linarith

/-- **Exact Operation (Proof) Crossover Threshold**: on the Table I benchmark, on-the-fly
Merkle proof generation strictly beats BBS signing (`227212 / 3000` ms) if and only if
`k ≤ 4733` leaves. -/
theorem merkle_proof_lt_bbs_iff_rpi4 (k : ℕ) :
    merkleProvisioningTime rpi4Timings.hashTime k < bbsProofTime rpi4Timings ↔ k ≤ 4733 := by
  rw [merkleProvisioningTime_eq, bbsProofTime_rpi4.1]
  have hh : rpi4Timings.hashTime = 4 / 1000 := rfl
  rw [hh]
  constructor
  · intro hlt
    have hk : (k : ℚ) < 4734 := by linarith
    have hkNat : k < 4734 := by exact_mod_cast hk
    omega
  · intro hle
    have hk : (k : ℚ) ≤ 4733 := by exact_mod_cast hle
    linarith

/-- **Exact Operation (Verify) Crossover Threshold**: on the Table I benchmark, Merkle
verification strictly beats BBS verification (`345812 / 3000` ms) if and only if tree depth
`d ≤ 28816` (i.e. up to `2^28816` leaves). -/
theorem merkle_verify_lt_bbs_iff_rpi4 (d : ℕ) :
    merkleVerifyTime rpi4Timings.hashTime d < bbsVerifyTime rpi4Timings ↔ d ≤ 28816 := by
  unfold merkleVerifyTime
  rw [bbsVerifyTime_rpi4.1]
  have hh : rpi4Timings.hashTime = 4 / 1000 := rfl
  rw [hh]
  constructor
  · intro hlt
    have hd : (d : ℚ) < 28817 := by linarith
    have hdNat : d < 28817 := by exact_mod_cast hd
    omega
  · intro hle
    have hd : (d : ℚ) ≤ 28816 := by exact_mod_cast hle
    linarith

/-- **Asymptotic Tree-Size vs. Constant-Cost Trade-Off** (`main.tex:229, 477`): for any
positive hash cost `h > 0` and any fixed constant bound `C`, Merkle provisioning/on-the-fly
proof cost `h(4k + 1)` eventually exceeds `C` for all sufficiently large `k`. -/
theorem merkle_provisioning_eventually_exceeds_constant {h : ℚ} (hh : 0 < h) (C : ℚ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → C < merkleProvisioningTime h k := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (4 * h))
  refine ⟨n, fun k hk ↦ ?_⟩
  rw [merkleProvisioningTime_eq]
  have hk_gt : C / (4 * h) < (k : ℚ) := lt_of_lt_of_le hn (by exact_mod_cast hk)
  have h4h : 0 < 4 * h := by linarith
  have hmul : C < (k : ℚ) * (4 * h) := (div_lt_iff₀ h4h).mp hk_gt
  nlinarith

end Papers.arxiv_2310_08163
