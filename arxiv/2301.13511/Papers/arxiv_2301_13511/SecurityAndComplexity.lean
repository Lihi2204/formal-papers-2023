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

public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2301_13511.Matching
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Security Analysis, Complexity Accounting, and Concrete Witnesses (Sections 4.1 and 4.3)

Formalizes the security guarantees (Section 2.1 semantic security and Section 4.3 threat models),
Table 2 operation-count and polynomial-time complexity bounds (Section 4.1), and concrete
non-degenerate joint-hypothesis witnesses for Zhiyu Huang, *Privacy-Preserving Online Sharing
Charging Pile Scheme with Different Needs Matching* (`arXiv:2301.13511`), directly connecting to
`CslibFrontier.Crypto.Computational.Paillier.*` under standard Lean axioms.

## Main results

* `Papers.arxiv_2301_13511.paillier_cpa_advantage_le_dcr`,
  `Papers.arxiv_2301_13511.paillier_indcpa_of_dcr`,
  `Papers.arxiv_2301_13511.homomorphic_add_distribution`: IND-CPA security under the
  Decisional Composite Residuosity (DCR) assumption and distributional additive homomorphism,
  recalled 1:1 from `CslibFrontier.Crypto.Computational.Paillier.{Finite,Security}`.
* `Papers.arxiv_2301_13511.circle_of_distance_infinite`,
  `Papers.arxiv_2301_13511.int_distance_at_least_four_locations`: distance-only location
  non-identifiability in `ℝ × ℝ` and `ℤ × ℤ` (Section 4.3, line 290).
* `Papers.arxiv_2301_13511.coord_differences_uniquely_determine_location`: clarifies that
  exposing both decrypted coordinate differences `(d_{x_ij}, d_{y_ij})` from Equation (18)
  alongside `(x_i, y_i)` uniquely recovers `(x_j, y_j)` (Section 4.3 formalization note).
* `Papers.arxiv_2301_13511.proxyTotalOps_eq_sum`,
  `Papers.arxiv_2301_13511.paillier_primitives_polyTime`: Section 4.1 Table 2 operation-count
  identities and polynomial-time complexity of Paillier primitives from `CslibFrontier`.
* `Papers.arxiv_2301_13511.key143General`, `Papers.arxiv_2301_13511.key323Optimized`,
  `Papers.arxiv_2301_13511.witness_end_to_end_protocol`: non-degenerate concrete witnesses
  jointly inhabiting all keys, range hypotheses, eligibility constraints, greedy matching,
  and Section 3.6 result-return theorems.
-/

public section

namespace Papers.arxiv_2301_13511

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Crypto.BalancedModulus
open Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM

/-! ### IND-CPA Security and Distributional Homomorphism (Sections 2.1 and 4.3) -/

/-- **Fixed-modulus IND-CPA reduction to DCR (Section 2.1, line 51; Section 4.3, line 290)**:
the chosen-plaintext advantage of any two-stage adversary `A` against Paillier encryption at
modulus `N` is bounded by the sum of two DCR advantages, recalled 1:1 from
`Cslib.Crypto.paillierCPAAdvantage_le_dcrAdvantage`. -/
theorem paillier_cpa_advantage_le_dcr (N : ℕ) [NeZero N] {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) :
    paillierCPAAdvantage N A ≤
      dcrAdvantage N (paillierToDCR N A false) + dcrAdvantage N (paillierToDCR N A true) :=
  paillierCPAAdvantage_le_dcrAdvantage A

/-- **Asymptotic IND-CPA security of Paillier encryption under DCR (Sections 2.1 and 4.3)**:
under the Decisional Composite Residuosity assumption for a balanced modulus generator with
`n`-bit prime factors, Paillier encryption is IND-CPA secure against all strict-PPT adversaries,
recalled 1:1 from `Cslib.Crypto.Paillier.DCR.indcpaOn_paillier`. -/
theorem paillier_indcpa_of_dcr {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n ↦ ProbComp.eval (gen n)) :
    INDCPAOn validMessages encNat (keyGen gen) encrypt :=
  DCR.indcpaOn_paillier hsize hDCR

/-- **Distributional additive homomorphism (Sections 2.1 and 4.3)**: multiplying two independent
fixed-modulus Paillier encryptions of `m₁` and `m₂` yields the exact distribution of a fresh
encryption of `m₁ + m₂`, recalled 1:1 from
`Cslib.Crypto.eval_paillierEncrypt_mul_paillierEncrypt`. -/
theorem homomorphic_add_distribution (N : ℕ) [NeZero N] (m₁ m₂ : ZMod N) :
    ProbComp.eval (do
        let c₁ ← paillierEncrypt N m₁
        let c₂ ← paillierEncrypt N m₂
        return c₁ * c₂) =
      ProbComp.eval (paillierEncrypt N (m₁ + m₂)) :=
  eval_paillierEncrypt_mul_paillierEncrypt m₁ m₂

/-! ### Location Privacy Analysis (Section 4.3, line 290) -/

/-- **Distance-only location non-identifiability in `ℝ × ℝ` (Section 4.3, line 290)**: given a
buyer location `(xi, yi)` and a positive Euclidean distance `d > 0`, infinitely many candidate
seller locations `(xj, yj) ∈ ℝ × ℝ` lie at distance `d` from `(xi, yi)`. -/
theorem circle_of_distance_infinite (xi yi d : ℝ) (hd : 0 < d) :
    { p : ℝ × ℝ | Real.sqrt ((xi - p.1) ^ 2 + (yi - p.2) ^ 2) = d }.Infinite := by
  let f : ℕ → ℝ × ℝ := fun n ↦
    let t : ℝ := d / ((n : ℝ) + 2)
    (xi + t, yi + Real.sqrt (d ^ 2 - t ^ 2))
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro n₁ n₂ h
    have hfst : xi + d / ((n₁ : ℝ) + 2) = xi + d / ((n₂ : ℝ) + 2) := congrArg Prod.fst h
    have hdiv : d / ((n₁ : ℝ) + 2) = d / ((n₂ : ℝ) + 2) := add_left_cancel hfst
    have hpos1 : (0 : ℝ) < (n₁ : ℝ) + 2 := by positivity
    have hpos2 : (0 : ℝ) < (n₂ : ℝ) + 2 := by positivity
    field_simp [hpos1.ne', hpos2.ne'] at hdiv
    exact_mod_cast (show (n₁ : ℝ) = (n₂ : ℝ) by linarith)
  · intro n
    set t : ℝ := d / ((n : ℝ) + 2)
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have ht_lt : t < d := by
      dsimp only [t]
      exact div_lt_self hd (by linarith)
    have ht_pos : 0 < t := div_pos hd (by linarith)
    have hnonneg : 0 ≤ d ^ 2 - t ^ 2 := by nlinarith
    have hsq : Real.sqrt (d ^ 2 - t ^ 2) ^ 2 = d ^ 2 - t ^ 2 := Real.sq_sqrt hnonneg
    change Real.sqrt ((xi - (xi + t)) ^ 2 + (yi - (yi + Real.sqrt (d ^ 2 - t ^ 2))) ^ 2) = d
    have hsum : (xi - (xi + t)) ^ 2 + (yi - (yi + Real.sqrt (d ^ 2 - t ^ 2))) ^ 2 = d ^ 2 := by
      calc (xi - (xi + t)) ^ 2 + (yi - (yi + Real.sqrt (d ^ 2 - t ^ 2))) ^ 2
          = t ^ 2 + Real.sqrt (d ^ 2 - t ^ 2) ^ 2 := by ring
        _ = t ^ 2 + (d ^ 2 - t ^ 2) := by rw [hsq]
        _ = d ^ 2 := by ring
    rw [hsum, Real.sqrt_sq hd.le]

/-- **Discrete lattice distance non-identifiability (Section 4.3, line 290)**: for any integer
buyer location `(xi, yi)` and any nonzero integer offset `(dx, dy)`, there are at least `4`
distinct integer seller locations at the exact same Euclidean distance `euclideanDistance dx dy`. -/
theorem int_distance_at_least_four_locations (xi yi dx dy : ℤ) (hne : dx ≠ 0 ∨ dy ≠ 0) :
    ∃ S : Finset (ℤ × ℤ), 4 ≤ S.card ∧
      ∀ p ∈ S, euclideanDistance (xi - p.1) (yi - p.2) = euclideanDistance dx dy := by
  let p0 : ℤ × ℤ := (xi - dx, yi - dy)
  let p1 : ℤ × ℤ := (xi + dy, yi - dx)
  let p2 : ℤ × ℤ := (xi + dx, yi + dy)
  let p3 : ℤ × ℤ := (xi - dy, yi + dx)
  refine ⟨{p0, p1, p2, p3}, ?_, ?_⟩
  · have h01 : p0 ≠ p1 := fun h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only [p0, p1] at h1 h2; omega
    have h02 : p0 ≠ p2 := fun h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only [p0, p2] at h1 h2; omega
    have h03 : p0 ≠ p3 := fun h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only [p0, p3] at h1 h2; omega
    have h12 : p1 ≠ p2 := fun h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only [p1, p2] at h1 h2; omega
    have h13 : p1 ≠ p3 := fun h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only [p1, p3] at h1 h2; omega
    have h23 : p2 ≠ p3 := fun h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only [p2, p3] at h1 h2; omega
    have hm2 : p2 ∉ ({p3} : Finset (ℤ × ℤ)) := by simp [h23]
    have hm1 : p1 ∉ ({p2, p3} : Finset (ℤ × ℤ)) := by simp [h12, h13]
    have hm0 : p0 ∉ ({p1, p2, p3} : Finset (ℤ × ℤ)) := by simp [h01, h02, h03]
    rw [Finset.card_insert_of_notMem hm0, Finset.card_insert_of_notMem hm1,
      Finset.card_insert_of_notMem hm2, Finset.card_singleton]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
    · apply euclideanDistance_eq_of_sq_add_sq_eq
      dsimp only [p0, p1, p2, p3]
      ring

/-- **Formalization note on Section 4.3 (line 290) — coordinate-difference exposure**: while
Euclidean distance alone leaves infinitely many candidate positions indistinguishable, if an
attacker obtains both separate decrypted coordinate differences `dx = xi - xj` and
`dy = yi - yj` produced by Equation (18) at the cloud server alongside `(xi, yi)`, then the
seller's exact position `(xj, yj)` is uniquely determined. -/
theorem coord_differences_uniquely_determine_location (xi yi dx dy xj yj : ℤ) :
    (xi - xj = dx ∧ yi - yj = dy) ↔ (xj = xi - dx ∧ yj = yi - dy) := by
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩)

/-! ### Complexity and Table 2 Operation-Count Accounting (Section 4.1) -/

/-- Total homomorphic ciphertext operations performed by the proxy server (and corresponding
decryption calls at the cloud server) for `numBuyers` buyers, `numSellers` sellers, and
`attrsPerUser` encrypted fields per participant (Section 4.1, Table 2: `I * J * k`). -/
@[expose] def proxyTotalOps (numBuyers numSellers attrsPerUser : ℕ) : ℕ :=
  numBuyers * numSellers * attrsPerUser

/-- Number of homomorphic ciphertext operations in `proxyProcess` for a single buyer-seller pair
with `numDemands` auxiliary demands: `3` base differences (`x, y, price`) plus `numDemands`
demand sums and `numDemands` demand price differences. -/
@[expose] def proxyPairOpCount (numDemands : ℕ) : ℕ :=
  3 + 2 * numDemands

/-- **Table 2 operation count (`I * J * k`)**: summing `attrsPerUser` homomorphic operations over
every buyer-seller pair `(i, j)` yields exactly `numBuyers * numSellers * attrsPerUser`. -/
theorem proxyTotalOps_eq_sum (numBuyers numSellers attrsPerUser : ℕ) :
    ∑ _ : Fin numBuyers, ∑ _ : Fin numSellers, attrsPerUser =
      proxyTotalOps numBuyers numSellers attrsPerUser := by
  unfold proxyTotalOps
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Polynomial-time complexity of Paillier operations (Section 4.1)**: key generation and
encryption are strict PPT, and decryption and homomorphic addition are polynomial-time computable,
directly recalled from `CslibFrontier.Crypto.Computational.Paillier`. -/
theorem paillier_primitives_polyTime {gen : ℕ → ProbComp Desc}
    (hgen : IsPPTOn encUnary encDesc gen) :
    IsPPTOn encUnary (encPair encBits encBits) (keyGen gen) ∧
      IsPPTOn (encPair encUnary (encPair encBits encNat)) encBits
        (fun ⟨n, pk, m⟩ ↦ encrypt n pk m) ∧
      ComputableInPolyTime (fun x : List Bool × List Bool ↦ decrypt x.1 x.2)
        (encPair encBits encBits) encBits ∧
      ComputableInPolyTime (fun ⟨pk, ct₁, ct₂⟩ ↦ addCiphertexts pk ct₁ ct₂)
        (encPair encBits (encPair encBits encBits)) encBits :=
  ⟨isPPTOn_keyGen hgen, isPPTOn_encrypt, computableInPolyTime_decrypt,
    computableInPolyTime_addCiphertexts⟩

/-! ### Non-Degenerate Concrete Joint-Hypothesis Witnesses -/

/-- Balanced RSA modulus description `(11, 13)` (`n = 143`, `11.size = 13.size = 4`). -/
@[expose] def desc143 : Desc :=
  ⟨(11, 13), ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Concrete non-optimized Paillier key with `p = 11`, `q = 13`, `n = 143`, `λ = 60`, and
generator `g = 2 ≠ n + 1`. -/
@[expose] def key143General : PaillierKey where
  p := 11
  q := 13
  p_prime := by decide
  q_prime := by decide
  p_ne_q := by decide
  g := ZMod.unitOfCoprime 2 (by decide)
  g_valid := by
    have hcop : (((((ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 ((11 * 13) ^ 2))) ^
        Nat.lcm (11 - 1) (13 - 1) : (ZMod ((11 * 13) ^ 2))ˣ) :
        ZMod ((11 * 13) ^ 2)).val - 1) / (11 * 13)).Coprime (11 * 13) := by
      decide
    exact (ZMod.isUnit_iff_coprime _ _).mpr hcop

/-- Concrete parameter-optimized Paillier key with `p = 11`, `q = 13`, `n = 143`, `g = 144`,
constructed directly from `desc143`. -/
@[expose] def key143Optimized : PaillierKey :=
  PaillierKey.ofBalancedDesc desc143

/-- Concrete parameter-optimized Paillier return key with `p = 17`, `q = 19`, `n = 323`,
`λ = 144`, and `g = 324 = 1 + 323` (large enough to encrypt `key143General`'s private key
components `λ = 60 < 323` and `μ.val < 143 < 323`). -/
@[expose] def key323Optimized : PaillierKey :=
  PaillierKey.optimized 17 19 (by decide) (by decide) (by decide) (by decide)

/-- Witness buyers (2 EV buyers with 2 auxiliary demands) for the concrete end-to-end protocol
instantiation. -/
@[expose] def witnessBuyers : Fin 2 → EVBuyer 2
  | ⟨0, _⟩ =>
    { x := 10
      y := 5
      price := 30
      maxDist := 10
      demand := ![true, true]
      demandPrice := ![12, 15]
      weightDist := 2
      weightPrice := 1
      weightDemand := ![1, 1] }
  | ⟨1, _⟩ =>
    { x := 2
      y := 3
      price := 25
      maxDist := 13
      demand := ![true, true]
      demandPrice := ![10, 14]
      weightDist := 1
      weightPrice := 2
      weightDemand := ![1, 1] }

/-- Witness charging pile sellers (3 PCP sellers with 2 auxiliary capabilities): sellers `0` and
`1` are eligible for the buyers with distinct matching indices, while seller `2` is ineligible
(distance too large and missing the second demand). -/
@[expose] def witnessSellers : Fin 3 → ChargingPileSeller 2
  | ⟨0, _⟩ =>
    { x := 13
      y := 9
      price := 20
      demand := ![true, true]
      demandPrice := ![8, 10] }
  | ⟨1, _⟩ =>
    { x := 10
      y := 6
      price := 22
      demand := ![true, true]
      demandPrice := ![9, 11] }
  | ⟨2, _⟩ =>
    { x := 40
      y := 40
      price := 15
      demand := ![true, false]
      demandPrice := ![5, 5] }

/-- Non-trivial randomness tuple (`r ≠ 1`) in `(ZMod 143)ˣ` for buyer encryption. -/
@[expose] def witnessBuyerRand : ParticipantRandomness key143General 2 where
  rx := ZMod.unitOfCoprime 3 (by decide)
  ry := ZMod.unitOfCoprime 5 (by decide)
  rPrice := ZMod.unitOfCoprime 7 (by decide)
  rDemand := ![ZMod.unitOfCoprime 2 (by decide), ZMod.unitOfCoprime 4 (by decide)]
  rDemandPrice := ![ZMod.unitOfCoprime 6 (by decide), ZMod.unitOfCoprime 8 (by decide)]

/-- Non-trivial randomness tuple (`r ≠ 1`) in `(ZMod 143)ˣ` for seller encryption. -/
@[expose] def witnessSellerRand : ParticipantRandomness key143General 2 where
  rx := ZMod.unitOfCoprime 9 (by decide)
  ry := ZMod.unitOfCoprime 10 (by decide)
  rPrice := ZMod.unitOfCoprime 12 (by decide)
  rDemand := ![ZMod.unitOfCoprime 14 (by decide), ZMod.unitOfCoprime 15 (by decide)]
  rDemandPrice := ![ZMod.unitOfCoprime 16 (by decide), ZMod.unitOfCoprime 17 (by decide)]

/-- Decrypted cloud-server pair info for witness buyer `0` and witness seller `1`. -/
@[expose] def witnessCloudInfo01 : DecryptedPairInfo 2 :=
  cloudDecryptCRT key143General
    (proxyProcess (encryptBuyer key143General (witnessBuyers 0) witnessBuyerRand)
      (encryptSeller key143General (witnessSellers 1) witnessSellerRand))

/-- **Concrete joint non-vacuity witness for the full charging-pile protocol**:
simultaneously inhabits the general non-optimized key `key143General` (`g = 2`), the
parameter-optimized return key `key323Optimized` (`g = 324`, `τ = 83`), `InPlaintextRange`,
eligibility and non-eligibility separation (`seller 0, 1` eligible vs. `seller 2` ineligible),
encrypted proxy/CRT matching soundness, greedy matching (`2` matched pairs), and Section 3.6
secret-key and counterparty recovery. -/
theorem witness_end_to_end_protocol :
    -- (1) Plaintext range holds for eligible pairs and seller 0, 1 are eligible while 2 is not.
    InPlaintextRange key143General.modulus (witnessBuyers 0) (witnessSellers 0) ∧
    IsEligible (witnessBuyers 0) (witnessSellers 0) ∧
    IsEligible (witnessBuyers 0) (witnessSellers 1) ∧
    ¬ IsEligible (witnessBuyers 0) (witnessSellers 2) ∧
    -- (2) Seller 1 has strictly smaller matching index W for buyer 0 than seller 0.
    matchingIndex (witnessBuyers 0) (witnessSellers 1) <
      matchingIndex (witnessBuyers 0) (witnessSellers 0) ∧
    -- (3) Encrypted proxy + CRT cloud matching matches plaintext eligibility and W_ij.
    (CloudEligible (witnessBuyers 0).maxDist witnessCloudInfo01 ∧
      cloudMatchingIndex (witnessBuyers 0).weightDist (witnessBuyers 0).weightPrice
        (witnessBuyers 0).weightDemand witnessCloudInfo01 =
        matchingIndex (witnessBuyers 0) (witnessSellers 1)) ∧
    -- (4) Greedy matching assigns both buyers to distinct eligible sellers.
    (greedyMatch witnessBuyers witnessSellers).length = 2 ∧
    -- (5) Result-return protocol recovers exact (λ, μ) and seller 1's (x, y, price).
    (optDecryptNat key323Optimized.modulus (83 * key323Optimized.lambda)
        (optEncrypt key323Optimized.modulus key143General.lambda 5) = key143General.lambda ∧
      optDecryptNat key323Optimized.modulus (83 * key323Optimized.lambda)
        (optEncrypt key323Optimized.modulus key143General.mu.val 7) = key143General.mu.val ∧
      (key143General.decrypt
        (encryptSeller key143General (witnessSellers 1) witnessSellerRand).cx).valMinAbs = 10 ∧
      (key143General.decrypt
        (encryptSeller key143General (witnessSellers 1) witnessSellerRand).cy).valMinAbs = 6 ∧
      (key143General.decrypt
        (encryptSeller key143General (witnessSellers 1) witnessSellerRand).cPrice).valMinAbs =
        22) := by
  have hrange00 : InPlaintextRange key143General.modulus (witnessBuyers 0) (witnessSellers 0) :=
    (inPlaintextRange_iff _ _ _).mpr ⟨by decide, by decide, by decide, by decide, fun d => by
      fin_cases d <;> decide⟩
  have hrange01 : InPlaintextRange key143General.modulus (witnessBuyers 0) (witnessSellers 1) :=
    (inPlaintextRange_iff _ _ _).mpr ⟨by decide, by decide, by decide, by decide, fun d => by
      fin_cases d <;> decide⟩
  have hdist00 : euclideanDistance ((witnessBuyers 0).x - (witnessSellers 0).x)
      ((witnessBuyers 0).y - (witnessSellers 0).y) = 5 :=
    euclideanDistance_eq_of_sq_eq (by norm_num) (by norm_num [witnessBuyers, witnessSellers])
  have hdist01 : euclideanDistance ((witnessBuyers 0).x - (witnessSellers 1).x)
      ((witnessBuyers 0).y - (witnessSellers 1).y) = 1 :=
    euclideanDistance_eq_of_sq_eq (by norm_num) (by norm_num [witnessBuyers, witnessSellers])
  have helig00 : IsEligible (witnessBuyers 0) (witnessSellers 0) :=
    (isEligible_iff _ _).mpr ⟨by rw [hdist00]; norm_num [witnessBuyers], fun d => by
      fin_cases d <;> decide⟩
  have helig01 : IsEligible (witnessBuyers 0) (witnessSellers 1) :=
    (isEligible_iff _ _).mpr ⟨by rw [hdist01]; norm_num [witnessBuyers], fun d => by
      fin_cases d <;> decide⟩
  have hnotelig02 : ¬ IsEligible (witnessBuyers 0) (witnessSellers 2) := by
    intro h
    have hdem := ((isEligible_iff _ _).mp h).2 1
    exact absurd hdem.1.2 (by decide)
  have hw00 : matchingIndex (witnessBuyers 0) (witnessSellers 0) = 29 := by
    rw [matchingIndex_eq_weighted_sum, hdist00]
    simp [witnessBuyers, witnessSellers, Fin.sum_univ_two]
    norm_num
  have hw01 : matchingIndex (witnessBuyers 0) (witnessSellers 1) = 17 := by
    rw [matchingIndex_eq_weighted_sum, hdist01]
    simp [witnessBuyers, witnessSellers, Fin.sum_univ_two]
    norm_num
  have hltW : matchingIndex (witnessBuyers 0) (witnessSellers 1) <
      matchingIndex (witnessBuyers 0) (witnessSellers 0) := by
    rw [hw01, hw00]
    norm_num
  have henc := encrypted_eligibility_and_index_eq key143General (witnessBuyers 0)
    (witnessSellers 1) hrange01 witnessBuyerRand witnessSellerRand
  have hdist10 : euclideanDistance ((witnessBuyers 1).x - (witnessSellers 0).x)
      ((witnessBuyers 1).y - (witnessSellers 0).y) < 13 :=
    euclideanDistance_lt_of_sq_lt (by norm_num) (by norm_num [witnessBuyers, witnessSellers])
  have hdist11 : euclideanDistance ((witnessBuyers 1).x - (witnessSellers 1).x)
      ((witnessBuyers 1).y - (witnessSellers 1).y) < 13 :=
    euclideanDistance_lt_of_sq_lt (by norm_num) (by norm_num [witnessBuyers, witnessSellers])
  have helig10 : IsEligible (witnessBuyers 1) (witnessSellers 0) :=
    (isEligible_iff _ _).mpr ⟨hdist10, fun d => by fin_cases d <;> decide⟩
  have helig11 : IsEligible (witnessBuyers 1) (witnessSellers 1) :=
    (isEligible_iff _ _).mpr ⟨hdist11, fun d => by fin_cases d <;> decide⟩
  have hmatch_len : (greedyMatch witnessBuyers witnessSellers).length = 2 := by
    refine greedyMatch_length_eq_of_eligible_pool witnessBuyers witnessSellers
      ({(0 : Fin 3), 1} : Finset (Fin 3)) (by decide) fun i j hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    fin_cases i <;> rcases hj with rfl | rfl
    · exact helig00
    · exact helig01
    · exact helig10
    · exact helig11
  have hret := result_return_decrypt_sk_and_counterparty key143General key323Optimized
    (tau := 83) (rLam := 5) (rMu := 7)
    (by decide)
    (by decide)
    (lt_trans (ZMod.val_lt _) (by decide : key143General.modulus < key323Optimized.modulus))
    (by decide)
    (by decide)
    (witnessSellers 1) witnessSellerRand
    (by decide) (by decide) (by decide)
  refine ⟨hrange00, helig00, helig01, hnotelig02, hltW, ⟨henc.1.mpr helig01, henc.2⟩, hmatch_len,
    hret⟩

end Papers.arxiv_2301_13511
