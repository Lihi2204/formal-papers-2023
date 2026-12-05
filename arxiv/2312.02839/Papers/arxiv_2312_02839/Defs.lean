module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Low-complexity Linear Multicast Beamforming for Cache-aided MIMO
   Communications", arXiv:2312.02839 (v1), https://arxiv.org/abs/2312.02839v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model, Cache Placement, and Multicast Signal Decomposition (`arXiv:2312.02839v1`)

Formalization of Section II (System Model) of Mohammad NaseriTehrani, MohammadJavad Salehi,
and Antti Tölli, *Low-complexity Linear Multicast Beamforming for Cache-aided MIMO
Communications* (`arXiv:2312.02839v1`), under standard Lean axioms.

## Main declarations

- **Network & Gaussian Channel/Noise Laws**:
  `Papers.arxiv_2312_02839.MimoCodedCachingNetwork`,
  `Papers.arxiv_2312_02839.channelLaw`,
  `Papers.arxiv_2312_02839.noiseLaw`,
  `Papers.arxiv_2312_02839.MimoCodedCachingNetwork.snr`,
  `Papers.arxiv_2312_02839.MimoCodedCachingNetwork.cacheSize`,
  `Papers.arxiv_2312_02839.MimoCodedCachingNetwork.codedCachingGain_eq`.
- **Uncoded Symmetric Placement, Subpacketization & XOR Delivery**:
  `Papers.arxiv_2312_02839.subfileIndices`,
  `Papers.arxiv_2312_02839.cachedSubfileIndices`,
  `Papers.arxiv_2312_02839.subpacketizationLevel`,
  `Papers.arxiv_2312_02839.MimoCodedCachingNetwork.subpacketization`,
  `Papers.arxiv_2312_02839.MimoCodedCachingNetwork.userCacheMemory_eq`,
  `Papers.arxiv_2312_02839.xorCodeword`,
  `Papers.arxiv_2312_02839.decodeXorCodeword_eq`,
  `Papers.arxiv_2312_02839.twoUserXor_decode_left`,
  `Papers.arxiv_2312_02839.twoUserXor_decode_right`.
- **Receive Signal & Symmetric Delivery Rate**:
  `Papers.arxiv_2312_02839.rxSignal`,
  `Papers.arxiv_2312_02839.slotDuration`,
  `Papers.arxiv_2312_02839.symmetricRate`,
  `Papers.arxiv_2312_02839.symmetricRate_eq_mul_div`,
  `Papers.arxiv_2312_02839.symmetricRate_const`.
- **Achievable DoF, Sub-Stream Splitting & Multicast Signal Decomposition**:
  `Papers.arxiv_2312_02839.maxPerUserStreams`,
  `Papers.arxiv_2312_02839.IsDofFeasible`,
  `Papers.arxiv_2312_02839.dofObjective`,
  `Papers.arxiv_2312_02839.maxDof`,
  `Papers.arxiv_2312_02839.substreamCount`,
  `Papers.arxiv_2312_02839.multicastGroups`,
  `Papers.arxiv_2312_02839.desiredGroups`,
  `Papers.arxiv_2312_02839.interferingGroups`,
  `Papers.arxiv_2312_02839.groupBeamformerMatrix`,
  `Papers.arxiv_2312_02839.multicastTxVector`,
  `Papers.arxiv_2312_02839.rxSignal_multicast_decomp`.

## Source correspondence

- `SYSTEM_MODEL.tex` (`arXiv:2312.02839v1`, Section II):
  - Section II-A: `MimoCodedCachingNetwork`, `channelLaw`,
    `noiseLaw`, `MimoCodedCachingNetwork.cacheSize`, `MimoCodedCachingNetwork.codedCachingGain_eq`,
    `subfileIndices`, `cachedSubfileIndices`, `MimoCodedCachingNetwork.userCacheMemory_eq`,
    `subpacketizationLevel`, `MimoCodedCachingNetwork.deliverySlots`.
  - Eq. `(1)`: `rxSignal`, `rxSignal_apply`.
  - Eq. `(2)`: `slotDuration`, `symmetricRate`,
    `symmetricRate_eq_inv_sum`, `symmetricRate_eq_mul_div`, `symmetricRate_const`,
    `symmetricRate_const_zero_cache`.
  - Section II-B: `xorCodeword`,
    `mem_cachedSubfileIndices_erase`, `decodeXorCodeword_eq`, `twoUserXor_decode_left`,
    `twoUserXor_decode_right`.
  - Eq. `(3)`: `maxPerUserStreams`, `IsDofFeasible`, `dofObjective`,
    `maxDof`, `dofObjective_le_maxDof`, `exists_omega_maxDof_eq`, `substreamCount`,
    `substreamCount_spec`, `substreamCount_minimal`, `substreamCount_mul_eq_of_dvd`.
  - Eq. `(4)` & Eq. `(5)`:
    `multicastGroups`, `desiredGroups`, `interferingGroups`, `groupBeamformerMatrix`,
    `multicastTxVector`, `multicastTxVector_eq_sum_smul`, `rxSignal_multicast_decomp`.

## Formalization notes

No discrepancies in Section II.
-/

public section

namespace Papers.arxiv_2312_02839

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Network Architecture and Gaussian Channel/Noise Laws -/

/-- Cache-aided MIMO broadcast network with `L` transmit spatial dimensions serving `K` users
each with `G` receive spatial dimensions, content library of `N` unit-sized files, coded caching
gain `t`, per-slot served user count `Ω` satisfying `t + 1 ≤ Ω ≤ min K (t + L)`, transmit power
budget `P_T > 0`, and additive receiver noise variance `N0 > 0`. -/
@[ext]
structure MimoCodedCachingNetwork where
  /-- Number of cache-enabled users `K`. -/
  K : ℕ
  /-- Number of unit-sized files `N` in the server library. -/
  N : ℕ
  /-- Integer coded caching gain `t = K * M / N`. -/
  t : ℕ
  /-- Transmitter spatial multiplexing gain `L`. -/
  L : ℕ
  /-- Per-user receiver spatial multiplexing gain `G`. -/
  G : ℕ
  /-- Number of users `Ω` served simultaneously in each delivery interval. -/
  Ω : ℕ
  /-- Transmit power budget `P_T`. -/
  P_T : ℝ
  /-- Receiver circularly symmetric Gaussian noise variance `N0`. -/
  N0 : ℝ
  /-- At least one user is present in the network. -/
  hK : 1 ≤ K
  /-- Coded caching gain does not exceed the number of users. -/
  ht : t ≤ K
  /-- Each transmission serves at least `t + 1` users. -/
  hΩ_low : t + 1 ≤ Ω
  /-- Each transmission serves at most `min K (t + L)` users. -/
  hΩ_high : Ω ≤ min K (t + L)
  /-- Each user has at least one receive spatial dimension. -/
  hG : 1 ≤ G
  /-- The base station has at least one transmit spatial dimension. -/
  hL : 1 ≤ L
  /-- Transmit power budget is strictly positive. -/
  hPT : 0 < P_T
  /-- Receiver noise variance is strictly positive. -/
  hN0 : 0 < N0

/-- Probability distribution `𝒞𝒩(0, I)` of an i.i.d. zero-mean unit-variance complex Gaussian
MIMO channel matrix `H_k ∈ ℂ^{G × L}`. -/
@[expose] noncomputable def channelLaw (G L : ℕ) : Measure (Matrix (Fin G) (Fin L) ℂ) :=
  stdComplexGaussianMatrix G L

theorem channelLaw_def (G L : ℕ) : channelLaw G L = stdComplexGaussianMatrix G L := rfl

/-- The i.i.d. complex Gaussian MIMO channel law is a probability measure. -/
instance isProbabilityMeasure_channelLaw (G L : ℕ) : IsProbabilityMeasure (channelLaw G L) := by
  rw [channelLaw_def]
  infer_instance

/-- Every MIMO channel matrix distributed according to `channelLaw G L` has zero mean. -/
theorem integral_id_channelLaw (G L : ℕ) :
    ∫ H : Matrix (Fin G) (Fin L) ℂ, H ∂channelLaw G L = 0 := by
  rw [channelLaw_def]
  exact integral_id_complexGaussianMatrix G L 0 1

/-- Probability distribution `𝒞𝒩(0, N0 • I_G)` of the circularly symmetric complex Gaussian
receiver noise vector in `ℂ^G`. -/
@[expose] noncomputable def noiseLaw (G : ℕ) (N0 : ℝ) : Measure (Fin G → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 ((N0 : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ))

theorem noiseLaw_def (G : ℕ) (N0 : ℝ) :
    noiseLaw G N0 =
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ)) := rfl

/-- The circularly symmetric complex Gaussian noise law is a probability measure. -/
instance isProbabilityMeasure_noiseLaw (G : ℕ) (N0 : ℝ) :
    IsProbabilityMeasure (noiseLaw G N0) := by
  rw [noiseLaw_def]
  infer_instance

/-- The receiver noise vector under `noiseLaw G N0` has zero mean. -/
theorem integral_id_noiseLaw (G : ℕ) (N0 : ℝ) :
    ∫ z : Fin G → ℂ, z ∂noiseLaw G N0 = 0 := by
  rw [noiseLaw_def]
  exact TauCeti.Probability.integral_id_properComplexGaussianMeasure 0 _

/-! ### 2. Cache Placement, Subpacketization, and XOR Delivery -/

/-- All `t`-element user subsets indexing the `Nat.choose K t` subfiles `W_𝒫` of each file. -/
@[expose] def subfileIndices (K t : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)).powersetCard t

theorem subfileIndices_def (K t : ℕ) :
    subfileIndices K t = (Finset.univ : Finset (Fin K)).powersetCard t := rfl

@[simp, grind =]
theorem mem_subfileIndices {K t : ℕ} {P : Finset (Fin K)} :
    P ∈ subfileIndices K t ↔ P.card = t := by
  simp [subfileIndices]

@[simp]
theorem card_subfileIndices (K t : ℕ) : (subfileIndices K t).card = Nat.choose K t := by
  simp [subfileIndices]

/-- Subfile index subsets `𝒫 ⊆ [K]` with `|𝒫| = t` stored in the cache of user `k` (`k ∈ 𝒫`). -/
@[expose] def cachedSubfileIndices (K t : ℕ) (k : Fin K) : Finset (Finset (Fin K)) :=
  (subfileIndices K t).filter (fun P ↦ k ∈ P)

theorem cachedSubfileIndices_def (K t : ℕ) (k : Fin K) :
    cachedSubfileIndices K t k = (subfileIndices K t).filter (fun P ↦ k ∈ P) := rfl

@[simp, grind =]
theorem mem_cachedSubfileIndices {K t : ℕ} {k : Fin K} {P : Finset (Fin K)} :
    P ∈ cachedSubfileIndices K t k ↔ P.card = t ∧ k ∈ P := by
  simp [cachedSubfileIndices]

/-- Each user caches `Nat.choose (K - 1) (t - 1)` subfiles per file when `1 ≤ t`. -/
theorem card_cachedSubfileIndices {K t : ℕ} (ht : 1 ≤ t) (k : Fin K) :
    (cachedSubfileIndices K t k).card = Nat.choose (K - 1) (t - 1) := by
  have hbij : (cachedSubfileIndices K t k).card =
      (((Finset.univ : Finset (Fin K)).erase k).powersetCard (t - 1)).card := by
    refine Finset.card_bij (fun P _ ↦ P.erase k) ?_ ?_ ?_
    · intro P hP
      rw [mem_cachedSubfileIndices] at hP
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase k (Finset.subset_univ P), ?_⟩
      rw [Finset.card_erase_of_mem hP.2, hP.1]
    · intro P₁ hP₁ P₂ hP₂ heq
      rw [mem_cachedSubfileIndices] at hP₁ hP₂
      rw [← Finset.insert_erase hP₁.2, ← Finset.insert_erase hP₂.2, heq]
    · intro Q hQ
      rw [Finset.mem_powersetCard] at hQ
      have hkQ : k ∉ Q := fun hk ↦ (Finset.notMem_erase k Finset.univ) (hQ.1 hk)
      refine ⟨insert k Q, ?_, Finset.erase_insert hkQ⟩
      rw [mem_cachedSubfileIndices]
      refine ⟨?_, Finset.mem_insert_self k Q⟩
      rw [Finset.card_insert_of_notMem hkQ, hQ.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin]

/-- Subpacketization level `Θ = Nat.choose K t * Nat.choose (K - t - 1) (Ω - t - 1)`. -/
@[expose] def subpacketizationLevel (K t Ω : ℕ) : ℕ :=
  Nat.choose K t * Nat.choose (K - t - 1) (Ω - t - 1)

theorem subpacketizationLevel_def (K t Ω : ℕ) :
    subpacketizationLevel K t Ω = Nat.choose K t * Nat.choose (K - t - 1) (Ω - t - 1) := rfl

private lemma sub_mul_choose_eq (n k : ℕ) (hk : k ≤ n) :
    (n - k) * Nat.choose n k = (k + 1) * Nat.choose n (k + 1) := by
  have h1 := Nat.add_one_mul_choose_eq n k
  have h2 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
    Nat.choose_succ_succ n k
  have h3 : (n - k) + (k + 1) = n + 1 := by omega
  have h4 : ((n - k) + (k + 1)) * Nat.choose n k =
      (Nat.choose n k + Nat.choose n (k + 1)) * (k + 1) := by
    rw [h3, ← h2]
    exact h1
  nlinarith

/-- Exact combinatorial identity `(K - t) * Θ = choose K Ω * Ω * choose (Ω - 1) t` relating
total uncached subpackets across all `K` users to subpackets delivered over `choose K Ω` slots. -/
theorem subpacketization_conservation_nat {K t Ω : ℕ} (hΩ_low : t + 1 ≤ Ω) :
    (K - t) * subpacketizationLevel K t Ω =
      Nat.choose K Ω * Ω * Nat.choose (Ω - 1) t := by
  rw [subpacketizationLevel_def]
  by_cases hΩK : Ω ≤ K
  · have htK : t ≤ K := by omega
    have h1 : (K - t) * Nat.choose K t = (t + 1) * Nat.choose K (t + 1) :=
      sub_mul_choose_eq K t htK
    have h2 : Nat.choose K (t + 1) * Nat.choose (K - (t + 1)) (Ω - (t + 1)) =
        Nat.choose K Ω * Nat.choose Ω (t + 1) := by
      simpa [Nat.sub_sub] using (Nat.choose_mul (n := K) hΩ_low).symm
    have h3 : (t + 1) * Nat.choose Ω (t + 1) = Ω * Nat.choose (Ω - 1) t := by
      have hsub := Nat.add_one_mul_choose_eq (Ω - 1) t
      have hΩ1 : Ω - 1 + 1 = Ω := by omega
      rw [hΩ1] at hsub
      linarith
    have hsub : K - t - 1 = K - (t + 1) := rfl
    have hsub2 : Ω - t - 1 = Ω - (t + 1) := rfl
    calc
      (K - t) * (Nat.choose K t * Nat.choose (K - t - 1) (Ω - t - 1))
          = ((K - t) * Nat.choose K t) * Nat.choose (K - (t + 1)) (Ω - (t + 1)) := by
            rw [hsub, hsub2, mul_assoc]
      _ = (t + 1) * (Nat.choose K (t + 1) * Nat.choose (K - (t + 1)) (Ω - (t + 1))) := by
            rw [h1, mul_assoc]
      _ = Nat.choose K Ω * ((t + 1) * Nat.choose Ω (t + 1)) := by
            rw [h2]; ring
      _ = Nat.choose K Ω * Ω * Nat.choose (Ω - 1) t := by
            rw [h3]; ring
  · have hgt2 : K < Ω := by omega
    rw [Nat.choose_eq_zero_of_lt hgt2]
    by_cases hKt : K ≤ t
    · have hsub0 : K - t = 0 := by omega
      rw [hsub0]
      simp
    · have hgt1 : K - t - 1 < Ω - t - 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt1]
      simp

namespace MimoCodedCachingNetwork

/-- Transmit signal-to-noise ratio `SNR = P_T / N0`. -/
@[expose] noncomputable def snr (net : MimoCodedCachingNetwork) : ℝ := net.P_T / net.N0

theorem snr_def (net : MimoCodedCachingNetwork) : net.snr = net.P_T / net.N0 := rfl

/-- The network SNR `P_T / N0` is strictly positive. -/
theorem snr_pos (net : MimoCodedCachingNetwork) : 0 < net.snr := div_pos net.hPT net.hN0

/-- Per-user cache memory size `M = N * t / K` in normalized file units. -/
@[expose] noncomputable def cacheSize (net : MimoCodedCachingNetwork) : ℝ :=
  (net.N : ℝ) * (net.t : ℝ) / (net.K : ℝ)

theorem cacheSize_def (net : MimoCodedCachingNetwork) :
    net.cacheSize = (net.N : ℝ) * (net.t : ℝ) / (net.K : ℝ) := rfl

/-- Per-user cache size `M` is nonnegative. -/
theorem cacheSize_nonneg (net : MimoCodedCachingNetwork) : 0 ≤ net.cacheSize := by
  rw [cacheSize_def]
  positivity

/-- Coded caching gain identity `K * M / N = t` whenever the library is nonempty (`0 < N`). -/
theorem codedCachingGain_eq (net : MimoCodedCachingNetwork) (hN : 0 < net.N) :
    (net.K : ℝ) * net.cacheSize / (net.N : ℝ) = (net.t : ℝ) := by
  rw [cacheSize_def]
  have hK0 : (net.K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt net.hK)
  have hN0 : (net.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp

/-- Subpacketization level `Θ` of the network. -/
@[expose] def subpacketization (net : MimoCodedCachingNetwork) : ℕ :=
  subpacketizationLevel net.K net.t net.Ω

theorem subpacketization_def (net : MimoCodedCachingNetwork) :
    net.subpacketization = subpacketizationLevel net.K net.t net.Ω := rfl

/-- The subpacketization level `Θ` is strictly positive on every valid network. -/
theorem subpacketization_pos (net : MimoCodedCachingNetwork) : 0 < net.subpacketization := by
  rw [subpacketization_def, subpacketizationLevel_def]
  have h1 : 0 < Nat.choose net.K net.t := Nat.choose_pos net.ht
  have hΩK : net.Ω ≤ net.K := le_trans net.hΩ_high (min_le_left _ _)
  have hlow := net.hΩ_low
  exact Nat.mul_pos h1 (Nat.choose_pos (by omega))

/-- Storing all subfiles `W_𝒫` with `k ∈ 𝒫` across all `N` files uses exactly `net.cacheSize`. -/
theorem userCacheMemory_eq (net : MimoCodedCachingNetwork) (k : Fin net.K) :
    (net.N : ℝ) * ((cachedSubfileIndices net.K net.t k).card : ℝ) /
      (Nat.choose net.K net.t : ℝ) = net.cacheSize := by
  by_cases ht0 : net.t = 0
  · have hempty : cachedSubfileIndices net.K 0 k = ∅ := by
      ext P
      simp only [mem_cachedSubfileIndices, Finset.notMem_empty, iff_false, not_and]
      intro hcard
      rw [Finset.card_eq_zero.mp hcard]
      exact Finset.notMem_empty k
    rw [ht0, hempty, Finset.card_empty, cacheSize_def, ht0]
    simp
  · have ht1 : 1 ≤ net.t := Nat.pos_of_ne_zero ht0
    have hK1_pos : 1 ≤ net.K := net.hK
    rw [card_cachedSubfileIndices ht1 k, cacheSize_def]
    have hK_ne : (net.K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt net.hK)
    have hch_ne : (Nat.choose net.K net.t : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos net.ht))
    have hid : net.t * Nat.choose net.K net.t = net.K * Nat.choose (net.K - 1) (net.t - 1) := by
      have hsub := Nat.add_one_mul_choose_eq (net.K - 1) (net.t - 1)
      have hK1 : net.K - 1 + 1 = net.K := by omega
      have ht2 : net.t - 1 + 1 = net.t := by omega
      rw [hK1, ht2] at hsub
      linarith
    have hidR : (net.t : ℝ) * (Nat.choose net.K net.t : ℝ) =
        (net.K : ℝ) * (Nat.choose (net.K - 1) (net.t - 1) : ℝ) := by
      exact_mod_cast hid
    field_simp
    linear_combination (net.N : ℝ) * hidR.symm

/-- Family of all `Ω`-user subsets `𝒦(i) ⊆ [K]` served across the delivery phase. -/
@[expose] def deliverySlots (net : MimoCodedCachingNetwork) : Finset (Finset (Fin net.K)) :=
  (Finset.univ : Finset (Fin net.K)).powersetCard net.Ω

theorem deliverySlots_def (net : MimoCodedCachingNetwork) :
    net.deliverySlots = (Finset.univ : Finset (Fin net.K)).powersetCard net.Ω := rfl

@[simp, grind =]
theorem mem_deliverySlots (net : MimoCodedCachingNetwork) (S : Finset (Fin net.K)) :
    S ∈ net.deliverySlots ↔ S.card = net.Ω := by
  simp [deliverySlots]

@[simp]
theorem card_deliverySlots (net : MimoCodedCachingNetwork) :
    net.deliverySlots.card = Nat.choose net.K net.Ω := by
  simp [deliverySlots]

/-- Every valid network has at least one `Ω`-user delivery slot. -/
theorem deliverySlots_nonempty (net : MimoCodedCachingNetwork) : net.deliverySlots.Nonempty := by
  rw [← Finset.card_pos, card_deliverySlots]
  exact Nat.choose_pos (le_trans net.hΩ_high (min_le_left _ _))

end MimoCodedCachingNetwork

/-- Finite-field XOR multicast codeword `⊕_{j ∈ T} W(j)_{T \ {j}}` over `Fin m → ZMod 2` for a
`(t + 1)`-user multicast group `T`. -/
@[expose] def xorCodeword {K m : ℕ} (T : Finset (Fin K))
    (req : Fin K → Finset (Fin K) → (Fin m → ZMod 2)) : Fin m → ZMod 2 :=
  ∑ j ∈ T, req j (T.erase j)

theorem xorCodeword_def {K m : ℕ} (T : Finset (Fin K))
    (req : Fin K → Finset (Fin K) → (Fin m → ZMod 2)) :
    xorCodeword T req = ∑ j ∈ T, req j (T.erase j) := rfl

/-- For every `(t + 1)`-user group `T` and distinct users `k, j ∈ T`, the subpacket index
`T.erase j` requested by user `j` lies in the cache `cachedSubfileIndices K t k` of user `k`. -/
theorem mem_cachedSubfileIndices_erase {K t : ℕ} {T : Finset (Fin K)}
    (hT : T.card = t + 1) {k j : Fin K} (hk : k ∈ T) (hj : j ∈ T) (hjk : j ≠ k) :
    T.erase j ∈ cachedSubfileIndices K t k := by
  rw [mem_cachedSubfileIndices]
  refine ⟨?_, Finset.mem_erase.mpr ⟨hjk.symm, hk⟩⟩
  rw [Finset.card_erase_of_mem hj, hT]
  omega

/-- Cache-aided XOR interference cancellation over `Fin m → ZMod 2`: adding (XORing) the cached
interfering subpackets `∑ j ∈ T.erase k, req j (T.erase j)` to `xorCodeword T req` recovers
user `k`'s requested subpacket `req k (T.erase k)`. -/
theorem decodeXorCodeword_eq {K m : ℕ} {T : Finset (Fin K)} {k : Fin K} (hk : k ∈ T)
    (req : Fin K → Finset (Fin K) → (Fin m → ZMod 2)) :
    xorCodeword T req + ∑ j ∈ T.erase k, req j (T.erase j) = req k (T.erase k) := by
  rw [xorCodeword_def, ← Finset.add_sum_erase _ _ hk]
  ext b
  simp only [Pi.add_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hchar : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by
    calc
      x + x = (2 : ZMod 2) * x := (two_mul x).symm
      _ = 0 := by rw [h2, zero_mul]
  rw [add_assoc, hchar, add_zero]

/-- Two-user SISO coded caching example (`K = 2, t = 1`): user 1 removes cached `B_1` from
`A_2 ⊕ B_1` over `Fin m → ZMod 2` to recover `A_2`. -/
theorem twoUserXor_decode_left {m : ℕ} (A₂ B₁ : Fin m → ZMod 2) :
    (A₂ + B₁) + B₁ = A₂ := by
  ext b
  simp only [Pi.add_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hchar : B₁ b + B₁ b = 0 := by
    calc
      B₁ b + B₁ b = (2 : ZMod 2) * B₁ b := (two_mul (B₁ b)).symm
      _ = 0 := by rw [h2, zero_mul]
  rw [add_assoc, hchar, add_zero]

/-- Two-user SISO coded caching example (`K = 2, t = 1`): user 2 removes cached `A_2` from
`A_2 ⊕ B_1` over `Fin m → ZMod 2` to recover `B_1`. -/
theorem twoUserXor_decode_right {m : ℕ} (A₂ B₁ : Fin m → ZMod 2) :
    (A₂ + B₁) + A₂ = B₁ := by
  rw [add_comm A₂ B₁]
  exact twoUserXor_decode_left B₁ A₂

/-! ### 3. Baseband Received Signal and Symmetric Delivery Rate -/

/-- Received baseband vector `y_k = H_k x + z_k` in `EuclideanSpace ℂ (Fin G)`. -/
@[expose] noncomputable def rxSignal {G L : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (x : EuclideanSpace ℂ (Fin L)) (z_k : EuclideanSpace ℂ (Fin G)) :
    EuclideanSpace ℂ (Fin G) :=
  H_k.toEuclideanLin x + z_k

theorem rxSignal_def {G L : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (x : EuclideanSpace ℂ (Fin L)) (z_k : EuclideanSpace ℂ (Fin G)) :
    rxSignal H_k x z_k = H_k.toEuclideanLin x + z_k := rfl

@[simp, grind =]
theorem rxSignal_apply {G L : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (x : EuclideanSpace ℂ (Fin L)) (z_k : EuclideanSpace ℂ (Fin G)) (g : Fin G) :
    rxSignal H_k x z_k g = (∑ l : Fin L, H_k g l * x l) + z_k g := by
  simp [rxSignal, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Transmission duration `T_i = 1 / (Θ * R_i)` of slot `i` at multicast rate `R_i`. -/
@[expose] noncomputable def slotDuration (Θ : ℕ) (R_i : ℝ) : ℝ :=
  1 / ((Θ : ℝ) * R_i)

theorem slotDuration_def (Θ : ℕ) (R_i : ℝ) :
    slotDuration Θ R_i = 1 / ((Θ : ℝ) * R_i) := rfl

/-- Slot transmission duration `1 / (Θ * R_i)` is strictly positive when `0 < Θ` and `0 < R_i`. -/
theorem slotDuration_pos {Θ : ℕ} {R_i : ℝ} (hΘ : 0 < Θ) (hR : 0 < R_i) :
    0 < slotDuration Θ R_i := by
  rw [slotDuration_def]
  positivity

/-- Symmetric delivery rate `R_sym = K / ∑ i ∈ slots, T_i` across delivery slots. -/
@[expose] noncomputable def symmetricRate (net : MimoCodedCachingNetwork) {ι : Type*}
    (slots : Finset ι) (R : ι → ℝ) : ℝ :=
  (net.K : ℝ) / ∑ i ∈ slots, slotDuration net.subpacketization (R i)

theorem symmetricRate_def (net : MimoCodedCachingNetwork) {ι : Type*}
    (slots : Finset ι) (R : ι → ℝ) :
    symmetricRate net slots R =
      (net.K : ℝ) / ∑ i ∈ slots, slotDuration net.subpacketization (R i) := rfl

/-- Expanded reciprocal-rate form `K / ∑ i ∈ slots, 1 / (Θ * R i)` of `symmetricRate`. -/
theorem symmetricRate_eq_inv_sum (net : MimoCodedCachingNetwork) {ι : Type*}
    (slots : Finset ι) (R : ι → ℝ) :
    symmetricRate net slots R =
      (net.K : ℝ) / ∑ i ∈ slots, (1 : ℝ) / ((net.subpacketization : ℝ) * R i) := rfl

/-- Factored binomial numerator form
`R_sym = (K * choose K t * choose (K - t - 1) (Ω - t - 1)) / ∑ i ∈ slots, 1 / R i`. -/
theorem symmetricRate_eq_mul_div (net : MimoCodedCachingNetwork) {ι : Type*}
    (slots : Finset ι) (R : ι → ℝ) :
    symmetricRate net slots R =
      ((net.K : ℝ) * (Nat.choose net.K net.t : ℝ) *
        (Nat.choose (net.K - net.t - 1) (net.Ω - net.t - 1) : ℝ)) /
        ∑ i ∈ slots, (1 : ℝ) / R i := by
  rw [symmetricRate_eq_inv_sum]
  have hsum : (∑ i ∈ slots, (1 : ℝ) / ((net.subpacketization : ℝ) * R i)) =
      ((1 : ℝ) / (net.subpacketization : ℝ)) * ∑ i ∈ slots, (1 : ℝ) / R i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hΘ_ne : (net.subpacketization : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt net.subpacketization_pos)
  have hΘ_eq : (net.subpacketization : ℝ) =
      (Nat.choose net.K net.t : ℝ) *
        (Nat.choose (net.K - net.t - 1) (net.Ω - net.t - 1) : ℝ) := by
    rw [MimoCodedCachingNetwork.subpacketization_def, subpacketizationLevel_def]
    push_cast
    rfl
  rw [hsum, hΘ_eq]
  have hprod_ne : (Nat.choose net.K net.t : ℝ) *
      (Nat.choose (net.K - net.t - 1) (net.Ω - net.t - 1) : ℝ) ≠ 0 := by
    rw [← hΘ_eq]
    exact hΘ_ne
  field_simp

/-- `symmetricRate` is strictly positive whenever `slots` is nonempty and all slot rates `R i`
are strictly positive. -/
theorem symmetricRate_pos (net : MimoCodedCachingNetwork) {ι : Type*}
    {slots : Finset ι} (hslots : slots.Nonempty) {R : ι → ℝ}
    (hR : ∀ i ∈ slots, 0 < R i) :
    0 < symmetricRate net slots R := by
  rw [symmetricRate_def]
  have hK : (0 : ℝ) < net.K := Nat.cast_pos.mpr net.hK
  have hden : 0 < ∑ i ∈ slots, slotDuration net.subpacketization (R i) :=
    Finset.sum_pos (fun i hi ↦ slotDuration_pos net.subpacketization_pos (hR i hi)) hslots
  exact div_pos hK hden

/-- Closed-form symmetric delivery rate when `slots.card = choose K Ω` and every slot achieves
common multicast rate `r`. -/
theorem symmetricRate_const (net : MimoCodedCachingNetwork) {ι : Type*}
    (slots : Finset ι) (R : ι → ℝ) (r : ℝ)
    (hcard : slots.card = Nat.choose net.K net.Ω)
    (hR : ∀ i ∈ slots, R i = r) :
    symmetricRate net slots R =
      ((net.K : ℝ) * (net.Ω : ℝ) * (Nat.choose (net.Ω - 1) net.t : ℝ) /
        ((net.K - net.t : ℕ) : ℝ)) * r := by
  rw [symmetricRate_eq_mul_div]
  have hsum : (∑ i ∈ slots, (1 : ℝ) / R i) = (Nat.choose net.K net.Ω : ℝ) / r := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [hR i hi]), Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  rw [hsum]
  by_cases hr : r = 0
  · simp [hr]
  · have hΩK : net.Ω ≤ net.K := le_trans net.hΩ_high (min_le_left _ _)
    have hlow := net.hΩ_low
    have hKt_ne : ((net.K - net.t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchoose_ne : (Nat.choose net.K net.Ω : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hΩK))
    have hcons : ((net.K - net.t : ℕ) : ℝ) *
        ((Nat.choose net.K net.t : ℝ) *
          (Nat.choose (net.K - net.t - 1) (net.Ω - net.t - 1) : ℝ)) =
        (Nat.choose net.K net.Ω : ℝ) * (net.Ω : ℝ) *
          (Nat.choose (net.Ω - 1) net.t : ℝ) := by
      have hnat := subpacketization_conservation_nat (K := net.K) net.hΩ_low
      rw [subpacketizationLevel_def] at hnat
      exact_mod_cast hnat
    field_simp
    linear_combination (net.K : ℝ) * hcons

/-- At zero cache memory (`t = 0`), a constant slot rate `r` over `choose K Ω` slots yields
symmetric rate `Ω * r`. -/
theorem symmetricRate_const_zero_cache (net : MimoCodedCachingNetwork) {ι : Type*}
    (slots : Finset ι) (R : ι → ℝ) (r : ℝ)
    (ht0 : net.t = 0)
    (hcard : slots.card = Nat.choose net.K net.Ω)
    (hR : ∀ i ∈ slots, R i = r) :
    symmetricRate net slots R = (net.Ω : ℝ) * r := by
  rw [symmetricRate_const net slots R r hcard hR, ht0]
  have hK_ne : (net.K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt net.hK)
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  field_simp

/-! ### 4. Achievable Degrees of Freedom, Sub-Streams, and Multicast Decomposition -/

/-- Upper bound `min(G, L * choose (Ω - 1) t / (1 + (Ω - t - 1) * choose (Ω - 1) t))` on the
number of parallel streams `β` decoded per user in a slot serving `Ω` users. -/
@[expose] noncomputable def maxPerUserStreams (L G t Ω : ℕ) : ℝ :=
  min (G : ℝ)
    (((L : ℝ) * (Nat.choose (Ω - 1) t : ℝ)) /
      (1 + ((Ω - t - 1 : ℕ) : ℝ) * (Nat.choose (Ω - 1) t : ℝ)))

theorem maxPerUserStreams_def (L G t Ω : ℕ) :
    maxPerUserStreams L G t Ω =
      min (G : ℝ)
        (((L : ℝ) * (Nat.choose (Ω - 1) t : ℝ)) /
          (1 + ((Ω - t - 1 : ℕ) : ℝ) * (Nat.choose (Ω - 1) t : ℝ))) := rfl

/-- `maxPerUserStreams` is nonnegative for all `(L, G, t, Ω)`. -/
theorem maxPerUserStreams_nonneg (L G t Ω : ℕ) : 0 ≤ maxPerUserStreams L G t Ω := by
  rw [maxPerUserStreams_def]
  exact le_min (Nat.cast_nonneg G) (by positivity)

/-- `maxPerUserStreams` is strictly positive whenever `1 ≤ L`, `1 ≤ G`, and `t + 1 ≤ Ω`. -/
theorem maxPerUserStreams_pos {L G t Ω : ℕ} (hL : 1 ≤ L) (hG : 1 ≤ G) (htΩ : t + 1 ≤ Ω) :
    0 < maxPerUserStreams L G t Ω := by
  rw [maxPerUserStreams_def]
  have hch : 0 < Nat.choose (Ω - 1) t := Nat.choose_pos (by omega)
  have hG' : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hch' : (0 : ℝ) < Nat.choose (Ω - 1) t := Nat.cast_pos.mpr hch
  exact lt_min hG' (by positivity)

/-- Real-subtraction form of `maxPerUserStreams L G t Ω` under `t + 1 ≤ Ω`. -/
theorem maxPerUserStreams_eq_sub (L G : ℕ) {t Ω : ℕ} (htΩ : t + 1 ≤ Ω) :
    maxPerUserStreams L G t Ω =
      min (G : ℝ)
        (((L : ℝ) * (Nat.choose (Ω - 1) t : ℝ)) /
          (1 + ((Ω : ℝ) - (t : ℝ) - 1) * (Nat.choose (Ω - 1) t : ℝ))) := by
  rw [maxPerUserStreams_def]
  have hsub : ((Ω - t - 1 : ℕ) : ℝ) = (Ω : ℝ) - (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub]

/-- Feasibility predicate `0 ≤ β ≤ maxPerUserStreams L G t Ω` for per-user parallel stream count
`β`. -/
@[expose] def IsDofFeasible (L G t Ω : ℕ) (β : ℝ) : Prop :=
  0 ≤ β ∧ β ≤ maxPerUserStreams L G t Ω

@[simp, grind =]
theorem isDofFeasible_iff (L G t Ω : ℕ) (β : ℝ) :
    IsDofFeasible L G t Ω β ↔ 0 ≤ β ∧ β ≤ maxPerUserStreams L G t Ω := Iff.rfl

/-- Total per-slot degrees-of-freedom objective `Ω * β`. -/
@[expose] def dofObjective (Ω : ℕ) (β : ℝ) : ℝ := (Ω : ℝ) * β

theorem dofObjective_def (Ω : ℕ) (β : ℝ) : dofObjective Ω β = (Ω : ℝ) * β := rfl

/-- Maximum achievable degrees of freedom `DoF_max` over admissible `Ω ∈ [t + 1, min K (t + L)]`. -/
@[expose] noncomputable def maxDof (K t L G : ℕ) : ℝ :=
  if h : (Finset.Icc (t + 1) (min K (t + L))).Nonempty then
    (Finset.Icc (t + 1) (min K (t + L))).sup' h
      (fun Ω ↦ dofObjective Ω (maxPerUserStreams L G t Ω))
  else 0

theorem maxDof_def (K t L G : ℕ) :
    maxDof K t L G =
      if h : (Finset.Icc (t + 1) (min K (t + L))).Nonempty then
        (Finset.Icc (t + 1) (min K (t + L))).sup' h
          (fun Ω ↦ dofObjective Ω (maxPerUserStreams L G t Ω))
      else 0 := rfl

/-- `maxPerUserStreams L G t Ω` is DoF-feasible. -/
theorem isDofFeasible_maxPerUserStreams (L G t Ω : ℕ) :
    IsDofFeasible L G t Ω (maxPerUserStreams L G t Ω) :=
  ⟨maxPerUserStreams_nonneg L G t Ω, le_rfl⟩

/-- Any DoF-feasible `(Ω, β)` with `t + 1 ≤ Ω ≤ min K (t + L)` satisfies
`dofObjective Ω β ≤ maxDof K t L G`. -/
theorem dofObjective_le_maxDof {K t L G Ω : ℕ} {β : ℝ}
    (hΩ_low : t + 1 ≤ Ω) (hΩ_high : Ω ≤ min K (t + L))
    (hβ : IsDofFeasible L G t Ω β) :
    dofObjective Ω β ≤ maxDof K t L G := by
  have hmem : Ω ∈ Finset.Icc (t + 1) (min K (t + L)) :=
    Finset.mem_Icc.mpr ⟨hΩ_low, hΩ_high⟩
  have hne : (Finset.Icc (t + 1) (min K (t + L))).Nonempty := ⟨Ω, hmem⟩
  rw [maxDof_def]
  split_ifs
  have hle : dofObjective Ω β ≤ dofObjective Ω (maxPerUserStreams L G t Ω) :=
    mul_le_mul_of_nonneg_left hβ.2 (Nat.cast_nonneg Ω)
  exact le_trans hle
    (Finset.le_sup' (fun Ω' ↦ dofObjective Ω' (maxPerUserStreams L G t Ω')) hmem)

/-- Whenever `t + 1 ≤ min K (t + L)`, some `Ω ∈ [t + 1, min K (t + L)]` attains `maxDof`. -/
theorem exists_omega_maxDof_eq {K t L G : ℕ} (h : t + 1 ≤ min K (t + L)) :
    ∃ Ω, t + 1 ≤ Ω ∧ Ω ≤ min K (t + L) ∧
      maxDof K t L G = dofObjective Ω (maxPerUserStreams L G t Ω) := by
  have hne : (Finset.Icc (t + 1) (min K (t + L))).Nonempty := Finset.nonempty_Icc.mpr h
  obtain ⟨Ω, hmem, hmax⟩ := Finset.exists_mem_eq_sup' hne
    (fun Ω' ↦ dofObjective Ω' (maxPerUserStreams L G t Ω'))
  rw [Finset.mem_Icc] at hmem
  refine ⟨Ω, hmem.1, hmem.2, ?_⟩
  rw [maxDof_def]
  split_ifs
  exact hmax

/-- Sub-stream splitting count `q = ⌈β / choose (Ω - 1) t⌉`, the smallest integer satisfying
`q * choose (Ω - 1) t ≥ β`. -/
@[expose] noncomputable def substreamCount (t Ω : ℕ) (β : ℝ) : ℕ :=
  Nat.ceil (β / (Nat.choose (Ω - 1) t : ℝ))

theorem substreamCount_def (t Ω : ℕ) (β : ℝ) :
    substreamCount t Ω β = Nat.ceil (β / (Nat.choose (Ω - 1) t : ℝ)) := rfl

/-- When `t + 1 ≤ Ω` and `0 < β`, `substreamCount t Ω β` is strictly positive. -/
theorem substreamCount_pos {t Ω : ℕ} {β : ℝ} (htΩ : t + 1 ≤ Ω) (hβ : 0 < β) :
    0 < substreamCount t Ω β := by
  rw [substreamCount_def, Nat.ceil_pos]
  have hc : (0 : ℝ) < Nat.choose (Ω - 1) t := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact div_pos hβ hc

/-- `substreamCount t Ω β` satisfies `β ≤ substreamCount t Ω β * choose (Ω - 1) t` when
`t + 1 ≤ Ω`. -/
theorem substreamCount_spec {t Ω : ℕ} (htΩ : t + 1 ≤ Ω) (β : ℝ) :
    β ≤ (substreamCount t Ω β : ℝ) * (Nat.choose (Ω - 1) t : ℝ) := by
  rw [substreamCount_def]
  have hc : (0 : ℝ) < Nat.choose (Ω - 1) t := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact (div_le_iff₀ hc).mp (Nat.le_ceil _)

/-- Minimality of `substreamCount`: any natural `q'` satisfying `β ≤ q' * choose (Ω - 1) t`
satisfies `substreamCount t Ω β ≤ q'`. -/
theorem substreamCount_minimal {t Ω q' : ℕ} (htΩ : t + 1 ≤ Ω) {β : ℝ}
    (hq' : β ≤ (q' : ℝ) * (Nat.choose (Ω - 1) t : ℝ)) :
    substreamCount t Ω β ≤ q' := by
  rw [substreamCount_def]
  have hc : (0 : ℝ) < Nat.choose (Ω - 1) t := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact Nat.ceil_le.mpr ((div_le_iff₀ hc).mpr hq')

/-- When `β` is an integer multiple of `choose (Ω - 1) t`, splitting into `substreamCount`
sub-streams attains `(substreamCount t Ω β) * choose (Ω - 1) t = β` with zero DoF slack. -/
theorem substreamCount_mul_eq_of_dvd {t Ω b : ℕ} (htΩ : t + 1 ≤ Ω)
    (hdvd : Nat.choose (Ω - 1) t ∣ b) :
    substreamCount t Ω (b : ℝ) * Nat.choose (Ω - 1) t = b := by
  rcases hdvd with ⟨m, rfl⟩
  rw [substreamCount_def]
  have hc_ne : (Nat.choose (Ω - 1) t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hdiv : ((Nat.choose (Ω - 1) t * m : ℕ) : ℝ) / (Nat.choose (Ω - 1) t : ℝ) = (m : ℝ) := by
    push_cast
    field_simp
  rw [hdiv, Nat.ceil_natCast, mul_comm]

/-- Set `mathsf{S}^𝒦` of all `(t + 1)`-user multicast groups inside a served user set `S`. -/
@[expose] def multicastGroups {K : ℕ} (S : Finset (Fin K)) (t : ℕ) : Finset (Finset (Fin K)) :=
  S.powersetCard (t + 1)

theorem multicastGroups_def {K : ℕ} (S : Finset (Fin K)) (t : ℕ) :
    multicastGroups S t = S.powersetCard (t + 1) := rfl

@[simp, grind =]
theorem mem_multicastGroups {K : ℕ} {S T : Finset (Fin K)} {t : ℕ} :
    T ∈ multicastGroups S t ↔ T ⊆ S ∧ T.card = t + 1 := by
  simp [multicastGroups]

@[simp]
theorem card_multicastGroups {K : ℕ} (S : Finset (Fin K)) (t : ℕ) :
    (multicastGroups S t).card = Nat.choose S.card (t + 1) := by
  simp [multicastGroups]

/-- Subset `mathsf{S}_k^𝒦` of multicast groups in `S` containing user `k`. -/
@[expose] def desiredGroups {K : ℕ} (S : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    Finset (Finset (Fin K)) :=
  (multicastGroups S t).filter (fun T ↦ k ∈ T)

theorem desiredGroups_def {K : ℕ} (S : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    desiredGroups S t k = (multicastGroups S t).filter (fun T ↦ k ∈ T) := rfl

@[simp, grind =]
theorem mem_desiredGroups {K : ℕ} {S T : Finset (Fin K)} {t : ℕ} {k : Fin K} :
    T ∈ desiredGroups S t k ↔ T ∈ multicastGroups S t ∧ k ∈ T := by
  simp [desiredGroups]

/-- Each served user `k ∈ S` belongs to `choose (S.card - 1) t` multicast groups in `S`. -/
theorem card_desiredGroups {K : ℕ} {S : Finset (Fin K)} (t : ℕ) {k : Fin K} (hk : k ∈ S) :
    (desiredGroups S t k).card = Nat.choose (S.card - 1) t := by
  have hbij : (desiredGroups S t k).card = ((S.erase k).powersetCard t).card := by
    refine Finset.card_bij (fun T _ ↦ T.erase k) ?_ ?_ ?_
    · intro T hT
      rw [mem_desiredGroups, mem_multicastGroups] at hT
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase k hT.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hT.2, hT.1.2]
      omega
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [mem_desiredGroups] at hT₁ hT₂
      rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, heq]
    · intro Q hQ
      rw [Finset.mem_powersetCard] at hQ
      have hkQ : k ∉ Q := fun hmem ↦ (Finset.notMem_erase k S) (hQ.1 hmem)
      refine ⟨insert k Q, ?_, Finset.erase_insert hkQ⟩
      rw [mem_desiredGroups, mem_multicastGroups]
      refine ⟨⟨Finset.insert_subset hk (hQ.1.trans (Finset.erase_subset k S)), ?_⟩,
        Finset.mem_insert_self k Q⟩
      rw [Finset.card_insert_of_notMem hkQ, hQ.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hk]

/-- Subset `bar{mathsf{S}}_k^𝒦` of interfering multicast groups in `S` not containing user `k`. -/
@[expose] def interferingGroups {K : ℕ} (S : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    Finset (Finset (Fin K)) :=
  (multicastGroups S t).filter (fun T ↦ k ∉ T)

theorem interferingGroups_def {K : ℕ} (S : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    interferingGroups S t k = (multicastGroups S t).filter (fun T ↦ k ∉ T) := rfl

@[simp, grind =]
theorem mem_interferingGroups {K : ℕ} {S T : Finset (Fin K)} {t : ℕ} {k : Fin K} :
    T ∈ interferingGroups S t k ↔ T ∈ multicastGroups S t ∧ k ∉ T := by
  simp [interferingGroups]

/-- Number of interfering multicast groups for user `k ∈ S` is `choose (S.card - 1) (t + 1)`. -/
theorem card_interferingGroups {K : ℕ} {S : Finset (Fin K)} (t : ℕ) {k : Fin K} (hk : k ∈ S) :
    (interferingGroups S t k).card = Nat.choose (S.card - 1) (t + 1) := by
  have heq : interferingGroups S t k = (S.erase k).powersetCard (t + 1) := by
    ext T
    simp only [mem_interferingGroups, mem_multicastGroups, Finset.mem_powersetCard,
      Finset.subset_erase]
    tauto
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem hk]

/-- Horizontal concatenation `W_T = [w_T^1, ..., w_T^q] ∈ ℂ^{L × q}` of the `q` sub-stream
transmit beamformers of multicast group `T`. -/
@[expose] def groupBeamformerMatrix {L q : ℕ} (w_T : Fin q → EuclideanSpace ℂ (Fin L)) :
    Matrix (Fin L) (Fin q) ℂ :=
  Matrix.of fun l i ↦ w_T i l

theorem groupBeamformerMatrix_def {L q : ℕ} (w_T : Fin q → EuclideanSpace ℂ (Fin L)) :
    groupBeamformerMatrix w_T = Matrix.of fun l i ↦ w_T i l := rfl

@[simp, grind =]
theorem groupBeamformerMatrix_apply {L q : ℕ} (w_T : Fin q → EuclideanSpace ℂ (Fin L))
    (l : Fin L) (i : Fin q) :
    groupBeamformerMatrix w_T l i = w_T i l := rfl

/-- Applying `groupBeamformerMatrix w_T` to a sub-stream symbol vector `x_T ∈ ℂ^q` equals
`∑ i : Fin q, x_T i • w_T i`. -/
theorem groupBeamformerMatrix_toEuclideanLin {L q : ℕ}
    (w_T : Fin q → EuclideanSpace ℂ (Fin L)) (x_T : EuclideanSpace ℂ (Fin q)) :
    (groupBeamformerMatrix w_T).toEuclideanLin x_T = ∑ i : Fin q, x_T i • w_T i := by
  ext l
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_apply, mul_comm]

/-- Multicast transmit vector `x = ∑_{T ∈ mathsf{S}^S} W_T x_T` in `EuclideanSpace ℂ (Fin L)`. -/
@[expose] noncomputable def multicastTxVector {K L q : ℕ} (S : Finset (Fin K)) (t : ℕ)
    (w : Finset (Fin K) → Fin q → EuclideanSpace ℂ (Fin L))
    (xSym : Finset (Fin K) → EuclideanSpace ℂ (Fin q)) :
    EuclideanSpace ℂ (Fin L) :=
  ∑ T ∈ multicastGroups S t, (groupBeamformerMatrix (w T)).toEuclideanLin (xSym T)

theorem multicastTxVector_def {K L q : ℕ} (S : Finset (Fin K)) (t : ℕ)
    (w : Finset (Fin K) → Fin q → EuclideanSpace ℂ (Fin L))
    (xSym : Finset (Fin K) → EuclideanSpace ℂ (Fin q)) :
    multicastTxVector S t w xSym =
      ∑ T ∈ multicastGroups S t, (groupBeamformerMatrix (w T)).toEuclideanLin (xSym T) := rfl

/-- Sub-stream expansion `x = ∑_{T ∈ mathsf{S}^S} ∑_{i : Fin q} X_T^i • w_T^i` of
`multicastTxVector`. -/
theorem multicastTxVector_eq_sum_smul {K L q : ℕ} (S : Finset (Fin K)) (t : ℕ)
    (w : Finset (Fin K) → Fin q → EuclideanSpace ℂ (Fin L))
    (xSym : Finset (Fin K) → EuclideanSpace ℂ (Fin q)) :
    multicastTxVector S t w xSym =
      ∑ T ∈ multicastGroups S t, ∑ i : Fin q, xSym T i • w T i := by
  rw [multicastTxVector_def]
  exact Finset.sum_congr rfl fun T _ ↦ groupBeamformerMatrix_toEuclideanLin (w T) (xSym T)

/-- Exact decomposition of the received signal `y_k` into desired multicast streams
(`T ∈ desiredGroups S t k`), interfering multicast streams (`T ∈ interferingGroups S t k`),
and additive noise `z_k`. -/
theorem rxSignal_multicast_decomp {K G L q : ℕ} (S : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (H_k : Matrix (Fin G) (Fin L) ℂ)
    (w : Finset (Fin K) → Fin q → EuclideanSpace ℂ (Fin L))
    (xSym : Finset (Fin K) → EuclideanSpace ℂ (Fin q))
    (z_k : EuclideanSpace ℂ (Fin G)) :
    rxSignal H_k (multicastTxVector S t w xSym) z_k =
      H_k.toEuclideanLin
        (∑ T ∈ desiredGroups S t k, (groupBeamformerMatrix (w T)).toEuclideanLin (xSym T)) +
      H_k.toEuclideanLin
        (∑ T ∈ interferingGroups S t k, (groupBeamformerMatrix (w T)).toEuclideanLin (xSym T)) +
      z_k := by
  rw [rxSignal_def, multicastTxVector_def, desiredGroups_def, interferingGroups_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not (multicastGroups S t) (fun T ↦ k ∈ T)
    (fun T ↦ (groupBeamformerMatrix (w T)).toEuclideanLin (xSym T))
  rw [← hsplit, map_add]

end Papers.arxiv_2312_02839
