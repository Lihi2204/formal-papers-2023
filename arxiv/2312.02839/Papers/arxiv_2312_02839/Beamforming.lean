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

public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2312_02839.Defs
import Mathlib.Tactic.Ring

/-!
# Multi-Group Multicast Beamforming, LMMSE Combiners, SCA, and KKT Operators (`arXiv:2312.02839v1`)

Core definitions and basic structural identities for Section III (Multi-Group Multicast
Transmission Design) of Mohammad NaseriTehrani, MohammadJavad Salehi, and Antti Tölli,
*Low-complexity Linear Multicast Beamforming for Cache-aided MIMO Communications*
(`arXiv:2312.02839v1`), under standard Lean axioms.

## Main declarations

- **Transmit Power, Covariance, LMMSE Receiver, SINR & Quadratic MSE (`Eqs. 6–8`)**:
  `Papers.arxiv_2312_02839.TxBeamformers`,
  `Papers.arxiv_2312_02839.RxCombiners`,
  `Papers.arxiv_2312_02839.totalTxPower`,
  `Papers.arxiv_2312_02839.rxCovMatrix`,
  `Papers.arxiv_2312_02839.lmmseCombiner`,
  `Papers.arxiv_2312_02839.interferenceNoisePower`,
  `Papers.arxiv_2312_02839.sinr`,
  `Papers.arxiv_2312_02839.mse`,
  `Papers.arxiv_2312_02839.mmse`,
  `Papers.arxiv_2312_02839.substreamRate`,
  `Papers.arxiv_2312_02839.worstCaseSumRate`.
- **Epigraph Problem & Successive Convex Approximation (`Eq. 9`, Algorithm 1)**:
  `Papers.arxiv_2312_02839.IsEpigraphFeasible`,
  `Papers.arxiv_2312_02839.scaSlope`,
  `Papers.arxiv_2312_02839.scaIntercept`,
  `Papers.arxiv_2312_02839.scaTangent`,
  `Papers.arxiv_2312_02839.IsScaEpigraphFeasible`.
- **Lagrangian, KKT Stationarity & Projected Subgradient Operators (`Eqs. 10–18`, Lemma 1,
  Algorithm 2)**:
  `Papers.arxiv_2312_02839.DualMultipliers`,
  `Papers.arxiv_2312_02839.scaLagrangian`,
  `Papers.arxiv_2312_02839.kktPrecoderMatrix`,
  `Papers.arxiv_2312_02839.kktPrecoderVector`,
  `Papers.arxiv_2312_02839.kktMultiplierLambda`,
  `Papers.arxiv_2312_02839.kktPowerMultiplier`,
  `Papers.arxiv_2312_02839.IsKktStationary`,
  `Papers.arxiv_2312_02839.subgradientV`,
  `Papers.arxiv_2312_02839.projectedSubgradientStep`.

## Source correspondence

- `Multi-Group_Multicast_Communication_in_Coded_caching.tex`
  (`arXiv:2312.02839v1`, Section III):
  - Eq. `(6)`: `TxBeamformers`, `RxCombiners`,
    `totalTxPower`, `substreamRate`, `worstCaseSumRate`.
  - Eq. `(7)`: `rxCovMatrix`, `lmmseCombiner`.
  - Eq. `(8)`: `interferenceNoisePower`, `sinr`, `mse`, `mmse`.
  - Eq. `(9)`: `IsEpigraphFeasible`, `scaSlope`, `scaIntercept`,
    `scaTangent`, `IsScaEpigraphFeasible`.
  - Eq. `(10)`: `DualMultipliers`, `scaLagrangian`.
  - Lemma 1 (, Eqs. `(11)`–`(17)`): `kktPrecoderMatrix`,
    `kktPrecoderVector`, `kktMultiplierLambda`, `kktPowerMultiplier`, `IsKktStationary`.
  - Eqs. `(17)`–`(18)`:
    `subgradientV`, `projectedSubgradientStep`.
- `SIMULATION_RESULTS.tex` (`arXiv:2312.02839v1`, Algorithm 2):
  - Algorithm 2: `normalizeUserDualWeights`.

## Formalization notes

See `Papers/arxiv_2312_02839/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2312_02839/DofRegimes.lean` for formal counterexamples to the printed sign of
`scaSlope` (`line 38`), missing `λ` weights in Eq. `(11)` (`lines 69–70`), per-user vs. network
normalization in Eq. `(14)` (`line 73`), missing noise factor `N0` in Eq. `(16)` (`line 75`), and
`r_c` vs. `r_k^i` in Eq. `(18)` (`line 86`).
-/

public section

namespace Papers.arxiv_2312_02839

open scoped InnerProductSpace Matrix

/-! ### 1. Beamformers, Receive Covariance, LMMSE Combiner, SINR, and MSE (`Eqs. 6–8`) -/

/-- Family of transmit beamformers `w_T^i ∈ ℂ^L` indexed by multicast group `T ⊆ [K]` and
sub-stream `i : Fin q`. -/
abbrev TxBeamformers (K L q : ℕ) :=
  Finset (Fin K) → Fin q → EuclideanSpace ℂ (Fin L)

/-- Family of receive combining vectors `u_{k,T}^i ∈ ℂ^G` indexed by user `k : Fin K`,
multicast group `T ⊆ [K]`, and sub-stream `i : Fin q`. -/
abbrev RxCombiners (K G q : ℕ) :=
  Fin K → Finset (Fin K) → Fin q → EuclideanSpace ℂ (Fin G)

/-- Total transmit power `∑_{T ∈ 𝒮^S} ∑_{i : Fin q} ‖w_T^i‖^2` across all active multicast
sub-streams in slot `S`. -/
@[expose] noncomputable def totalTxPower {K L q : ℕ} (S : Finset (Fin K)) (t : ℕ)
    (w : TxBeamformers K L q) : ℝ :=
  ∑ T ∈ multicastGroups S t, ∑ i : Fin q, ‖w T i‖ ^ 2

theorem totalTxPower_def {K L q : ℕ} (S : Finset (Fin K)) (t : ℕ) (w : TxBeamformers K L q) :
    totalTxPower S t w = ∑ T ∈ multicastGroups S t, ∑ i : Fin q, ‖w T i‖ ^ 2 := rfl

/-- Total transmit power is always nonnegative. -/
theorem totalTxPower_nonneg {K L q : ℕ} (S : Finset (Fin K)) (t : ℕ) (w : TxBeamformers K L q) :
    0 ≤ totalTxPower S t w := by
  rw [totalTxPower_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Rank-one Hermitian outer product `v v^H ∈ ℂ^{G × G}` of `v ∈ EuclideanSpace ℂ (Fin G)`. -/
@[expose] def outerSelf {G : ℕ} (v : EuclideanSpace ℂ (Fin G)) : Matrix (Fin G) (Fin G) ℂ :=
  Matrix.of fun r c ↦ v r * star (v c)

@[simp]
theorem outerSelf_apply {G : ℕ} (v : EuclideanSpace ℂ (Fin G)) (r c : Fin G) :
    outerSelf v r c = v r * star (v c) := rfl

theorem outerSelf_def {G : ℕ} (v : EuclideanSpace ℂ (Fin G)) :
    outerSelf v = Matrix.of fun r c ↦ v r * star (v c) := rfl

/-- Quadratic form identity `⟪u, (v v^H) u⟫_ℂ = ‖⟪u, v⟫_ℂ‖^2` for `outerSelf v`. -/
theorem inner_outerSelf_toEuclideanLin {G : ℕ} (u v : EuclideanSpace ℂ (Fin G)) :
    inner ℂ u ((outerSelf v).toEuclideanLin u) = (‖inner ℂ u v‖ ^ 2 : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, outerSelf, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply,
    RCLike.star_def]
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
  calc
    ∑ r : Fin G, (∑ c : Fin G, v r * starRingEnd ℂ (v c) * u c) * starRingEnd ℂ (u r)
        = ∑ r : Fin G, ∑ c : Fin G,
            (v r * starRingEnd ℂ (u r)) * (u c * starRingEnd ℂ (v c)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          ring
    _ = (∑ r : Fin G, v r * starRingEnd ℂ (u r)) *
          (∑ c : Fin G, u c * starRingEnd ℂ (v c)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
    _ = (∑ r : Fin G, v r * starRingEnd ℂ (u r)) *
          starRingEnd ℂ (∑ c : Fin G, v c * starRingEnd ℂ (u c)) := by
          congr 1
          rw [map_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    _ = (Complex.normSq (∑ r : Fin G, v r * starRingEnd ℂ (u r)) : ℂ) := by
          rw [Complex.mul_conj]

/-- Received signal covariance matrix `R_{y,k} = ∑_{T,i} (H_k w_T^i)(H_k w_T^i)^H + N0 I_G`
appearing in Eq. `(7)`. -/
@[expose] noncomputable def rxCovMatrix {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q) :
    Matrix (Fin G) (Fin G) ℂ :=
  (∑ T ∈ multicastGroups S t, ∑ i : Fin q, outerSelf (H_k.toEuclideanLin (w T i))) +
    (N0 : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ)

theorem rxCovMatrix_def {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q) :
    rxCovMatrix H_k S t N0 w =
      (∑ T ∈ multicastGroups S t, ∑ i : Fin q, outerSelf (H_k.toEuclideanLin (w T i))) +
        (N0 : ℂ) • (1 : Matrix (Fin G) (Fin G) ℂ) := rfl

/-- LMMSE receive beamforming vector `u_{k,T}^i = (H_k W W^H H_k^H + N0 I)^{-1} H_k w_T^i`
from Eq. `(7)`. -/
@[expose] noncomputable def lmmseCombiner {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) : EuclideanSpace ℂ (Fin G) :=
  (rxCovMatrix H_k S t N0 w)⁻¹.toEuclideanLin (H_k.toEuclideanLin (w T i))

theorem lmmseCombiner_def {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) :
    lmmseCombiner H_k S t N0 w T i =
      (rxCovMatrix H_k S t N0 w)⁻¹.toEuclideanLin (H_k.toEuclideanLin (w T i)) := rfl

/-- Total interference-plus-noise power
`∑_{(T̄, j) ∈ (𝒮^S × [q]) \ {(T, i)}} |⟪u, H_k w_{T̄}^j⟫_ℂ|^2 + N0 ‖u‖^2` in the denominator of
Eq. `(8)`. -/
@[expose] noncomputable def interferenceNoisePower {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) (u : EuclideanSpace ℂ (Fin G)) : ℝ :=
  (∑ p ∈ (multicastGroups S t ×ˢ (Finset.univ : Finset (Fin q))).erase (T, i),
    ‖inner ℂ u (H_k.toEuclideanLin (w p.1 p.2))‖ ^ 2) + N0 * ‖u‖ ^ 2

theorem interferenceNoisePower_def {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) (u : EuclideanSpace ℂ (Fin G)) :
    interferenceNoisePower H_k S t N0 w T i u =
      (∑ p ∈ (multicastGroups S t ×ˢ (Finset.univ : Finset (Fin q))).erase (T, i),
        ‖inner ℂ u (H_k.toEuclideanLin (w p.1 p.2))‖ ^ 2) + N0 * ‖u‖ ^ 2 := rfl

/-- Post-combining SINR `γ_{k,T}^i` from Eq. `(8)`. -/
@[expose] noncomputable def sinr {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) (u : EuclideanSpace ℂ (Fin G)) : ℝ :=
  ‖inner ℂ u (H_k.toEuclideanLin (w T i))‖ ^ 2 /
    interferenceNoisePower H_k S t N0 w T i u

theorem sinr_def {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) (u : EuclideanSpace ℂ (Fin G)) :
    sinr H_k S t N0 w T i u =
      ‖inner ℂ u (H_k.toEuclideanLin (w T i))‖ ^ 2 /
        interferenceNoisePower H_k S t N0 w T i u := rfl

/-- Post-combining mean-square error
`ε_{k,T}^i(w, u) = ‖⟪u, H_k w_T^i⟫_ℂ - 1‖^2 + interferenceNoisePower H_k S t N0 w T i u`. -/
@[expose] noncomputable def mse {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) (u : EuclideanSpace ℂ (Fin G)) : ℝ :=
  ‖inner ℂ u (H_k.toEuclideanLin (w T i)) - 1‖ ^ 2 +
    interferenceNoisePower H_k S t N0 w T i u

theorem mse_def {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) (u : EuclideanSpace ℂ (Fin G)) :
    mse H_k S t N0 w T i u =
      ‖inner ℂ u (H_k.toEuclideanLin (w T i)) - 1‖ ^ 2 +
        interferenceNoisePower H_k S t N0 w T i u := rfl

/-- Minimum mean-square error `ε_{k,T}^{i,MMSE}` achieved by `lmmseCombiner`. -/
@[expose] noncomputable def mmse {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) : ℝ :=
  mse H_k S t N0 w T i (lmmseCombiner H_k S t N0 w T i)

theorem mmse_def {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) :
    mmse H_k S t N0 w T i =
      mse H_k S t N0 w T i (lmmseCombiner H_k S t N0 w T i) := rfl

/-- Achievable sub-stream rate `log_2(1 + γ_{k,T}^i)` in bits/s/Hz (consistent with `f(t) = 2^t` in
Eq. `(9)` and `ln 2` in Eq. `(15)`). -/
@[expose] noncomputable def substreamRate {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) (u : EuclideanSpace ℂ (Fin G)) : ℝ :=
  Real.logb 2 (1 + sinr H_k S t N0 w T i u)

theorem substreamRate_def {K G L q : ℕ} (H_k : Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (N0 : ℝ) (w : TxBeamformers K L q)
    (T : Finset (Fin K)) (i : Fin q) (u : EuclideanSpace ℂ (Fin G)) :
    substreamRate H_k S t N0 w T i u =
      Real.logb 2 (1 + sinr H_k S t N0 w T i u) := rfl

/-- Worst-case per-slot multicast sum-rate objective
`min_{k ∈ S} ∑_{i : Fin q} min_{T ∈ 𝒮_k^S} log_2(1 + γ_{k,T}^i)` of Eq. `(6)`. -/
@[expose] noncomputable def worstCaseSumRate {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (hS : S.Nonempty) (t : ℕ) (hG : ∀ k ∈ S, (desiredGroups S t k).Nonempty)
    (N0 : ℝ) (w : TxBeamformers K L q) (u : RxCombiners K G q) : ℝ :=
  S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) fun k ↦
    ∑ i : Fin q,
      (desiredGroups S t k.1).inf' (hG k.1 k.2) fun T ↦
        substreamRate (H k.1) S t N0 w T i (u k.1 T i)

theorem worstCaseSumRate_def {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (hS : S.Nonempty) (t : ℕ) (hG : ∀ k ∈ S, (desiredGroups S t k).Nonempty)
    (N0 : ℝ) (w : TxBeamformers K L q) (u : RxCombiners K G q) :
    worstCaseSumRate H S hS t hG N0 w u =
      S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) fun k ↦
        ∑ i : Fin q,
          (desiredGroups S t k.1).inf' (hG k.1 k.2) fun T ↦
            substreamRate (H k.1) S t N0 w T i (u k.1 T i) := rfl

/-! ### 2. Epigraph Formulation and SCA Linearization (`Eq. 9`, Algorithm 1) -/

/-- Exact non-convex epigraph feasibility predicate corresponding to Eq. `(6)` / Eq. `(9)`
before linearizing `2^{-t_{k,T}^i}`. -/
@[expose] def IsEpigraphFeasible {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ) : Prop :=
  totalTxPower S t w ≤ P_T ∧
    (∀ k ∈ S, r_c ≤ ∑ i : Fin q, r k i) ∧
    (∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
      r k i ≤ tRate k T i ∧
        mse (H k) S t N0 w T i (u k T i) ≤ (2 : ℝ) ^ (-tRate k T i))

theorem isEpigraphFeasible_iff {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ) :
    IsEpigraphFeasible H S t P_T N0 w u r_c r tRate ↔
      totalTxPower S t w ≤ P_T ∧
        (∀ k ∈ S, r_c ≤ ∑ i : Fin q, r k i) ∧
        (∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
          r k i ≤ tRate k T i ∧
            mse (H k) S t N0 w T i (u k T i) ≤ (2 : ℝ) ^ (-tRate k T i)) := Iff.rfl

/-- Repaired first-order Taylor slope `ᾱ_{k,T}^i = -f'(t̄) / f(t̄)^2 = -(ln 2) 2^{-t̄} < 0`
of `t ↦ 2^{-t}` for `f(t) = 2^t` (correcting the printed sign in Section III, line 38;
see `README.md` (`## Formalization Notes`)). -/
@[expose] noncomputable def scaSlope (tBar : ℝ) : ℝ :=
  -(Real.log 2 * (2 : ℝ) ^ (-tBar))

theorem scaSlope_def (tBar : ℝ) :
    scaSlope tBar = -(Real.log 2 * (2 : ℝ) ^ (-tBar)) := rfl

/-- First-order Taylor intercept
`ψ̄_{k,T}^i = (f(t̄) + t̄ f'(t̄)) / f(t̄)^2 = (1 + t̄ ln 2) 2^{-t̄}` of `t ↦ 2^{-t}` at `t̄`
(`Section III`, line 38). -/
@[expose] noncomputable def scaIntercept (tBar : ℝ) : ℝ :=
  (1 + tBar * Real.log 2) * (2 : ℝ) ^ (-tBar)

theorem scaIntercept_def (tBar : ℝ) :
    scaIntercept tBar = (1 + tBar * Real.log 2) * (2 : ℝ) ^ (-tBar) := rfl

/-- Affine SCA tangent approximation `ᾱ_{k,T}^i t + ψ̄_{k,T}^i` to `2^{-t}` around `t̄`. -/
@[expose] noncomputable def scaTangent (tBar tRate : ℝ) : ℝ :=
  scaSlope tBar * tRate + scaIntercept tBar

theorem scaTangent_def (tBar tRate : ℝ) :
    scaTangent tBar tRate = scaSlope tBar * tRate + scaIntercept tBar := rfl

/-- Convex SCA epigraph feasibility predicate from Eq. `(9)` around
expansion rates `tBar_{k,T}^i`. -/
@[expose] def IsScaEpigraphFeasible {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ) : Prop :=
  totalTxPower S t w ≤ P_T ∧
    (∀ k ∈ S, r_c ≤ ∑ i : Fin q, r k i) ∧
    (∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
      r k i ≤ tRate k T i ∧
        mse (H k) S t N0 w T i (u k T i) ≤ scaTangent (tBar k T i) (tRate k T i))

theorem isScaEpigraphFeasible_iff {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ) :
    IsScaEpigraphFeasible H S t P_T N0 tBar w u r_c r tRate ↔
      totalTxPower S t w ≤ P_T ∧
        (∀ k ∈ S, r_c ≤ ∑ i : Fin q, r k i) ∧
        (∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
          r k i ≤ tRate k T i ∧
            mse (H k) S t N0 w T i (u k T i) ≤ scaTangent (tBar k T i) (tRate k T i)) := Iff.rfl

/-! ### 3. Lagrangian, KKT Operators, and Subgradient Updates (`Eqs. 10–18`, Lemma 1) -/

/-- Dual multiplier tuple `(λ_{k,T}^i, ζ_k, v_{k,T}^i, μ)` for the SCA epigraph Lagrangian in
Eq. `(10)`. -/
structure DualMultipliers (K q : ℕ) where
  /-- MSE linearization multipliers `λ_{k,T}^i ≥ 0`. -/
  lam : Fin K → Finset (Fin K) → Fin q → ℝ
  /-- User common-rate multipliers `ζ_k ≥ 0`. -/
  zeta : Fin K → ℝ
  /-- Group rate multipliers `v_{k,T}^i ≥ 0`. -/
  v : Fin K → Finset (Fin K) → Fin q → ℝ
  /-- Total transmit power multiplier `μ ≥ 0`. -/
  mu : ℝ

/-- Lagrangian function `ℒ` of the SCA subproblem Eq. `(9)` defined in Eq. `(10)`. -/
@[expose] noncomputable def scaLagrangian {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ) : ℝ :=
  -r_c + dual.mu * (totalTxPower S t w - P_T) +
    (∑ k ∈ S, dual.zeta k * (r_c - ∑ i : Fin q, r k i)) +
    (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.v k T i * (r k i - tRate k T i)) +
    (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
      dual.lam k T i * (mse (H k) S t N0 w T i (u k T i) - scaTangent (tBar k T i) (tRate k T i)))

theorem scaLagrangian_def {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ) :
    scaLagrangian H S t P_T N0 tBar dual w u r_c r tRate =
      -r_c + dual.mu * (totalTxPower S t w - P_T) +
        (∑ k ∈ S, dual.zeta k * (r_c - ∑ i : Fin q, r k i)) +
        (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, dual.v k T i * (r k i - tRate k T i)) +
        (∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
          dual.lam k T i *
            (mse (H k) S t N0 w T i (u k T i) - scaTangent (tBar k T i) (tRate k T i))) := rfl

/-- Repaired KKT precoder Gram matrix
`∑_{k ∈ S, T̄ ∈ 𝒮_k^S, j ∈ [q]} λ_{k,T̄}^j H_k^H u_{k,T̄}^j (u_{k,T̄}^j)^H H_k + μ I_L`
from Lemma 1 Eq. `(11)` (restoring the `λ_{k,T̄}^j` weights; see `README.md`,
`## Formalization Notes`). -/
@[expose] noncomputable def kktPrecoderMatrix {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ)
    (lam : Fin K → Finset (Fin K) → Fin q → ℝ) (mu : ℝ)
    (u : RxCombiners K G q) : Matrix (Fin L) (Fin L) ℂ :=
  (∑ k ∈ S, ∑ Tbar ∈ desiredGroups S t k, ∑ j : Fin q,
      (lam k Tbar j : ℂ) • outerSelf ((H k).conjTranspose.toEuclideanLin (u k Tbar j))) +
    (mu : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)

theorem kktPrecoderMatrix_def {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ)
    (lam : Fin K → Finset (Fin K) → Fin q → ℝ) (mu : ℝ)
    (u : RxCombiners K G q) :
    kktPrecoderMatrix H S t lam mu u =
      (∑ k ∈ S, ∑ Tbar ∈ desiredGroups S t k, ∑ j : Fin q,
          (lam k Tbar j : ℂ) • outerSelf ((H k).conjTranspose.toEuclideanLin (u k Tbar j))) +
        (mu : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := rfl

/-- Right-hand side vector `∑_{k ∈ T} λ_{k,T}^i H_k^H u_{k,T}^i` of the transmit beamformer
stationarity equation in Lemma 1 Eq. `(11)`. -/
@[expose] noncomputable def kktPrecoderVector {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (lam : Fin K → Finset (Fin K) → Fin q → ℝ)
    (u : RxCombiners K G q) (T : Finset (Fin K)) (i : Fin q) : EuclideanSpace ℂ (Fin L) :=
  ∑ k ∈ T, (lam k T i : ℂ) • (H k).conjTranspose.toEuclideanLin (u k T i)

theorem kktPrecoderVector_def {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (lam : Fin K → Finset (Fin K) → Fin q → ℝ)
    (u : RxCombiners K G q) (T : Finset (Fin K)) (i : Fin q) :
    kktPrecoderVector H lam u T i =
      ∑ k ∈ T, (lam k T i : ℂ) • (H k).conjTranspose.toEuclideanLin (u k T i) := rfl

/-- Dual MSE multiplier `λ_{k,T}^i = v_{k,T}^i / (ε_{k,T}^i ln 2)` from Lemma 1 Eq. `(15)`. -/
@[expose] noncomputable def kktMultiplierLambda (v_val eps : ℝ) : ℝ :=
  v_val / (eps * Real.log 2)

theorem kktMultiplierLambda_def (v_val eps : ℝ) :
    kktMultiplierLambda v_val eps = v_val / (eps * Real.log 2) := rfl

/-- Repaired uplink-downlink power multiplier formula
`μ = (N0 / P_T) ∑_{k ∈ S, T ∈ 𝒮_k^S, i ∈ [q]} λ_{k,T}^i ‖u_{k,T}^i‖^2` from Lemma 1 Eq. `(16)`
(including the noise factor `N0`; see `README.md` (`## Formalization Notes`)). -/
@[expose] noncomputable def kktPowerMultiplier {K G q : ℕ} (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (lam : Fin K → Finset (Fin K) → Fin q → ℝ) (u : RxCombiners K G q) : ℝ :=
  (N0 / P_T) * ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q, lam k T i * ‖u k T i‖ ^ 2

theorem kktPowerMultiplier_def {K G q : ℕ} (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (lam : Fin K → Finset (Fin K) → Fin q → ℝ) (u : RxCombiners K G q) :
    kktPowerMultiplier S t P_T N0 lam u =
      (N0 / P_T) * ∑ k ∈ S, ∑ T ∈ desiredGroups S t k, ∑ i : Fin q,
        lam k T i * ‖u k T i‖ ^ 2 := rfl

/-- Complete KKT primal-dual optimality system for the convex SCA subproblem Eq. `(9)` with fixed
receive combiners `u`. -/
structure IsKktStationary {K G L q : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (S : Finset (Fin K)) (t : ℕ) (P_T N0 : ℝ)
    (tBar : Fin K → Finset (Fin K) → Fin q → ℝ)
    (dual : DualMultipliers K q)
    (w : TxBeamformers K L q) (u : RxCombiners K G q)
    (r_c : ℝ) (r : Fin K → Fin q → ℝ) (tRate : Fin K → Finset (Fin K) → Fin q → ℝ) : Prop where
  /-- Primal feasibility in the convex SCA subproblem Eq. `(9)`. -/
  primalFeasible : IsScaEpigraphFeasible H S t P_T N0 tBar w u r_c r tRate
  /-- Nonnegativity of MSE multipliers `λ_{k,T}^i ≥ 0`. -/
  lam_nonneg : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q, 0 ≤ dual.lam k T i
  /-- Nonnegativity of user multipliers `ζ_k ≥ 0`. -/
  zeta_nonneg : ∀ k ∈ S, 0 ≤ dual.zeta k
  /-- Nonnegativity of group rate multipliers `v_{k,T}^i ≥ 0`. -/
  v_nonneg : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q, 0 ≤ dual.v k T i
  /-- Nonnegativity of power multiplier `μ ≥ 0`. -/
  mu_nonneg : 0 ≤ dual.mu
  /-- Stationarity w.r.t. `r_c`: `∑_{k ∈ S} ζ_k = 1`. -/
  stat_rc : ∑ k ∈ S, dual.zeta k = 1
  /-- Stationarity w.r.t. `r_k^i`: `∑_{T ∈ 𝒮_k^S} v_{k,T}^i = ζ_k`. -/
  stat_r : ∀ k ∈ S, ∀ i : Fin q, ∑ T ∈ desiredGroups S t k, dual.v k T i = dual.zeta k
  /-- Stationarity w.r.t. `t_{k,T}^i`: `v_{k,T}^i + λ_{k,T}^i ᾱ_{k,T}^i = 0`. -/
  stat_t : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
    dual.v k T i + dual.lam k T i * scaSlope (tBar k T i) = 0
  /-- Stationarity w.r.t. `w_T^i`: `kktPrecoderMatrix * w_T^i = kktPrecoderVector`. -/
  stat_w : ∀ T ∈ multicastGroups S t, ∀ i : Fin q,
    (kktPrecoderMatrix H S t dual.lam dual.mu u).toEuclideanLin (w T i) =
      kktPrecoderVector H dual.lam u T i
  /-- Complementary slackness for total transmit power. -/
  comp_power : dual.mu * (totalTxPower S t w - P_T) = 0
  /-- Complementary slackness for user rate constraints `r_c ≤ ∑_i r_k^i`. -/
  comp_zeta : ∀ k ∈ S, dual.zeta k * (r_c - ∑ i : Fin q, r k i) = 0
  /-- Complementary slackness for group rate constraints `r_k^i ≤ t_{k,T}^i`. -/
  comp_v : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
    dual.v k T i * (r k i - tRate k T i) = 0
  /-- Complementary slackness for linearized MSE constraints. -/
  comp_lam : ∀ k ∈ S, ∀ T ∈ desiredGroups S t k, ∀ i : Fin q,
    dual.lam k T i *
      (mse (H k) S t N0 w T i (u k T i) - scaTangent (tBar k T i) (tRate k T i)) = 0

/-- Repaired partial derivative `∂ℒ / ∂v_{k,T}^i = r_k^i + log_2(ε_{k,T}^i)` at
`t_{k,T}^i = -log_2(ε_{k,T}^i)` (Eqs. `(17)`–`(18)`, correcting `r_c` to `r_k^i` for `q ≥ 2`;
see `README.md` (`## Formalization Notes`)). -/
@[expose] noncomputable def subgradientV (r_ki eps : ℝ) : ℝ :=
  r_ki + Real.logb 2 eps

theorem subgradientV_def (r_ki eps : ℝ) : subgradientV r_ki eps = r_ki + Real.logb 2 eps := rfl

/-- Projected subgradient ascent step `[v + η (r_k^i + log_2(ε_{k,T}^i))]^+` from Eq. `(17)`. -/
@[expose] noncomputable def projectedSubgradientStep (v_old eta r_ki eps : ℝ) : ℝ :=
  max (v_old + eta * subgradientV r_ki eps) 0

theorem projectedSubgradientStep_def (v_old eta r_ki eps : ℝ) :
    projectedSubgradientStep v_old eta r_ki eps =
      max (v_old + eta * subgradientV r_ki eps) 0 := rfl

/-- User-level normalization `v_{k,T}^i / ((1 / q) ∑_{T' ∈ 𝒮_k^S, j} v_{k,T'}^j)` in Step 8 of
Algorithm 2 (`SIMULATION_RESULTS.tex`, line 78). -/
@[expose] noncomputable def normalizeUserDualWeights {K q : ℕ} (S : Finset (Fin K)) (t : ℕ)
    (v : Fin K → Finset (Fin K) → Fin q → ℝ) (k : Fin K) (T : Finset (Fin K)) (i : Fin q) : ℝ :=
  v k T i / (((1 : ℝ) / (q : ℝ)) * ∑ T' ∈ desiredGroups S t k, ∑ j : Fin q, v k T' j)

theorem normalizeUserDualWeights_def {K q : ℕ} (S : Finset (Fin K)) (t : ℕ)
    (v : Fin K → Finset (Fin K) → Fin q → ℝ) (k : Fin K) (T : Finset (Fin K)) (i : Fin q) :
    normalizeUserDualWeights S t v k T i =
      v k T i / (((1 : ℝ) / (q : ℝ)) * ∑ T' ∈ desiredGroups S t k, ∑ j : Fin q, v k T' j) := rfl

end Papers.arxiv_2312_02839
