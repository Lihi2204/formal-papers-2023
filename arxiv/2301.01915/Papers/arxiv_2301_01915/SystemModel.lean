module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Jiang, Bin Lyu, Pengcheng Chen, Zhen
   Yang, "Sum-Rate Maximization in Active RIS-Assisted Multi-Antenna WPCN", arXiv:2301.01915
   (v1), https://arxiv.org/abs/2301.01915. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active RIS-Assisted Multi-Antenna WPCN System Model and Sum-Rate Problem (P1)

Formalizes the harvest-then-transmit (HTT) system model and non-convex sum-rate maximization
problem **(P1)** for an active reconfigurable intelligent surface (RIS)-assisted multi-antenna
wireless powered communication network (WPCN) from Sections II and III of Jiang, Lyu, Chen,
and Yang (`arXiv:2301.01915v1`).

## Main declarations

- `WpcnChannelModel`: quasi-static flat-fading channel matrices/vectors (`H_r`, `h_u`, `h_d`,
  `g_u`, `G_r`, `g_d`), noise variances, power budgets (`P_0`, `P_r`), energy conversion
  efficiency `β`, and per-element RIS maximum reflection amplitudes `a_max`.
- `WpcnControl`: optimization variables `(τ_0, τ, w_0, a_0, θ_0, a_wit, θ_wit, p, w_rx)`
  for wireless energy transfer (WET) and wireless information transmission (WIT).
- `harvestedEnergy`, `wetRisAmpPower`, `witRisAmpPower`, `snr`, `userRate`, `sumRate`:
  harvested DC energy, active-RIS amplification power, uplink SNR, and achievable sum-rate.
- `IsFeasibleP1`: full feasible set of problem **(P1)** combining time scheduling, transmit
  power, active-RIS amplitude/phase/amplification constraints, energy causality, and
  nonnegativity.
- `exists_nontrivial_feasibleP1`: non-vacuity witness on a nontrivial `2 × 2 × 2 × 2` active-RIS
  WPCN with amplification gain (`a_max > 1`) and strictly positive sum-rate.

## Source correspondence

- `final_main.tex`: Section II (`\label{sysmod}`, Eqs.
  `\eqref{time}`–`\eqref{SNR}`) and Section III (Problem **P1**, Eqs. `\eqref{pro_obj}`–
  `\eqref{positive}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01915

open scoped ComplexConjugate Matrix

/-- Quasi-static flat-fading channel parameters, noise variances, power budgets, energy
conversion efficiency, and active-RIS maximum reflection amplitudes for a WPCN with an `M`-antenna
power station (PS), an `N`-element active RIS, an `L`-antenna receiving station (RS), and `K`
single-antenna users. -/
@[ext]
structure WpcnChannelModel (M N L K : ℕ) where
  /-- Downlink PS-to-RIS baseband channel matrix `H_r ∈ ℂ^{N × M}`. -/
  H_r : Matrix (Fin N) (Fin M) ℂ
  /-- Downlink RIS-to-user channel vectors `h_{u,k} ∈ ℂ^N` (whose conjugate transpose enters
  `h_{u,k}^H Φ_0 H_r`). -/
  h_u : Fin K → Fin N → ℂ
  /-- Downlink direct PS-to-user channel vectors `h_{d,k} ∈ ℂ^M`. -/
  h_d : Fin K → Fin M → ℂ
  /-- Uplink user-to-RIS channel vectors `g_{u,k} ∈ ℂ^N`. -/
  g_u : Fin K → Fin N → ℂ
  /-- Uplink RIS-to-RS baseband channel matrix `G_r ∈ ℂ^{L × N}`. -/
  G_r : Matrix (Fin L) (Fin N) ℂ
  /-- Uplink direct user-to-RS channel vectors `g_{d,k} ∈ ℂ^L`. -/
  g_d : Fin K → Fin L → ℂ
  /-- Maximum transmit power `P_0 > 0` at the PS. -/
  P_0 : ℝ
  /-- Maximum amplification power budget `P_r ≥ 0` at the active RIS. -/
  P_r : ℝ
  /-- Linear energy conversion efficiency `β ∈ (0, 1]` at each user's rectifier. -/
  β : ℝ
  /-- Thermal noise variance `σ_v^2 ≥ 0` per element at the active RIS. -/
  σ_v_sq : ℝ
  /-- Additive white Gaussian noise variance `σ_r^2 > 0` per antenna at the RS. -/
  σ_r_sq : ℝ
  /-- Maximum amplitude reflection coefficient `a_{n,\max} ≥ 0` of each active RIS element. -/
  a_max : Fin N → ℝ
  /-- Positivity of PS maximum transmit power. -/
  hP_0 : 0 < P_0
  /-- Nonnegativity of RIS amplification power budget. -/
  hP_r : 0 ≤ P_r
  /-- Positivity of energy conversion efficiency. -/
  hβ_pos : 0 < β
  /-- Upper bound `β ≤ 1` on energy conversion efficiency. -/
  hβ_le_one : β ≤ 1
  /-- Nonnegativity of RIS thermal noise variance. -/
  hσ_v : 0 ≤ σ_v_sq
  /-- Positivity of RS receiver noise variance. -/
  hσ_r : 0 < σ_r_sq
  /-- Nonnegativity of maximum RIS element reflection amplitudes. -/
  ha_max : ∀ n, 0 ≤ a_max n

/-- Optimization variables for the active RIS-assisted multi-antenna WPCN: WET time `τ_0`,
uplink TDMA slot durations `τ_k`, PS energy beamformer `w_0`, WET RIS amplitudes and phases
`(a_0, θ_0)`, WIT RIS amplitudes and phases `(a_wit, θ_wit)`, user transmit powers `p_k`, and
RS receive beamformers `w_rx`. -/
@[ext]
structure WpcnControl (M N L K : ℕ) where
  /-- Duration `τ_0` of the downlink WET phase. -/
  τ_0 : ℝ
  /-- Durations `τ_k` of the uplink TDMA WIT slots. -/
  τ : Fin K → ℝ
  /-- Downlink energy beamforming vector `w_0 ∈ ℂ^M` at the PS. -/
  w_0 : Fin M → ℂ
  /-- Amplitude reflection coefficients `a_{0,n}` of the RIS during WET. -/
  a_0 : Fin N → ℝ
  /-- Phase shifts `θ_{0,n}` of the RIS during WET. -/
  θ_0 : Fin N → ℝ
  /-- Amplitude reflection coefficients `a_{k,n}` of the RIS during user `k`'s WIT slot. -/
  a_wit : Fin K → Fin N → ℝ
  /-- Phase shifts `θ_{k,n}` of the RIS during user `k`'s WIT slot. -/
  θ_wit : Fin K → Fin N → ℝ
  /-- Uplink transmit powers `p_k` of the users during WIT. -/
  p : Fin K → ℝ
  /-- Linear receive beamforming vectors `w_k ∈ ℂ^L` at the RS during WIT. -/
  w_rx : Fin K → Fin L → ℂ

section ModelDefinitions

variable {M N L K : ℕ}

/-- Complex reflection coefficient `ϕ_{0,n} = a_{0,n} e^{j θ_{0,n}}` of the `n`-th RIS element
during the WET phase. -/
noncomputable def phiWET (u : WpcnControl M N L K) (n : Fin N) : ℂ :=
  (u.a_0 n : ℂ) * Complex.exp ((u.θ_0 n : ℂ) * Complex.I)

lemma phiWET_def (u : WpcnControl M N L K) (n : Fin N) :
    phiWET u n = (u.a_0 n : ℂ) * Complex.exp ((u.θ_0 n : ℂ) * Complex.I) := rfl

/-- Complex reflection coefficient `ϕ_{k,n} = a_{k,n} e^{j θ_{k,n}}` of the `n`-th RIS element
during user `k`'s WIT slot. -/
noncomputable def phiWIT (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) : ℂ :=
  (u.a_wit k n : ℂ) * Complex.exp ((u.θ_wit k n : ℂ) * Complex.I)

lemma phiWIT_def (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) :
    phiWIT u k n = (u.a_wit k n : ℂ) * Complex.exp ((u.θ_wit k n : ℂ) * Complex.I) := rfl

/-- Diagonal RIS reflecting matrix `Φ_0 = diag(ϕ_{0,1}, …, ϕ_{0,N})` during WET. -/
noncomputable def risMatWET (u : WpcnControl M N L K) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (phiWET u)

lemma risMatWET_def (u : WpcnControl M N L K) :
    risMatWET u = Matrix.diagonal (phiWET u) := rfl

/-- Diagonal RIS reflecting matrix `Φ_k = diag(ϕ_{k,1}, …, ϕ_{k,N})` during WIT slot `k`. -/
noncomputable def risMatWIT (u : WpcnControl M N L K) (k : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (phiWIT u k)

lemma risMatWIT_def (u : WpcnControl M N L K) (k : Fin K) :
    risMatWIT u k = Matrix.diagonal (phiWIT u k) := rfl

/-- Equivalent downlink channel vector `h_k ∈ ℂ^M` satisfying
`h_k^H = h_{u,k}^H Φ_0 H_r + h_{d,k}^H`, defined entrywise by
`h_{k,m} = h_{d,k,m} + ∑_n conj(ϕ_{0,n}) h_{u,k,n} conj((H_r)_{n,m})`. -/
noncomputable def equivDownlink (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : Fin M → ℂ :=
  fun m ↦ sys.h_d k m + ∑ n : Fin N, star (phiWET u n) * sys.h_u k n * star (sys.H_r n m)

lemma equivDownlink_apply (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) (m : Fin M) :
    equivDownlink sys u k m =
      sys.h_d k m + ∑ n : Fin N, star (phiWET u n) * sys.h_u k n * star (sys.H_r n m) := rfl

/-- Equivalent uplink channel vector `g_k = g_{d,k} + G_r Φ_k g_{u,k} ∈ ℂ^L`. -/
noncomputable def equivUplink (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : Fin L → ℂ :=
  sys.g_d k + (sys.G_r * risMatWIT u k).mulVec (sys.g_u k)

lemma equivUplink_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) :
    equivUplink sys u k = sys.g_d k + (sys.G_r * risMatWIT u k).mulVec (sys.g_u k) := rfl

/-- Squared Euclidean norm `‖x‖^2 = ∑_i ‖x_i‖^2` of a finite complex vector. -/
noncomputable def vecNormSq {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ‖x i‖ ^ 2

@[simp]
lemma vecNormSq_zero {n : ℕ} : vecNormSq (0 : Fin n → ℂ) = 0 := by
  simp [vecNormSq]

lemma vecNormSq_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i,j} ‖A_{i,j}‖^2` of a complex matrix. -/
noncomputable def frobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2

lemma frobNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Harvested DC energy `E_k = β |h_k^H w_0|^2 τ_0 + β ‖h_{u,k}^H Φ_0‖^2 σ_v^2 τ_0` at user `k`
during the WET phase (`\eqref{ReceivedSignal}`–line 126). -/
noncomputable def harvestedEnergy (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : ℝ :=
  sys.β * ‖star (equivDownlink sys u k) ⬝ᵥ u.w_0‖ ^ 2 * u.τ_0 +
    sys.β * vecNormSq (fun n ↦ star (sys.h_u k n) * phiWET u n) * sys.σ_v_sq * u.τ_0

lemma harvestedEnergy_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) :
    harvestedEnergy sys u k =
      sys.β * ‖star (equivDownlink sys u k) ⬝ᵥ u.w_0‖ ^ 2 * u.τ_0 +
        sys.β * vecNormSq (fun n ↦ star (sys.h_u k n) * phiWET u n) * sys.σ_v_sq * u.τ_0 := rfl

/-- Active-RIS amplification power `P_0 ‖Φ_0 H_r‖_F^2 + σ_v^2 ‖Φ_0 I_N‖_F^2` consumed during the
WET phase (`\eqref{Pr_WET}`). -/
noncomputable def wetRisAmpPower (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) : ℝ :=
  sys.P_0 * frobNormSq (risMatWET u * sys.H_r) +
    sys.σ_v_sq * frobNormSq (risMatWET u * (1 : Matrix (Fin N) (Fin N) ℂ))

lemma wetRisAmpPower_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) :
    wetRisAmpPower sys u =
      sys.P_0 * frobNormSq (risMatWET u * sys.H_r) +
        sys.σ_v_sq * frobNormSq (risMatWET u * (1 : Matrix (Fin N) (Fin N) ℂ)) := rfl

/-- Active-RIS amplification power `p_k ‖Φ_k g_{u,k}‖^2 + σ_v^2 ‖Φ_k I_N‖_F^2` consumed during
user `k`'s WIT slot (`\eqref{Pr_WIT}`). -/
noncomputable def witRisAmpPower (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : ℝ :=
  u.p k * vecNormSq ((risMatWIT u k).mulVec (sys.g_u k)) +
    sys.σ_v_sq * frobNormSq (risMatWIT u k * (1 : Matrix (Fin N) (Fin N) ℂ))

lemma witRisAmpPower_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) (k : Fin K) :
    witRisAmpPower sys u k =
      u.p k * vecNormSq ((risMatWIT u k).mulVec (sys.g_u k)) +
        sys.σ_v_sq * frobNormSq (risMatWIT u k * (1 : Matrix (Fin N) (Fin N) ℂ)) := rfl

/-- Uplink signal-to-noise ratio `γ_k` at the RS during user `k`'s WIT slot (`\eqref{SNR}`). -/
noncomputable def snr (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) (k : Fin K) : ℝ :=
  (u.p k * ‖star (u.w_rx k) ⬝ᵥ equivUplink sys u k‖ ^ 2) /
    (vecNormSq (star (u.w_rx k) ᵥ* (sys.G_r * risMatWIT u k)) * sys.σ_v_sq +
      vecNormSq (u.w_rx k) * sys.σ_r_sq)

lemma snr_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) (k : Fin K) :
    snr sys u k =
      (u.p k * ‖star (u.w_rx k) ⬝ᵥ equivUplink sys u k‖ ^ 2) /
        (vecNormSq (star (u.w_rx k) ᵥ* (sys.G_r * risMatWIT u k)) * sys.σ_v_sq +
          vecNormSq (u.w_rx k) * sys.σ_r_sq) := rfl

/-- Achievable information rate `R_k = τ_k log(1 + γ_k)` of user `k` (`\eqref{SNR}`–line 176). -/
noncomputable def userRate (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K)
    (k : Fin K) : ℝ :=
  u.τ k * Real.log (1 + snr sys u k)

lemma userRate_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) (k : Fin K) :
    userRate sys u k = u.τ k * Real.log (1 + snr sys u k) := rfl

/-- Total network sum-rate `∑_{k=1}^K R_k` (`\eqref{pro_obj}`). -/
noncomputable def sumRate (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) : ℝ :=
  ∑ k : Fin K, userRate sys u k

lemma sumRate_def (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) :
    sumRate sys u = ∑ k : Fin K, userRate sys u k := rfl

/-- Feasibility predicate for the joint optimization problem **(P1)** (`\eqref{time}`,
`\eqref{W0_WET}`, `\eqref{RE_WET}`, `\eqref{Pr_WET}`, `\eqref{E_k1}`, `\eqref{RE_WIT}`,
`\eqref{Pr_WIT}`, and `\eqref{positive}`). -/
def IsFeasibleP1 (sys : WpcnChannelModel M N L K) (u : WpcnControl M N L K) : Prop :=
  0 ≤ u.τ_0 ∧
  (∀ k, 0 ≤ u.τ k) ∧
  u.τ_0 + ∑ k : Fin K, u.τ k ≤ 1 ∧
  vecNormSq u.w_0 ≤ sys.P_0 ∧
  (∀ n, 0 ≤ u.a_0 n ∧ u.a_0 n ≤ sys.a_max n ∧ 0 ≤ u.θ_0 n ∧ u.θ_0 n ≤ 2 * Real.pi) ∧
  wetRisAmpPower sys u ≤ sys.P_r ∧
  (∀ k, 0 ≤ u.p k ∧ u.p k * u.τ k ≤ harvestedEnergy sys u k) ∧
  (∀ k n, 0 ≤ u.a_wit k n ∧ u.a_wit k n ≤ sys.a_max n ∧
    0 ≤ u.θ_wit k n ∧ u.θ_wit k n ≤ 2 * Real.pi) ∧
  (∀ k, witRisAmpPower sys u k ≤ sys.P_r)

end ModelDefinitions

end Papers.arxiv_2301_01915

public section

namespace Papers.arxiv_2301_01915

open scoped ComplexConjugate Matrix

section ModelLemmas

variable {M N L K : ℕ}

/-- Squared modulus of a WET RIS reflection coefficient equals `a_{0,n}^2`. -/
@[simp]
lemma normSq_phiWET (u : WpcnControl M N L K) (n : Fin N) :
    ‖phiWET u n‖ ^ 2 = u.a_0 n ^ 2 := by
  rw [phiWET_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp ((u.θ_0 n : ℂ) * Complex.I)‖ = 1 := by
    simp [mul_comm]
  rw [hexp, mul_one, sq_abs]

/-- Squared modulus of a WIT RIS reflection coefficient equals `a_{k,n}^2`. -/
@[simp]
lemma normSq_phiWIT (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) :
    ‖phiWIT u k n‖ ^ 2 = u.a_wit k n ^ 2 := by
  rw [phiWIT_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp ((u.θ_wit k n : ℂ) * Complex.I)‖ = 1 := by
    simp [mul_comm]
  rw [hexp, mul_one, sq_abs]

/-- Harvested energy is nonnegative whenever `τ_0 ≥ 0`. -/
lemma harvestedEnergy_nonneg (sys : WpcnChannelModel M N L K) {u : WpcnControl M N L K}
    (hτ0 : 0 ≤ u.τ_0) (k : Fin K) : 0 ≤ harvestedEnergy sys u k := by
  rw [harvestedEnergy_def]
  have h1 : 0 ≤ sys.β * ‖star (equivDownlink sys u k) ⬝ᵥ u.w_0‖ ^ 2 * u.τ_0 :=
    mul_nonneg (mul_nonneg sys.hβ_pos.le (sq_nonneg _)) hτ0
  have h2 : 0 ≤ sys.β * vecNormSq (fun n ↦ star (sys.h_u k n) * phiWET u n) * sys.σ_v_sq * u.τ_0 :=
    mul_nonneg (mul_nonneg (mul_nonneg sys.hβ_pos.le (vecNormSq_nonneg _)) sys.hσ_v) hτ0
  linarith

/-- Uplink SNR is nonnegative whenever `p_k ≥ 0`. -/
lemma snr_nonneg (sys : WpcnChannelModel M N L K) {u : WpcnControl M N L K} {k : Fin K}
    (hp : 0 ≤ u.p k) : 0 ≤ snr sys u k := by
  rw [snr_def]
  refine div_nonneg (mul_nonneg hp (sq_nonneg _)) ?_
  exact add_nonneg (mul_nonneg (vecNormSq_nonneg _) sys.hσ_v)
    (mul_nonneg (vecNormSq_nonneg _) sys.hσ_r.le)

/-- Achievable sum-rate is nonnegative for every feasible control of **(P1)**. -/
lemma sumRate_nonneg (sys : WpcnChannelModel M N L K) {u : WpcnControl M N L K}
    (hu : IsFeasibleP1 sys u) : 0 ≤ sumRate sys u := by
  rcases hu with ⟨_, hτ, _, _, _, _, hp, _, _⟩
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [userRate_def]
  exact mul_nonneg (hτ k) (Real.log_nonneg (by linarith [snr_nonneg sys (hp k).1]))

/-- **Intended-domain non-vacuity witness**: there exists a nontrivial `2 × 2 × 2 × 2` active-RIS
WPCN (`M = 2` PS antennas, `N = 2` active RIS elements with maximum amplitude gain `a_max = 2 > 1`,
`L = 2` RS antennas, `K = 2` users) together with a feasible control achieving strictly positive
sum-rate. -/
theorem exists_nontrivial_feasibleP1 :
    ∃ (sys : WpcnChannelModel 2 2 2 2) (u : WpcnControl 2 2 2 2),
      (∀ n, 1 < sys.a_max n) ∧ IsFeasibleP1 sys u ∧ 0 < sumRate sys u := by
  let sys : WpcnChannelModel 2 2 2 2 := {
    H_r := 1
    h_u := fun _ _ ↦ 0
    h_d := fun _ _ ↦ 1
    g_u := fun _ _ ↦ 0
    G_r := 1
    g_d := fun _ _ ↦ 1
    P_0 := 4
    P_r := 10
    β := 1
    σ_v_sq := 0
    σ_r_sq := 1
    a_max := fun _ ↦ 2
    hP_0 := by norm_num
    hP_r := by norm_num
    hβ_pos := by norm_num
    hβ_le_one := by norm_num
    hσ_v := by norm_num
    hσ_r := by norm_num
    ha_max := fun _ ↦ by norm_num
  }
  let u : WpcnControl 2 2 2 2 := {
    τ_0 := 1 / 2
    τ := fun _ ↦ 1 / 4
    w_0 := fun _ ↦ 1
    a_0 := fun _ ↦ 1
    θ_0 := fun _ ↦ 0
    a_wit := fun _ _ ↦ 1
    θ_wit := fun _ _ ↦ 0
    p := fun _ ↦ 1
    w_rx := fun _ _ ↦ 1
  }
  refine ⟨sys, u, fun _ ↦ by norm_num, ?_, ?_⟩
  · refine ⟨by norm_num, fun _ ↦ by norm_num, ?_, ?_, fun _ ↦ ?_, ?_, fun _ ↦ ?_,
      fun _ _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [u]; norm_num
    · simp [u, vecNormSq]; norm_num
    · exact ⟨by norm_num, by norm_num, le_rfl, by linarith [Real.pi_pos]⟩
    · simp [sys, u, wetRisAmpPower_def, risMatWET_def, phiWET_def, frobNormSq, Fin.sum_univ_two]
      norm_num
    · refine ⟨by norm_num, ?_⟩
      simp [sys, u, harvestedEnergy_def, equivDownlink_apply]
      norm_num
    · exact ⟨by norm_num, by norm_num, le_rfl, by linarith [Real.pi_pos]⟩
    · have hzero : (fun _ : Fin 2 ↦ (0 : ℂ)) = 0 := rfl
      simp [sys, u, witRisAmpPower_def, risMatWIT_def, phiWIT_def, frobNormSq, vecNormSq,
        hzero, Fin.sum_univ_two]
  · have hzero : (fun _ : Fin 2 ↦ (0 : ℂ)) = 0 := rfl
    have hsnr : ∀ k : Fin 2, 0 < snr sys u k := by
      intro k
      simp [sys, u, snr_def, equivUplink_def, vecNormSq, hzero]
    rw [sumRate_def, Fin.sum_univ_two]
    have h0 : 0 < userRate sys u 0 :=
      mul_pos (by norm_num) (Real.log_pos (by linarith [hsnr 0]))
    have h1 : 0 < userRate sys u 1 :=
      mul_pos (by norm_num) (Real.log_pos (by linarith [hsnr 1]))
    linarith

end ModelLemmas

end Papers.arxiv_2301_01915
