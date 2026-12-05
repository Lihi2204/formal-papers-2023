module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.Model
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeck
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeckCovariance
public import Papers.arxiv_2309_03328.FluxComputation
public import Papers.arxiv_2309_03328.FluxTimeBrackets
import Papers.arxiv_2309_03328.FluxSinPairLimits
import Papers.arxiv_2309_03328.FluxStationaryLimit
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases

/-!
# Girsanov Time-Integral Flux Terms `W₁` and `W₂` (Eqs. (31), (33)) and Erratum #4 Disproofs

This module formalizes the finite-`t`, stationary `t → ∞`, and low-temperature `τ → 0⁺`
evaluations of `-⟨Ω(φ(t)); ∫₀ᵗ W₁(φ(s)) ds⟩₀` and `-⟨Ω(φ(t)); ∫₀ᵗ W₂(φ(s)) ds⟩₀` from
Section 2 (Eqs. (30)–(33)) of `arXiv:2309.03328v1` under standard Lean axioms:

1. Finite-`t` covariance, `t → ∞` stationary limit, and `τ → 0⁺` low-temperature limit for
   `W₁` (`w1FluxFinite`, `w1FluxStationary`, `fluxW1Lim`, corrected Eq. (31)).
2. Finite-`t` covariance, `t → ∞` stationary limit, and `τ → 0⁺` low-temperature limit for
   `W₂` (`w2FluxFinite`, `w2FluxStationary`, `fluxW2Lim`, corrected Eq. (33)).
3. Erratum #4 disproofs under standard Lean axioms for the `1 / κ` vs `κ⁴` scaling in
   Eqs. (30), (31), (33) and the spurious extra `D_{α,β}` denominator in Eq. (31)
   (`eq:W1rot_Tpeq_calc`).
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Finset TauCeti TauCeti.Probability
open scoped NNReal Topology

public section

noncomputable section

/-! ### 1. First Girsanov Time-Integral Contribution `-⟨Ω; ∫ W₁⟩₀` (Eq. (31)) -/

section W1Contribution

/-- Exact finite-`t` negated covariance `-⟨Ω_α(φ(t)); ∫₀ᵗ W₁(φ(s)) ds⟩₀` expressed via
two-time OU brackets. -/
def w1FluxFinite {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (t : ℝ≥0) : ℝ :=
  -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
      ∫ s in (0 : ℝ)..(t : ℝ),
        sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
          (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
          α β j l (Sum.inl j)

theorem w1FluxFinite_def {N : ℕ} : (@w1FluxFinite N) = fun m M ζ T lam κ α t ↦
    -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
            α β j l (Sum.inl j) := by rfl

@[simp] theorem w1FluxFinite_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (t : ℝ≥0) : w1FluxFinite m M ζ T lam κ α t =
    -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
            α β j l (Sum.inl j) := by rfl

/-- **Exact finite-`t` `W₁` covariance**:
`-cov[Ω_α(φ(t)), ∫₀ᵗ W₁(φ(s)) ds; P] = w1FluxFinite m M ζ T lam κ α t`. -/
theorem neg_cov_bulkObservableOmega_integral_girsanovW1_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) (t : ℝ≥0) :
    let φ := ouDuhamelProcess m M ζ T W 0;
    -cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
        fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), girsanovW1 m M ζ T lam κ (φ s.toNNReal ω); P] =
      w1FluxFinite m M ζ T lam κ α t := by
  intro φ
  let coeff : Fin N → Fin N → ℝ := fun j l ↦ lam j l * κ * M j / (2 * ζ j * m j * T j)
  have hg : girsanovW1 m M ζ T lam κ = pairSinLinearObs coeff κ (fun j ↦ Sum.inl j) := by
    ext v; simp only [girsanovW1_apply, pairSinLinearObs_apply, posCoord_apply, coeff]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hg, cov_bulkObservableOmega_integral_pairSinLinearObs m M ζ T hW hind lam coeff κ
    (fun j ↦ Sum.inl j) α t, w1FluxFinite_apply]
  congr 1; refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [coeff]; ring

/-- `nnvolume`-integral form of `neg_cov_bulkObservableOmega_integral_girsanovW1_eq` matching
`GirsanovExpansion`. -/
theorem neg_cov_bulkObservableOmega_setIntegral_girsanovW1_eq {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) (t : ℝ≥0) :
    let φ := ouDuhamelProcess m M ζ T W 0;
    -cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
        fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) ∂nnvolume; P] =
      w1FluxFinite m M ζ T lam κ α t := by
  have := hind.isProbabilityMeasure
  intro φ
  let coeff : Fin N → Fin N → ℝ := fun j l ↦ lam j l * κ * M j / (2 * ζ j * m j * T j)
  have hg : girsanovW1 m M ζ T lam κ = pairSinLinearObs coeff κ (fun j ↦ Sum.inl j) := by
    ext v; simp only [girsanovW1_apply, pairSinLinearObs_apply, posCoord_apply, coeff]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h_ae : (fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), girsanovW1 m M ζ T lam κ (φ s.toNNReal ω) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).cont] with ω hWc
    have hcont : Continuous fun s : ℝ≥0 ↦ girsanovW1 m M ζ T lam κ (φ s ω) := by
      rw [hg]
      exact (continuous_pairSinLinearObs coeff κ _).comp
        (continuous_ouDuhamelProcess m M ζ T 0 hWc)
    exact setIntegral_Ioc_coe_nnvolume_eq hcont t
  rw [covariance_congr_right_ae h_ae]
  exact neg_cov_bulkObservableOmega_integral_girsanovW1_eq m M ζ T hW hind lam κ α t

/-- Stationary `t → ∞` limit of `-⟨Ω_α(φ(t)); ∫₀ᵗ W₁(φ(s)) ds⟩₀`. -/
def w1FluxStationary {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
      ∫ u in Set.Ioi (0 : ℝ),
        sinPairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
          (stationaryLagCov m M ζ T u) α β j l (Sum.inl j)

theorem w1FluxStationary_def {N : ℕ} : (@w1FluxStationary N) = fun m M ζ T lam κ α ↦
    -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
        ∫ u in Set.Ioi (0 : ℝ),
          sinPairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
            (stationaryLagCov m M ζ T u) α β j l (Sum.inl j) := by rfl

@[simp] theorem w1FluxStationary_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : w1FluxStationary m M ζ T lam κ α =
    -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
        ∫ u in Set.Ioi (0 : ℝ),
          sinPairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
            (stationaryLagCov m M ζ T u) α β j l (Sum.inl j) := by rfl

/-- **Stationary `t → ∞` limit of `-⟨Ω; ∫ W₁⟩₀`**:
`w1FluxFinite m M ζ T lam κ α t → w1FluxStationary m M ζ T lam κ α` as `t → ∞`. -/
theorem tendsto_w1FluxFinite_atTop {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun t : ℝ≥0 ↦ w1FluxFinite m M ζ T lam κ α t)
      atTop (𝓝 (w1FluxStationary m M ζ T lam κ α)) := by
  simp_rw [w1FluxFinite_apply, w1FluxStationary_apply]
  exact Tendsto.neg (tendsto_finsetSum _ fun β _ ↦ tendsto_finsetSum _ fun j _ ↦
    tendsto_finsetSum _ fun l _ ↦
      (tendsto_integral_sinPairCovBracket hm hM hζ hT κ α β j l (Sum.inl j)).const_mul _)

/-- Low-temperature `τ → 0⁺` limit of `τ⁻¹ * (-⟨Ω; ∫ W₁⟩₀)` (Eq. (31) corrected: `κ⁴` scaling
and single `D_{α,β}` in the `T_β / (ζ_α D_{α,β})` term). -/
def fluxW1Lim {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  ∑ β ∈ Finset.univ.filter (α < ·),
    (lam α β ^ 2 * κ ^ 4 / (4 * m α * M α) * (T α / ζ α) -
      lam α β * lam β α * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) +
  ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
    (lam α β * lam α l * κ ^ 4 / (4 * m α * M α) * (T α / ζ α) -
      lam α β * lam β l * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) +
  ∑ β ∈ Finset.univ.filter (α < ·),
    (lam α β * κ ^ 4 / (4 * m α * m β)) * ((ζ α + ζ β) / denomD m M ζ α β) *
      (lam β α * T α - lam α β * T β) +
  ∑ β ∈ Finset.univ.filter (α < ·),
    (lam α β * κ ^ 4 / (4 * m α * m β * denomD m M ζ α β)) *
      (M α / m α - M β / m β) * (lam β α * T α / ζ β + lam α β * T β / ζ α) +
  ∑ β ∈ Finset.univ.filter (α < ·),
    (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
        (ζ β * (ζ α + ζ β) / (ζ α * denomD m M ζ α β)) * T β -
      lam α β * lam β α * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
        (ζ α * (ζ α + ζ β) / (ζ β * denomD m M ζ α β)) * T α) +
  ∑ β ∈ Finset.univ.filter (α < ·),
    (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
        (M α / m α - M β / m β) * (T β / (ζ α * denomD m M ζ α β)) +
      lam α β * lam β α * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
        (M α / m α - M β / m β) * (T α / (ζ β * denomD m M ζ α β)))

theorem fluxW1Lim_def {N : ℕ} : (@fluxW1Lim N) = fun m M ζ T lam κ α ↦
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β ^ 2 * κ ^ 4 / (4 * m α * M α) * (T α / ζ α) -
        lam α β * lam β α * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) +
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
      (lam α β * lam α l * κ ^ 4 / (4 * m α * M α) * (T α / ζ α) -
        lam α β * lam β l * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) +
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β * κ ^ 4 / (4 * m α * m β)) * ((ζ α + ζ β) / denomD m M ζ α β) *
        (lam β α * T α - lam α β * T β) +
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β * κ ^ 4 / (4 * m α * m β * denomD m M ζ α β)) *
        (M α / m α - M β / m β) * (lam β α * T α / ζ β + lam α β * T β / ζ α) +
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
          (ζ β * (ζ α + ζ β) / (ζ α * denomD m M ζ α β)) * T β -
        lam α β * lam β α * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
          (ζ α * (ζ α + ζ β) / (ζ β * denomD m M ζ α β)) * T α) +
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
          (M α / m α - M β / m β) * (T β / (ζ α * denomD m M ζ α β)) +
        lam α β * lam β α * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
          (M α / m α - M β / m β) * (T α / (ζ β * denomD m M ζ α β))) := by rfl

@[simp] theorem fluxW1Lim_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : fluxW1Lim m M ζ T lam κ α =
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β ^ 2 * κ ^ 4 / (4 * m α * M α) * (T α / ζ α) -
        lam α β * lam β α * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) +
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
      (lam α β * lam α l * κ ^ 4 / (4 * m α * M α) * (T α / ζ α) -
        lam α β * lam β l * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) +
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β * κ ^ 4 / (4 * m α * m β)) * ((ζ α + ζ β) / denomD m M ζ α β) *
        (lam β α * T α - lam α β * T β) +
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β * κ ^ 4 / (4 * m α * m β * denomD m M ζ α β)) *
        (M α / m α - M β / m β) * (lam β α * T α / ζ β + lam α β * T β / ζ α) +
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
          (ζ β * (ζ α + ζ β) / (ζ α * denomD m M ζ α β)) * T β -
        lam α β * lam β α * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
          (ζ α * (ζ α + ζ β) / (ζ β * denomD m M ζ α β)) * T α) +
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
          (M α / m α - M β / m β) * (T β / (ζ α * denomD m M ζ α β)) +
        lam α β * lam β α * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
          (M α / m α - M β / m β) * (T α / (ζ β * denomD m M ζ α β))) := by rfl

/-- Simplified `fluxW1Lim` when the coupling matrix `lam` is symmetric. -/
theorem fluxW1Lim_eq_of_symm {N : ℕ} (m M ζ T : Fin N → ℝ)
    {lam : Fin N → Fin N → ℝ} (hlam : ∀ j l, lam j l = lam l j) (κ : ℝ) (α : Fin N) :
    fluxW1Lim m M ζ T lam κ α =
      ∑ β ∈ Finset.univ.filter (α < ·),
        (lam α β ^ 2 * κ ^ 4 / 4) *
          (T α / (ζ α * m α * M α) - T β / (ζ β * m β * M β)) +
      ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
        (lam α β * κ ^ 4 / 4) *
          (lam α l * T α / (ζ α * m α * M α) - lam β l * T β / (ζ β * m β * M β)) +
      ∑ β ∈ Finset.univ.filter (α < ·),
        (lam α β ^ 2 * κ ^ 4 / (4 * m α * m β)) * ((ζ α + ζ β) / denomD m M ζ α β) *
          (T α - T β) +
      ∑ β ∈ Finset.univ.filter (α < ·),
        (lam α β ^ 2 * κ ^ 4 / (4 * m α * m β * denomD m M ζ α β)) *
          (M α / m α - M β / m β) * (T α / ζ β + T β / ζ α) +
      ∑ β ∈ Finset.univ.filter (α < ·),
        (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
            (ζ β * (ζ α + ζ β) / (ζ α * denomD m M ζ α β)) * T β -
          lam α β ^ 2 * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
            (ζ α * (ζ α + ζ β) / (ζ β * denomD m M ζ α β)) * T α) +
      ∑ β ∈ Finset.univ.filter (α < ·),
        (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
            (M α / m α - M β / m β) * (T β / (ζ α * denomD m M ζ α β)) +
          lam α β ^ 2 * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
            (M α / m α - M β / m β) * (T α / (ζ β * denomD m M ζ α β))) := by
  simp only [fluxW1Lim_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [hlam β α]; ring
  · refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [hlam β α]; ring
  · refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [hlam β α]; ring
  · refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [hlam β α]; ring
  · refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [hlam β α]; ring

/-- **Low-temperature limit of `-⟨Ω; ∫ W₁⟩₀` (Eq. (31) corrected)**:
as `τ → 0⁺`, `τ⁻¹ * w1FluxStationary m M ζ (τ • T) lam κ α → fluxW1Lim m M ζ T lam κ α`. -/
theorem tendsto_inv_mul_w1FluxStationary_smul {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 < T j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ * w1FluxStationary m M ζ (τ • T) lam κ α)
      (𝓝[>] 0) (𝓝 (fluxW1Lim m M ζ T lam κ α)) := by
  have hT_nn : ∀ j, 0 ≤ T j := fun j ↦ (hT j).le
  let limSum : ℝ := -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
      ∫ u in Set.Ioi (0 : ℝ), sinPairZeroLimitIntegrand m M ζ T κ α β j l (Sum.inl j) u
  have hlim : Tendsto (fun τ : ℝ ↦ τ⁻¹ * w1FluxStationary m M ζ (τ • T) lam κ α)
      (𝓝[>] 0) (𝓝 limSum) := by
    have ht0 : Tendsto (fun τ : ℝ ↦ -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N,
        ∑ l ∈ Finset.univ.erase j, (lam α β * lam j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
          (τ⁻¹ ^ 2 * ∫ u in Set.Ioi (0 : ℝ), sinPairCovBracket m κ
            (stationaryCov m M (τ • T)) (stationaryCov m M (τ • T))
            (stationaryLagCov m M ζ (τ • T) u) α β j l (Sum.inl j))) (𝓝[>] 0) (𝓝 limSum) :=
      Tendsto.neg (tendsto_finsetSum _ fun β _ ↦ tendsto_finsetSum _ fun j _ ↦
        tendsto_finsetSum _ fun l _ ↦
          (tendsto_inv_sq_setIntegral_sinPairCovBracket_smul hm hM hζ hT_nn κ α β j l
            (Sum.inl j)).const_mul _)
    refine ht0.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ ?_)
    simp only [w1FluxStationary_apply, mul_neg, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    field_simp [hτ.ne']
  suffices h_eq : limSum = fluxW1Lim m M ζ T lam κ α by rwa [← h_eq]
  have her (β : Fin N) : (Finset.univ.erase β).erase α = (Finset.univ.erase α).erase β := by
    ext l; simp only [Finset.mem_erase]; tauto
  dsimp only [limSum]
  have hterm (β : Fin N) (hβ : β ∈ Finset.univ.filter (α < ·)) :
      -(∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam α β * lam j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
          ∫ u in Set.Ioi (0 : ℝ), sinPairZeroLimitIntegrand m M ζ T κ α β j l (Sum.inl j) u) =
      ((lam α β ^ 2 * κ ^ 4 / (4 * m α * M α) * (T α / ζ α) -
          lam α β * lam β α * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) +
        ∑ l ∈ (Finset.univ.erase α).erase β,
          (lam α β * lam α l * κ ^ 4 / (4 * m α * M α) * (T α / ζ α) -
            lam α β * lam β l * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) +
        (lam α β * κ ^ 4 / (4 * m α * m β)) * ((ζ α + ζ β) / denomD m M ζ α β) *
          (lam β α * T α - lam α β * T β) +
        (lam α β * κ ^ 4 / (4 * m α * m β * denomD m M ζ α β)) *
          (M α / m α - M β / m β) * (lam β α * T α / ζ β + lam α β * T β / ζ α) +
        (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
            (ζ β * (ζ α + ζ β) / (ζ α * denomD m M ζ α β)) * T β -
          lam α β * lam β α * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
            (ζ α * (ζ α + ζ β) / (ζ β * denomD m M ζ α β)) * T α) +
        (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
            (M α / m α - M β / m β) * (T β / (ζ α * denomD m M ζ α β)) +
          lam α β * lam β α * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
            (M α / m α - M β / m β) * (T α / (ζ β * denomD m M ζ α β)))) := by
    have hlt : α < β := (Finset.mem_filter.mp hβ).2
    have hαβ : α ≠ β := ne_of_lt hlt
    let g (j : Fin N) : ℝ := ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
        ∫ u in Set.Ioi (0 : ℝ), sinPairZeroLimitIntegrand m M ζ T κ α β j l (Sum.inl j) u
    change -(∑ j : Fin N, g j) = _
    have hg0 : ∑ j ∈ (Finset.univ.erase α).erase β, g j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun l hl ↦ by
        have hjα : j ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjβ : j ≠ β := (Finset.mem_erase.mp hj).1
        rw [integral_sinPairZeroLimitIntegrand_inl hm hM hζ κ hlt (Finset.mem_erase.mp hl).1,
          ite_eq_right hjα, ite_eq_right hjβ, mul_zero]
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ α),
      ← Finset.add_sum_erase (Finset.univ.erase α) g
        (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩), hg0, add_zero]
    have hgα : g α =
        (lam α β ^ 2 * κ ^ 2 * M α / (4 * ζ α * m α * T α)) *
          (-κ ^ 2 * T α ^ 2 / M α ^ 2 +
            (κ ^ 2 / m α) * sylvesterSiteSol m M ζ T α β 0 0 1 0 -
            (κ ^ 2 / m β) * sylvesterSiteSol m M ζ T β α 0 0 1 0) +
        ∑ l ∈ (Finset.univ.erase α).erase β,
          (lam α β * lam α l * κ ^ 2 * M α / (4 * ζ α * m α * T α)) *
            (-κ ^ 2 * T α ^ 2 / M α ^ 2) := by
      dsimp only [g]
      rw [← Finset.add_sum_erase (Finset.univ.erase α) _
        (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩),
        integral_sinPairZeroLimitIntegrand_inl hm hM hζ κ hlt hαβ.symm,
        ite_eq_left rfl, ite_eq_left rfl]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlα : l ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hlβ : l ≠ β := (Finset.mem_erase.mp hl).1
        rw [integral_sinPairZeroLimitIntegrand_inl hm hM hζ κ hlt hlα,
          ite_eq_left rfl, ite_eq_right hlβ]
    have hgβ : g β =
        (lam α β * lam β α * κ ^ 2 * M β / (4 * ζ β * m β * T β)) *
          (κ ^ 2 * T β ^ 2 / M β ^ 2 -
            (κ ^ 2 / m β) * sylvesterSiteSol m M ζ T β α 0 0 1 0 +
            (κ ^ 2 / m α) * sylvesterSiteSol m M ζ T α β 0 0 1 0) +
        ∑ l ∈ (Finset.univ.erase α).erase β,
          (lam α β * lam β l * κ ^ 2 * M β / (4 * ζ β * m β * T β)) *
            (κ ^ 2 * T β ^ 2 / M β ^ 2) := by
      dsimp only [g]
      rw [← Finset.add_sum_erase (Finset.univ.erase β) _
        (Finset.mem_erase.mpr ⟨hαβ, Finset.mem_univ α⟩), her β,
        integral_sinPairZeroLimitIntegrand_inl hm hM hζ κ hlt hαβ,
        ite_eq_right hαβ.symm, ite_eq_left rfl, ite_eq_left rfl]
      congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlα : l ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hlβ : l ≠ β := (Finset.mem_erase.mp hl).1
      rw [integral_sinPairZeroLimitIntegrand_inl hm hM hζ κ hlt hlβ,
        ite_eq_right hαβ.symm, ite_eq_left rfl, ite_eq_right hlα]
    rw [hgα, hgβ, sylvesterSiteSol_cross_00_10 T hm hM hζ α β,
      sylvesterSiteSol_cross_00_10 T hm hM hζ β α, denomD_symm m M ζ α β]
    have hsum_rew : -(∑ l ∈ (Finset.univ.erase α).erase β,
          (lam α β * lam α l * κ ^ 2 * M α / (4 * ζ α * m α * T α)) *
            (-κ ^ 2 * T α ^ 2 / M α ^ 2) +
        ∑ l ∈ (Finset.univ.erase α).erase β,
          (lam α β * lam β l * κ ^ 2 * M β / (4 * ζ β * m β * T β)) *
            (κ ^ 2 * T β ^ 2 / M β ^ 2)) =
        ∑ l ∈ (Finset.univ.erase α).erase β,
          (lam α β * lam α l * κ ^ 4 / (4 * m α * M α) * (T α / ζ α) -
            lam α β * lam β l * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      field_simp [(hm α).ne', (hm β).ne', (hM α).ne', (hM β).ne', (hζ α).ne', (hζ β).ne',
        (hT α).ne', (hT β).ne']
      ring
    have hD := (denomD_pos (hm α) (hm β) (hM α) (hM β) (hζ α) (hζ β)).ne'
    have hpair_rew :
        -((lam α β ^ 2 * κ ^ 2 * M α / (4 * ζ α * m α * T α)) *
            (-κ ^ 2 * T α ^ 2 / M α ^ 2 +
              (κ ^ 2 / m α) * ((T α * T β / (M β * denomD m M ζ α β)) *
                (-(M α / m α - M β / m β) - ζ β * (ζ α + ζ β))) -
              (κ ^ 2 / m β) * ((T β * T α / (M α * denomD m M ζ α β)) *
                (-(M β / m β - M α / m α) - ζ α * (ζ β + ζ α)))) +
          (lam α β * lam β α * κ ^ 2 * M β / (4 * ζ β * m β * T β)) *
            (κ ^ 2 * T β ^ 2 / M β ^ 2 -
              (κ ^ 2 / m β) * ((T β * T α / (M α * denomD m M ζ α β)) *
                (-(M β / m β - M α / m α) - ζ α * (ζ β + ζ α))) +
              (κ ^ 2 / m α) * ((T α * T β / (M β * denomD m M ζ α β)) *
                (-(M α / m α - M β / m β) - ζ β * (ζ α + ζ β))))) =
        (lam α β ^ 2 * κ ^ 4 / (4 * m α * M α) * (T α / ζ α) -
          lam α β * lam β α * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) +
        (lam α β * κ ^ 4 / (4 * m α * m β)) * ((ζ α + ζ β) / denomD m M ζ α β) *
          (lam β α * T α - lam α β * T β) +
        (lam α β * κ ^ 4 / (4 * m α * m β * denomD m M ζ α β)) *
          (M α / m α - M β / m β) * (lam β α * T α / ζ β + lam α β * T β / ζ α) +
        (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
            (ζ β * (ζ α + ζ β) / (ζ α * denomD m M ζ α β)) * T β -
          lam α β * lam β α * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
            (ζ α * (ζ α + ζ β) / (ζ β * denomD m M ζ α β)) * T α) +
        (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
            (M α / m α - M β / m β) * (T β / (ζ α * denomD m M ζ α β)) +
          lam α β * lam β α * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
            (M α / m α - M β / m β) * (T α / (ζ β * denomD m M ζ α β))) := by
      field_simp [(hm α).ne', (hm β).ne', (hM α).ne', (hM β).ne', (hζ α).ne', (hζ β).ne',
        (hT α).ne', (hT β).ne', hD]
      ring
    linarith [hsum_rew, hpair_rew]
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, fluxW1Lim_apply]

end W1Contribution

/-! ### 2. Second Girsanov Time-Integral Contribution `-⟨Ω; ∫ W₂⟩₀` (Eq. (33)) -/

section W2Contribution

/-- Exact finite-`t` negated covariance `-⟨Ω_α(φ(t)); ∫₀ᵗ W₂(φ(s)) ds⟩₀` expressed via
two-time OU brackets. -/
def w2FluxFinite {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (t : ℝ≥0) : ℝ :=
  -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
      ∫ s in (0 : ℝ)..(t : ℝ),
        sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
          (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
          α β j l (Sum.inr j)

theorem w2FluxFinite_def {N : ℕ} : (@w2FluxFinite N) = fun m M ζ T lam κ α t ↦
    -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
            α β j l (Sum.inr j) := by rfl

@[simp] theorem w2FluxFinite_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (t : ℝ≥0) : w2FluxFinite m M ζ T lam κ α t =
    -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
            α β j l (Sum.inr j) := by rfl

/-- **Exact finite-`t` `W₂` covariance**:
`-cov[Ω_α(φ(t)), ∫₀ᵗ W₂(φ(s)) ds; P] = w2FluxFinite m M ζ T lam κ α t`. -/
theorem neg_cov_bulkObservableOmega_integral_girsanovW2_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) (t : ℝ≥0) :
    let φ := ouDuhamelProcess m M ζ T W 0;
    -cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
        fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), girsanovW2 m ζ T lam κ (φ s.toNNReal ω); P] =
      w2FluxFinite m M ζ T lam κ α t := by
  intro φ
  let coeff : Fin N → Fin N → ℝ := fun j l ↦ lam j l * κ * ζ j / (2 * ζ j * m j * T j)
  have hg : girsanovW2 m ζ T lam κ = pairSinLinearObs coeff κ (fun j ↦ Sum.inr j) := by
    ext v; simp only [girsanovW2_apply, pairSinLinearObs_apply, momCoord_apply, coeff]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hg, cov_bulkObservableOmega_integral_pairSinLinearObs m M ζ T hW hind lam coeff κ
    (fun j ↦ Sum.inr j) α t, w2FluxFinite_apply]
  congr 1; refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [coeff]; ring

/-- `nnvolume`-integral form of `neg_cov_bulkObservableOmega_integral_girsanovW2_eq` matching
`GirsanovExpansion`. -/
theorem neg_cov_bulkObservableOmega_setIntegral_girsanovW2_eq {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) (t : ℝ≥0) :
    let φ := ouDuhamelProcess m M ζ T W 0;
    -cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
        fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW2 m ζ T lam κ (φ s ω) ∂nnvolume; P] =
      w2FluxFinite m M ζ T lam κ α t := by
  have := hind.isProbabilityMeasure
  intro φ
  let coeff : Fin N → Fin N → ℝ := fun j l ↦ lam j l * κ * ζ j / (2 * ζ j * m j * T j)
  have hg : girsanovW2 m ζ T lam κ = pairSinLinearObs coeff κ (fun j ↦ Sum.inr j) := by
    ext v; simp only [girsanovW2_apply, pairSinLinearObs_apply, momCoord_apply, coeff]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h_ae : (fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW2 m ζ T lam κ (φ s ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), girsanovW2 m ζ T lam κ (φ s.toNNReal ω) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).cont] with ω hWc
    have hcont : Continuous fun s : ℝ≥0 ↦ girsanovW2 m ζ T lam κ (φ s ω) := by
      rw [hg]
      exact (continuous_pairSinLinearObs coeff κ _).comp
        (continuous_ouDuhamelProcess m M ζ T 0 hWc)
    exact setIntegral_Ioc_coe_nnvolume_eq hcont t
  rw [covariance_congr_right_ae h_ae]
  exact neg_cov_bulkObservableOmega_integral_girsanovW2_eq m M ζ T hW hind lam κ α t

/-- Stationary `t → ∞` limit of `-⟨Ω_α(φ(t)); ∫₀ᵗ W₂(φ(s)) ds⟩₀`. -/
def w2FluxStationary {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
      ∫ u in Set.Ioi (0 : ℝ),
        sinPairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
          (stationaryLagCov m M ζ T u) α β j l (Sum.inr j)

theorem w2FluxStationary_def {N : ℕ} : (@w2FluxStationary N) = fun m M ζ T lam κ α ↦
    -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
        ∫ u in Set.Ioi (0 : ℝ),
          sinPairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
            (stationaryLagCov m M ζ T u) α β j l (Sum.inr j) := by rfl

@[simp] theorem w2FluxStationary_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : w2FluxStationary m M ζ T lam κ α =
    -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
        ∫ u in Set.Ioi (0 : ℝ),
          sinPairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
            (stationaryLagCov m M ζ T u) α β j l (Sum.inr j) := by rfl

/-- **Stationary `t → ∞` limit of `-⟨Ω; ∫ W₂⟩₀`**:
`w2FluxFinite m M ζ T lam κ α t → w2FluxStationary m M ζ T lam κ α` as `t → ∞`. -/
theorem tendsto_w2FluxFinite_atTop {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun t : ℝ≥0 ↦ w2FluxFinite m M ζ T lam κ α t)
      atTop (𝓝 (w2FluxStationary m M ζ T lam κ α)) := by
  simp_rw [w2FluxFinite_apply, w2FluxStationary_apply]
  exact Tendsto.neg (tendsto_finsetSum _ fun β _ ↦ tendsto_finsetSum _ fun j _ ↦
    tendsto_finsetSum _ fun l _ ↦
      (tendsto_integral_sinPairCovBracket hm hM hζ hT κ α β j l (Sum.inr j)).const_mul _)

/-- Low-temperature `τ → 0⁺` limit of `τ⁻¹ * (-⟨Ω; ∫ W₂⟩₀)` (Eq. (33), `\label{eq:W2rotTpeq}`,
corrected with `κ⁴` scaling). -/
def fluxW2Lim {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  ∑ β ∈ Finset.univ.filter (α < ·),
    (lam α β * κ ^ 4 / (2 * m α * m β)) * ((ζ α + ζ β) / denomD m M ζ α β) *
      (lam β α * T α - lam α β * T β)

theorem fluxW2Lim_def {N : ℕ} : (@fluxW2Lim N) = fun m M ζ T lam κ α ↦
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β * κ ^ 4 / (2 * m α * m β)) * ((ζ α + ζ β) / denomD m M ζ α β) *
        (lam β α * T α - lam α β * T β) := by rfl

@[simp] theorem fluxW2Lim_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : fluxW2Lim m M ζ T lam κ α =
    ∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β * κ ^ 4 / (2 * m α * m β)) * ((ζ α + ζ β) / denomD m M ζ α β) *
        (lam β α * T α - lam α β * T β) := by rfl

/-- Simplified `fluxW2Lim` when the coupling matrix `lam` is symmetric. -/
theorem fluxW2Lim_eq_of_symm {N : ℕ} (m M ζ T : Fin N → ℝ)
    {lam : Fin N → Fin N → ℝ} (hlam : ∀ j l, lam j l = lam l j) (κ : ℝ) (α : Fin N) :
    fluxW2Lim m M ζ T lam κ α =
      ∑ β ∈ Finset.univ.filter (α < ·),
        (lam α β ^ 2 * κ ^ 4 / (2 * m α * m β)) * ((ζ α + ζ β) / denomD m M ζ α β) *
          (T α - T β) := by
  simp only [fluxW2Lim_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [hlam β α]; ring

/-- **Low-temperature limit of `-⟨Ω; ∫ W₂⟩₀` (Eq. (33) corrected)**:
as `τ → 0⁺`, `τ⁻¹ * w2FluxStationary m M ζ (τ • T) lam κ α → fluxW2Lim m M ζ T lam κ α`. -/
theorem tendsto_inv_mul_w2FluxStationary_smul {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 < T j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ * w2FluxStationary m M ζ (τ • T) lam κ α)
      (𝓝[>] 0) (𝓝 (fluxW2Lim m M ζ T lam κ α)) := by
  have hT_nn : ∀ j, 0 ≤ T j := fun j ↦ (hT j).le
  let limSum : ℝ := -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
      ∫ u in Set.Ioi (0 : ℝ), sinPairZeroLimitIntegrand m M ζ T κ α β j l (Sum.inr j) u
  have hlim : Tendsto (fun τ : ℝ ↦ τ⁻¹ * w2FluxStationary m M ζ (τ • T) lam κ α)
      (𝓝[>] 0) (𝓝 limSum) := by
    have ht0 : Tendsto (fun τ : ℝ ↦ -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N,
        ∑ l ∈ Finset.univ.erase j, (lam α β * lam j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
          (τ⁻¹ ^ 2 * ∫ u in Set.Ioi (0 : ℝ), sinPairCovBracket m κ
            (stationaryCov m M (τ • T)) (stationaryCov m M (τ • T))
            (stationaryLagCov m M ζ (τ • T) u) α β j l (Sum.inr j))) (𝓝[>] 0) (𝓝 limSum) :=
      Tendsto.neg (tendsto_finsetSum _ fun β _ ↦ tendsto_finsetSum _ fun j _ ↦
        tendsto_finsetSum _ fun l _ ↦
          (tendsto_inv_sq_setIntegral_sinPairCovBracket_smul hm hM hζ hT_nn κ α β j l
            (Sum.inr j)).const_mul _)
    refine ht0.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ ?_)
    simp only [w2FluxStationary_apply, mul_neg, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    field_simp [hτ.ne']
  suffices h_eq : limSum = fluxW2Lim m M ζ T lam κ α by rwa [← h_eq]
  have her (β : Fin N) : (Finset.univ.erase β).erase α = (Finset.univ.erase α).erase β := by
    ext l; simp only [Finset.mem_erase]; tauto
  dsimp only [limSum]
  rw [← Finset.sum_neg_distrib, fluxW2Lim_apply]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hlt : α < β := (Finset.mem_filter.mp hβ).2
  have hαβ : α ≠ β := ne_of_lt hlt
  let g (j : Fin N) : ℝ := ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
      ∫ u in Set.Ioi (0 : ℝ), sinPairZeroLimitIntegrand m M ζ T κ α β j l (Sum.inr j) u
  change -(∑ j : Fin N, g j) = _
  have hg0 : ∑ j ∈ (Finset.univ.erase α).erase β, g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun l hl ↦ by
      have hjα : j ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hjβ : j ≠ β := (Finset.mem_erase.mp hj).1
      rw [integral_sinPairZeroLimitIntegrand_inr hm hM hζ κ hlt (Finset.mem_erase.mp hl).1,
        ite_eq_right hjα, ite_eq_right hjβ, mul_zero]
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ α),
    ← Finset.add_sum_erase (Finset.univ.erase α) g
      (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩), hg0, add_zero]
  have hgα : g α =
      (lam α β ^ 2 * κ ^ 2 * ζ α / (4 * ζ α * m α * T α)) *
        (κ ^ 2 * (2 * T α * T β * (ζ α + ζ β) / (m β * denomD m M ζ α β))) := by
    dsimp only [g]
    rw [← Finset.add_sum_erase (Finset.univ.erase α) _
      (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩),
      integral_sinPairZeroLimitIntegrand_inr hm hM hζ κ hlt hαβ.symm,
      ite_eq_left rfl, ite_eq_left rfl,
      Finset.sum_eq_zero (fun l hl ↦ by
        have hlα : l ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hlβ : l ≠ β := (Finset.mem_erase.mp hl).1
        rw [integral_sinPairZeroLimitIntegrand_inr hm hM hζ κ hlt hlα,
          ite_eq_left rfl, ite_eq_right hlβ, mul_zero]), add_zero]
    ring
  have hgβ : g β =
      (lam α β * lam β α * κ ^ 2 * ζ β / (4 * ζ β * m β * T β)) *
        (-κ ^ 2 * (2 * T β * T α * (ζ β + ζ α) / (m α * denomD m M ζ β α))) := by
    dsimp only [g]
    rw [← Finset.add_sum_erase (Finset.univ.erase β) _
      (Finset.mem_erase.mpr ⟨hαβ, Finset.mem_univ α⟩), her β,
      integral_sinPairZeroLimitIntegrand_inr hm hM hζ κ hlt hαβ,
      ite_eq_right hαβ.symm, ite_eq_left rfl, ite_eq_left rfl,
      Finset.sum_eq_zero (fun l hl ↦ by
        have hlα : l ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hlβ : l ≠ β := (Finset.mem_erase.mp hl).1
        rw [integral_sinPairZeroLimitIntegrand_inr hm hM hζ κ hlt hlβ,
          ite_eq_right hαβ.symm, ite_eq_left rfl, ite_eq_right hlα, mul_zero]), add_zero]
  have hD := (denomD_pos (hm α) (hm β) (hM α) (hM β) (hζ α) (hζ β)).ne'
  rw [hgα, hgβ, denomD_symm m M ζ α β]
  field_simp [(hm α).ne', (hm β).ne', (hζ α).ne', (hζ β).ne', (hT α).ne', (hT β).ne', hD]
  ring

end W2Contribution

/-! ### 3. Erratum #4 Disproofs for Eqs. (30)–(33) -/

section Erratum4Disproofs

private lemma fin2_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ j : Fin 2, 0 < (![a, b] : Fin 2 → ℝ) j := fun j ↦ by
  fin_cases j <;> simpa

/-- **Erratum #4a (`κ⁴` vs `1 / κ` scaling in Eq. (30))**:
`2023-09-06.tex:325` prints `1 / κ` instead of `κ⁴` in `-⟨Ω; F_t⟩₀` (`eq:FtTpeq`), differing
from `fluxBoundaryLim` by `κ⁻⁵` on a non-degenerate `N = 2` chain (`m = ![1, 2]`, `κ = 2`). -/
theorem not_fluxBoundaryLim_inv_kappa_eq30 :
    let m : Fin 2 → ℝ := ![1, 2]
    let M : Fin 2 → ℝ := ![2, 1]
    let ζ : Fin 2 → ℝ := ![1, 3]
    let T : Fin 2 → ℝ := ![3, 1]
    let lam : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let κ : ℝ := 2
    (∀ j, 0 < m j) ∧ (∀ j, 0 < M j) ∧ (∀ j, 0 < ζ j) ∧ (∀ j, 0 < T j) ∧
      fluxBoundaryLim m M ζ T lam κ 0 ≠ κ⁻¹ ^ 5 * fluxBoundaryLim m M ζ T lam κ 0 := by
  intro m M ζ T lam κ
  refine ⟨fin2_pos_of_pos one_pos two_pos, fin2_pos_of_pos two_pos one_pos,
    fin2_pos_of_pos one_pos three_pos, fin2_pos_of_pos three_pos one_pos, ?_⟩
  have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have he0 : ((Finset.univ.erase (0 : Fin 2)).erase 1 : Finset (Fin 2)) = ∅ := by decide
  simp only [fluxBoundaryLim_apply, hf0, he0, Finset.sum_singleton, Finset.sum_empty, add_zero,
    m, M, ζ, T, lam, κ, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **Erratum #4b (spurious extra `D_{α,β}` denominator in Eq. (31))**:
`2023-09-06.tex:373` prints `T_β / (ζ_α D_{α,β})` in the `4 m_α m_β κ D_{α,β}` term of
`-⟨Ω; W₁⟩₀` (`eq:W1rot_Tpeq_calc`), producing `D_{α,β}^2` in that term's denominator; this fails
on an explicit non-degenerate `N = 2` chain with distinct masses (`m = ![1, 2]`). -/
theorem not_fluxW1Lim_extra_denom_eq31 :
    let m : Fin 2 → ℝ := ![1, 2]
    let M : Fin 2 → ℝ := ![1, 1]
    let ζ : Fin 2 → ℝ := ![1, 1]
    let T : Fin 2 → ℝ := ![1, 1]
    let lam : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let κ : ℝ := 1
    let paperWithExtraDenom : ℝ :=
      ∑ β ∈ Finset.univ.filter ((0 : Fin 2) < ·),
        (lam 0 β ^ 2 * κ ^ 4 / (4 * m 0 * M 0) * (T 0 / ζ 0) -
          lam 0 β * lam β 0 * κ ^ 4 / (4 * m β * M β) * (T β / ζ β)) +
      ∑ β ∈ Finset.univ.filter ((0 : Fin 2) < ·),
        (lam 0 β * κ ^ 4 / (4 * m 0 * m β)) * ((ζ 0 + ζ β) / denomD m M ζ 0 β) *
          (lam β 0 * T 0 - lam 0 β * T β) +
      ∑ β ∈ Finset.univ.filter ((0 : Fin 2) < ·),
        (lam 0 β * κ ^ 4 / (4 * m 0 * m β * denomD m M ζ 0 β)) *
          (M 0 / m 0 - M β / m β) *
          (lam β 0 * T 0 / ζ β + lam 0 β * T β / (ζ 0 * denomD m M ζ 0 β)) +
      ∑ β ∈ Finset.univ.filter ((0 : Fin 2) < ·),
        (lam 0 β ^ 2 * M 0 * κ ^ 4 / (4 * m 0 ^ 2 * M β) *
            (ζ β * (ζ 0 + ζ β) / (ζ 0 * denomD m M ζ 0 β)) * T β -
          lam 0 β * lam β 0 * M β * κ ^ 4 / (4 * m β ^ 2 * M 0) *
            (ζ 0 * (ζ 0 + ζ β) / (ζ β * denomD m M ζ 0 β)) * T 0) +
      ∑ β ∈ Finset.univ.filter ((0 : Fin 2) < ·),
        (lam 0 β ^ 2 * M 0 * κ ^ 4 / (4 * m 0 ^ 2 * M β) *
            (M 0 / m 0 - M β / m β) * (T β / (ζ 0 * denomD m M ζ 0 β)) +
          lam 0 β * lam β 0 * M β * κ ^ 4 / (4 * m β ^ 2 * M 0) *
            (M 0 / m 0 - M β / m β) * (T 0 / (ζ β * denomD m M ζ 0 β)))
    (∀ j, 0 < m j) ∧ (∀ j, 0 < M j) ∧ (∀ j, 0 < ζ j) ∧ (∀ j, 0 < T j) ∧
      fluxW1Lim m M ζ T lam κ 0 ≠ paperWithExtraDenom := by
  intro m M ζ T lam κ paperWithExtraDenom
  refine ⟨fin2_pos_of_pos one_pos two_pos, fin2_pos_of_pos one_pos one_pos,
    fin2_pos_of_pos one_pos one_pos, fin2_pos_of_pos one_pos one_pos, ?_⟩
  have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have he0 : ((Finset.univ.erase (0 : Fin 2)).erase 1 : Finset (Fin 2)) = ∅ := by decide
  have hD : denomD m M ζ 0 1 = 13 / 4 := by
    simp only [denomD_apply, m, M, ζ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  simp only [fluxW1Lim_apply, paperWithExtraDenom, hf0, he0, Finset.sum_singleton,
    Finset.sum_empty, add_zero, hD, m, M, ζ, T, lam, κ, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **Erratum #4c (`κ⁴` vs `1 / κ` scaling in Eq. (31))**:
when `M / m` is constant (`![1, 2]` for both `m` and `M`) so the spurious extra `D` vanishes,
the paper's `1 / κ` scaling in `eq:W1rot_Tpeq_calc` differs from the true `κ⁴` scaling (`κ = 2`). -/
theorem not_fluxW1Lim_inv_kappa_eq31 :
    let m : Fin 2 → ℝ := ![1, 2]
    let M : Fin 2 → ℝ := ![1, 2]
    let ζ : Fin 2 → ℝ := ![1, 2]
    let T : Fin 2 → ℝ := ![3, 2]
    let lam : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let κ : ℝ := 2
    (∀ j, 0 < m j) ∧ (∀ j, 0 < M j) ∧ (∀ j, 0 < ζ j) ∧ (∀ j, 0 < T j) ∧
      fluxW1Lim m M ζ T lam κ 0 ≠ κ⁻¹ ^ 5 * fluxW1Lim m M ζ T lam κ 0 := by
  intro m M ζ T lam κ
  refine ⟨fin2_pos_of_pos one_pos two_pos, fin2_pos_of_pos one_pos two_pos,
    fin2_pos_of_pos one_pos two_pos, fin2_pos_of_pos three_pos two_pos, ?_⟩
  have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have he0 : ((Finset.univ.erase (0 : Fin 2)).erase 1 : Finset (Fin 2)) = ∅ := by decide
  have hD : denomD m M ζ 0 1 = 9 := by
    simp only [denomD_apply, m, M, ζ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  simp only [fluxW1Lim_apply, hf0, he0, Finset.sum_singleton, Finset.sum_empty, add_zero, hD,
    m, M, ζ, T, lam, κ, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **Erratum #4d (`κ⁴` vs `1 / κ` scaling in Eq. (33))**:
the paper's `1 / κ` prefactor in Eq. (33) (`eq:W2rotTpeq`, `2023-09-06.tex:387`) differs from
the true `κ⁴` scaling on a non-degenerate `N = 2` chain (`κ = 2`). -/
theorem not_fluxW2Lim_inv_kappa_eq33 :
    let m : Fin 2 → ℝ := ![1, 2]
    let M : Fin 2 → ℝ := ![2, 3]
    let ζ : Fin 2 → ℝ := ![1, 3]
    let T : Fin 2 → ℝ := ![3, 1]
    let lam : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let κ : ℝ := 2
    let paperW2 : ℝ :=
      ∑ β ∈ Finset.univ.filter ((0 : Fin 2) < ·),
        (lam 0 β / (2 * m 0 * m β * κ)) * ((ζ 0 + ζ β) / denomD m M ζ 0 β) *
          (lam β 0 * T 0 - lam 0 β * T β)
    (∀ j, 0 < m j) ∧ (∀ j, 0 < M j) ∧ (∀ j, 0 < ζ j) ∧ (∀ j, 0 < T j) ∧
      fluxW2Lim m M ζ T lam κ 0 ≠ paperW2 := by
  intro m M ζ T lam κ paperW2
  refine ⟨fin2_pos_of_pos one_pos two_pos, fin2_pos_of_pos two_pos three_pos,
    fin2_pos_of_pos one_pos three_pos, fin2_pos_of_pos three_pos one_pos, ?_⟩
  have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have hD : denomD m M ζ 0 1 = 121 / 4 := by
    simp only [denomD_apply, m, M, ζ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  simp only [fluxW2Lim_apply, paperW2, hf0, Finset.sum_singleton, hD, m, M, ζ, T, lam, κ,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Erratum4Disproofs

end

end

end Papers.arxiv_2309_03328
