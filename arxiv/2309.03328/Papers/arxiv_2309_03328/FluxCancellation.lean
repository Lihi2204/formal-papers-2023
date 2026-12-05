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
public import Papers.arxiv_2309_03328.FluxW1W2
public import Papers.arxiv_2309_03328.FluxW3Finite
public import Papers.arxiv_2309_03328.FluxW3Stationary
public import Papers.arxiv_2309_03328.FluxW3Limits
public import Papers.arxiv_2309_03328.GirsanovPerturbation
public import Papers.arxiv_2309_03328.GirsanovExpansion
public import Papers.arxiv_2309_03328.GirsanovAsymptotics
import Papers.arxiv_2309_03328.FluxStationaryLimit
import Papers.arxiv_2309_03328.FluxTimeBrackets
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Miraculous Cancellation (Eq. (35)) and Full Eq. (26) Perturbative Flux Bridge

This module unifies the boundary term (`FluxComputation`), `W₁` and `W₂` (`FluxW1W2`), and `W₃`
(`FluxW3Finite`/`FluxW3Stationary`/`FluxW3Limits`) contributions to the perturbative heat flux
of `arXiv:2309.03328v1` Section 2 strictly under standard Lean axioms:

1. **Miraculous cancellation (`fluxTotalLim_eq_of_symm`)**: for any positive `m, M, ζ > 0` and
   symmetric coupling `lam`, all three-site `l ≠ α, β` terms, single-site `T / (ζ m M)` terms,
   and frequency-asymmetry terms cancel identically across `fluxBoundaryLim + fluxW1Lim +
   fluxW2Lim + fluxW3Lim`, yielding the symmetric Kirchhoff bond sum
   `∑ β > α, pairConductance m M ζ lam κ α β * (T α - T β)`.
2. **Full Eq. (26) perturbative flux bridge**: combines `perturbFluxFinite` and
   `perturbFluxStationary`, identifies the finite-`t` covariance linear response in
   `exists_girsanov_perturb_coupled_expansion_bound` with `perturbFluxFinite`, proves quadratic
   scaling in coupling `ε`, and establishes the `t → ∞` stationary limit and `τ → 0⁺`
   low-temperature limit to `fluxTotalLim`.
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal Topology Matrix

public section

noncomputable section

/-! ### 1. Pairwise Thermal Conductance and Miraculous Cancellation (Eq. (35)) -/

section MiraculousCancellation

/-- Effective pairwise thermal conductance `K_{a,b}` appearing in the corrected low-temperature
`O(λ² κ⁴ T)` heat current formula (Eq. (35)). -/
def pairConductance {N : ℕ} (m M ζ : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (a b : Fin N) : ℝ :=
  lam a b ^ 2 * κ ^ 4 * (ζ a + ζ b) / (m a * m b * denomD m M ζ a b)

theorem pairConductance_def {N : ℕ} : (@pairConductance N) = fun m M ζ lam κ a b ↦
    lam a b ^ 2 * κ ^ 4 * (ζ a + ζ b) / (m a * m b * denomD m M ζ a b) := by rfl

@[simp] theorem pairConductance_apply {N : ℕ} (m M ζ : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (a b : Fin N) :
    pairConductance m M ζ lam κ a b =
      lam a b ^ 2 * κ ^ 4 * (ζ a + ζ b) / (m a * m b * denomD m M ζ a b) := by rfl

/-- Symmetry of the effective pairwise thermal conductance when `lam` is symmetric. -/
theorem pairConductance_symm {N : ℕ} (m M ζ : Fin N → ℝ) {lam : Fin N → Fin N → ℝ}
    (hlam : ∀ a b, lam a b = lam b a) (κ : ℝ) (a b : Fin N) :
    pairConductance m M ζ lam κ b a = pairConductance m M ζ lam κ a b := by
  simp only [pairConductance_apply, hlam b a, denomD_symm]; ring

/-- Nonnegativity of `pairConductance` for positive `m, M, ζ > 0`. -/
theorem pairConductance_nonneg {N : ℕ} {m M ζ : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (a b : Fin N) :
    0 ≤ pairConductance m M ζ lam κ a b := by
  rw [pairConductance_apply]
  have hD := denomD_pos (hm a) (hm b) (hM a) (hM b) (hζ a) (hζ b)
  have hma := hm a; have hmb := hm b; have hζa := hζ a; have hζb := hζ b
  positivity

/-- Strict positivity of `pairConductance` when `lam a b ≠ 0` and `κ ≠ 0`. -/
theorem pairConductance_pos {N : ℕ} {m M ζ : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    {lam : Fin N → Fin N → ℝ} {κ : ℝ} {a b : Fin N} (hlam : lam a b ≠ 0) (hκ : κ ≠ 0) :
    0 < pairConductance m M ζ lam κ a b := by
  rw [pairConductance_apply]
  have hD := denomD_pos (hm a) (hm b) (hM a) (hM b) (hζ a) (hζ b)
  have hma := hm a; have hmb := hm b; have hζa := hζ a; have hζb := hζ b
  have hκ4 : 0 < κ ^ 4 := by
    have h2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
    exact (pow_pos h2 2).trans_eq (by ring)
  exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hlam) hκ4) (add_pos hζa hζb))
    (mul_pos (mul_pos hma hmb) hD)

/-- Quadratic scaling of `pairConductance` under `lam ↦ ε * lam₀`. -/
theorem pairConductance_scale {N : ℕ} (m M ζ : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (a b : Fin N) :
    pairConductance m M ζ (fun j l ↦ ε * lam₀ j l) κ a b =
      ε ^ 2 * pairConductance m M ζ lam₀ κ a b := by
  simp only [pairConductance_apply]; ring

/-- Exact specialization of `pairConductance` when sites `a` and `b` share equal mass `m₀` and
pinning constant `M₀`. -/
theorem pairConductance_eq_of_uniform_mass_pinning {N : ℕ} {m M ζ : Fin N → ℝ}
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) {a b : Fin N} {m₀ M₀ : ℝ}
    (hma : m a = m₀) (hmb : m b = m₀) (hMa : M a = M₀) (hMb : M b = M₀)
    (hm0 : m₀ ≠ 0) (hM0 : M₀ ≠ 0) (hζ : ζ a + ζ b ≠ 0) :
    pairConductance m M ζ lam κ a b = lam a b ^ 2 * κ ^ 4 / (m₀ * M₀ * (ζ a + ζ b)) := by
  rw [pairConductance_apply, denomD_apply, hma, hmb, hMa, hMb]
  have hD : (ζ a + ζ b) * (ζ b * (M₀ / m₀) + ζ a * (M₀ / m₀)) + (M₀ / m₀ - M₀ / m₀) ^ 2 =
      (ζ a + ζ b) ^ 2 * (M₀ / m₀) := by ring
  rw [hD]
  field_simp [hm0, hM0, hζ]

/-- Total low-temperature `O(λ² κ⁴ T)` perturbative flux `fluxBoundaryLim + W₁ + W₂ + W₃`
at site `α` (Eq. (35)). -/
def fluxTotalLim {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  fluxBoundaryLim m M ζ T lam κ α + fluxW1Lim m M ζ T lam κ α +
    fluxW2Lim m M ζ T lam κ α + fluxW3Lim m M ζ T lam κ α

theorem fluxTotalLim_def {N : ℕ} : (@fluxTotalLim N) = fun m M ζ T lam κ α ↦
    fluxBoundaryLim m M ζ T lam κ α + fluxW1Lim m M ζ T lam κ α +
      fluxW2Lim m M ζ T lam κ α + fluxW3Lim m M ζ T lam κ α := by rfl

@[simp] theorem fluxTotalLim_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : fluxTotalLim m M ζ T lam κ α =
    fluxBoundaryLim m M ζ T lam κ α + fluxW1Lim m M ζ T lam κ α +
      fluxW2Lim m M ζ T lam κ α + fluxW3Lim m M ζ T lam κ α := by rfl

/-- **Miraculous cancellation (Eq. (35) corrected)**: for any positive parameters `m, M, ζ > 0`
and symmetric coupling `lam`, all three-site `l ≠ α, β` terms, single-site `T / (ζ m M)` terms,
and frequency-asymmetry terms cancel identically, yielding the symmetric Kirchhoff bond sum
`∑ β > α, pairConductance m M ζ lam κ α β * (T α - T β)`. -/
theorem fluxTotalLim_eq_of_symm {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    {lam : Fin N → Fin N → ℝ} (hlam : ∀ j l, lam j l = lam l j) (κ : ℝ) (α : Fin N) :
    fluxTotalLim m M ζ T lam κ α =
      ∑ β ∈ Finset.univ.filter (α < ·), pairConductance m M ζ lam κ α β * (T α - T β) := by
  rw [fluxTotalLim_apply, fluxBoundaryLim_eq_of_symm m M ζ T hlam κ α,
    fluxW1Lim_eq_of_symm m M ζ T hlam κ α, fluxW2Lim_eq_of_symm m M ζ T hlam κ α,
    fluxW3Lim_eq_of_symm m M ζ T hlam κ α]
  have h3_cancel :
      (∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
        (lam α β * κ ^ 4 / 4) *
          (lam β l / (ζ β * m β) * (T β / M β) - lam α l / (ζ α * m α) * (T α / M α))) +
      (∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
        (lam α β * κ ^ 4 / 4) *
          (lam α l * T α / (ζ α * m α * M α) - lam β l * T β / (ζ β * m β * M β))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    ring
  have hpair_comb :
      (∑ β ∈ Finset.univ.filter (α < ·), (lam α β ^ 2 * κ ^ 4 / 4) * (T α / M α + T β / M β) *
          (1 / (ζ β * m β) - 1 / (ζ α * m α))) +
      (∑ β ∈ Finset.univ.filter (α < ·), (lam α β ^ 2 * κ ^ 4 / 4) *
          (T α / (ζ α * m α * M α) - T β / (ζ β * m β * M β))) +
      (∑ β ∈ Finset.univ.filter (α < ·), (lam α β ^ 2 * κ ^ 4 / (4 * m α * m β)) *
          ((ζ α + ζ β) / denomD m M ζ α β) * (T α - T β)) +
      (∑ β ∈ Finset.univ.filter (α < ·),
        (lam α β ^ 2 * κ ^ 4 / (4 * m α * m β * denomD m M ζ α β)) *
          (M α / m α - M β / m β) * (T α / ζ β + T β / ζ α)) +
      (∑ β ∈ Finset.univ.filter (α < ·),
          (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
              (ζ β * (ζ α + ζ β) / (ζ α * denomD m M ζ α β)) * T β -
            lam α β ^ 2 * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
              (ζ α * (ζ α + ζ β) / (ζ β * denomD m M ζ α β)) * T α)) +
      (∑ β ∈ Finset.univ.filter (α < ·),
          (lam α β ^ 2 * M α * κ ^ 4 / (4 * m α ^ 2 * M β) *
              (M α / m α - M β / m β) * (T β / (ζ α * denomD m M ζ α β)) +
            lam α β ^ 2 * M β * κ ^ 4 / (4 * m β ^ 2 * M α) *
              (M α / m α - M β / m β) * (T α / (ζ β * denomD m M ζ α β)))) +
      (∑ β ∈ Finset.univ.filter (α < ·), (lam α β ^ 2 * κ ^ 4 / (2 * m α * m β)) *
          ((ζ α + ζ β) / denomD m M ζ α β) * (T α - T β)) +
      (-∑ β ∈ Finset.univ.filter (α < ·),
          (lam α β ^ 2 * κ ^ 4 / (2 * m α * m β * denomD m M ζ α β)) *
            (M α / m α - M β / m β) * (T α / ζ β + T β / ζ α)) =
      ∑ β ∈ Finset.univ.filter (α < ·), pairConductance m M ζ lam κ α β * (T α - T β) := by
    rw [← Finset.sum_neg_distrib]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hD := (denomD_pos (hm α) (hm β) (hM α) (hM β) (hζ α) (hζ β)).ne'
    rw [pairConductance_apply]
    field_simp [(hm α).ne', (hm β).ne', (hM α).ne', (hM β).ne', (hζ α).ne', (hζ β).ne', hD]
    rw [denomD_apply]
    field_simp [(hm α).ne', (hm β).ne']
    ring
  linarith [h3_cancel, hpair_comb]

end MiraculousCancellation

/-! ### 2. Combined Perturbative Flux Bridge (`perturbFluxFinite` and `perturbFluxStationary`) -/

section PerturbativeFluxBridge

/-- Combined finite-`t` first-order perturbative Girsanov heat-flux term
`-⟨Ω; ΔF⟩₀ - ⟨Ω; ∫ (W₁ + W₂ + W₃)⟩₀` at site `α` (assuming zero initial state `φ(0) = 0`). -/
def perturbFluxFinite {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (t : ℝ≥0) : ℝ :=
  -bdryFluxFinite m M ζ T lam κ α t + w1FluxFinite m M ζ T lam κ α t +
    w2FluxFinite m M ζ T lam κ α t + w3FluxFinite m M ζ T lam κ α t

theorem perturbFluxFinite_def {N : ℕ} : (@perturbFluxFinite N) = fun m M ζ T lam κ α t ↦
    -bdryFluxFinite m M ζ T lam κ α t + w1FluxFinite m M ζ T lam κ α t +
      w2FluxFinite m M ζ T lam κ α t + w3FluxFinite m M ζ T lam κ α t := by rfl

theorem perturbFluxFinite_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (t : ℝ≥0) : perturbFluxFinite m M ζ T lam κ α t =
    -bdryFluxFinite m M ζ T lam κ α t + w1FluxFinite m M ζ T lam κ α t +
      w2FluxFinite m M ζ T lam κ α t + w3FluxFinite m M ζ T lam κ α t := by rfl

/-- Combined stationary `t → ∞` first-order perturbative heat-flux coefficient (Eq. (26) + (35)). -/
def perturbFluxStationary {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  bdryFluxStationary m M ζ T lam κ α + w1FluxStationary m M ζ T lam κ α +
    w2FluxStationary m M ζ T lam κ α + w3FluxStationary m M ζ T lam κ α

theorem perturbFluxStationary_def {N : ℕ} : (@perturbFluxStationary N) = fun m M ζ T lam κ α ↦
    bdryFluxStationary m M ζ T lam κ α + w1FluxStationary m M ζ T lam κ α +
      w2FluxStationary m M ζ T lam κ α + w3FluxStationary m M ζ T lam κ α := by rfl

@[simp] theorem perturbFluxStationary_apply {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) : perturbFluxStationary m M ζ T lam κ α =
    bdryFluxStationary m M ζ T lam κ α + w1FluxStationary m M ζ T lam κ α +
      w2FluxStationary m M ζ T lam κ α + w3FluxStationary m M ζ T lam κ α := by rfl

/-- Quadratic scaling of `perturbFluxFinite` under `lam ↦ ε * lam₀`. -/
theorem perturbFluxFinite_scale {N : ℕ} (m M ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (α : Fin N) (t : ℝ≥0) :
    perturbFluxFinite m M ζ T (fun j l ↦ ε * lam₀ j l) κ α t =
      ε ^ 2 * perturbFluxFinite m M ζ T lam₀ κ α t := by
  simp only [perturbFluxFinite_apply, bdryFluxFinite_apply, w1FluxFinite_apply,
    w2FluxFinite_apply, w3FluxFinite_apply]
  have hb : -(∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      ((ε * lam₀ α β) * (ε * lam₀ j l) * κ ^ 2 / (4 * ζ j * m j * T j)) *
        sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
          (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T t) α β j l (Sum.inr j)) =
      ε ^ 2 * -(∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam₀ α β * lam₀ j l * κ ^ 2 / (4 * ζ j * m j * T j)) *
          sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T t) α β j l (Sum.inr j)) := by
    rw [mul_neg, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hw1 : -(∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      ((ε * lam₀ α β) * (ε * lam₀ j l) * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
        ∫ s in (0 : ℝ)..(t : ℝ), sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
          (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
          α β j l (Sum.inl j)) =
      ε ^ 2 * -(∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam₀ α β * lam₀ j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
          ∫ s in (0 : ℝ)..(t : ℝ), sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
            α β j l (Sum.inl j)) := by
    rw [mul_neg, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hw2 : -(∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      ((ε * lam₀ α β) * (ε * lam₀ j l) * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
        ∫ s in (0 : ℝ)..(t : ℝ), sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
          (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
          α β j l (Sum.inr j)) =
      ε ^ 2 * -(∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam₀ α β * lam₀ j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
          ∫ s in (0 : ℝ)..(t : ℝ), sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
            α β j l (Sum.inr j)) := by
    rw [mul_neg, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hw3 : (∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      ((ε * lam₀ α β) * (ε * lam₀ j l) * κ ^ 3 / (4 * ζ j * m j * T j)) *
        ∫ s in (0 : ℝ)..(t : ℝ), w3PairCovBracket m κ (ouSameTimeCov m M ζ T t)
          (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l) =
      ε ^ 2 * (∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam₀ α β * lam₀ j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
          ∫ s in (0 : ℝ)..(t : ℝ), w3PairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hb, hw1, hw2, hw3]; ring

/-- Quadratic scaling of `perturbFluxStationary` under `lam ↦ ε * lam₀`. -/
theorem perturbFluxStationary_scale {N : ℕ} (m M ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (α : Fin N) :
    perturbFluxStationary m M ζ T (fun j l ↦ ε * lam₀ j l) κ α =
      ε ^ 2 * perturbFluxStationary m M ζ T lam₀ κ α := by
  simp only [perturbFluxStationary_apply, bdryFluxStationary_apply, w1FluxStationary_apply,
    w2FluxStationary_apply, w3FluxStationary_apply]
  have hb : (∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
      ((ε * lam₀ α β) * (ε * lam₀ α l) * κ ^ 2 / (8 * ζ α * m α)) *
        (Real.exp (-κ ^ 2 * (4 * (T α / M α) + T β / M β + T l / M l +
            (if l = β then 2 * (T β / M β) else 0)) / 2) -
          Real.exp (-κ ^ 2 * (T β / M β + T l / M l -
            (if l = β then 2 * (T β / M β) else 0)) / 2))) +
      (∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
        ((ε * lam₀ α β) * (ε * lam₀ β l) * κ ^ 2 / (8 * ζ β * m β)) *
          (Real.exp (-κ ^ 2 * (T α / M α + T l / M l -
              (if l = α then 2 * (T α / M α) else 0)) / 2) -
            Real.exp (-κ ^ 2 * (4 * (T β / M β) + T α / M α + T l / M l +
              (if l = α then 2 * (T α / M α) else 0)) / 2))) =
      ε ^ 2 * ((∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
        (lam₀ α β * lam₀ α l * κ ^ 2 / (8 * ζ α * m α)) *
          (Real.exp (-κ ^ 2 * (4 * (T α / M α) + T β / M β + T l / M l +
              (if l = β then 2 * (T β / M β) else 0)) / 2) -
            Real.exp (-κ ^ 2 * (T β / M β + T l / M l -
              (if l = β then 2 * (T β / M β) else 0)) / 2))) +
        (∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
          (lam₀ α β * lam₀ β l * κ ^ 2 / (8 * ζ β * m β)) *
            (Real.exp (-κ ^ 2 * (T α / M α + T l / M l -
                (if l = α then 2 * (T α / M α) else 0)) / 2) -
              Real.exp (-κ ^ 2 * (4 * (T β / M β) + T α / M α + T l / M l +
                (if l = α then 2 * (T α / M α) else 0)) / 2)))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    · refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hw1 : -(∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      ((ε * lam₀ α β) * (ε * lam₀ j l) * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
        ∫ u in Set.Ioi (0 : ℝ), sinPairCovBracket m κ (stationaryCov m M T)
          (stationaryCov m M T) (stationaryLagCov m M ζ T u) α β j l (Sum.inl j)) =
      ε ^ 2 * -(∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam₀ α β * lam₀ j l * κ ^ 2 * M j / (4 * ζ j * m j * T j)) *
          ∫ u in Set.Ioi (0 : ℝ), sinPairCovBracket m κ (stationaryCov m M T)
            (stationaryCov m M T) (stationaryLagCov m M ζ T u) α β j l (Sum.inl j)) := by
    rw [mul_neg, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hw2 : -(∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      ((ε * lam₀ α β) * (ε * lam₀ j l) * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
        ∫ u in Set.Ioi (0 : ℝ), sinPairCovBracket m κ (stationaryCov m M T)
          (stationaryCov m M T) (stationaryLagCov m M ζ T u) α β j l (Sum.inr j)) =
      ε ^ 2 * -(∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam₀ α β * lam₀ j l * κ ^ 2 * ζ j / (4 * ζ j * m j * T j)) *
          ∫ u in Set.Ioi (0 : ℝ), sinPairCovBracket m κ (stationaryCov m M T)
            (stationaryCov m M T) (stationaryLagCov m M ζ T u) α β j l (Sum.inr j)) := by
    rw [mul_neg, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hw3 : (∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      ((ε * lam₀ α β) * (ε * lam₀ j l) * κ ^ 3 / (4 * ζ j * m j * T j)) *
        ∫ u in Set.Ioi (0 : ℝ), w3PairCovBracket m κ (stationaryCov m M T)
          (stationaryCov m M T) (stationaryLagCov m M ζ T u) α β j l) =
      ε ^ 2 * (∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam₀ α β * lam₀ j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
          ∫ u in Set.Ioi (0 : ℝ), w3PairCovBracket m κ (stationaryCov m M T)
            (stationaryCov m M T) (stationaryLagCov m M ζ T u) α β j l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hb, hw1, hw2, hw3]; ring

/-- **Stationary `t → ∞` limit of `perturbFluxFinite`**:
`perturbFluxFinite m M ζ T lam κ α t → perturbFluxStationary m M ζ T lam κ α` as `t → ∞`. -/
theorem tendsto_perturbFluxFinite_atTop {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 < T j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun t : ℝ≥0 ↦ perturbFluxFinite m M ζ T lam κ α t)
      atTop (𝓝 (perturbFluxStationary m M ζ T lam κ α)) := by
  have hB : ∀ j : Fin N, IsBrownianReal (multiWienerCoord j) (multiWienerMeasure (Fin N)) :=
    fun j ↦ ⟨(isFilteredPreBrownianReal_multiWienerCoord j).toIsPreBrownianReal,
      .of_forall (continuous_multiWienerCoord j)⟩
  have hind : iIndepFun (fun (j : Fin N) (ω : MultiWienerSpace (Fin N)) t ↦ multiWienerCoord j t ω)
      (multiWienerMeasure (Fin N)) := by
    rw [multiWienerMeasure_def]
    exact iIndepFun_pi fun j ↦ (measurable_pi_iff.mpr fun t ↦
      measurable_gluedWienerProcess t).aemeasurable
  have hbdry : Tendsto (fun t : ℝ≥0 ↦ -bdryFluxFinite m M ζ T lam κ α t)
      atTop (𝓝 (bdryFluxStationary m M ζ T lam κ α)) := by
    simpa only [covariance_bulkObservableOmega_girsanovBoundaryF_eq m M ζ T hB hind lam κ α] using
      tendsto_neg_covariance_bulkObservableOmega_girsanovBoundaryF hm hM hζ hT hB hind lam κ α
  have hT_nn : ∀ j, 0 ≤ T j := fun j ↦ (hT j).le
  simp_rw [perturbFluxFinite_apply, perturbFluxStationary_apply]
  exact ((hbdry.add (tendsto_w1FluxFinite_atTop hm hM hζ hT_nn lam κ α)).add
    (tendsto_w2FluxFinite_atTop hm hM hζ hT_nn lam κ α)).add
    (tendsto_w3FluxFinite_atTop hm hM hζ hT_nn lam κ α)

/-- **Low-temperature `τ → 0⁺` limit of the combined perturbative stationary flux**:
`τ⁻¹ * perturbFluxStationary m M ζ (τ • T) lam κ α → fluxTotalLim m M ζ T lam κ α`. -/
theorem tendsto_inv_mul_perturbFluxStationary_smul {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 < T j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ * perturbFluxStationary m M ζ (τ • T) lam κ α)
      (𝓝[>] 0) (𝓝 (fluxTotalLim m M ζ T lam κ α)) := by
  have heq (τ : ℝ) : τ⁻¹ * perturbFluxStationary m M ζ (τ • T) lam κ α =
      τ⁻¹ * bdryFluxStationary m M ζ (τ • T) lam κ α +
        τ⁻¹ * w1FluxStationary m M ζ (τ • T) lam κ α +
        τ⁻¹ * w2FluxStationary m M ζ (τ • T) lam κ α +
        τ⁻¹ * w3FluxStationary m M ζ (τ • T) lam κ α := by
    rw [perturbFluxStationary_apply]; ring
  simp_rw [heq, fluxTotalLim_apply]
  exact (((tendsto_inv_mul_bdryFluxStationary_smul T lam κ α).add
    (tendsto_inv_mul_w1FluxStationary_smul hm hM hζ hT lam κ α)).add
    (tendsto_inv_mul_w2FluxStationary_smul hm hM hζ hT lam κ α)).add
    (tendsto_inv_mul_w3FluxStationary_smul hm hM hζ hT lam κ α)

private lemma coord_abs_le_one_add_sq {N : ℕ} (v : PhaseSpace N) (x : Fin N ⊕ Fin N) :
    |v.ofLp x| ≤ 1 + ∑ y : Fin N ⊕ Fin N, |v.ofLp y| ^ 2 :=
  (by nlinarith [sq_nonneg (|v.ofLp x| - 1), abs_nonneg (v.ofLp x)] :
    |v.ofLp x| ≤ 1 + |v.ofLp x| ^ 2).trans
    (add_le_add le_rfl (Finset.single_le_sum (fun y _ ↦ sq_nonneg |v.ofLp y|) (Finset.mem_univ x)))

private lemma continuous_girsanovW1_obs {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) : Continuous (girsanovW1 m M ζ T lam κ) := by
  have hq (j : Fin N) : Continuous fun v : PhaseSpace N ↦ posCoord v j := by
    rw [posCoord_def]; exact (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _)
  simp_rw [girsanovW1_def]
  exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
    ((continuous_const.mul (hq j)).div_const _).mul
      (Real.continuous_sin.comp (continuous_const.mul ((hq j).sub (hq l))))

private lemma continuous_girsanovW2_obs {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) : Continuous (girsanovW2 m ζ T lam κ) := by
  have hq (j : Fin N) : Continuous fun v : PhaseSpace N ↦ posCoord v j := by
    rw [posCoord_def]; exact (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _)
  have hp (j : Fin N) : Continuous fun v : PhaseSpace N ↦ momCoord v j := by
    rw [momCoord_def]; exact (continuous_apply (Sum.inr j)).comp (PiLp.continuous_ofLp 2 _)
  simp_rw [girsanovW2_def]
  exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
    ((continuous_const.mul (hp j)).div_const _).mul
      (Real.continuous_sin.comp (continuous_const.mul ((hq j).sub (hq l))))

private lemma continuous_girsanovW3_obs {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) : Continuous (girsanovW3 m ζ T lam κ) := by
  have hq (j : Fin N) : Continuous fun v : PhaseSpace N ↦ posCoord v j := by
    rw [posCoord_def]; exact (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _)
  have hp (j : Fin N) : Continuous fun v : PhaseSpace N ↦ momCoord v j := by
    rw [momCoord_def]; exact (continuous_apply (Sum.inr j)).comp (PiLp.continuous_ofLp 2 _)
  simp_rw [girsanovW3_def]
  exact (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
    (((continuous_const.mul (hp j)).div_const _).mul
      (Real.continuous_cos.comp (continuous_const.mul ((hq j).sub (hq l))))).mul
      (((hp j).div_const _).sub ((hp l).div_const _))).neg

private lemma abs_girsanovW1_le_quad {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PhaseSpace N,
      |girsanovW1 m M ζ T lam κ v| ≤ C * (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) := by
  let C : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, |lam j l * κ * M j / (2 * ζ j * m j * T j)|
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun v ↦ ?_⟩
  rw [girsanovW1_apply]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [show lam j l * κ * M j * posCoord v j / (2 * ζ j * m j * T j) *
      Real.sin (κ * (posCoord v j - posCoord v l)) =
      (lam j l * κ * M j / (2 * ζ j * m j * T j)) *
      (v.ofLp (Sum.inl j) * Real.sin (κ * (posCoord v j - posCoord v l))) by
    simp [posCoord_apply]; ring, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _)
    (Real.abs_sin_le_one _)).trans (coord_abs_le_one_add_sq v (Sum.inl j))) (abs_nonneg _)

private lemma abs_girsanovW2_le_quad {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PhaseSpace N,
      |girsanovW2 m ζ T lam κ v| ≤ C * (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) := by
  let C : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, |lam j l * κ * ζ j / (2 * ζ j * m j * T j)|
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun v ↦ ?_⟩
  rw [girsanovW2_apply]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [show lam j l * κ * ζ j * momCoord v j / (2 * ζ j * m j * T j) *
      Real.sin (κ * (posCoord v j - posCoord v l)) =
      (lam j l * κ * ζ j / (2 * ζ j * m j * T j)) *
      (v.ofLp (Sum.inr j) * Real.sin (κ * (posCoord v j - posCoord v l))) by
    simp [momCoord_apply]; ring, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _)
    (Real.abs_sin_le_one _)).trans (coord_abs_le_one_add_sq v (Sum.inr j))) (abs_nonneg _)

private lemma abs_girsanovW3_le_quad' {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PhaseSpace N,
      |girsanovW3 m ζ T lam κ v| ≤ C * (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) := by
  let C : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    |lam j l * κ ^ 2 / (2 * ζ j * m j * T j)| * (|(m j)⁻¹| + |(m l)⁻¹|)
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, fun v ↦ ?_⟩
  rw [girsanovW3_apply, abs_neg]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hp (a : Fin N) : |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr a)| ≤
      1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 := by
    have hj := Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr j))
    have ha := Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr a))
    rw [abs_mul]; nlinarith [sq_nonneg (|v.ofLp (Sum.inr j)| - |v.ofLp (Sum.inr a)|)]
  have heq : lam j l * κ ^ 2 * momCoord v j / (2 * ζ j * m j * T j) *
      Real.cos (κ * (posCoord v j - posCoord v l)) * (momCoord v j / m j - momCoord v l / m l) =
      (lam j l * κ ^ 2 / (2 * ζ j * m j * T j)) * Real.cos (κ * (posCoord v j - posCoord v l)) *
      ((m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
        (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))) := by
    simp only [momCoord_apply, div_eq_mul_inv]; ring
  rw [heq, abs_mul, abs_mul]
  calc |lam j l * κ ^ 2 / (2 * ζ j * m j * T j)| *
        |Real.cos (κ * (posCoord v j - posCoord v l))| *
        |(m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
          (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))|
      ≤ |lam j l * κ ^ 2 / (2 * ζ j * m j * T j)| * 1 *
          (|(m j)⁻¹| * |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)| +
            |(m l)⁻¹| * |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)|) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · simpa only [sub_eq_add_neg, abs_mul, abs_neg] using abs_add_le
              ((m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)))
              (-((m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))))
    _ ≤ |lam j l * κ ^ 2 / (2 * ζ j * m j * T j)| *
          (|(m j)⁻¹| * (1 + ∑ x, |v.ofLp x| ^ 2) + |(m l)⁻¹| * (1 + ∑ x, |v.ofLp x| ^ 2)) := by
          rw [mul_one]; gcongr; exacts [hp j, hp l]
    _ = _ := by ring

private lemma aestronglyMeasurable_uncurry_Ioc_of_ae_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ≥0 → Ω → ℝ} (t : ℝ≥0)
    (hf_am : ∀ r : ℝ≥0, AEStronglyMeasurable (f r) P)
    (hf_cont : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ f r ω)) :
    AEStronglyMeasurable (fun q : ℝ × Ω ↦ f q.1.toNNReal q.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) := by
  let μt : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))
  rcases eq_or_ne t 0 with rfl | ht_ne
  · simp
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
  let rgrid : ℕ → ℕ → ℝ≥0 := fun n k ↦ ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal
  let g : ℕ → ℕ → Ω → ℝ := fun n k ↦ (hf_am (rgrid n k)).mk (f (rgrid n k))
  let approx : ℕ → ℝ × Ω → ℝ := fun n q ↦
    g n (Nat.floor (q.1 * ((n : ℝ) + 1) / (t : ℝ))) q.2
  have happrox_sm (n : ℕ) : StronglyMeasurable (approx n) := by
    have hcomp : Measurable (fun q : ℝ × Ω ↦
        (Nat.floor (q.1 * ((n : ℝ) + 1) / (t : ℝ)), q.2)) :=
      ((Monotone.measurable Nat.floor_mono).comp
        (((measurable_fst.mul measurable_const).div_const _))).prodMk measurable_snd
    have hpair : Measurable (fun p : ℕ × Ω ↦ g n p.1 p.2) := by
      intro s hs
      have heq : (fun p : ℕ × Ω ↦ g n p.1 p.2) ⁻¹' s =
          ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ (g n k ⁻¹' s) := by
        ext ⟨k, ω⟩; simp
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦
        (measurableSet_singleton k).prod ((hf_am (rgrid n k)).stronglyMeasurable_mk.measurable hs)
    exact (hpair.comp hcomp).stronglyMeasurable
  have hae_mk : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ f r ω) ∧
      ∀ n k : ℕ, g n k ω = f (rgrid n k) ω :=
    hf_cont.and (ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ ((hf_am (rgrid n k)).ae_eq_mk).symm)
  have hae_prod : ∀ᵐ q ∂(μt.prod P),
      Tendsto (fun n ↦ approx n q) atTop (𝓝 (f q.1.toNNReal q.2)) := by
    have hmem_fst : ∀ᵐ q ∂(μt.prod P), q.1 ∈ Set.Ioc (0 : ℝ) (t : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hω_snd : ∀ᵐ q ∂(μt.prod P), Continuous (fun r : ℝ≥0 ↦ f r q.2) ∧
        ∀ n k : ℕ, g n k q.2 = f (rgrid n k) q.2 :=
      Measure.quasiMeasurePreserving_snd.ae hae_mk
    filter_upwards [hmem_fst, hω_snd] with ⟨s, ω⟩ hs ⟨hcont, hgk⟩
    have hs0 : 0 ≤ s := hs.1.le
    have hgrid : Tendsto (fun n : ℕ ↦ rgrid n (Nat.floor (s * ((n : ℝ) + 1) / (t : ℝ))))
        atTop (𝓝 s.toNNReal) := by
      refine continuous_real_toNNReal.continuousAt.tendsto.comp ?_
      have hsub : Tendsto (fun n : ℕ ↦ s - (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 s) := by
        have ht0 : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_mono (fun n : ℕ ↦ show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
              tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub ht0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds (fun n ↦ ?_)
        (fun n ↦ ?_)
      · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlt : s * ((n : ℝ) + 1) / (t : ℝ) - 1 <
            (Nat.floor (s * ((n : ℝ) + 1) / (t : ℝ)) : ℝ) := by
          linarith [Nat.lt_floor_add_one (s * ((n : ℝ) + 1) / (t : ℝ))]
        have hmul := mul_lt_mul_of_pos_right hlt (div_pos ht_pos hn1)
        have hL : (s * ((n : ℝ) + 1) / (t : ℝ) - 1) * ((t : ℝ) / ((n : ℝ) + 1)) =
            s - (t : ℝ) / ((n : ℝ) + 1) := by field_simp [ht_pos.ne', hn1.ne']
        rw [hL, mul_div_assoc'] at hmul
        exact hmul.le
      · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : (Nat.floor (s * ((n : ℝ) + 1) / (t : ℝ)) : ℝ) ≤
            s * ((n : ℝ) + 1) / (t : ℝ) :=
          Nat.floor_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hle (div_pos ht_pos hn1).le
        have hR : (s * ((n : ℝ) + 1) / (t : ℝ)) * ((t : ℝ) / ((n : ℝ) + 1)) = s := by
          field_simp [ht_pos.ne', hn1.ne']
        rw [hR, mul_div_assoc'] at hmul
        exact hmul
    exact ((hcont.continuousAt.tendsto).comp hgrid).congr fun n ↦ (hgk n _).symm
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (happrox_sm n).aestronglyMeasurable)
    hae_prod

private lemma memLp_two_setIntegral_Ioc_ou_of_bound {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (t : ℝ≥0) {F : PhaseSpace N → ℝ} (hF_cont : Continuous F)
    (hF_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PhaseSpace N,
      |F v| ≤ C * (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2)) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t,
      F (ouDuhamelProcess m M ζ T W 0 s ω) ∂nnvolume) 2 P := by
  have := hind.isProbabilityMeasure
  let φ := ouDuhamelProcess m M ζ T W 0
  let Y : ℝ≥0 → Ω → ℝ := fun r ω ↦ F (φ r ω)
  let μt : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))
  obtain ⟨C, hC0, hC⟩ := hF_bd
  have hY_cont : ∀ᵐ ω ∂P, Continuous fun r : ℝ≥0 ↦ Y r ω := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).cont] with ω hWc
    exact hF_cont.comp (continuous_ouDuhamelProcess m M ζ T 0 hWc)
  have hY_am (r : ℝ≥0) : AEStronglyMeasurable (Y r) P :=
    (memLp_two_ou_of_bound m M ζ T hW hind hF_cont ⟨C, hC⟩ r).aestronglyMeasurable
  have hY_sq : Integrable (fun q : ℝ × Ω ↦ (Y q.1.toNNReal q.2) ^ 2) (μt.prod P) :=
    integrable_ou_sq_of_quad_bound m M ζ T hW hind t hF_cont ⟨C, hC0, hC⟩
  have hY_int : Integrable (fun q : ℝ × Ω ↦ Y q.1.toNNReal q.2) (μt.prod P) := by
    refine ((integrable_const (1 : ℝ)).add hY_sq).mono'
      (aestronglyMeasurable_uncurry_Ioc_of_ae_continuous t hY_am hY_cont) (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|Y q.1.toNNReal q.2| - 1), sq_abs (Y q.1.toNNReal q.2)]
  let Z : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal ω
  have hZ_eq (ω : Ω) : Z ω = ∫ s, Y s.toNNReal ω ∂μt :=
    intervalIntegral.integral_of_le t.coe_nonneg
  have hZ_am : AEStronglyMeasurable Z P := by
    simpa only [← hZ_eq] using hY_int.integral_prod_right.aestronglyMeasurable
  have hZ_sq_bd : ∀ᵐ ω ∂P, ‖Z ω‖ ^ 2 ≤ (t : ℝ) * ∫ s, (Y s.toNNReal ω) ^ 2 ∂μt := by
    filter_upwards [hY_cont] with ω hω
    have hcont_r : Continuous fun s : ℝ ↦ Y s.toNNReal ω := hω.comp continuous_real_toNNReal
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (⟨0, le_rfl, t.coe_nonneg⟩)
      hcont_r.norm.continuousOn
    have hmem_f : MemLp (fun s : ℝ ↦ Y s.toNNReal ω) 2 μt := by
      refine MemLp.of_bound hcont_r.aestronglyMeasurable (max ‖Y s₀.toNNReal ω‖ 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hs₀ (Set.Ioc_subset_Icc_self hs)).trans (le_max_left _ _)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_f (memLp_const (1 : ℝ))
    have hμt_one : ∫ _ : ℝ, (1 : ℝ) ^ 2 ∂μt = (t : ℝ) := by
      simp [μt, Measure.real_def, Real.volume_Ioc]
    rw [hZ_eq ω, Real.norm_eq_abs, sq_abs]; simp only [mul_one] at hcs
    rw [hμt_one, mul_comm] at hcs; exact hcs
  have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
    refine ((hY_sq.integral_prod_right).const_mul (t : ℝ)).mono' (hZ_am.norm.pow 2) ?_
    filter_upwards [hZ_sq_bd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω
  have hZ_lp : MemLp Z 2 P := (memLp_two_iff_integrable_sq_norm hZ_am).mpr hZ_sq_int
  refine hZ_lp.ae_eq ?_
  filter_upwards [hY_cont] with ω hω
  exact (setIntegral_Ioc_coe_nnvolume_eq hω t).symm

/-- **Exact identification of the first-order Girsanov covariance sum**:
for any Brownian family `W` and zero initial state `φ(0) = 0`, the sum of first-order negated
covariances `-cov[Ω, ΔF] - cov[Ω, ∫ (W₁ + W₂ + W₃)]` equals `perturbFluxFinite`. -/
theorem neg_cov_girsanov_firstOrder_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (α : Fin N) (t : ℝ≥0) :
    let φ := ouDuhamelProcess m M ζ T W 0;
    -cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
        fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω) -
          girsanovBoundaryF m ζ T lam κ (φ 0 ω); P] -
      cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
        fun ω ↦ ∫ s in Set.Ioc 0 t,
          girsanovW1 m M ζ T lam κ (φ s ω) + girsanovW2 m ζ T lam κ (φ s ω) +
            girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume; P] =
      perturbFluxFinite m M ζ T lam κ α t := by
  have := hind.isProbabilityMeasure
  intro φ
  have hφ0_ae : (fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω) -
      girsanovBoundaryF m ζ T lam κ (φ 0 ω)) =ᵐ[P]
      fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).eval_zero_ae_eq_zero] with ω hW0
    have h0 : φ 0 ω = 0 := ouDuhamelProcess_zero m M ζ T hW0
    have hF0 : girsanovBoundaryF m ζ T lam κ 0 = 0 := by simp [girsanovBoundaryF_apply]
    rw [h0, hF0, sub_zero]
  have hbdry : -cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
      fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω) -
        girsanovBoundaryF m ζ T lam κ (φ 0 ω); P] = -bdryFluxFinite m M ζ T lam κ α t := by
    rw [covariance_congr_right_ae hφ0_ae,
      covariance_bulkObservableOmega_girsanovBoundaryF_eq m M ζ T hW hind lam κ α t]
  obtain ⟨AΩ, _, hAΩ⟩ := abs_bulkObservableOmega_le m lam κ α
  have hOm : MemLp (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)) 2 P :=
    memLp_two_ou_of_bound m M ζ T hW hind (continuous_bulkObservableOmega m lam κ α) ⟨AΩ, hAΩ⟩ t
  have hI1 : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t,
      girsanovW1 m M ζ T lam κ (φ s ω) ∂nnvolume) 2 P :=
    memLp_two_setIntegral_Ioc_ou_of_bound m M ζ T hW hind t
      (continuous_girsanovW1_obs m M ζ T lam κ) (abs_girsanovW1_le_quad m M ζ T lam κ)
  have hI2 : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t,
      girsanovW2 m ζ T lam κ (φ s ω) ∂nnvolume) 2 P :=
    memLp_two_setIntegral_Ioc_ou_of_bound m M ζ T hW hind t (continuous_girsanovW2_obs m ζ T lam κ)
      (abs_girsanovW2_le_quad m ζ T lam κ)
  have hI3 : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t,
      girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume) 2 P :=
    memLp_two_setIntegral_Ioc_ou_of_bound m M ζ T hW hind t (continuous_girsanovW3_obs m ζ T lam κ)
      (abs_girsanovW3_le_quad' m ζ T lam κ)
  have hI_ae : (fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
        girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ (∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) ∂nnvolume) +
        (∫ s in Set.Ioc 0 t, girsanovW2 m ζ T lam κ (φ s ω) ∂nnvolume) +
        (∫ s in Set.Ioc 0 t, girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume) := by
    have h_int {f : PhaseSpace N → ℝ} (hf : Continuous f) (ω : Ω)
        (hWc : ∀ j, Continuous fun r ↦ W j r ω) :
        IntegrableOn (fun s : ℝ≥0 ↦ f (φ s ω)) (Set.Ioc 0 t) nnvolume := by
      have hfc : Continuous fun s : ℝ≥0 ↦ f (φ s ω) :=
        hf.comp (continuous_ouDuhamelProcess m M ζ T 0 hWc)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ≥0) t) hfc.continuousOn
      exact IntegrableOn.of_bound (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        hfc.measurable.aestronglyMeasurable C
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s ⟨zero_le, hs.2⟩)
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).cont] with ω hWc
    have hi1 := h_int (continuous_girsanovW1_obs m M ζ T lam κ) ω hWc
    have hi2 := h_int (continuous_girsanovW2_obs m ζ T lam κ) ω hWc
    have hi3 := h_int (continuous_girsanovW3_obs m ζ T lam κ) ω hWc
    have hadd1 := integral_add (hi1.add hi2) hi3
    have hadd2 := integral_add hi1 hi2
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2]
  have hWsum : -cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
      fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
        girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume; P] =
      w1FluxFinite m M ζ T lam κ α t + w2FluxFinite m M ζ T lam κ α t +
        w3FluxFinite m M ζ T lam κ α t := by
    rw [covariance_congr_right_ae hI_ae,
      show (fun ω ↦ (∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) ∂nnvolume) +
          (∫ s in Set.Ioc 0 t, girsanovW2 m ζ T lam κ (φ s ω) ∂nnvolume) +
          (∫ s in Set.Ioc 0 t, girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume)) =
        (fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) ∂nnvolume) +
        (fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW2 m ζ T lam κ (φ s ω) ∂nnvolume) +
        (fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume) from rfl,
      covariance_add_right hOm (hI1.add hI2) hI3, covariance_add_right hOm hI1 hI2]
    have h1 := neg_cov_bulkObservableOmega_setIntegral_girsanovW1_eq m M ζ T hW hind lam κ α t
    have h2 := neg_cov_bulkObservableOmega_setIntegral_girsanovW2_eq m M ζ T hW hind lam κ α t
    have h3 := neg_cov_bulkObservableOmega_setIntegral_girsanovW3_eq m M ζ T hW hind lam κ α t
    dsimp only at h1 h2 h3
    linarith
  rw [perturbFluxFinite_apply]
  linarith [hbdry, hWsum]

/-- **Full coupled-SDE Eq. (26) perturbative flux theorem**:
for any coupled rotor Langevin solution `ψ` under `Q_ε = rotorGirsanovMeasure ... t`, the finite-`t`
expectation `∫ Ω_ε(ψ t) dQ_ε` equals `⟨Ω_ε(φ t)⟩₀ + perturbFluxFinite - discrepancy` up to
`O(|ε|³)`, where `⟨Ω_ε(φ t)⟩₀ → 0`, `discrepancy → 0`, and `perturbFluxFinite →
perturbFluxStationary` as `t → ∞`, while `τ⁻¹ * perturbFluxStationary (τ • T) → fluxTotalLim`
as `τ → 0⁺`. -/
theorem exists_coupled_perturbative_flux_expansion {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 < T j)
    (lam₀ : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    let P := multiWienerMeasure (Fin N)
    let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
    (∀ t : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      let lam : Fin N → Fin N → ℝ := fun j l ↦ ε * lam₀ j l
      let Q := rotorGirsanovMeasure m M ζ T lam κ 0 t
      ∀ {hWQ : ∀ j : Fin N, IsFilteredPreBrownianReal (multiWienerFiltration (Fin N))
          (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ 0) t j) Q}
        {ψ : ℝ≥0 → MultiWienerSpace (Fin N) → PhaseSpace N},
        IsRotorLangevinSolution (multiWienerFiltration (Fin N))
          (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ 0) t)
          Q hWQ m M ζ T lam κ 0 ψ →
        Integrable (fun ω ↦ bulkObservableOmega m lam κ α (ψ t ω)) Q ∧
          |∫ ω, bulkObservableOmega m lam κ α (ψ t ω) ∂Q -
              ((∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) +
                ε ^ 2 * perturbFluxFinite m M ζ T lam₀ κ α t -
                (∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) *
                  ((∫ ω, girsanovBoundaryF m ζ T lam κ (φ t ω) -
                      girsanovBoundaryF m ζ T lam κ (φ 0 ω) ∂P) +
                    ∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
                      girsanovW2 m ζ T lam κ (φ s ω) +
                      girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume ∂P))| ≤
            C * |ε| ^ 3) ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, bulkObservableOmega m lam₀ κ α (φ t ω) ∂P) atTop (𝓝 0) ∧
      (∀ ε : ℝ,
        let lam : Fin N → Fin N → ℝ := fun j l ↦ ε * lam₀ j l
        Tendsto (fun t : ℝ≥0 ↦
          (∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) *
            ((∫ ω, girsanovBoundaryF m ζ T lam κ (φ t ω) -
                girsanovBoundaryF m ζ T lam κ (φ 0 ω) ∂P) +
              ∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
                girsanovW2 m ζ T lam κ (φ s ω) +
                girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume ∂P))
          atTop (𝓝 0)) ∧
      Tendsto (fun t : ℝ≥0 ↦ perturbFluxFinite m M ζ T lam₀ κ α t)
        atTop (𝓝 (perturbFluxStationary m M ζ T lam₀ κ α)) ∧
      Tendsto (fun τ : ℝ ↦ τ⁻¹ * perturbFluxStationary m M ζ (τ • T) lam₀ κ α)
        (𝓝[>] 0) (𝓝 (fluxTotalLim m M ζ T lam₀ κ α)) := by
  intro P φ
  have hpos : ∀ j : Fin N, 0 < 2 * m j * ζ j * T j := fun j ↦ by
    have := hm j; have := hζ j; have := hT j; positivity
  have hT_nn : ∀ j, 0 ≤ T j := fun j ↦ (hT j).le
  have hB : ∀ j : Fin N, IsBrownianReal (multiWienerCoord j) P := fun j ↦
    ⟨(isFilteredPreBrownianReal_multiWienerCoord j).toIsPreBrownianReal,
      .of_forall (continuous_multiWienerCoord j)⟩
  have hind : iIndepFun (fun (j : Fin N) (ω : MultiWienerSpace (Fin N)) t ↦ multiWienerCoord j t ω)
      P := by
    dsimp only [P]
    rw [multiWienerMeasure_def]
    exact iIndepFun_pi fun j ↦ (measurable_pi_iff.mpr fun t ↦
      measurable_gluedWienerProcess t).aemeasurable
  refine ⟨fun t ↦ ?_, tendsto_integral_bulkObservableOmega_ou_atTop hm hM hζ hT_nn lam₀ κ α,
    fun ε ↦ tendsto_girsanov_cov_discrepancy_atTop hm hM hζ hT_nn lam₀ κ α ε,
    tendsto_perturbFluxFinite_atTop hm hM hζ hT lam₀ κ α,
    tendsto_inv_mul_perturbFluxStationary_smul hm hM hζ hT lam₀ κ α⟩
  obtain ⟨C, hC_nn, hC⟩ := exists_girsanov_perturb_coupled_expansion_bound (M := M) hpos lam₀ κ α t
  refine ⟨C, hC_nn, fun ε hε ↦ ?_⟩
  intro lam Q hWQ ψ hψ
  obtain ⟨hint, hbd⟩ := hC ε hε hψ
  have hcov := neg_cov_girsanov_firstOrder_eq m M ζ T hB hind lam κ α t
  dsimp only at hcov
  rw [perturbFluxFinite_scale] at hcov
  refine ⟨hint, ?_⟩
  have heq : (∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) -
        cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
          fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω) -
            girsanovBoundaryF m ζ T lam κ (φ 0 ω); P] -
        cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
          fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
            girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume; P] =
      (∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) +
        ε ^ 2 * perturbFluxFinite m M ζ T lam₀ κ α t := by
    linarith [hcov]
  simpa only [← heq] using hbd

end PerturbativeFluxBridge

end

end

end Papers.arxiv_2309_03328
