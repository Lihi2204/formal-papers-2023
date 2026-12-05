module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukun Yue, "Two novel numerical methods for
   gradient flows: generalizations of the Invariant Energy Quadratization method",
   arXiv:2306.06586 (v1), https://arxiv.org/abs/2306.06586. Original paper copyright (c) 2023
   Yukun Yue, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2306_06586.DiscreteGrid

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete Energy Stability, Executable Trajectories, and Benchmarks for IEC/IEF

Discrete modified-energy dissipation laws, executable multi-step trajectories for Algorithm 1
(Softplus IEC) and Algorithm 2 (odd-monomial IEF), exact discrete Cahn–Hilliard mass conservation,
and the $40 \times 40$ two-dimensional periodic benchmark instantiation on $[0, 2\pi]^2$.

## Main declarations

* `gridIECModifiedEnergy`, `gridIEFModifiedEnergy`, `gridIECModifiedEnergy_nonneg`,
  `gridIECModifiedEnergy_step_le`, `gridIEFModifiedEnergy_step_le`: discrete modified energies and
  one-step energy dissipation laws on `Grid2D N`.
* `Alg1GridState`, `alg1SoftplusStep`, `alg1SoftplusTrajectory`,
  `alg1SoftplusTrajectory_step_spec`, `alg1SoftplusTrajectory_energy_antitone`,
  `alg1SoftplusTrajectory_cahnHilliard_mass_conserved`: Algorithm 1 (Softplus IEC, $L = 1/4$)
  executable solver trajectory, monotonic energy decay, and Cahn–Hilliard mass conservation.
* `Alg2GridState`, `alg2MonomialStep`, `alg2MonomialTrajectory`,
  `alg2MonomialTrajectory_step_spec`, `alg2MonomialTrajectory_energy_antitone`,
  `alg2MonomialTrajectory_cahnHilliard_mass_conserved`: Algorithm 2 (odd-monomial IEF,
  $g_k(r) = r^{2k+1}$) executable solver trajectory, monotonic energy decay, and Cahn–Hilliard
  mass conservation.
* `sec4InitialPhi40`, `sec4InitialPhi40_nonconstant`, `sec4_benchmark_grid40_instantiation`:
  $40 \times 40$ periodic initial condition $\sin(x)\cos(y)$ and joint Allen–Cahn /
  Cahn–Hilliard benchmark instantiation with $M = 3/5$, $\varepsilon = 2/5$, $h = 2\pi / 40$.

## Source correspondence

* `main.tex` (`arXiv:2306.06586v1`):
  * `\label{thm:IEC_energy_stability}`, `\label{alg:IEC_softplus}`:
    `gridIECModifiedEnergy`, `gridIECModifiedEnergy_step_le`, `Alg1GridState`,
    `alg1SoftplusStep`, `alg1SoftplusTrajectory`, `alg1SoftplusTrajectory_step_spec`,
    `alg1SoftplusTrajectory_energy_antitone`, `alg1SoftplusTrajectory_cahnHilliard_mass_conserved`.
  * `\label{thm:IEF_energy_stability}`, `\label{alg:IEF_monomial}`:
    `gridIEFModifiedEnergy`, `gridIEFModifiedEnergy_step_le`, `Alg2GridState`,
    `alg2MonomialStep`, `alg2MonomialTrajectory`, `alg2MonomialTrajectory_step_spec`,
    `alg2MonomialTrajectory_energy_antitone`, `alg2MonomialTrajectory_cahnHilliard_mass_conserved`.
  * `\eqref{eq:energy_stability_example_initial_condition}`, Section 4 (`main.tex:637, 748–751`):
    `sec4InitialPhi40`, `sec4InitialPhi40_nonconstant`, `sec4_benchmark_grid40_instantiation`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2306_06586

/-! ### 4. Discrete Energy Stability, Executable Trajectories, and Benchmarks -/

section TrajectoriesAndStability

/-- Discrete IEC modified energy
$E_h(\phi, r) = \frac{\varepsilon^2}{2}\langle -\Delta_h \phi, \phi \rangle_h +
h^2 \sum_p c(r_p)$ on `Grid2D N`. -/
def gridIECModifiedEnergy {N : ℕ} [NeZero N] (h ε : ℝ) (c : ℝ → ℝ)
    (φ r : Grid2D N → ℝ) : ℝ :=
  (ε ^ 2 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ)) φ +
    h ^ 2 * ∑ p : Grid2D N, c (r p)

theorem gridIECModifiedEnergy_def {N : ℕ} [NeZero N] (h ε : ℝ) (c : ℝ → ℝ)
    (φ r : Grid2D N → ℝ) :
    gridIECModifiedEnergy h ε c φ r =
      (ε ^ 2 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ)) φ +
        h ^ 2 * ∑ p : Grid2D N, c (r p) := rfl

/-- Discrete IEF modified energy
$\hat{E}_h(\phi, r, g) = \frac{\varepsilon^2}{2}\langle -\Delta_h \phi, \phi \rangle_h +
h^2 \sum_p g_p r_p$ on `Grid2D N`. -/
def gridIEFModifiedEnergy {N : ℕ} [NeZero N] (h ε : ℝ) (φ r g : Grid2D N → ℝ) : ℝ :=
  (ε ^ 2 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ)) φ +
    h ^ 2 * ∑ p : Grid2D N, g p * r p

theorem gridIEFModifiedEnergy_def {N : ℕ} [NeZero N] (h ε : ℝ) (φ r g : Grid2D N → ℝ) :
    gridIEFModifiedEnergy h ε φ r g =
      (ε ^ 2 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ)) φ +
        h ^ 2 * ∑ p : Grid2D N, g p * r p := rfl

/-- Nonnegativity of `gridIECModifiedEnergy` whenever `c` is nonnegative. -/
theorem gridIECModifiedEnergy_nonneg {N : ℕ} [NeZero N] (h ε : ℝ) {c : ℝ → ℝ}
    (hc : ∀ x, 0 ≤ c x) (φ r : Grid2D N → ℝ) :
    0 ≤ gridIECModifiedEnergy h ε c φ r := by
  rw [gridIECModifiedEnergy_def]
  have h1 : 0 ≤ gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ)) φ := by
    rw [gridInner_def, dotProduct_comm, ← neg_mulVec]
    have hpsd : 0 ≤ φ ⬝ᵥ (-scaledPeriodicLaplacian2D N h) *ᵥ φ := by
      simpa only [star_trivial] using
        (posSemidef_neg_scaledPeriodicLaplacian2D N h).dotProduct_mulVec_nonneg φ
    exact mul_nonneg (sq_nonneg h) hpsd
  have h2 : 0 ≤ ∑ p : Grid2D N, c (r p) := Finset.sum_nonneg fun p _ ↦ hc (r p)
  positivity

private lemma dirichlet_three_point_identity {N : ℕ} [NeZero N] (h : ℝ)
    (φ_old φ_new : Grid2D N → ℝ) :
    gridInner h (φ_new - φ_old) (-(scaledPeriodicLaplacian2D N h *ᵥ φ_new)) =
      (1 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ_new)) φ_new -
        (1 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ_old)) φ_old +
        (1 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ (φ_new - φ_old)))
          (φ_new - φ_old) := by
  let A := -scaledPeriodicLaplacian2D N h
  have hsym : ∀ u v : Grid2D N → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := fun u v ↦ by
    have hs : Aᵀ = A := (isSymm_scaledPeriodicLaplacian2D N h).neg
    rw [dotProduct_mulVec, ← vecMul_transpose, hs, dotProduct_comm]
  have h0 : A *ᵥ φ_old ⬝ᵥ φ_new = A *ᵥ φ_new ⬝ᵥ φ_old := by
    rw [dotProduct_comm, hsym φ_new φ_old, dotProduct_comm]
  have h1 : φ_old ⬝ᵥ A *ᵥ φ_new = A *ᵥ φ_new ⬝ᵥ φ_old := dotProduct_comm _ _
  simp only [gridInner_def, show -(scaledPeriodicLaplacian2D N h *ᵥ φ_new) = A *ᵥ φ_new from
    (neg_mulVec _ _).symm, show -(scaledPeriodicLaplacian2D N h *ᵥ φ_old) = A *ᵥ φ_old from
    (neg_mulVec _ _).symm, show -(scaledPeriodicLaplacian2D N h *ᵥ (φ_new - φ_old)) =
    A *ᵥ (φ_new - φ_old) from (neg_mulVec _ _).symm]
  rw [sub_dotProduct, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (A *ᵥ φ_new) φ_new, dotProduct_comm (A *ᵥ φ_old) φ_old, h0, h1]
  ring

private lemma gridInner_G_mulVec_self_nonneg_mul_le {N : ℕ} [NeZero N] {Δt h : ℝ}
    (hΔt : 0 < Δt) {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef)
    (μ : Grid2D N → ℝ) : gridInner h (G *ᵥ μ) μ * Δt ≤ 0 := by
  have h1 : 0 ≤ μ ⬝ᵥ ((-G) *ᵥ μ) := by
    simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg μ
  rw [neg_mulVec, dotProduct_neg] at h1
  have h2 : (G *ᵥ μ) ⬝ᵥ μ ≤ 0 := by rw [dotProduct_comm]; linarith
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) h2) hΔt.le

private lemma gridInner_neg_laplacian_self_nonneg {N : ℕ} [NeZero N] (h : ℝ)
    (u : Grid2D N → ℝ) : 0 ≤ gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ u)) u := by
  rw [gridInner_def, dotProduct_comm, ← neg_mulVec]
  exact mul_nonneg (sq_nonneg h) (by simpa only [star_trivial] using
    (posSemidef_neg_scaledPeriodicLaplacian2D N h).dotProduct_mulVec_nonneg u)

private lemma gridInner_dt_eq_diff {N : ℕ} [NeZero N] {Δt h : ℝ} (hΔt : Δt ≠ 0)
    {G : Matrix (Grid2D N) (Grid2D N) ℝ} {φ_old φ_new μ_new : Grid2D N → ℝ}
    (hφ : ∀ p, (φ_new p - φ_old p) / Δt = (G *ᵥ μ_new) p) :
    gridInner h (G *ᵥ μ_new) μ_new * Δt = gridInner h (φ_new - φ_old) μ_new := by
  rw [gridInner_def, gridInner_def, dotProduct, dotProduct, mul_assoc, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp := hφ p; field_simp [hΔt] at hp
  change (G *ᵥ μ_new) p * μ_new p * Δt = (φ_new p - φ_old p) * μ_new p; rw [hp]; ring

/-- Discrete modified energy dissipation law for one step of the IEC scheme (`α ≥ 1 / 2`). -/
theorem gridIECModifiedEnergy_step_le {N : ℕ} [NeZero N] {Δt h ε α L : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α) (hL : 0 ≤ L)
    {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef)
    {c c_deriv : ℝ → ℝ}
    (hsmooth : ∀ x y, c y ≤ c x + c_deriv x * (y - x) + (L / 2) * (y - x) ^ 2)
    {φ_old r_old P_old φ_new μ_new r_new : Grid2D N → ℝ}
    (hstep : IsDiscreteIECStep Δt h ε α L G c_deriv φ_old r_old P_old φ_new μ_new r_new) :
    gridIECModifiedEnergy h ε c φ_new r_new - gridIECModifiedEnergy h ε c φ_old r_old ≤
      gridInner h (G *ᵥ μ_new) μ_new * Δt ∧
    gridIECModifiedEnergy h ε c φ_new r_new ≤ gridIECModifiedEnergy h ε c φ_old r_old := by
  rcases isDiscreteIECStep_iff.mp hstep with ⟨hφ, hμ, hr⟩
  have hG_diss := gridInner_G_mulVec_self_nonneg_mul_le hΔt hG (h := h) μ_new
  have hlhs := gridInner_dt_eq_diff (h := h) hΔt.ne' hφ
  have hrhs : gridInner h (φ_new - φ_old) μ_new =
      ε ^ 2 * gridInner h (φ_new - φ_old) (-(scaledPeriodicLaplacian2D N h *ᵥ φ_new)) +
        h ^ 2 * ∑ p : Grid2D N,
          (c_deriv (r_old p) * (r_new p - r_old p) + α * L * (r_new p - r_old p) ^ 2) := by
    rw [gridInner_def, gridInner_def, dotProduct, dotProduct]
    have hterm : ∀ p : Grid2D N, (φ_new - φ_old) p * μ_new p =
        ε ^ 2 * ((φ_new - φ_old) p * (-(scaledPeriodicLaplacian2D N h *ᵥ φ_new)) p) +
          (c_deriv (r_old p) * (r_new p - r_old p) + α * L * (r_new p - r_old p) ^ 2) := fun p ↦ by
      have h1 : P_old p * (φ_new p - φ_old p) = r_new p - r_old p := (hr p).symm
      change (φ_new p - φ_old p) * μ_new p =
        ε ^ 2 * ((φ_new p - φ_old p) * -(scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) + _
      rw [hμ p]; linear_combination (c_deriv (r_old p) + α * L * (r_new p - r_old p)) * h1
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hsum_ge : ∑ p : Grid2D N, (c (r_new p) - c (r_old p)) ≤
      ∑ p : Grid2D N,
        (c_deriv (r_old p) * (r_new p - r_old p) + α * L * (r_new p - r_old p) ^ 2) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hsp := hsmooth (r_old p) (r_new p)
    have hsq : (L / 2) * (r_new p - r_old p) ^ 2 ≤ α * L * (r_new p - r_old p) ^ 2 := by
      have h0 : 0 ≤ (α - 1 / 2) * (L * (r_new p - r_old p) ^ 2) :=
        mul_nonneg (by linarith) (mul_nonneg hL (sq_nonneg _))
      linarith
    linarith
  have hmain : gridIECModifiedEnergy h ε c φ_new r_new - gridIECModifiedEnergy h ε c φ_old r_old ≤
      gridInner h (G *ᵥ μ_new) μ_new * Δt := by
    rw [hlhs, hrhs, dirichlet_three_point_identity, gridIECModifiedEnergy_def,
      gridIECModifiedEnergy_def]
    have hcsum : ∑ p : Grid2D N, c (r_new p) - ∑ p : Grid2D N, c (r_old p) =
        ∑ p : Grid2D N, (c (r_new p) - c (r_old p)) := (Finset.sum_sub_distrib _ _).symm
    have hmul_sum := mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg h)
    have hdiff_ε : 0 ≤ (ε ^ 2 / 2) *
        gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ (φ_new - φ_old))) (φ_new - φ_old) :=
      mul_nonneg (by positivity) (gridInner_neg_laplacian_self_nonneg h (φ_new - φ_old))
    have hinner_id :
        ε ^ 2 * ((1 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ_new)) φ_new -
            (1 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ_old)) φ_old +
          (1 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ (φ_new - φ_old)))
            (φ_new - φ_old)) =
        (ε ^ 2 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ_new)) φ_new -
          (ε ^ 2 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ_old)) φ_old +
          (ε ^ 2 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ (φ_new - φ_old)))
            (φ_new - φ_old) := by ring
    rw [hinner_id]
    nlinarith [hcsum, hmul_sum, hdiff_ε]
  exact ⟨hmain, by linarith⟩

/-- Discrete modified energy dissipation law for one step of the IEF scheme (`g' ≥ 0`). -/
theorem gridIEFModifiedEnergy_step_le {N : ℕ} [NeZero N] {Δt h ε : ℝ} (hΔt : 0 < Δt)
    {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef)
    {g_deriv : ℝ → ℝ} {φ_old r_old g_old P_old φ_new μ_new r_new g_new : Grid2D N → ℝ}
    (hg_nn : ∀ p, 0 ≤ g_deriv (r_old p))
    (hstep : IsDiscreteIEFStep Δt h ε G g_deriv φ_old r_old g_old P_old φ_new μ_new r_new g_new) :
    gridIEFModifiedEnergy h ε φ_new r_new g_new - gridIEFModifiedEnergy h ε φ_old r_old g_old ≤
      gridInner h (G *ᵥ μ_new) μ_new * Δt ∧
    gridIEFModifiedEnergy h ε φ_new r_new g_new ≤ gridIEFModifiedEnergy h ε φ_old r_old g_old := by
  rcases isDiscreteIEFStep_iff.mp hstep with ⟨hφ, hμ, hr, hg⟩
  have hG_diss := gridInner_G_mulVec_self_nonneg_mul_le hΔt hG (h := h) μ_new
  have hlhs := gridInner_dt_eq_diff (h := h) hΔt.ne' hφ
  have hrhs : gridInner h (φ_new - φ_old) μ_new =
      ε ^ 2 * gridInner h (φ_new - φ_old) (-(scaledPeriodicLaplacian2D N h *ᵥ φ_new)) +
        h ^ 2 * ∑ p : Grid2D N,
          ((g_new p * r_new p - g_old p * r_old p) +
            g_deriv (r_old p) * (r_new p - r_old p) ^ 2) := by
    rw [gridInner_def, gridInner_def, dotProduct, dotProduct]
    have hterm : ∀ p : Grid2D N, (φ_new - φ_old) p * μ_new p =
        ε ^ 2 * ((φ_new - φ_old) p * (-(scaledPeriodicLaplacian2D N h *ᵥ φ_new)) p) +
          ((g_new p * r_new p - g_old p * r_old p) +
            g_deriv (r_old p) * (r_new p - r_old p) ^ 2) := fun p ↦ by
      have h1 : P_old p * (φ_new p - φ_old p) = r_new p - r_old p := (hr p).symm
      have h2 : g_deriv (r_old p) * (r_new p - r_old p) = g_new p - g_old p := (hg p).symm
      change (φ_new p - φ_old p) * μ_new p =
        ε ^ 2 * ((φ_new p - φ_old p) * -(scaledPeriodicLaplacian2D N h *ᵥ φ_new) p) + _
      rw [hμ p]; linear_combination (r_new p * g_deriv (r_old p) + g_new p) * h1 + r_old p * h2
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hsq_sum : 0 ≤ ∑ p : Grid2D N, g_deriv (r_old p) * (r_new p - r_old p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hg_nn p) (sq_nonneg _)
  have hmain : gridIEFModifiedEnergy h ε φ_new r_new g_new -
      gridIEFModifiedEnergy h ε φ_old r_old g_old ≤ gridInner h (G *ᵥ μ_new) μ_new * Δt := by
    rw [hlhs, hrhs, dirichlet_three_point_identity, gridIEFModifiedEnergy_def,
      gridIEFModifiedEnergy_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hdiff_ε : 0 ≤ (ε ^ 2 / 2) *
        gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ (φ_new - φ_old))) (φ_new - φ_old) :=
      mul_nonneg (by positivity) (gridInner_neg_laplacian_self_nonneg h (φ_new - φ_old))
    have hsq_h : 0 ≤ h ^ 2 * ∑ p : Grid2D N, g_deriv (r_old p) * (r_new p - r_old p) ^ 2 :=
      mul_nonneg (sq_nonneg h) hsq_sum
    have hinner_id :
        ε ^ 2 * ((1 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ_new)) φ_new -
            (1 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ_old)) φ_old +
          (1 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ (φ_new - φ_old)))
            (φ_new - φ_old)) =
        (ε ^ 2 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ_new)) φ_new -
          (ε ^ 2 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ φ_old)) φ_old +
          (ε ^ 2 / 2) * gridInner h (-(scaledPeriodicLaplacian2D N h *ᵥ (φ_new - φ_old)))
            (φ_new - φ_old) := by ring
    rw [hinner_id]; linarith
  exact ⟨hmain, by linarith⟩

/-- Single-step state bundle `(φ, μ, r, P)` for Algorithm 1 (Softplus IEC). -/
@[ext] structure Alg1GridState (N : ℕ) where
  /-- Phase field at the current discrete time step. -/
  φ : Grid2D N → ℝ
  /-- Chemical potential at the current discrete time step. -/
  μ : Grid2D N → ℝ
  /-- Auxiliary variable at the current discrete time step. -/
  r : Grid2D N → ℝ
  /-- Explicit chain-rule weight `P(φ)` at the current discrete time step. -/
  P : Grid2D N → ℝ

/-- Canonical single-step linear solver update for Algorithm 1 (Softplus IEC, $L = 1/4$). -/
def alg1SoftplusStep {N : ℕ} [NeZero N] (Δt h ε α : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (F f : ℝ → ℝ) (A₁ : ℝ)
    (st : Alg1GridState N) : Alg1GridState N :=
  let X : Fin 3 × Grid2D N → ℝ := (iecBlockMatrix Δt h ε α (1 / 4) G st.P)⁻¹ *ᵥ
    iecBlockRHS Δt α (1 / 4) (deriv Real.softplus) st.φ st.r st.P
  let φ_new : Grid2D N → ℝ := fun p ↦ X (0, p)
  { φ := φ_new, μ := fun p ↦ X (1, p), r := fun p ↦ X (2, p)
    P := fun p ↦ softplusWeight F f A₁ (φ_new p) }

/-- Total executable trajectory `ℕ → Alg1GridState N` for Algorithm 1 (Softplus IEC). -/
def alg1SoftplusTrajectory {N : ℕ} [NeZero N] (Δt h ε α : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (F f : ℝ → ℝ) (A₁ : ℝ)
    (φ₀ : Grid2D N → ℝ) : ℕ → Alg1GridState N
  | 0 =>
    { φ := φ₀
      μ := 0
      r := fun p ↦ softplusAux F A₁ (φ₀ p)
      P := fun p ↦ softplusWeight F f A₁ (φ₀ p) }
  | n + 1 => alg1SoftplusStep Δt h ε α G F f A₁
      (alg1SoftplusTrajectory Δt h ε α G F f A₁ φ₀ n)

theorem alg1SoftplusTrajectory_zero_φ {N : ℕ} [NeZero N] (Δt h ε α : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (F f : ℝ → ℝ) (A₁ : ℝ) (φ₀ : Grid2D N → ℝ) :
    (alg1SoftplusTrajectory Δt h ε α G F f A₁ φ₀ 0).φ = φ₀ := rfl

@[simp, grind =] theorem alg1SoftplusTrajectory_P {N : ℕ} [NeZero N] (Δt h ε α : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (F f : ℝ → ℝ) (A₁ : ℝ) (φ₀ : Grid2D N → ℝ)
    (n : ℕ) (p : Grid2D N) :
    (alg1SoftplusTrajectory Δt h ε α G F f A₁ φ₀ n).P p =
      softplusWeight F f A₁ ((alg1SoftplusTrajectory Δt h ε α G F f A₁ φ₀ n).φ p) := by
  cases n <;> rfl

/-- Every step of `alg1SoftplusTrajectory` solves `iecBlockMatrix ... *ᵥ X = iecBlockRHS ...`
and satisfies `IsDiscreteIECStep`. -/
theorem alg1SoftplusTrajectory_step_spec {N : ℕ} [NeZero N] {Δt α : ℝ}
    (hΔt : 0 < Δt) (hα : 0 ≤ α) (h ε : ℝ) {G : Matrix (Grid2D N) (Grid2D N) ℝ}
    (hG : (-G).PosSemidef) (F f : ℝ → ℝ) (A₁ : ℝ) (φ₀ : Grid2D N → ℝ) (n : ℕ) :
    let cur := alg1SoftplusTrajectory Δt h ε α G F f A₁ φ₀ n
    let nxt := alg1SoftplusTrajectory Δt h ε α G F f A₁ φ₀ (n + 1)
    let X : Fin 3 × Grid2D N → ℝ := fun | (0, p) => nxt.φ p | (1, p) => nxt.μ p | (2, p) => nxt.r p
    iecBlockMatrix Δt h ε α (1 / 4) G cur.P *ᵥ X =
      iecBlockRHS Δt α (1 / 4) (deriv Real.softplus) cur.φ cur.r cur.P ∧
    IsDiscreteIECStep Δt h ε α (1 / 4) G (deriv Real.softplus)
      cur.φ cur.r cur.P nxt.φ nxt.μ nxt.r := by
  intro cur nxt X
  have hunit := isUnit_iecBlockMatrix hΔt h ε hα (by norm_num : (0 : ℝ) ≤ 1 / 4) hG cur.P
  have hXeq : X = (iecBlockMatrix Δt h ε α (1 / 4) G cur.P)⁻¹ *ᵥ
      iecBlockRHS Δt α (1 / 4) (deriv Real.softplus) cur.φ cur.r cur.P := by
    ext ⟨i, p⟩; fin_cases i <;> rfl
  have hmat : iecBlockMatrix Δt h ε α (1 / 4) G cur.P *ᵥ X =
      iecBlockRHS Δt α (1 / 4) (deriv Real.softplus) cur.φ cur.r cur.P := by
    rw [hXeq, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hunit), one_mulVec]
  exact ⟨hmat, (iecBlockMatrix_mulVec_eq_iff hΔt.ne' h ε α (1 / 4) G (deriv Real.softplus)
    cur.φ cur.r cur.P X).mp hmat⟩

/-- Unconditional monotonic modified-energy decay along `alg1SoftplusTrajectory` for `1 / 2 ≤ α`. -/
theorem alg1SoftplusTrajectory_energy_antitone {N : ℕ} [NeZero N] {Δt α : ℝ}
    (hΔt : 0 < Δt) (hα : 1 / 2 ≤ α) (h ε : ℝ) {G : Matrix (Grid2D N) (Grid2D N) ℝ}
    (hG : (-G).PosSemidef) (F f : ℝ → ℝ) (A₁ : ℝ) (φ₀ : Grid2D N → ℝ) (n : ℕ) :
    let cur := alg1SoftplusTrajectory Δt h ε α G F f A₁ φ₀ n
    let nxt := alg1SoftplusTrajectory Δt h ε α G F f A₁ φ₀ (n + 1)
    gridIECModifiedEnergy h ε Real.softplus nxt.φ nxt.r ≤
      gridIECModifiedEnergy h ε Real.softplus cur.φ cur.r := by
  intro cur nxt
  have hstep := (alg1SoftplusTrajectory_step_spec hΔt (by linarith) h ε hG F f A₁ φ₀ n).2
  exact (gridIECModifiedEnergy_step_le hΔt hα (by norm_num : (0 : ℝ) ≤ 1 / 4) hG
    (fun x y ↦ isLSmooth1D_softplus.apply_le_add_deriv_add_half_sq x y)
    hstep).2

/-- Exact discrete mass conservation along `alg1SoftplusTrajectory` for `cahnHilliardGridOp`. -/
theorem alg1SoftplusTrajectory_cahnHilliard_mass_conserved {N : ℕ} [NeZero N] {Δt M α : ℝ}
    (hΔt : 0 < Δt) (hM : 0 ≤ M) (hα : 0 ≤ α) (h ε : ℝ) (F f : ℝ → ℝ) (A₁ : ℝ)
    (φ₀ : Grid2D N → ℝ) (n : ℕ) :
    ∑ p : Grid2D N,
        (alg1SoftplusTrajectory Δt h ε α (cahnHilliardGridOp N h M) F f A₁ φ₀ (n + 1)).φ p =
      ∑ p : Grid2D N,
        (alg1SoftplusTrajectory Δt h ε α (cahnHilliardGridOp N h M) F f A₁ φ₀ n).φ p ∧
    ∑ p : Grid2D N,
        (alg1SoftplusTrajectory Δt h ε α (cahnHilliardGridOp N h M) F f A₁ φ₀ n).φ p =
      ∑ p : Grid2D N, φ₀ p := by
  have hstep_mass : ∀ m : ℕ,
      ∑ p : Grid2D N,
          (alg1SoftplusTrajectory Δt h ε α (cahnHilliardGridOp N h M) F f A₁ φ₀ (m + 1)).φ p =
        ∑ p : Grid2D N,
          (alg1SoftplusTrajectory Δt h ε α (cahnHilliardGridOp N h M) F f A₁ φ₀ m).φ p := by
    intro m
    have hst := (alg1SoftplusTrajectory_step_spec hΔt hα h ε
      (posSemidef_neg_cahnHilliardGridOp N h hM) F f A₁ φ₀ m).2
    rcases isDiscreteIECStep_iff.mp hst with ⟨hφ, _, _⟩
    have hpt : ∀ p,
        (alg1SoftplusTrajectory Δt h ε α (cahnHilliardGridOp N h M) F f A₁ φ₀ (m + 1)).φ p =
        (alg1SoftplusTrajectory Δt h ε α (cahnHilliardGridOp N h M) F f A₁ φ₀ m).φ p +
          Δt * (cahnHilliardGridOp N h M *ᵥ
            (alg1SoftplusTrajectory Δt h ε α (cahnHilliardGridOp N h M) F f A₁ φ₀ (m + 1)).μ) p :=
      fun p ↦ by have hp := hφ p; field_simp [hΔt.ne'] at hp; linarith
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_cahnHilliardGridOp_mulVec,
      mul_zero, add_zero]
  refine ⟨hstep_mass n, ?_⟩
  induction n with | zero => rfl | succ m ih => exact (hstep_mass m).trans ih

/-- Single-step state bundle `(φ, μ, r, g, P)` for Algorithm 2 (Odd-Monomial IEF). -/
@[ext] structure Alg2GridState (N : ℕ) where
  /-- Phase field at the current discrete time step. -/
  φ : Grid2D N → ℝ
  /-- Chemical potential at the current discrete time step. -/
  μ : Grid2D N → ℝ
  /-- Primary auxiliary variable at the current discrete time step. -/
  r : Grid2D N → ℝ
  /-- Secondary auxiliary variable `g` at the current discrete time step. -/
  g : Grid2D N → ℝ
  /-- Explicit chain-rule weight `P(φ)` at the current discrete time step. -/
  P : Grid2D N → ℝ

/-- Canonical single-step linear solver update for Algorithm 2 (Odd-Monomial IEF). -/
def alg2MonomialStep {N : ℕ} [NeZero N] (k : ℕ) (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (F f : ℝ → ℝ) (A₁ : ℝ)
    (st : Alg2GridState N) : Alg2GridState N :=
  let Y : Fin 4 × Grid2D N → ℝ :=
    (iefBlockMatrix Δt h ε G (deriv (iefMonomial k)) st.r st.P)⁻¹ *ᵥ
      iefBlockRHS Δt (deriv (iefMonomial k)) st.φ st.r st.g st.P
  let φ_new : Grid2D N → ℝ := fun p ↦ Y (0, p)
  { φ := φ_new, μ := fun p ↦ Y (1, p), r := fun p ↦ Y (2, p), g := fun p ↦ Y (3, p)
    P := fun p ↦ iefMonomialWeight k F f A₁ (φ_new p) }

/-- Total executable trajectory `ℕ → Alg2GridState N` for Algorithm 2 (Odd-Monomial IEF). -/
def alg2MonomialTrajectory {N : ℕ} [NeZero N] (k : ℕ) (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (F f : ℝ → ℝ) (A₁ : ℝ)
    (φ₀ : Grid2D N → ℝ) : ℕ → Alg2GridState N
  | 0 => let r₀ : Grid2D N → ℝ := fun p ↦ iefMonomialAux k F A₁ (φ₀ p)
    { φ := φ₀, μ := 0, r := r₀, g := fun p ↦ iefMonomial k (r₀ p)
      P := fun p ↦ iefMonomialWeight k F f A₁ (φ₀ p) }
  | n + 1 => alg2MonomialStep k Δt h ε G F f A₁
      (alg2MonomialTrajectory k Δt h ε G F f A₁ φ₀ n)

theorem alg2MonomialTrajectory_zero_φ {N : ℕ} [NeZero N] (k : ℕ) (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (F f : ℝ → ℝ) (A₁ : ℝ) (φ₀ : Grid2D N → ℝ) :
    (alg2MonomialTrajectory k Δt h ε G F f A₁ φ₀ 0).φ = φ₀ := rfl

@[simp, grind =] theorem alg2MonomialTrajectory_P {N : ℕ} [NeZero N] (k : ℕ) (Δt h ε : ℝ)
    (G : Matrix (Grid2D N) (Grid2D N) ℝ) (F f : ℝ → ℝ) (A₁ : ℝ) (φ₀ : Grid2D N → ℝ)
    (n : ℕ) (p : Grid2D N) :
    (alg2MonomialTrajectory k Δt h ε G F f A₁ φ₀ n).P p =
      iefMonomialWeight k F f A₁ ((alg2MonomialTrajectory k Δt h ε G F f A₁ φ₀ n).φ p) := by
  cases n <;> rfl

/-- Every step of `alg2MonomialTrajectory` solves `iefBlockMatrix ... *ᵥ Y = iefBlockRHS ...`
and satisfies `IsDiscreteIEFStep`. -/
theorem alg2MonomialTrajectory_step_spec {N : ℕ} [NeZero N] (k : ℕ) {Δt : ℝ} (hΔt : 0 < Δt)
    (h ε : ℝ) {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef)
    (F f : ℝ → ℝ) (A₁ : ℝ) (φ₀ : Grid2D N → ℝ) (n : ℕ) :
    let cur := alg2MonomialTrajectory k Δt h ε G F f A₁ φ₀ n
    let nxt := alg2MonomialTrajectory k Δt h ε G F f A₁ φ₀ (n + 1)
    let Y : Fin 4 × Grid2D N → ℝ :=
      fun | (0, p) => nxt.φ p | (1, p) => nxt.μ p | (2, p) => nxt.r p | (3, p) => nxt.g p
    iefBlockMatrix Δt h ε G (deriv (iefMonomial k)) cur.r cur.P *ᵥ Y =
      iefBlockRHS Δt (deriv (iefMonomial k)) cur.φ cur.r cur.g cur.P ∧
    IsDiscreteIEFStep Δt h ε G (deriv (iefMonomial k))
      cur.φ cur.r cur.g cur.P nxt.φ nxt.μ nxt.r nxt.g := by
  intro cur nxt Y
  have hunit := isUnit_iefBlockMatrix hΔt h ε hG (fun p ↦ deriv_iefMonomial_nonneg k (cur.r p))
    cur.P
  have hYeq : Y = (iefBlockMatrix Δt h ε G (deriv (iefMonomial k)) cur.r cur.P)⁻¹ *ᵥ
      iefBlockRHS Δt (deriv (iefMonomial k)) cur.φ cur.r cur.g cur.P := by
    ext ⟨i, p⟩; fin_cases i <;> rfl
  have hmat : iefBlockMatrix Δt h ε G (deriv (iefMonomial k)) cur.r cur.P *ᵥ Y =
      iefBlockRHS Δt (deriv (iefMonomial k)) cur.φ cur.r cur.g cur.P := by
    rw [hYeq, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hunit), one_mulVec]
  exact ⟨hmat, (iefBlockMatrix_mulVec_eq_iff hΔt.ne' h ε G (deriv (iefMonomial k))
    cur.φ cur.r cur.g cur.P Y).mp hmat⟩

/-- Unconditional monotonic modified-energy decay along `alg2MonomialTrajectory`. -/
theorem alg2MonomialTrajectory_energy_antitone {N : ℕ} [NeZero N] (k : ℕ) {Δt : ℝ}
    (hΔt : 0 < Δt) (h ε : ℝ) {G : Matrix (Grid2D N) (Grid2D N) ℝ} (hG : (-G).PosSemidef)
    (F f : ℝ → ℝ) (A₁ : ℝ) (φ₀ : Grid2D N → ℝ) (n : ℕ) :
    let cur := alg2MonomialTrajectory k Δt h ε G F f A₁ φ₀ n
    let nxt := alg2MonomialTrajectory k Δt h ε G F f A₁ φ₀ (n + 1)
    gridIEFModifiedEnergy h ε nxt.φ nxt.r nxt.g ≤
      gridIEFModifiedEnergy h ε cur.φ cur.r cur.g := by
  intro cur nxt
  have hstep := (alg2MonomialTrajectory_step_spec k hΔt h ε hG F f A₁ φ₀ n).2
  exact (gridIEFModifiedEnergy_step_le hΔt hG
    (fun p ↦ deriv_iefMonomial_nonneg k (cur.r p)) hstep).2

/-- Exact discrete mass conservation along `alg2MonomialTrajectory` for `cahnHilliardGridOp`. -/
theorem alg2MonomialTrajectory_cahnHilliard_mass_conserved {N : ℕ} [NeZero N] (k : ℕ)
    {Δt M : ℝ} (hΔt : 0 < Δt) (hM : 0 ≤ M) (h ε : ℝ) (F f : ℝ → ℝ) (A₁ : ℝ)
    (φ₀ : Grid2D N → ℝ) (n : ℕ) :
    ∑ p : Grid2D N,
        (alg2MonomialTrajectory k Δt h ε (cahnHilliardGridOp N h M) F f A₁ φ₀ (n + 1)).φ p =
      ∑ p : Grid2D N,
        (alg2MonomialTrajectory k Δt h ε (cahnHilliardGridOp N h M) F f A₁ φ₀ n).φ p ∧
    ∑ p : Grid2D N,
        (alg2MonomialTrajectory k Δt h ε (cahnHilliardGridOp N h M) F f A₁ φ₀ n).φ p =
      ∑ p : Grid2D N, φ₀ p := by
  have hstep_mass : ∀ m : ℕ,
      ∑ p : Grid2D N,
          (alg2MonomialTrajectory k Δt h ε (cahnHilliardGridOp N h M) F f A₁ φ₀ (m + 1)).φ p =
        ∑ p : Grid2D N,
          (alg2MonomialTrajectory k Δt h ε (cahnHilliardGridOp N h M) F f A₁ φ₀ m).φ p := by
    intro m
    have hst := (alg2MonomialTrajectory_step_spec k hΔt h ε
      (posSemidef_neg_cahnHilliardGridOp N h hM) F f A₁ φ₀ m).2
    rcases isDiscreteIEFStep_iff.mp hst with ⟨hφ, _, _, _⟩
    have hpt : ∀ p,
        (alg2MonomialTrajectory k Δt h ε (cahnHilliardGridOp N h M) F f A₁ φ₀ (m + 1)).φ p =
        (alg2MonomialTrajectory k Δt h ε (cahnHilliardGridOp N h M) F f A₁ φ₀ m).φ p +
          Δt * (cahnHilliardGridOp N h M *ᵥ
            (alg2MonomialTrajectory k Δt h ε (cahnHilliardGridOp N h M) F f A₁ φ₀ (m + 1)).μ) p :=
      fun p ↦ by have hp := hφ p; field_simp [hΔt.ne'] at hp; linarith
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_cahnHilliardGridOp_mulVec,
      mul_zero, add_zero]
  refine ⟨hstep_mass n, ?_⟩
  induction n with | zero => rfl | succ m ih => exact (hstep_mass m).trans ih

/-- Exact $40 \times 40$ periodic initial condition
$\phi_0(i, j) = \sin(2\pi i / 40) \cos(2\pi j / 40)$. -/
def sec4InitialPhi40 : Grid2D 40 → ℝ := fun (i, j) ↦
  Real.sin (2 * Real.pi * (i.val : ℝ) / 40) * Real.cos (2 * Real.pi * (j.val : ℝ) / 40)

theorem sec4InitialPhi40_def (i j : ZMod 40) :
    sec4InitialPhi40 (i, j) =
      Real.sin (2 * Real.pi * (i.val : ℝ) / 40) * Real.cos (2 * Real.pi * (j.val : ℝ) / 40) := rfl

/-- Non-constancy of `sec4InitialPhi40` on `Grid2D 40`. -/
theorem sec4InitialPhi40_nonconstant :
    sec4InitialPhi40 (0, 0) = 0 ∧ sec4InitialPhi40 (10, 0) = 1 ∧
      ∃ p q : Grid2D 40, sec4InitialPhi40 p ≠ sec4InitialPhi40 q := by
  have h00 : sec4InitialPhi40 (0, 0) = 0 := by
    rw [sec4InitialPhi40_def, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero,
      zero_mul]
  have h10 : sec4InitialPhi40 (10, 0) = 1 := by
    rw [sec4InitialPhi40_def, show (10 : ZMod 40).val = 10 from rfl, ZMod.val_zero, Nat.cast_ofNat,
      Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
      show 2 * Real.pi * (10 : ℝ) / 40 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  exact ⟨h00, h10, (0, 0), (10, 0), by rw [h00, h10]; norm_num⟩

/-- Non-vacuous $40 \times 40$ periodic grid instantiation of Algorithm 1 (Softplus IEC) and
Algorithm 2 ($g(r) = r^7$, $k = 3$) with $M = 3/5$, $\varepsilon = 2/5$, $h = 2\pi / 40$. -/
theorem sec4_benchmark_grid40_instantiation {Δt : ℝ} (hΔt : 0 < Δt) :
    let h := gridSpacing2Pi 40
    let M : ℝ := 3 / 5
    let ε : ℝ := 2 / 5
    let trajAC1 := alg1SoftplusTrajectory Δt h ε (1 / 2) (allenCahnGridOp 40 M)
      doubleWellPotential doubleWellDeriv 1 sec4InitialPhi40
    let trajCH1 := alg1SoftplusTrajectory Δt h ε (1 / 2) (cahnHilliardGridOp 40 h M)
      doubleWellPotential doubleWellDeriv 1 sec4InitialPhi40
    let trajCH2 := alg2MonomialTrajectory 3 Δt h ε (cahnHilliardGridOp 40 h M)
      doubleWellPotential doubleWellDeriv 1 sec4InitialPhi40
    (∃ p q : Grid2D 40, (trajCH1 0).φ p ≠ (trajCH1 0).φ q) ∧
    (∀ p : Grid2D 40, 0 < doubleWellPotential (sec4InitialPhi40 p) + 1) ∧
    (∀ n : ℕ,
      gridIECModifiedEnergy h ε Real.softplus (trajAC1 (n + 1)).φ (trajAC1 (n + 1)).r ≤
        gridIECModifiedEnergy h ε Real.softplus (trajAC1 n).φ (trajAC1 n).r ∧
      gridIECModifiedEnergy h ε Real.softplus (trajCH1 (n + 1)).φ (trajCH1 (n + 1)).r ≤
        gridIECModifiedEnergy h ε Real.softplus (trajCH1 n).φ (trajCH1 n).r ∧
      gridIEFModifiedEnergy h ε (trajCH2 (n + 1)).φ (trajCH2 (n + 1)).r (trajCH2 (n + 1)).g ≤
        gridIEFModifiedEnergy h ε (trajCH2 n).φ (trajCH2 n).r (trajCH2 n).g ∧
      ∑ p : Grid2D 40, (trajCH1 n).φ p = ∑ p : Grid2D 40, sec4InitialPhi40 p ∧
      ∑ p : Grid2D 40, (trajCH2 n).φ p = ∑ p : Grid2D 40, sec4InitialPhi40 p) := by
  intro h M ε trajAC1 trajCH1 trajCH2
  refine ⟨sec4InitialPhi40_nonconstant.2.2,
    fun p ↦ by linarith [doubleWellPotential_nonneg (sec4InitialPhi40 p)], fun n ↦ ?_⟩
  refine ⟨alg1SoftplusTrajectory_energy_antitone hΔt le_rfl h ε
      (posSemidef_neg_allenCahnGridOp 40 (by norm_num))
      doubleWellPotential doubleWellDeriv 1 sec4InitialPhi40 n,
    alg1SoftplusTrajectory_energy_antitone hΔt le_rfl h ε
      (posSemidef_neg_cahnHilliardGridOp 40 h (by norm_num))
      doubleWellPotential doubleWellDeriv 1 sec4InitialPhi40 n,
    alg2MonomialTrajectory_energy_antitone 3 hΔt h ε
      (posSemidef_neg_cahnHilliardGridOp 40 h (by norm_num))
      doubleWellPotential doubleWellDeriv 1 sec4InitialPhi40 n,
    (alg1SoftplusTrajectory_cahnHilliard_mass_conserved hΔt (by norm_num) (by norm_num) h ε
      doubleWellPotential doubleWellDeriv 1 sec4InitialPhi40 n).2,
    (alg2MonomialTrajectory_cahnHilliard_mass_conserved 3 hΔt (by norm_num) h ε
      doubleWellPotential doubleWellDeriv 1 sec4InitialPhi40 n).2⟩

end TrajectoriesAndStability

end Papers.arxiv_2306_06586

end
