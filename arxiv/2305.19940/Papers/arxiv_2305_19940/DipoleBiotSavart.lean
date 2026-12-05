module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Helin, N Hyvönen, J Maaninen, J-P Puska,
   "Bayesian design of measurements for magnetorelaxometry imaging *", arXiv:2305.19940,
   https://arxiv.org/abs/2305.19940, DOI: https://doi.org/10.1088/1361-6420/ad07fd. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.DipoleKernel
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Magnetorelaxometry Nonnegative Concentration Cone, Biot–Savart Law, and Dipole Expansion

Formalizes Sections 2 and 2.1 of Helin, Hyvönen, Maaninen, and Puska, *Bayesian design of
measurements for magnetorelaxometry imaging* (`arXiv:2305.19940`): the nonnegative magnetic
nanoparticle (MNP) concentration cone $L^2_+(\Omega)$, the three-dimensional Euclidean cross
product and Biot–Savart coil field law, the general-$d$ magnetic dipole tensor bridged to
`Electromagnetism.dipoleKernel`, and the quantitative non-asymptotic and $O(
ho^4 / \|x - a\|^5)$
circular-loop dipole expansion.

## Main declarations

* Nonnegative $L^2$ cone: `l2NonnegCone`,
  `mem_l2NonnegCone_iff`,
  `mem_l2NonnegCone_iff_ae`,
  `mem_l2NonnegCone_iff_ereal_limsInf`,
  `convex_l2NonnegCone`,
  `isClosed_l2NonnegCone`.
* Cross product, Biot–Savart law, and dipole tensor:
  `crossEuclid3`,
  `biotSavartCoilField`,
  `dipoleTensor`,
  `dipoleTensor_eq_smul_dipoleKernel`,
  `dipoleTensor_apply`,
  `inner_dipoleTensor_symm`,
  `norm_dipoleTensor_le`,
  `contDiffAt_dipoleTensor`.
* Circular coil loop and dipole asymptotics:
  `circularCoilLoop`,
  `norm_deriv_circularCoilLoop`,
  `norm_biotSavartCoilField_circularCoilLoop_sub_le`,
  `exists_biotSavartCoilField_circularCoilLoop_sub_le`,
  `isBigO_biotSavartCoilField_circularCoilLoop_sub`,
  `dipoleActivationField`.

## Source correspondence

Corresponds to `mrxi_opt.tex`, Section 2 (`\label{sec:mm}`,
lines 139–169):
* Lines 139–143 ($L^2_+(\Omega)$ cone): `l2NonnegCone`, `mem_l2NonnegCone_iff`,
  `mem_l2NonnegCone_iff_ae`, `mem_l2NonnegCone_iff_ereal_limsInf`, `convex_l2NonnegCone`,
  `isClosed_l2NonnegCone`.
* `\label{eq:biot_savart_coil}` (lines 146–156): `crossEuclid3`, `biotSavartCoilField`.
* `\label{eq:asymp_dipole}` and lines 159–169: `dipoleTensor`, `circularCoilLoop`,
  `norm_deriv_circularCoilLoop`, `norm_biotSavartCoilField_circularCoilLoop_sub_le`,
  `exists_biotSavartCoilField_circularCoilLoop_sub_le`,
  `isBigO_biotSavartCoilField_circularCoilLoop_sub`, `dipoleActivationField`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19940

open Electromagnetism Filter Function InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Nonnegative $L^2$ Cone $L^2_+(\Omega)$ -/

section NonnegCone

/-- The cone $L^2_+(\Omega) = \{v \in L^2(\Omega) \mid 0 \le v\}$ of almost-everywhere nonnegative
magnetic nanoparticle concentrations on $\Omega \subseteq \mathbb{R}^d$. -/
def l2NonnegCone {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Lp ℝ 2 (volume.restrict Ω)) :=
  {v | 0 ≤ v}

theorem l2NonnegCone_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    l2NonnegCone Ω = {v | 0 ≤ v} := rfl

@[simp, grind =]
theorem mem_l2NonnegCone_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : Lp ℝ 2 (volume.restrict Ω)} :
    v ∈ l2NonnegCone Ω ↔ 0 ≤ v := Iff.rfl

/-- Almost-everywhere characterization of membership in $L^2_+(\Omega)$. -/
theorem mem_l2NonnegCone_iff_ae {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : Lp ℝ 2 (volume.restrict Ω)} :
    v ∈ l2NonnegCone Ω ↔ ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ v x := by
  rw [mem_l2NonnegCone_iff, ← Lp.coeFn_nonneg]
  rfl

/-- Guarded `EReal` essential-infimum characterization of $L^2_+(\Omega)$, matching
$L^2_+(\Omega) = \{v \in L^2(\Omega) \mid \mathrm{ess}\,\inf v \ge 0\}$ without real `limsInf`
totalization defaults. -/
theorem mem_l2NonnegCone_iff_ereal_limsInf {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : Lp ℝ 2 (volume.restrict Ω)} :
    v ∈ l2NonnegCone Ω ↔
      (0 : EReal) ≤ Filter.limsInf
        ((fun x ↦ ((v : EuclideanSpace ℝ (Fin d) → ℝ) x : EReal)) <$>
          MeasureTheory.ae (volume.restrict Ω)) := by
  rw [mem_l2NonnegCone_iff_ae]
  constructor
  · intro h
    refine le_sSup ?_
    change ∀ᵐ x ∂(volume.restrict Ω), (0 : EReal) ≤ ((v : EuclideanSpace ℝ (Fin d) → ℝ) x : EReal)
    exact h.mono fun x hx ↦ EReal.coe_nonneg.mpr hx
  · intro h
    have hn : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict Ω), -(1 / ((n : ℝ) + 1)) ≤ v x := by
      intro n
      set c : EReal := ((-(1 / ((n : ℝ) + 1)) : ℝ) : EReal)
      have hc_lt : c < (0 : EReal) := by
        rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hlt : c < Filter.limsInf
          ((fun x ↦ ((v : EuclideanSpace ℝ (Fin d) → ℝ) x : EReal)) <$>
            MeasureTheory.ae (volume.restrict Ω)) := hc_lt.trans_le h
      obtain ⟨a, haF, hca⟩ := lt_sSup_iff.mp hlt
      have ha_ae : ∀ᵐ x ∂(volume.restrict Ω),
          a ≤ ((v : EuclideanSpace ℝ (Fin d) → ℝ) x : EReal) := haF
      exact ha_ae.mono fun x hx ↦ EReal.coe_le_coe_iff.mp (hca.le.trans hx)
    filter_upwards [ae_all_iff.mpr hn] with x hx
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn_gt⟩ := exists_nat_gt (1 / (-v x))
    have hpos : 0 < -v x := neg_pos.mpr hneg
    have hn1 : 1 / (-v x) < (n : ℝ) + 1 := by linarith
    have hinv : 1 / ((n : ℝ) + 1) < -v x := (one_div_lt (by positivity) hpos).mpr hn1
    linarith [hx n]

/-- The zero $L^2$ function belongs to $L^2_+(\Omega)$. -/
theorem zero_mem_l2NonnegCone {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    0 ∈ l2NonnegCone Ω := by
  rw [mem_l2NonnegCone_iff]

/-- $L^2_+(\Omega)$ is closed under addition. -/
theorem add_mem_l2NonnegCone {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u v : Lp ℝ 2 (volume.restrict Ω)} (hu : u ∈ l2NonnegCone Ω) (hv : v ∈ l2NonnegCone Ω) :
    u + v ∈ l2NonnegCone Ω := by
  rw [mem_l2NonnegCone_iff] at hu hv ⊢
  exact add_nonneg hu hv

/-- $L^2_+(\Omega)$ is closed under nonnegative scalar multiplication. -/
theorem smul_mem_l2NonnegCone {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} (hr : 0 ≤ r) {v : Lp ℝ 2 (volume.restrict Ω)} (hv : v ∈ l2NonnegCone Ω) :
    r • v ∈ l2NonnegCone Ω := by
  rw [mem_l2NonnegCone_iff_ae] at hv ⊢
  filter_upwards [Lp.coeFn_smul r v, hv] with x hsmul hx
  rw [hsmul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hr hx

/-- $L^2_+(\Omega)$ is a convex subset of $L^2(\Omega)$. -/
theorem convex_l2NonnegCone {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (l2NonnegCone Ω) := by
  intro u hu v hv a b ha hb _
  exact add_mem_l2NonnegCone (smul_mem_l2NonnegCone ha hu) (smul_mem_l2NonnegCone hb hv)

/-- $L^2_+(\Omega)$ is norm-closed in $L^2(\Omega)$. -/
theorem isClosed_l2NonnegCone {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (l2NonnegCone Ω) :=
  isClosed_Ici

end NonnegCone

/-! ### 2. Three-Dimensional Cross Product, Biot–Savart Coil Law, and Dipole Tensor -/

section CrossAndDipole

open scoped Matrix

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def crossEuclid3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

theorem crossEuclid3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := rfl

@[simp, grind =]
theorem ofLp_crossEuclid3 (u v : EuclideanSpace ℝ (Fin 3)) :
    (crossEuclid3 u v).ofLp = crossProduct u.ofLp v.ofLp := rfl

@[simp]
theorem crossEuclid3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : crossEuclid3 0 v = 0 := by
  ext i; simp

@[simp]
theorem crossEuclid3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : crossEuclid3 u 0 = 0 := by
  ext i; simp

@[simp]
theorem crossEuclid3_self (u : EuclideanSpace ℝ (Fin 3)) : crossEuclid3 u u = 0 := by
  ext i; simp [cross_self]

@[simp]
theorem crossEuclid3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 (u₁ + u₂) v = crossEuclid3 u₁ v + crossEuclid3 u₂ v := by
  ext i; simp

@[simp]
theorem crossEuclid3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 u (v₁ + v₂) = crossEuclid3 u v₁ + crossEuclid3 u v₂ := by
  ext i; simp

@[simp]
theorem crossEuclid3_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 (u₁ - u₂) v = crossEuclid3 u₁ v - crossEuclid3 u₂ v := by
  ext i; simp

@[simp]
theorem crossEuclid3_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 u (v₁ - v₂) = crossEuclid3 u v₁ - crossEuclid3 u v₂ := by
  ext i; simp

@[simp]
theorem crossEuclid3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 (c • u) v = c • crossEuclid3 u v := by
  ext i; simp

@[simp]
theorem crossEuclid3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 u (c • v) = c • crossEuclid3 u v := by
  ext i; simp

@[simp]
theorem crossEuclid3_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 (-u) v = -crossEuclid3 u v := by
  simpa using crossEuclid3_smul_left (-1) u v

@[simp]
theorem crossEuclid3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 u (-v) = -crossEuclid3 u v := by
  simpa using crossEuclid3_smul_right (-1) u v

/-- Antisymmetry of the 3D Euclidean cross product: `u × v = -(v × u)`. -/
theorem crossEuclid3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 u v = -crossEuclid3 v u := by
  ext i
  have h := congrFun (cross_anticomm v.ofLp u.ofLp) i
  simp only [Pi.neg_apply] at h
  simpa using h.symm

@[simp]
theorem inner_self_crossEuclid3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, crossEuclid3 u v⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

@[simp]
theorem inner_self_crossEuclid3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, crossEuclid3 u v⟫_ℝ = 0 := by
  rw [crossEuclid3_anticomm, inner_neg_right, inner_self_crossEuclid3_left, neg_zero]

/-- Vector triple product (BAC–CAB) identity on `EuclideanSpace ℝ (Fin 3)`:
`(u × v) × w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem crossEuclid3_crossEuclid3 (u v w : EuclideanSpace ℝ (Fin 3)) :
    crossEuclid3 (crossEuclid3 u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  ext i
  have h := congrFun (cross_cross_eq_smul_sub_smul u.ofLp v.ofLp w.ofLp) i
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h

/-- Lagrange's norm identity `‖u × v‖² = ‖u‖² ‖v‖² - ⟪u, v⟫²` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_crossEuclid3_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖crossEuclid3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  have hdot : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    intro x
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hdot, hdot, hdot, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_crossEuclid3, cross_dot_cross, dotProduct_comm v.ofLp u.ofLp]
  ring

/-- Submultiplicativity `‖u × v‖ ≤ ‖u‖ * ‖v‖` of `crossEuclid3`. -/
theorem norm_crossEuclid3_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖crossEuclid3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖crossEuclid3 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_crossEuclid3_sq, mul_pow]
    linarith [sq_nonneg ⟪u, v⟫_ℝ]
  nlinarith [norm_nonneg (crossEuclid3 u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Exact norm `‖u × v‖ = ‖u‖ * ‖v‖` when `u` and `v` are orthogonal. -/
theorem norm_crossEuclid3_of_ortho {u v : EuclideanSpace ℝ (Fin 3)} (h : ⟪u, v⟫_ℝ = 0) :
    ‖crossEuclid3 u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖crossEuclid3 u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_crossEuclid3_sq, h, mul_pow]; ring
  nlinarith [norm_nonneg (crossEuclid3 u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Biot–Savart magnetic field generated at `x` by an arclength-parametrized coil `γ` on `[0, L]`
carrying constant current `J`:
$$B_a(x) = \frac{\mu_0}{4\pi} J \int_0^L
  \frac{\gamma'(\tau) \times (x - \gamma(\tau))}{\|x - \gamma(\tau)\|^3} \, d\tau.$$ -/
def biotSavartCoilField (μ₀ J L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (μ₀ / (4 * Real.pi) * J) •
    ∫ τ in (0 : ℝ)..L, ‖x - γ τ‖ ^ (-3 : ℤ) • crossEuclid3 (deriv γ τ) (x - γ τ)

theorem biotSavartCoilField_def (μ₀ J L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    biotSavartCoilField μ₀ J L γ x =
      (μ₀ / (4 * Real.pi) * J) •
        ∫ τ in (0 : ℝ)..L, ‖x - γ τ‖ ^ (-3 : ℤ) • crossEuclid3 (deriv γ τ) (x - γ τ) :=
  rfl

@[grind =]
theorem biotSavartCoilField_apply (μ₀ J L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    biotSavartCoilField μ₀ J L γ x =
      (μ₀ / (4 * Real.pi) * J) •
        ∫ τ in (0 : ℝ)..L, ‖x - γ τ‖ ^ (-3 : ℤ) • crossEuclid3 (deriv γ τ) (x - γ τ) :=
  rfl

/-- General-$d$ magnetic dipole operator
$$D(z) = \frac{3 z z^\top}{\|z\|^5} - \frac{I}{\|z\|^3}$$
(with $D(0) = 0$), bridged directly to `(4 * Real.pi) • Electromagnetism.dipoleKernel z`. -/
def dipoleTensor {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (4 * Real.pi) • Electromagnetism.dipoleKernel z

theorem dipoleTensor_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    dipoleTensor z = (4 * Real.pi) • Electromagnetism.dipoleKernel z := rfl

/-- Bridge expressing `dipoleTensor z` as `(4 * Real.pi) • Electromagnetism.dipoleKernel z`. -/
theorem dipoleTensor_eq_smul_dipoleKernel {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    dipoleTensor z = (4 * Real.pi) • Electromagnetism.dipoleKernel z := rfl

@[simp, grind =]
theorem dipoleTensor_zero {d : ℕ} : dipoleTensor (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [dipoleTensor_def, Electromagnetism.dipoleKernel_zero, smul_zero]

/-- Explicit pointwise formula `dipoleTensor z α = (3 * ⟪z, α⟫_ℝ / ‖z‖ ^ 5) • z - (1 / ‖z‖ ^ 3)
• α` valid for all `z`. -/
theorem dipoleTensor_apply {d : ℕ} (z α : EuclideanSpace ℝ (Fin d)) :
    dipoleTensor z α = (3 * ⟪z, α⟫_ℝ / ‖z‖ ^ 5) • z - (1 / ‖z‖ ^ 3) • α := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hpi : 4 * Real.pi ≠ 0 := by positivity
    rw [dipoleTensor_def, smul_apply,
      Electromagnetism.dipoleKernel_apply, smul_sub]
    have h1 : (4 * Real.pi) • (-(4 * Real.pi * ‖z‖ ^ 3)⁻¹ • α) = (-(1 / ‖z‖ ^ 3)) • α := by
      rw [smul_smul]; congr 1; field_simp [hpi, hnorm]
    have h2 : (4 * Real.pi) • (-(4 * Real.pi * ‖z‖ ^ 3)⁻¹ •
        ((3 * (⟪z, α⟫_ℝ / ‖z‖ ^ 2)) • z)) = (-(3 * ⟪z, α⟫_ℝ / ‖z‖ ^ 5)) • z := by
      rw [smul_smul, smul_smul]; congr 1; field_simp [hpi, hnorm]
    rw [smul_sub]
    rw [h1, h2, neg_smul, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

/-- Explicit pointwise formula for `dipoleTensor z α` at every nonzero displacement `z ≠ 0`. -/
theorem dipoleTensor_apply_of_ne_zero {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (_hz : z ≠ 0)
    (α : EuclideanSpace ℝ (Fin d)) :
    dipoleTensor z α = (3 * ⟪z, α⟫_ℝ / ‖z‖ ^ 5) • z - (1 / ‖z‖ ^ 3) • α :=
  dipoleTensor_apply z α

/-- Symmetry of `dipoleTensor z` with respect to the Euclidean inner product. -/
theorem inner_dipoleTensor_symm {d : ℕ} (z σ α : EuclideanSpace ℝ (Fin d)) :
    ⟪σ, dipoleTensor z α⟫_ℝ = ⟪α, dipoleTensor z σ⟫_ℝ := by
  rw [dipoleTensor_def, smul_apply, smul_apply,
    inner_smul_right, inner_smul_right, Electromagnetism.inner_dipoleKernel_symm,
    real_inner_comm]

@[simp]
theorem dipoleTensor_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    dipoleTensor (-z) = dipoleTensor z := by
  rw [dipoleTensor_def, dipoleTensor_def, Electromagnetism.dipoleKernel_neg]

/-- Positive homogeneity of degree `-3` of `dipoleTensor`:
`dipoleTensor (c • z) = c⁻¹ ^ 3 • dipoleTensor z` for `0 < c`. -/
theorem dipoleTensor_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin d)) :
    dipoleTensor (c • z) = c⁻¹ ^ 3 • dipoleTensor z := by
  rw [dipoleTensor_def, dipoleTensor_def, Electromagnetism.dipoleKernel_smul_pos hc,
    inv_pow, smul_comm]

/-- Uniform operator-norm bound `‖dipoleTensor z‖ ≤ 2 / ‖z‖ ^ 3`, derived from
`Electromagnetism.norm_dipoleKernel_le`. -/
theorem norm_dipoleTensor_le {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖dipoleTensor z‖ ≤ 2 / ‖z‖ ^ 3 := by
  rw [dipoleTensor_def, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * Real.pi)]
  calc
    4 * Real.pi * ‖Electromagnetism.dipoleKernel z‖
        ≤ 4 * Real.pi * (2 / (4 * Real.pi * ‖z‖ ^ 3)) := by
          gcongr; exact Electromagnetism.norm_dipoleKernel_le z
    _ = 2 / ‖z‖ ^ 3 := by
          have hpi : 4 * Real.pi ≠ 0 := by positivity
          by_cases hz : ‖z‖ = 0
          · simp [hz]
          · field_simp [hpi, hz]

/-- Pointwise norm bound `‖dipoleTensor z α‖ ≤ 2 * ‖α‖ / ‖z‖ ^ 3`. -/
theorem norm_dipoleTensor_apply_le {d : ℕ} (z α : EuclideanSpace ℝ (Fin d)) :
    ‖dipoleTensor z α‖ ≤ 2 * ‖α‖ / ‖z‖ ^ 3 := by
  calc
    ‖dipoleTensor z α‖ ≤ ‖dipoleTensor z‖ * ‖α‖ := ContinuousLinearMap.le_opNorm _ α
    _ ≤ (2 / ‖z‖ ^ 3) * ‖α‖ := by gcongr; exact norm_dipoleTensor_le z
    _ = 2 * ‖α‖ / ‖z‖ ^ 3 := by ring

/-- Smoothness `ContDiffAt ℝ n dipoleTensor z` (in particular `n = ⊤`) at every `z ≠ 0`,
derived from `Electromagnetism.contDiffAt_dipoleKernel`. -/
theorem contDiffAt_dipoleTensor {d : ℕ} {n : WithTop ℕ∞} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ≠ 0) :
    ContDiffAt ℝ n (dipoleTensor (d := d)) z := by
  have hfun : (dipoleTensor (d := d)) = fun y ↦ (4 * Real.pi) • Electromagnetism.dipoleKernel y :=
    rfl
  rw [hfun]
  exact (Electromagnetism.contDiffAt_dipoleKernel hz).const_smul (4 * Real.pi)

end CrossAndDipole

/-! ### 3. Circular-Loop Parametrization and Dipole Asymptotic Expansion -/

section CircularLoopDipole

/-- Arclength-parametrized circular coil loop of radius `ρ` centered at `a` in the plane spanned
by orthonormal vectors `e₁, e₂`, with traversal orientation `orient` (`orient ^ 2 = 1`):
$$\gamma_a(\tau) = a + \rho \cos(\tau/\rho) e_1 + \mathrm{orient} \cdot \rho \sin(\tau/\rho) e_2.$$
-/
def circularCoilLoop (a : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient : ℝ) (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a + (ρ * Real.cos (τ / ρ)) • e₁ + (orient * ρ * Real.sin (τ / ρ)) • e₂

theorem circularCoilLoop_def (a : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient : ℝ) (τ : ℝ) :
    circularCoilLoop a ρ e₁ e₂ orient τ =
      a + (ρ * Real.cos (τ / ρ)) • e₁ + (orient * ρ * Real.sin (τ / ρ)) • e₂ := rfl

@[grind =]
theorem circularCoilLoop_apply (a : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient : ℝ) (τ : ℝ) :
    circularCoilLoop a ρ e₁ e₂ orient τ =
      a + (ρ * Real.cos (τ / ρ)) • e₁ + (orient * ρ * Real.sin (τ / ρ)) • e₂ := rfl

/-- Closure of `circularCoilLoop` over one full period `L = 2 * π * ρ` (`ρ ≠ 0`). -/
theorem circularCoilLoop_two_pi_mul (a : EuclideanSpace ℝ (Fin 3)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient : ℝ) :
    circularCoilLoop a ρ e₁ e₂ orient (2 * Real.pi * ρ) = circularCoilLoop a ρ e₁ e₂ orient 0 := by
  simp [circularCoilLoop_def, mul_div_cancel_right₀ _ hρ]

private def loopUnit (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos θ • e₁ + (orient * Real.sin θ) • e₂

private def loopTang (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (-Real.sin θ) • e₁ + (orient * Real.cos θ) • e₂

private lemma circularCoilLoop_eq_loopUnit (a : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient τ : ℝ) :
    circularCoilLoop a ρ e₁ e₂ orient τ = a + ρ • loopUnit e₁ e₂ orient (τ / ρ) := by
  simp only [circularCoilLoop_def, loopUnit, smul_add, smul_smul, add_assoc]
  congr 2; rw [show orient * ρ * Real.sin (τ / ρ) = ρ * (orient * Real.sin (τ / ρ)) by ring]

/-- Derivative of `circularCoilLoop` for `ρ ≠ 0`. -/
theorem hasDerivAt_circularCoilLoop (a : EuclideanSpace ℝ (Fin 3)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient τ : ℝ) :
    HasDerivAt (circularCoilLoop a ρ e₁ e₂ orient)
      ((-Real.sin (τ / ρ)) • e₁ + (orient * Real.cos (τ / ρ)) • e₂) τ := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / ρ) (1 / ρ) τ := by
    simpa using (hasDerivAt_id τ).div_const ρ
  have hc : HasDerivAt (fun t : ℝ ↦ ρ * Real.cos (t / ρ)) (-Real.sin (τ / ρ)) τ := by
    have h1 := ((Real.hasDerivAt_cos (τ / ρ)).comp τ hdiv).const_mul ρ
    have hval : ρ * (-Real.sin (τ / ρ) * (1 / ρ)) = -Real.sin (τ / ρ) := by field_simp [hρ]
    exact hval ▸ h1
  have hs : HasDerivAt (fun t : ℝ ↦ orient * ρ * Real.sin (t / ρ))
      (orient * Real.cos (τ / ρ)) τ := by
    have h1 := ((Real.hasDerivAt_sin (τ / ρ)).comp τ hdiv).const_mul (orient * ρ)
    have hval : orient * ρ * (Real.cos (τ / ρ) * (1 / ρ)) = orient * Real.cos (τ / ρ) := by
      field_simp [hρ]
    have hfun : (fun t : ℝ ↦ orient * ρ * Real.sin (t / ρ)) =
        fun t : ℝ ↦ (orient * ρ) * (Real.sin ∘ fun x ↦ x / ρ) t := rfl
    rw [hfun]
    exact hval ▸ h1
  have hsum : HasDerivAt
      (fun t : ℝ ↦ a + (ρ * Real.cos (t / ρ)) • e₁ + (orient * ρ * Real.sin (t / ρ)) • e₂)
      (0 + (-Real.sin (τ / ρ)) • e₁ + (orient * Real.cos (τ / ρ)) • e₂) τ :=
    ((hasDerivAt_const τ a).add (hc.smul_const e₁)).add (hs.smul_const e₂)
  rw [zero_add] at hsum
  exact hsum.congr_of_eventuallyEq (.of_forall fun t ↦ circularCoilLoop_def a ρ e₁ e₂ orient t)

/-- Explicit tangent formula `deriv (circularCoilLoop ...) τ` for `ρ ≠ 0`. -/
theorem deriv_circularCoilLoop (a : EuclideanSpace ℝ (Fin 3)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient τ : ℝ) :
    deriv (circularCoilLoop a ρ e₁ e₂ orient) τ =
      (-Real.sin (τ / ρ)) • e₁ + (orient * Real.cos (τ / ρ)) • e₂ :=
  (hasDerivAt_circularCoilLoop a hρ e₁ e₂ orient τ).deriv

private lemma norm_linComb_ortho {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (p q : ℝ) :
    ‖p • e₁ + q • e₂‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, horth,
    he₁, he₂, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [mul_one, mul_zero, RCLike.conj_to_real]
  rw [sq_abs, sq_abs]
  ring

/-- Arclength (unit-speed) property `‖deriv (circularCoilLoop ...) τ‖ = 1` for `ρ ≠ 0` and an
orthonormal pair `(e₁, e₂)` with `orient ^ 2 = 1`. -/
theorem norm_deriv_circularCoilLoop (a : EuclideanSpace ℝ (Fin 3)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} {orient : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (horient : orient ^ 2 = 1)
    (τ : ℝ) :
    ‖deriv (circularCoilLoop a ρ e₁ e₂ orient) τ‖ = 1 := by
  rw [deriv_circularCoilLoop a hρ e₁ e₂ orient τ]
  have hsq : ‖(-Real.sin (τ / ρ)) • e₁ + (orient * Real.cos (τ / ρ)) • e₂‖ ^ 2 = 1 := by
    rw [norm_linComb_ortho he₁ he₂ horth]
    calc (-Real.sin (τ / ρ)) ^ 2 + (orient * Real.cos (τ / ρ)) ^ 2
        = Real.sin (τ / ρ) ^ 2 + orient ^ 2 * Real.cos (τ / ρ) ^ 2 := by ring
      _ = 1 := by rw [horient, one_mul, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg ((-Real.sin (τ / ρ)) • e₁ + (orient * Real.cos (τ / ρ)) • e₂)]

private lemma norm_loopUnit {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} {orient : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (horient : orient ^ 2 = 1)
    (θ : ℝ) :
    ‖loopUnit e₁ e₂ orient θ‖ = 1 := by
  have hsq : ‖loopUnit e₁ e₂ orient θ‖ ^ 2 = 1 := by
    rw [loopUnit, norm_linComb_ortho he₁ he₂ horth]
    calc Real.cos θ ^ 2 + (orient * Real.sin θ) ^ 2
        = Real.cos θ ^ 2 + orient ^ 2 * Real.sin θ ^ 2 := by ring
      _ = 1 := by rw [horient, one_mul, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (loopUnit e₁ e₂ orient θ)]

private lemma norm_loopTang {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} {orient : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (horient : orient ^ 2 = 1)
    (θ : ℝ) :
    ‖loopTang e₁ e₂ orient θ‖ = 1 := by
  have hsq : ‖loopTang e₁ e₂ orient θ‖ ^ 2 = 1 := by
    rw [loopTang, norm_linComb_ortho he₁ he₂ horth]
    calc (-Real.sin θ) ^ 2 + (orient * Real.cos θ) ^ 2
        = Real.sin θ ^ 2 + orient ^ 2 * Real.cos θ ^ 2 := by ring
      _ = 1 := by rw [horient, one_mul, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (loopTang e₁ e₂ orient θ)]

private lemma loopUnit_add_pi (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient θ : ℝ) :
    loopUnit e₁ e₂ orient (θ + Real.pi) = -loopUnit e₁ e₂ orient θ := by
  simp only [loopUnit, Real.cos_add_pi, Real.sin_add_pi, mul_neg, neg_smul, neg_add_rev]
  abel

private lemma loopTang_add_pi (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient θ : ℝ) :
    loopTang e₁ e₂ orient (θ + Real.pi) = -loopTang e₁ e₂ orient θ := by
  simp only [loopTang, Real.cos_add_pi, Real.sin_add_pi, neg_neg, mul_neg, neg_smul]
  module

private lemma loopUnit_periodic (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient : ℝ) :
    Function.Periodic (loopUnit e₁ e₂ orient) (2 * Real.pi) := fun θ ↦ by
  simp [loopUnit, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma loopTang_periodic (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient : ℝ) :
    Function.Periodic (loopTang e₁ e₂ orient) (2 * Real.pi) := fun θ ↦ by
  simp [loopTang, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma crossEuclid3_loopTang_loopUnit (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient θ : ℝ) :
    crossEuclid3 (loopTang e₁ e₂ orient θ) (loopUnit e₁ e₂ orient θ) =
      (-orient) • crossEuclid3 e₁ e₂ := by
  simp only [loopTang, loopUnit, crossEuclid3_add_left, crossEuclid3_add_right,
    crossEuclid3_smul_left, crossEuclid3_smul_right, crossEuclid3_self, smul_zero, zero_add,
    add_zero, smul_smul]
  rw [crossEuclid3_anticomm e₂ e₁, smul_neg, ← neg_smul, ← add_smul]
  congr 1
  have hcs := Real.sin_sq_add_cos_sq θ
  calc -(Real.cos θ * (orient * Real.cos θ)) + orient * Real.sin θ * -Real.sin θ
      = -orient * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = -orient := by rw [hcs, mul_one]

private lemma integral_sin_mul_cos_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos θ = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2 / 2) (Real.sin θ * Real.cos θ) θ := fun θ _ ↦ by
    have h1 := ((Real.hasDerivAt_sin θ).pow 2).div_const 2
    have hval : (2 : ℝ) * Real.sin θ ^ (2 - 1) * Real.cos θ / 2 = Real.sin θ * Real.cos θ := by
      ring
    exact hval ▸ h1
  have hint : IntervalIntegrable (fun θ ↦ Real.sin θ * Real.cos θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

private lemma integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ t / 2 + Real.sin (2 * t) / 4) (Real.cos θ ^ 2) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ := by
      have h3' := ((Real.hasDerivAt_sin (2 * θ)).comp θ h2).div_const 4
      have hfun : (fun t : ℝ ↦ Real.sin (2 * t) / 4) =
          fun y ↦ (Real.sin ∘ fun t ↦ 2 * t) y / 4 := rfl
      have hval : Real.cos (2 * θ) * 2 / 4 = Real.cos (2 * θ) / 2 := by ring
      rwa [← hfun, hval] at h3'
    convert h1.add h3 using 1
    have hcos := Real.cos_two_mul θ
    linarith
  have hint : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  rw [hsin]
  simp

private lemma integral_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  have heq : (fun θ : ℝ ↦ Real.sin θ ^ 2) = fun θ ↦ 1 - Real.cos θ ^ 2 := by
    ext θ; linarith [Real.sin_sq_add_cos_sq θ]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
    integral_cos_sq_two_pi]
  simp only [sub_zero, smul_eq_mul, mul_one]
  ring

private lemma integral_inner_loopUnit_smul_loopTang (e₁ e₂ z : EuclideanSpace ℝ (Fin 3))
    {orient : ℝ} (_horient : orient ^ 2 = 1) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪z, loopUnit e₁ e₂ orient θ⟫_ℝ • loopTang e₁ e₂ orient θ) =
      (orient * Real.pi) • crossEuclid3 (crossEuclid3 e₁ e₂) z := by
  let v₁ : EuclideanSpace ℝ (Fin 3) := (-⟪z, e₁⟫_ℝ) • e₁ + (orient ^ 2 * ⟪z, e₂⟫_ℝ) • e₂
  let v₂ : EuclideanSpace ℝ (Fin 3) := (orient * ⟪z, e₁⟫_ℝ) • e₂
  let v₃ : EuclideanSpace ℝ (Fin 3) := (-orient * ⟪z, e₂⟫_ℝ) • e₁
  have hfun : (fun θ : ℝ ↦ ⟪z, loopUnit e₁ e₂ orient θ⟫_ℝ • loopTang e₁ e₂ orient θ) =
      fun θ ↦ (Real.sin θ * Real.cos θ) • v₁ + (Real.cos θ ^ 2) • v₂ + (Real.sin θ ^ 2) • v₃ := by
    ext θ
    simp only [v₁, v₂, v₃, loopUnit, loopTang, inner_add_right, inner_smul_right, smul_add,
      smul_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul]
    ring
  have hi1 : IntervalIntegrable (fun θ ↦ (Real.sin θ * Real.cos θ) • v₁) volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.mul Real.continuous_cos).smul continuous_const).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ (Real.cos θ ^ 2) • v₂) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).smul continuous_const).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ ↦ (Real.sin θ ^ 2) • v₃) volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.pow 2).smul continuous_const).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, integral_sin_mul_cos_two_pi, integral_cos_sq_two_pi,
    integral_sin_sq_two_pi, zero_smul, zero_add]
  rw [crossEuclid3_crossEuclid3]
  dsimp only [v₂, v₃]
  rw [real_inner_comm z e₁, real_inner_comm z e₂]
  module

private lemma inv_cube_antipodal_core {s c a b : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (hc : |c| ≤ 1) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab_lo : 1 - s ^ 2 ≤ a * b) (hab_hi : a * b ≤ 1 + s ^ 2)
    (hapb_lo : 2 ≤ a + b) (hapb_hi : a + b ≤ 2 + s ^ 2)
    (ha2b2 : a ^ 2 + b ^ 2 = 2 + 2 * s ^ 2)
    (hba : (b - a) * (a + b) = 4 * s * c) :
    |(a ^ 3)⁻¹ + (b ^ 3)⁻¹ - 2| ≤ 68 * s ^ 2 ∧
      |(a ^ 3)⁻¹ - (b ^ 3)⁻¹ - 6 * s * c| ≤ 120 * s ^ 3 := by
  let u : ℝ := a + b - 2
  let v : ℝ := a * b - 1
  have hs2_le : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hu_nonneg : 0 ≤ u := by simp only [u]; linarith
  have hu_le : u ≤ s ^ 2 := by simp only [u]; linarith
  have hv_abs : |v| ≤ s ^ 2 := by
    simp only [v]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hab_ge : 3 / 4 ≤ a * b := by linarith
  have hab3_ge : 1 / 4 ≤ (a * b) ^ 3 := by
    have h27 : (3 / 4 : ℝ) ^ 3 ≤ (a * b) ^ 3 := pow_le_pow_left₀ (by norm_num) hab_ge 3
    linarith
  have ha3_ne : a ^ 3 ≠ 0 := pow_ne_zero 3 ha0.ne'
  have hb3_ne : b ^ 3 ≠ 0 := pow_ne_zero 3 hb0.ne'
  have hapb_ne : a + b ≠ 0 := by linarith
  have hv2 : v ^ 2 ≤ (1 / 4) * s ^ 2 := by
    have h : |v| * |v| ≤ s ^ 2 * (1 / 4) :=
      mul_le_mul hv_abs (hv_abs.trans hs2_le) (abs_nonneg v) (sq_nonneg s)
    rw [← sq, sq_abs] at h
    linarith
  have hv3 : |v ^ 3| ≤ (1 / 16) * s ^ 2 := by
    rw [show v ^ 3 = v ^ 2 * v by ring, abs_mul, abs_of_nonneg (sq_nonneg v)]
    calc v ^ 2 * |v| ≤ ((1 / 4) * s ^ 2) * (1 / 4) :=
          mul_le_mul hv2 (hv_abs.trans hs2_le) (abs_nonneg v) (by positivity)
      _ = (1 / 16) * s ^ 2 := by ring
  have huv : |u * v| ≤ (1 / 4) * s ^ 2 := by
    rw [abs_mul, abs_of_nonneg hu_nonneg]
    calc u * |v| ≤ s ^ 2 * (1 / 4) :=
          mul_le_mul hu_le (hv_abs.trans hs2_le) (abs_nonneg v) (sq_nonneg s)
      _ = (1 / 4) * s ^ 2 := by ring
  have hus2 : u * s ^ 2 ≤ (1 / 4) * s ^ 2 := by
    have h : u * s ^ 2 ≤ s ^ 2 * (1 / 4) :=
      mul_le_mul hu_le hs2_le (sq_nonneg s) (sq_nonneg s)
    linarith
  have hv_bnd := abs_le.mp hv_abs
  have hv3_bnd := abs_le.mp hv3
  have huv_bnd := abs_le.mp huv
  have hs2_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
  have hv2_nonneg : 0 ≤ v ^ 2 := sq_nonneg v
  constructor
  · have hid1 : (a ^ 3)⁻¹ + (b ^ 3)⁻¹ - 2 =
        (4 * s ^ 2 - 8 * v + u + 2 * u * s ^ 2 - u * v - 6 * v ^ 2 - 2 * v ^ 3) / (a * b) ^ 3 := by
      have hnum : b ^ 3 + a ^ 3 - 2 * a ^ 3 * b ^ 3 =
          4 * s ^ 2 - 8 * v + u + 2 * u * s ^ 2 - u * v - 6 * v ^ 2 - 2 * v ^ 3 := by
        have hsum3 : b ^ 3 + a ^ 3 = (a + b) * (a ^ 2 + b ^ 2 - a * b) := by ring
        have hu_def : a + b = 2 + u := by simp [u]
        have hv_def : a * b = 1 + v := by simp [v]
        have hab3 : a ^ 3 * b ^ 3 = (a * b) ^ 3 := (mul_pow a b 3).symm
        calc b ^ 3 + a ^ 3 - 2 * a ^ 3 * b ^ 3
            = b ^ 3 + a ^ 3 - 2 * (a ^ 3 * b ^ 3) := by ring
          _ = (a + b) * (a ^ 2 + b ^ 2 - a * b) - 2 * (a * b) ^ 3 := by rw [hsum3, hab3]
          _ = (2 + u) * (2 + 2 * s ^ 2 - (1 + v)) - 2 * (1 + v) ^ 3 := by
              rw [ha2b2, hu_def, hv_def]
          _ = 4 * s ^ 2 - 8 * v + u + 2 * u * s ^ 2 - u * v - 6 * v ^ 2 - 2 * v ^ 3 := by ring
      field_simp [ha3_ne, hb3_ne]
      linarith [hnum]
    have hnum_le :
        |4 * s ^ 2 - 8 * v + u + 2 * u * s ^ 2 - u * v - 6 * v ^ 2 - 2 * v ^ 3| ≤ 17 * s ^ 2 := by
      have hup_s : 4 * s ^ 2 - 8 * v + u + 2 * u * s ^ 2 - u * v - 6 * v ^ 2 - 2 * v ^ 3 ≤
          17 * s ^ 2 := by
        linarith [hv_bnd.1, hv_bnd.2, hv3_bnd.1, hv3_bnd.2, huv_bnd.1, huv_bnd.2,
          hu_nonneg, hu_le, hv2, hus2, hs2_nonneg, hv2_nonneg]
      have hlo_s : -(17 * s ^ 2) ≤
          4 * s ^ 2 - 8 * v + u + 2 * u * s ^ 2 - u * v - 6 * v ^ 2 - 2 * v ^ 3 := by
        have h6v2 : 6 * v ^ 2 ≤ 3 / 2 * s ^ 2 := by linarith
        have h2us2 : 0 ≤ 2 * u * s ^ 2 := mul_nonneg (by linarith) hs2_nonneg
        have hlhs : 4 * s ^ 2 - 8 * s ^ 2 + 0 + 0 - 1 / 4 * s ^ 2 - 3 / 2 * s ^ 2 -
            2 * (1 / 16 * s ^ 2) ≤
            4 * s ^ 2 - 8 * v + u + 2 * u * s ^ 2 - u * v - 6 * v ^ 2 - 2 * v ^ 3 := by
          linarith [hv_bnd.2, hv3_bnd.2, huv_bnd.2, hu_nonneg, h6v2, h2us2]
        linarith [hs2_nonneg]
      exact abs_le.mpr ⟨hlo_s, hup_s⟩
    rw [hid1, abs_div, abs_of_pos (by linarith : 0 < (a * b) ^ 3)]
    calc |4 * s ^ 2 - 8 * v + u + 2 * u * s ^ 2 - u * v - 6 * v ^ 2 - 2 * v ^ 3| / (a * b) ^ 3
        ≤ (17 * s ^ 2) / (1 / 4) := div_le_div₀ (by positivity) hnum_le (by norm_num) hab3_ge
      _ = 68 * s ^ 2 := by ring
  · have hid2 : (a ^ 3)⁻¹ - (b ^ 3)⁻¹ - 6 * s * c =
        (2 * s * c) *
          (4 * s ^ 2 - 16 * v - 3 * u - 9 * u * v - 18 * v ^ 2 - 9 * u * v ^ 2 -
            6 * v ^ 3 - 3 * u * v ^ 3) / ((a + b) * (a * b) ^ 3) := by
      have hb3a3 : (b ^ 3 - a ^ 3) * (a + b) = 4 * s * c * (2 + 2 * s ^ 2 + a * b) := by
        calc (b ^ 3 - a ^ 3) * (a + b)
            = ((b - a) * (a + b)) * (a ^ 2 + b ^ 2 + a * b) := by ring
          _ = 4 * s * c * (2 + 2 * s ^ 2 + a * b) := by rw [hba, ha2b2]
      have hpoly :
          4 * s * c * (2 + 2 * s ^ 2 + a * b) - 6 * s * c * (a + b) * (a * b) ^ 3 =
            (2 * s * c) *
              (4 * s ^ 2 - 16 * v - 3 * u - 9 * u * v - 18 * v ^ 2 - 9 * u * v ^ 2 -
                6 * v ^ 3 - 3 * u * v ^ 3) := by
        have hu_def : a + b = 2 + u := by simp [u]
        have hv_def : a * b = 1 + v := by simp [v]
        rw [hu_def, hv_def]; ring
      have hab3 : a ^ 3 * b ^ 3 = (a * b) ^ 3 := (mul_pow a b 3).symm
      field_simp [ha3_ne, hb3_ne, hapb_ne]
      calc (b ^ 3 - a ^ 3 - a ^ 3 * b ^ 3 * 6 * s * c) * (a + b)
          = (b ^ 3 - a ^ 3) * (a + b) - 6 * s * c * (a + b) * (a ^ 3 * b ^ 3) := by ring
        _ = (b ^ 3 - a ^ 3) * (a + b) - 6 * s * c * (a + b) * (a * b) ^ 3 := by rw [hab3]
        _ = 4 * s * c * (2 + 2 * s ^ 2 + a * b) - 6 * s * c * (a + b) * (a * b) ^ 3 := by
              rw [hb3a3]
        _ = (2 * s * c) *
              (4 * s ^ 2 - 16 * v - 3 * u - 9 * u * v - 18 * v ^ 2 - 9 * u * v ^ 2 -
                6 * v ^ 3 - 3 * u * v ^ 3) := hpoly
        _ = s * c * 2 * (s ^ 2 * 4 - 16 * v - 3 * u - v * u * 9 - v ^ 2 * 18 - v ^ 2 * u * 9 -
              6 * v ^ 3 - v ^ 3 * 3 * u) := by ring
    have huv2 : u * v ^ 2 ≤ (1 / 16) * s ^ 2 := by
      calc u * v ^ 2 ≤ (1 / 4) * ((1 / 4) * s ^ 2) :=
            mul_le_mul (hu_le.trans hs2_le) hv2 (sq_nonneg v) (by positivity)
        _ = (1 / 16) * s ^ 2 := by ring
    have huv3 : |u * v ^ 3| ≤ (1 / 64) * s ^ 2 := by
      rw [abs_mul, abs_of_nonneg hu_nonneg]
      calc u * |v ^ 3| ≤ (1 / 4) * ((1 / 16) * s ^ 2) :=
            mul_le_mul (hu_le.trans hs2_le) hv3 (abs_nonneg _) (by positivity)
        _ = (1 / 64) * s ^ 2 := by ring
    have huv3_bnd := abs_le.mp huv3
    have huv2_nonneg : 0 ≤ u * v ^ 2 := mul_nonneg hu_nonneg hv2_nonneg
    have hnum2_le :
        |4 * s ^ 2 - 16 * v - 3 * u - 9 * u * v - 18 * v ^ 2 - 9 * u * v ^ 2 -
            6 * v ^ 3 - 3 * u * v ^ 3| ≤ 30 * s ^ 2 := by
      rw [abs_le]
      constructor
      · linarith [hv_bnd.1, hv_bnd.2, hv3_bnd.1, hv3_bnd.2, huv_bnd.1, huv_bnd.2,
          huv3_bnd.1, huv3_bnd.2, hu_nonneg, hu_le, hv2, huv2, hs2_nonneg, hv2_nonneg, huv2_nonneg]
      · linarith [hv_bnd.1, hv_bnd.2, hv3_bnd.1, hv3_bnd.2, huv_bnd.1, huv_bnd.2,
          huv3_bnd.1, huv3_bnd.2, hu_nonneg, hu_le, hv2, huv2, hs2_nonneg, hv2_nonneg, huv2_nonneg]
    have hden_ge : 1 / 2 ≤ (a + b) * (a * b) ^ 3 := by
      have h : (2 : ℝ) * (1 / 4) ≤ (a + b) * (a * b) ^ 3 :=
        mul_le_mul hapb_lo hab3_ge (by norm_num) (by linarith)
      linarith
    have h2sc_le : |2 * s * c| ≤ 2 * s := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hs0]
      calc 2 * s * |c| ≤ 2 * s * 1 := by gcongr
        _ = 2 * s := mul_one _
    have hden_pos : 0 < (a + b) * (a * b) ^ 3 := by positivity
    rw [hid2, abs_div, abs_mul, abs_of_pos hden_pos]
    calc |2 * s * c| *
            |4 * s ^ 2 - 16 * v - 3 * u - 9 * u * v - 18 * v ^ 2 - 9 * u * v ^ 2 -
                6 * v ^ 3 - 3 * u * v ^ 3| / ((a + b) * (a * b) ^ 3)
        ≤ ((2 * s) * (30 * s ^ 2)) / (1 / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul h2sc_le hnum2_le (abs_nonneg _) (by positivity)) (by norm_num) hden_ge
      _ = 120 * s ^ 3 := by ring

/-- Elementary algebraic remainder bounds for antipodal inverse-cube square roots:
for `0 ≤ s ≤ 1 / 2` and `|c| ≤ 1`, letting `a = √(1 - 2 s c + s²)` and `b = √(1 + 2 s c + s²)`,
both `|a⁻³ + b⁻³ - 2| ≤ 68 s²` and `|a⁻³ - b⁻³ - 6 s c| ≤ 120 s³`. -/
private lemma inv_cube_sqrt_antipodal_bounds {s c : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (hc : |c| ≤ 1) :
    |(Real.sqrt (1 - 2 * s * c + s ^ 2) ^ 3)⁻¹ +
        (Real.sqrt (1 + 2 * s * c + s ^ 2) ^ 3)⁻¹ - 2| ≤ 68 * s ^ 2 ∧
      |(Real.sqrt (1 - 2 * s * c + s ^ 2) ^ 3)⁻¹ -
        (Real.sqrt (1 + 2 * s * c + s ^ 2) ^ 3)⁻¹ - 6 * s * c| ≤ 120 * s ^ 3 := by
  have hc2 : c ^ 2 ≤ 1 := by
    have h := sq_le_sq.mpr (by simpa using hc : |c| ≤ |1|)
    simpa [sq_abs] using h
  have hqp_ge : 1 / 4 ≤ 1 - 2 * s * c + s ^ 2 := by
    have hcl : c ≤ 1 := (le_abs_self c).trans hc
    nlinarith [sq_nonneg (s - 1 / 2)]
  have hqm_ge : 1 / 4 ≤ 1 + 2 * s * c + s ^ 2 := by
    have hcl : -1 ≤ c := neg_le_of_abs_le hc
    nlinarith [sq_nonneg (s - 1 / 2)]
  set a := Real.sqrt (1 - 2 * s * c + s ^ 2)
  set b := Real.sqrt (1 + 2 * s * c + s ^ 2)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = 1 - 2 * s * c + s ^ 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = 1 + 2 * s * c + s ^ 2 := Real.sq_sqrt (by linarith)
  have hab_sq : (a * b) ^ 2 = (1 + s ^ 2) ^ 2 - 4 * s ^ 2 * c ^ 2 := by
    rw [mul_pow, ha2, hb2]; ring
  have hab_lo : 1 - s ^ 2 ≤ a * b := by
    have h1 : (1 - s ^ 2) ^ 2 ≤ (a * b) ^ 2 := by
      rw [hab_sq]; nlinarith [sq_nonneg s]
    exact le_of_sq_le_sq h1 (mul_nonneg ha0.le hb0.le)
  have hab_hi : a * b ≤ 1 + s ^ 2 := by
    have h1 : (a * b) ^ 2 ≤ (1 + s ^ 2) ^ 2 := by
      rw [hab_sq]; nlinarith [sq_nonneg (s * c)]
    exact le_of_sq_le_sq h1 (by positivity)
  have hapb_sq : (a + b) ^ 2 = 2 + 2 * s ^ 2 + 2 * (a * b) := by nlinarith [ha2, hb2]
  have hapb_lo : 2 ≤ a + b :=
    le_of_sq_le_sq (by linarith [hapb_sq, hab_lo] : (2 : ℝ) ^ 2 ≤ (a + b) ^ 2) (by linarith)
  have hapb_hi : a + b ≤ 2 + s ^ 2 := by
    have h1 : (a + b) ^ 2 ≤ (2 + s ^ 2) ^ 2 := by
      have hstep : 2 + 2 * s ^ 2 + 2 * (a * b) ≤ 2 + 2 * s ^ 2 + 2 * (1 + s ^ 2) := by linarith
      linarith [hapb_sq, sq_nonneg (s ^ 2)]
    exact le_of_sq_le_sq h1 (by positivity)
  have ha2b2 : a ^ 2 + b ^ 2 = 2 + 2 * s ^ 2 := by linarith [ha2, hb2]
  have hba : (b - a) * (a + b) = 4 * s * c := by nlinarith [ha2, hb2]
  exact inv_cube_antipodal_core hs0 hs hc ha0 hb0 hab_lo hab_hi hapb_lo hapb_hi ha2b2 hba

/-- Quantitative non-asymptotic circular-loop dipole approximation theorem: for any orthonormal
pair `e₁, e₂ ∈ ℝ³`, orientation `orient` with `orient ^ 2 = 1`, coil center `a`, evaluation
point `x ≠ a`, and loop radius `0 < ρ` satisfying `2 * ρ ≤ ‖x - a‖`, the Biot–Savart field of
`circularCoilLoop` agrees with the magnetic dipole field of moment `α = (π ρ² J) • (e₁ × e₂)` up
to `47 * |μ₀ * J| * (ρ ^ 4 / ‖x - a‖ ^ 5)`. -/
theorem norm_biotSavartCoilField_circularCoilLoop_sub_le
    (μ₀ J : ℝ) (a x e₁ e₂ : EuclideanSpace ℝ (Fin 3)) {orient ρ : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (horient : orient ^ 2 = 1)
    (hxa : x ≠ a) (hρ : 0 < ρ) (hρ_le : 2 * ρ ≤ ‖x - a‖) :
    ‖biotSavartCoilField μ₀ J (2 * Real.pi * ρ) (circularCoilLoop a ρ e₁ e₂ orient) x -
        orient • ((μ₀ / (4 * Real.pi)) •
          dipoleTensor (x - a) ((Real.pi * ρ ^ 2 * J) • crossEuclid3 e₁ e₂))‖ ≤
      47 * |μ₀ * J| * (ρ ^ 4 / ‖x - a‖ ^ 5) := by
  set z : EuclideanSpace ℝ (Fin 3) := x - a
  set R : ℝ := ‖z‖
  have hz : z ≠ 0 := sub_ne_zero.mpr hxa
  have hR_pos : 0 < R := norm_pos_iff.mpr hz
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  set ν : EuclideanSpace ℝ (Fin 3) := crossEuclid3 e₁ e₂
  have hν_norm : ‖ν‖ = 1 := by rw [norm_crossEuclid3_of_ortho horth, he₁, he₂, mul_one]
  set s : ℝ := ρ / R
  have hs_pos : 0 < s := div_pos hρ hR_pos
  have hs_le : s ≤ 1 / 2 := (div_le_div_iff₀ hR_pos (by norm_num)).mpr (by linarith)
  set u : ℝ → EuclideanSpace ℝ (Fin 3) := loopUnit e₁ e₂ orient
  set v : ℝ → EuclideanSpace ℝ (Fin 3) := loopTang e₁ e₂ orient
  have hzu_pos : ∀ θ : ℝ, 0 < ‖z - ρ • u θ‖ := fun θ ↦ by
    have htri : R - ρ * ‖u θ‖ ≤ ‖z - ρ • u θ‖ := by
      have h := norm_sub_norm_le z (ρ • u θ)
      rw [norm_smul, Real.norm_of_nonneg hρ.le] at h
      exact h
    rw [norm_loopUnit he₁ he₂ horth horient θ, mul_one] at htri
    linarith
  set g : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ ↦
    ρ • ‖z - ρ • u θ‖ ^ (-3 : ℤ) • crossEuclid3 (v θ) (z - ρ • u θ)
  have hg_cont : Continuous g := by
    have hv_c : Continuous v :=
      (Real.continuous_sin.neg.smul continuous_const).add
        ((continuous_const.mul Real.continuous_cos).smul continuous_const)
    have hu_c : Continuous u :=
      (Real.continuous_cos.smul continuous_const).add
        ((continuous_const.mul Real.continuous_sin).smul continuous_const)
    have hnorm_c : Continuous fun θ ↦ ‖z - ρ • u θ‖ :=
      Continuous.norm (continuous_const.sub (hu_c.const_smul ρ))
    have hzpow_c : Continuous fun θ ↦ ‖z - ρ • u θ‖ ^ (-3 : ℤ) :=
      hnorm_c.zpow₀ (-3) fun θ ↦ .inl (hzu_pos θ).ne'
    have hcr_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        crossEuclid3 p.1 p.2 := by
      have hcomp : (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          crossEuclid3 q.1 q.2) =
          WithLp.toLp 2 ∘
            (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
              ![q.1 1 * q.2 2 - q.1 2 * q.2 1,
                q.1 2 * q.2 0 - q.1 0 * q.2 2,
                q.1 0 * q.2 1 - q.1 1 * q.2 0]) ∘
            (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              (q.1.ofLp, q.2.ofLp)) := by
        ext q i
        fin_cases i <;> rfl
      rw [hcomp]
      refine (PiLp.continuous_toLp 2 _).comp (Continuous.comp ?_
        ((PiLp.continuous_ofLp 2 _).prodMap (PiLp.continuous_ofLp 2 _)))
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact ((continuous_apply 1).comp continuous_fst |>.mul
          ((continuous_apply 2).comp continuous_snd)).sub
          ((continuous_apply 2).comp continuous_fst |>.mul
          ((continuous_apply 1).comp continuous_snd))
      · exact ((continuous_apply 2).comp continuous_fst |>.mul
          ((continuous_apply 0).comp continuous_snd)).sub
          ((continuous_apply 0).comp continuous_fst |>.mul
          ((continuous_apply 2).comp continuous_snd))
      · exact ((continuous_apply 0).comp continuous_fst |>.mul
          ((continuous_apply 1).comp continuous_snd)).sub
          ((continuous_apply 1).comp continuous_fst |>.mul
          ((continuous_apply 0).comp continuous_snd))
    have hcr_full : Continuous fun θ ↦
        crossEuclid3 (v θ) (z - ρ • u θ) :=
      hcr_cont.comp (hv_c.prodMk (continuous_const.sub (hu_c.const_smul ρ)))
    exact (hzpow_c.smul hcr_full).const_smul ρ
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, u, v, (loopUnit_periodic e₁ e₂ orient) θ, (loopTang_periodic e₁ e₂ orient) θ]
  -- Change of variables τ = ρ * θ in Biot-Savart integral
  have hbs_eq :
      (∫ τ in (0 : ℝ)..(2 * Real.pi * ρ),
          ‖x - circularCoilLoop a ρ e₁ e₂ orient τ‖ ^ (-3 : ℤ) •
            crossEuclid3 (deriv (circularCoilLoop a ρ e₁ e₂ orient) τ)
              (x - circularCoilLoop a ρ e₁ e₂ orient τ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    have hintegrand : ∀ τ : ℝ,
        ‖x - circularCoilLoop a ρ e₁ e₂ orient τ‖ ^ (-3 : ℤ) •
            crossEuclid3 (deriv (circularCoilLoop a ρ e₁ e₂ orient) τ)
              (x - circularCoilLoop a ρ e₁ e₂ orient τ) =
          ρ⁻¹ • g (τ / ρ) := fun τ ↦ by
      have hsub : x - circularCoilLoop a ρ e₁ e₂ orient τ = z - ρ • u (τ / ρ) := by
        rw [circularCoilLoop_eq_loopUnit]; simp [z, u, sub_add_eq_sub_sub]
      rw [hsub, deriv_circularCoilLoop a hρ_ne e₁ e₂ orient τ]
      change ‖z - ρ • u (τ / ρ)‖ ^ (-3 : ℤ) •
          crossEuclid3 (v (τ / ρ)) (z - ρ • u (τ / ρ)) =
        ρ⁻¹ • (ρ • ‖z - ρ • u (τ / ρ)‖ ^ (-3 : ℤ) •
          crossEuclid3 (v (τ / ρ)) (z - ρ • u (τ / ρ)))
      rw [smul_smul, inv_mul_cancel₀ hρ_ne, one_smul]
    simp_rw [hintegrand]
    rw [intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_div (fun θ ↦ g θ) hρ_ne, smul_smul,
      inv_mul_cancel₀ hρ_ne, one_smul, zero_div, mul_div_cancel_right₀ _ hρ_ne]
  -- Antipodal averaging of g
  have hantip :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) • (g θ + g (θ + Real.pi)) := by
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      rw [intervalIntegral.integral_comp_add_right _ Real.pi, zero_add,
        show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring,
        hg_per.intervalIntegral_add_eq Real.pi 0, zero_add]
    have hsum_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + g (θ + Real.pi)) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) + ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi) :=
      intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _)
        ((hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    have hsmul_int :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) • (g θ + g (θ + Real.pi))) =
          (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + g (θ + Real.pi)) :=
      intervalIntegral.integral_smul (1 / 2 : ℝ) _
    rw [hsmul_int, hsum_int, hshift,
      ← two_smul ℝ (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ), smul_smul]
    norm_num
  -- Dipole target as an integral over [0, 2π]
  set d_int : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ ↦
    (ρ / (2 * R ^ 3)) •
      ((6 * s * (⟪z, u θ⟫_ℝ / R)) • crossEuclid3 (v θ) z + (2 * ρ * orient) • ν)
  have hd_cont : Continuous d_int := by
    have hv_c : Continuous v :=
      (Real.continuous_sin.neg.smul continuous_const).add
        ((continuous_const.mul Real.continuous_cos).smul continuous_const)
    have hu_c : Continuous u :=
      (Real.continuous_cos.smul continuous_const).add
        ((continuous_const.mul Real.continuous_sin).smul continuous_const)
    have hinner_c : Continuous fun θ ↦ ⟪z, u θ⟫_ℝ :=
      (innerSL ℝ z).continuous.comp hu_c
    have hcrz_c : Continuous fun θ ↦ crossEuclid3 (v θ) z := by
      have hlin : ∀ w : EuclideanSpace ℝ (Fin 3),
          crossEuclid3 w z =
            w.ofLp 0 • crossEuclid3 (EuclideanSpace.single 0 1) z +
            w.ofLp 1 • crossEuclid3 (EuclideanSpace.single 1 1) z +
            w.ofLp 2 • crossEuclid3 (EuclideanSpace.single 2 1) z := fun w ↦ by
        have hw : w = w.ofLp 0 • EuclideanSpace.single 0 1 +
            w.ofLp 1 • EuclideanSpace.single 1 1 +
            w.ofLp 2 • EuclideanSpace.single 2 1 := by
          ext i
          fin_cases i
          · change w.ofLp 0 = w.ofLp 0 * 1 + w.ofLp 1 * 0 + w.ofLp 2 * 0; ring
          · change w.ofLp 1 = w.ofLp 0 * 0 + w.ofLp 1 * 1 + w.ofLp 2 * 0; ring
          · change w.ofLp 2 = w.ofLp 0 * 0 + w.ofLp 1 * 0 + w.ofLp 2 * 1; ring
        conv_lhs => rw [hw]
        rw [crossEuclid3_add_left, crossEuclid3_add_left, crossEuclid3_smul_left,
          crossEuclid3_smul_left, crossEuclid3_smul_left]
      have hcrz_eq : (fun θ ↦ crossEuclid3 (v θ) z) = fun θ ↦
          (v θ).ofLp 0 • crossEuclid3 (EuclideanSpace.single 0 1) z +
          (v θ).ofLp 1 • crossEuclid3 (EuclideanSpace.single 1 1) z +
          (v θ).ofLp 2 • crossEuclid3 (EuclideanSpace.single 2 1) z :=
        funext fun θ ↦ hlin (v θ)
      rw [hcrz_eq]
      have hcoord : ∀ i : Fin 3, Continuous fun θ ↦ (v θ).ofLp i := fun i ↦
        (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hv_c)
      exact (((hcoord 0).smul continuous_const).add
        ((hcoord 1).smul continuous_const)).add ((hcoord 2).smul continuous_const)
    have hpart : Continuous fun θ ↦
        (6 * s * (⟪z, u θ⟫_ℝ / R)) • crossEuclid3 (v θ) z + (2 * ρ * orient) • ν :=
      (((hinner_c.div_const R).const_mul (6 * s)).smul hcrz_c).add continuous_const
    exact hpart.const_smul (ρ / (2 * R ^ 3))
  have hd_integral :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), d_int θ =
        orient • dipoleTensor z ((Real.pi * ρ ^ 2) • ν) := by
    have hcr_lin : ∀ θ : ℝ,
        (6 * s * (⟪z, u θ⟫_ℝ / R)) • crossEuclid3 (v θ) z =
          (6 * s / R) • crossEuclid3 (⟪z, u θ⟫_ℝ • v θ) z := fun θ ↦ by
      rw [crossEuclid3_smul_left, smul_smul]; congr 1; ring
    have hi_left : IntervalIntegrable
        (fun θ ↦ (6 * s * (⟪z, u θ⟫_ℝ / R)) • crossEuclid3 (v θ) z) volume 0 (2 * Real.pi) := by
      have hc1 : Continuous fun θ ↦
          (ρ / (2 * R ^ 3))⁻¹ • (d_int θ - (ρ / (2 * R ^ 3)) • (2 * ρ * orient) • ν) :=
        (hd_cont.sub continuous_const).const_smul (ρ / (2 * R ^ 3))⁻¹
      have heq1 : (fun θ ↦ (6 * s * (⟪z, u θ⟫_ℝ / R)) • crossEuclid3 (v θ) z) =
          fun θ ↦ (ρ / (2 * R ^ 3))⁻¹ • (d_int θ - (ρ / (2 * R ^ 3)) • (2 * ρ * orient) • ν) := by
        ext θ
        have hden_ne : ρ / (2 * R ^ 3) ≠ 0 := by positivity
        dsimp only [d_int]
        rw [smul_add, add_sub_cancel_right, inv_smul_smul₀ hden_ne]
      rw [heq1]
      exact hc1.intervalIntegrable _ _
    have hsplit_int :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), d_int θ =
          (ρ / (2 * R ^ 3)) •
            ((∫ θ in (0 : ℝ)..(2 * Real.pi),
                (6 * s * (⟪z, u θ⟫_ℝ / R)) • crossEuclid3 (v θ) z) +
              (2 * Real.pi) • ((2 * ρ * orient) • ν)) := by
      change (∫ θ in (0 : ℝ)..(2 * Real.pi), (ρ / (2 * R ^ 3)) •
          ((6 * s * (⟪z, u θ⟫_ℝ / R)) • crossEuclid3 (v θ) z + (2 * ρ * orient) • ν)) = _
      rw [intervalIntegral.integral_smul,
        intervalIntegral.integral_add hi_left intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero]
    rw [hsplit_int]
    -- Commute linear map `w ↦ crossEuclid3 w z` with integral
    let Lz : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.mkContinuous
        { toFun := fun w ↦ crossEuclid3 w z
          map_add' := fun w₁ w₂ ↦ crossEuclid3_add_left w₁ w₂ z
          map_smul' := fun r w ↦ crossEuclid3_smul_left r w z }
        ‖z‖ (fun w ↦ by rw [mul_comm]; exact norm_crossEuclid3_le w z)
    have hLz_int :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (6 * s * (⟪z, u θ⟫_ℝ / R)) • crossEuclid3 (v θ) z) =
          (6 * s / R) • crossEuclid3 ((orient * Real.pi) • crossEuclid3 ν z) z := by
      simp_rw [hcr_lin]
      rw [intervalIntegral.integral_smul]
      congr 1
      have hfu_cont : Continuous fun θ ↦ ⟪z, u θ⟫_ℝ • v θ := by
        have hv_c : Continuous v :=
          (Real.continuous_sin.neg.smul continuous_const).add
            ((continuous_const.mul Real.continuous_cos).smul continuous_const)
        have hu_c : Continuous u :=
          (Real.continuous_cos.smul continuous_const).add
            ((continuous_const.mul Real.continuous_sin).smul continuous_const)
        exact ((innerSL ℝ z).continuous.comp hu_c).smul hv_c
      have hcomm : (∫ θ in (0 : ℝ)..(2 * Real.pi), Lz (⟪z, u θ⟫_ℝ • v θ)) =
          Lz (∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪z, u θ⟫_ℝ • v θ) := by
        rw [intervalIntegral.integral_of_le (by positivity),
          intervalIntegral.integral_of_le (by positivity)]
        exact Lz.integral_comp_comm (hfu_cont.integrableOn_Ioc)
      change (∫ θ in (0 : ℝ)..(2 * Real.pi), Lz (⟪z, u θ⟫_ℝ • v θ)) =
        Lz ((orient * Real.pi) • crossEuclid3 ν z)
      rw [hcomm, integral_inner_loopUnit_smul_loopTang e₁ e₂ z horient]
    rw [hLz_int, crossEuclid3_smul_left, crossEuclid3_crossEuclid3 ν z z,
      real_inner_self_eq_norm_sq, show ‖z‖ = R from rfl]
    rw [dipoleTensor_apply, inner_smul_right, real_inner_comm z ν]
    simp only [smul_sub, smul_add, smul_smul]
    have hz_coeff :
        ρ / (2 * R ^ 3) * (6 * s / R * (orient * Real.pi * ⟪z, ν⟫_ℝ)) =
          orient * (3 * (Real.pi * ρ ^ 2 * ⟪z, ν⟫_ℝ) / R ^ 5) := by
      simp only [s]; field_simp [hR_ne]; ring
    have hν_coeff :
        -(ρ / (2 * R ^ 3) * (6 * s / R * (orient * Real.pi * R ^ 2))) +
            ρ / (2 * R ^ 3) * (2 * Real.pi * (2 * ρ * orient)) =
          -(orient * (1 / R ^ 3 * (Real.pi * ρ ^ 2))) := by
      simp only [s]; field_simp [hR_ne]; ring
    calc (ρ / (2 * R ^ 3) * (6 * s / R * (orient * Real.pi * ⟪z, ν⟫_ℝ))) • z -
            (ρ / (2 * R ^ 3) * (6 * s / R * (orient * Real.pi * R ^ 2))) • ν +
            (ρ / (2 * R ^ 3) * (2 * Real.pi * (2 * ρ * orient))) • ν
        = (ρ / (2 * R ^ 3) * (6 * s / R * (orient * Real.pi * ⟪z, ν⟫_ℝ))) • z +
            (-(ρ / (2 * R ^ 3) * (6 * s / R * (orient * Real.pi * R ^ 2))) +
              ρ / (2 * R ^ 3) * (2 * Real.pi * (2 * ρ * orient))) • ν := by module
      _ = (orient * (3 * (Real.pi * ρ ^ 2 * ⟪z, ν⟫_ℝ) / ‖z‖ ^ 5)) • z -
            (orient * (1 / ‖z‖ ^ 3 * (Real.pi * ρ ^ 2))) • ν := by
            change _ = (orient * (3 * (Real.pi * ρ ^ 2 * ⟪z, ν⟫_ℝ) / R ^ 5)) • z -
              (orient * (1 / R ^ 3 * (Real.pi * ρ ^ 2))) • ν
            rw [hz_coeff, hν_coeff, neg_smul, ← sub_eq_add_neg]
  -- Pointwise remainder bound on [0, 2π]
  have hrem_pt : ∀ θ : ℝ,
      ‖(1 / 2 : ℝ) • (g θ + g (θ + Real.pi)) - d_int θ‖ ≤ 94 * (ρ ^ 4 / R ^ 5) := fun θ ↦ by
    set c : ℝ := ⟪z, u θ⟫_ℝ / R
    have hc_le : |c| ≤ 1 := by
      rw [abs_div, abs_of_pos hR_pos]
      refine (div_le_one hR_pos).mpr ?_
      calc |⟪z, u θ⟫_ℝ| ≤ ‖z‖ * ‖u θ‖ := abs_real_inner_le_norm z (u θ)
        _ = R * 1 := by rw [norm_loopUnit he₁ he₂ horth horient θ]
        _ = R := mul_one R
    have hnorm_p : ‖z - ρ • u θ‖ = R * Real.sqrt (1 - 2 * s * c + s ^ 2) := by
      have hsq : ‖z - ρ • u θ‖ ^ 2 = R ^ 2 * (1 - 2 * s * c + s ^ 2) := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hρ.le,
          norm_loopUnit he₁ he₂ horth horient θ, mul_one, inner_smul_right]
        have hzc : ⟪z, u θ⟫_ℝ = R * c := by simp only [c]; field_simp [hR_ne]
        have hρs : ρ = R * s := by simp only [s]; field_simp [hR_ne]
        change R ^ 2 - 2 * (ρ * ⟪z, u θ⟫_ℝ) + ρ ^ 2 = _
        rw [hzc, hρs]; ring
      have hqp_nonneg : 0 ≤ 1 - 2 * s * c + s ^ 2 := by
        have hcl : c ≤ 1 := (le_abs_self c).trans hc_le
        nlinarith [sq_nonneg (s - 1)]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg R),
        Real.sqrt_sq hR_pos.le]
    have hnorm_m : ‖z - ρ • u (θ + Real.pi)‖ = R * Real.sqrt (1 + 2 * s * c + s ^ 2) := by
      have hu_pi : u (θ + Real.pi) = -u θ := loopUnit_add_pi e₁ e₂ orient θ
      rw [hu_pi, smul_neg, sub_neg_eq_add]
      have hsq : ‖z + ρ • u θ‖ ^ 2 = R ^ 2 * (1 + 2 * s * c + s ^ 2) := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hρ.le,
          norm_loopUnit he₁ he₂ horth horient θ, mul_one, inner_smul_right]
        have hzc : ⟪z, u θ⟫_ℝ = R * c := by simp only [c]; field_simp [hR_ne]
        have hρs : ρ = R * s := by simp only [s]; field_simp [hR_ne]
        change R ^ 2 + 2 * (ρ * ⟪z, u θ⟫_ℝ) + ρ ^ 2 = _
        rw [hzc, hρs]; ring
      have hqm_nonneg : 0 ≤ 1 + 2 * s * c + s ^ 2 := by
        have hcl : -1 ≤ c := neg_le_of_abs_le hc_le
        nlinarith [sq_nonneg (s - 1)]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg R),
        Real.sqrt_sq hR_pos.le]
    set ap : ℝ := (Real.sqrt (1 - 2 * s * c + s ^ 2) ^ 3)⁻¹
    set am : ℝ := (Real.sqrt (1 + 2 * s * c + s ^ 2) ^ 3)⁻¹
    have hzpow_p : ‖z - ρ • u θ‖ ^ (-3 : ℤ) = (R ^ 3)⁻¹ * ap := by
      rw [zpow_neg, zpow_ofNat, hnorm_p, mul_pow, mul_inv]
    have hzpow_m : ‖z - ρ • u (θ + Real.pi)‖ ^ (-3 : ℤ) = (R ^ 3)⁻¹ * am := by
      rw [zpow_neg, zpow_ofNat, hnorm_m, mul_pow, mul_inv]
    have hcr_p : crossEuclid3 (v θ) (z - ρ • u θ) = crossEuclid3 (v θ) z + (ρ * orient) • ν := by
      rw [crossEuclid3_sub_right, crossEuclid3_smul_right,
        crossEuclid3_loopTang_loopUnit e₁ e₂ orient θ]
      simp only [ν, smul_neg, neg_smul, sub_neg_eq_add, smul_smul]
    have hcr_m : crossEuclid3 (v (θ + Real.pi)) (z - ρ • u (θ + Real.pi)) =
        -crossEuclid3 (v θ) z + (ρ * orient) • ν := by
      have hu_pi : u (θ + Real.pi) = -u θ := loopUnit_add_pi e₁ e₂ orient θ
      have hv_pi : v (θ + Real.pi) = -v θ := loopTang_add_pi e₁ e₂ orient θ
      rw [hu_pi, hv_pi, smul_neg, sub_neg_eq_add, crossEuclid3_add_right,
        crossEuclid3_neg_left, crossEuclid3_smul_right, crossEuclid3_neg_left,
        crossEuclid3_loopTang_loopUnit e₁ e₂ orient θ]
      simp only [ν, neg_smul, neg_neg, smul_smul]
    have hdiff_eq :
        (1 / 2 : ℝ) • (g θ + g (θ + Real.pi)) - d_int θ =
          (ρ / (2 * R ^ 3)) •
            ((ap - am - 6 * s * c) • crossEuclid3 (v θ) z +
              (ρ * orient * (ap + am - 2)) • ν) := by
      simp only [g, d_int, c]
      rw [hzpow_p, hzpow_m, hcr_p, hcr_m]
      simp only [smul_add, smul_neg, smul_smul]
      have h1 : (1 / 2 : ℝ) * (ρ * ((R ^ 3)⁻¹ * ap)) = ρ / (2 * R ^ 3) * ap := by ring
      have h2 : (1 / 2 : ℝ) * (ρ * ((R ^ 3)⁻¹ * am)) = ρ / (2 * R ^ 3) * am := by ring
      have h3 : (1 / 2 : ℝ) * (ρ * ((R ^ 3)⁻¹ * ap * (ρ * orient))) =
          ρ / (2 * R ^ 3) * (ρ * orient * ap) := by ring
      have h4 : (1 / 2 : ℝ) * (ρ * ((R ^ 3)⁻¹ * am * (ρ * orient))) =
          ρ / (2 * R ^ 3) * (ρ * orient * am) := by ring
      rw [h1, h2, h3, h4]
      module
    obtain ⟨hb_sum, hb_diff⟩ := inv_cube_sqrt_antipodal_bounds hs_pos.le hs_le hc_le
    have hvz_le : ‖crossEuclid3 (v θ) z‖ ≤ R := by
      calc ‖crossEuclid3 (v θ) z‖ ≤ ‖v θ‖ * ‖z‖ := norm_crossEuclid3_le _ _
        _ = 1 * R := by rw [norm_loopTang he₁ he₂ horth horient θ]
        _ = R := one_mul R
    have horient_abs : |orient| = 1 := by
      have hsq_abs : |orient| ^ 2 = 1 := by rw [sq_abs]; exact horient
      nlinarith [abs_nonneg orient]
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ρ / (2 * R ^ 3))]
    calc (ρ / (2 * R ^ 3)) *
            ‖(ap - am - 6 * s * c) • crossEuclid3 (v θ) z +
              (ρ * orient * (ap + am - 2)) • ν‖
        ≤ (ρ / (2 * R ^ 3)) *
            (‖(ap - am - 6 * s * c) • crossEuclid3 (v θ) z‖ +
              ‖(ρ * orient * (ap + am - 2)) • ν‖) := by
          gcongr; exact norm_add_le _ _
      _ = (ρ / (2 * R ^ 3)) *
            (|ap - am - 6 * s * c| * ‖crossEuclid3 (v θ) z‖ +
              ρ * |ap + am - 2|) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos hρ, horient_abs, hν_norm, mul_one, mul_one]
      _ ≤ (ρ / (2 * R ^ 3)) * ((120 * s ^ 3) * R + ρ * (68 * s ^ 2)) := by
          have ht1 : |ap - am - 6 * s * c| * ‖crossEuclid3 (v θ) z‖ ≤ (120 * s ^ 3) * R :=
            mul_le_mul hb_diff hvz_le (norm_nonneg _) (by positivity)
          have ht2 : ρ * |ap + am - 2| ≤ ρ * (68 * s ^ 2) :=
            mul_le_mul_of_nonneg_left hb_sum hρ.le
          exact mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
      _ = 94 * (ρ ^ 4 / R ^ 5) := by
          simp only [s]; field_simp [hR_ne]; ring
  -- Combine scaling factor with interval integral norm estimate
  have hlhs_eq :
      biotSavartCoilField μ₀ J (2 * Real.pi * ρ) (circularCoilLoop a ρ e₁ e₂ orient) x -
          orient • ((μ₀ / (4 * Real.pi)) •
            dipoleTensor (x - a) ((Real.pi * ρ ^ 2 * J) • crossEuclid3 e₁ e₂)) =
        (μ₀ * J / (4 * Real.pi)) •
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((1 / 2 : ℝ) • (g θ + g (θ + Real.pi)) - d_int θ) := by
    rw [biotSavartCoilField_def, hbs_eq, hantip]
    have hdip_pull :
        orient • ((μ₀ / (4 * Real.pi)) •
            dipoleTensor z ((Real.pi * ρ ^ 2 * J) • ν)) =
          (μ₀ * J / (4 * Real.pi)) • (orient • dipoleTensor z ((Real.pi * ρ ^ 2) • ν)) := by
      have hJ : (Real.pi * ρ ^ 2 * J) • ν = J • ((Real.pi * ρ ^ 2) • ν) := by
        rw [smul_smul]; congr 1; ring
      rw [hJ, map_smul, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    change (μ₀ / (4 * Real.pi) * J) •
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) • (g θ + g (θ + Real.pi))) -
        orient • ((μ₀ / (4 * Real.pi)) • dipoleTensor z ((Real.pi * ρ ^ 2 * J) • ν)) = _
    have hsub_int :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ((1 / 2 : ℝ) • (g θ + g (θ + Real.pi)) - d_int θ)) =
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) • (g θ + g (θ + Real.pi))) -
            ∫ θ in (0 : ℝ)..(2 * Real.pi), d_int θ :=
      intervalIntegral.integral_sub
        (((hg_cont.add (hg_cont.comp (continuous_id.add continuous_const))).const_smul
          (1 / 2 : ℝ)).intervalIntegrable _ _)
        (hd_cont.intervalIntegrable _ _)
    rw [hdip_pull, ← hd_integral, show μ₀ / (4 * Real.pi) * J = μ₀ * J / (4 * Real.pi) by ring,
      ← smul_sub, ← hsub_int]
  rw [hlhs_eq, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
  have hint_norm :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((1 / 2 : ℝ) • (g θ + g (θ + Real.pi)) - d_int θ)‖ ≤
        (94 * (ρ ^ 4 / R ^ 5)) * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ hrem_pt θ
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hint_norm
  calc |μ₀ * J| / (4 * Real.pi) *
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((1 / 2 : ℝ) • (g θ + g (θ + Real.pi)) - d_int θ)‖
      ≤ |μ₀ * J| / (4 * Real.pi) * ((94 * (ρ ^ 4 / R ^ 5)) * (2 * Real.pi)) := by
        gcongr
    _ = 47 * |μ₀ * J| * (ρ ^ 4 / R ^ 5) := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]; ring

/-- Universal-constant existential form of the circular-loop Biot–Savart dipole expansion. -/
theorem exists_biotSavartCoilField_circularCoilLoop_sub_le :
    ∃ C > (0 : ℝ),
      ∀ (μ₀ J : ℝ) (a x e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (orient ρ : ℝ),
        ‖e₁‖ = 1 → ‖e₂‖ = 1 → ⟪e₁, e₂⟫_ℝ = 0 → orient ^ 2 = 1 →
        x ≠ a → 0 < ρ → 2 * ρ ≤ ‖x - a‖ →
        ‖biotSavartCoilField μ₀ J (2 * Real.pi * ρ) (circularCoilLoop a ρ e₁ e₂ orient) x -
            orient • ((μ₀ / (4 * Real.pi)) •
              dipoleTensor (x - a) ((Real.pi * ρ ^ 2 * J) • crossEuclid3 e₁ e₂))‖ ≤
          C * |μ₀ * J| * (ρ ^ 4 / ‖x - a‖ ^ 5) :=
  ⟨47, by norm_num, fun μ₀ J a x e₁ e₂ _ _ he₁ he₂ horth horient hxa hρ hρ_le ↦
    norm_biotSavartCoilField_circularCoilLoop_sub_le μ₀ J a x e₁ e₂ he₁ he₂ horth horient
      hxa hρ hρ_le⟩

/-- Filter `Asymptotics.IsBigO` form of the circular-loop Biot–Savart dipole expansion as
`ρ → 0⁺`. -/
theorem isBigO_biotSavartCoilField_circularCoilLoop_sub
    (μ₀ J : ℝ) {a x e₁ e₂ : EuclideanSpace ℝ (Fin 3)} {orient : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (horient : orient ^ 2 = 1)
    (hxa : x ≠ a) :
    (fun ρ ↦
      biotSavartCoilField μ₀ J (2 * Real.pi * ρ) (circularCoilLoop a ρ e₁ e₂ orient) x -
        orient • ((μ₀ / (4 * Real.pi)) •
          dipoleTensor (x - a) ((Real.pi * ρ ^ 2 * J) • crossEuclid3 e₁ e₂))) =O[𝓝[>] (0 : ℝ)]
      (fun ρ ↦ ρ ^ 4 / ‖x - a‖ ^ 5) := by
  have hR_pos : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
  refine Asymptotics.IsBigO.of_bound (47 * |μ₀ * J|) ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR_pos)] with ρ hρ
  have hle := norm_biotSavartCoilField_circularCoilLoop_sub_le μ₀ J a x e₁ e₂
    he₁ he₂ horth horient hxa hρ.1 (by linarith [hρ.2])
  have hnonneg : 0 ≤ ρ ^ 4 / ‖x - a‖ ^ 5 :=
    div_nonneg (pow_nonneg hρ.1.le 4) (pow_nonneg hR_pos.le 5)
  simpa [Real.norm_of_nonneg hnonneg, mul_assoc] using hle

/-- Simplified dipole activation magnetic field $B_a(x) = D(x - a)\alpha$ with physical constants
absorbed into the dipole moment $\alpha \in \mathbb{R}^d$. -/
def dipoleActivationField {d : ℕ} (a α x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  dipoleTensor (x - a) α

theorem dipoleActivationField_def {d : ℕ} (a α x : EuclideanSpace ℝ (Fin d)) :
    dipoleActivationField a α x = dipoleTensor (x - a) α := rfl

@[simp, grind =]
theorem dipoleActivationField_apply {d : ℕ} (a α x : EuclideanSpace ℝ (Fin d)) :
    dipoleActivationField a α x = dipoleTensor (x - a) α := rfl

end CircularLoopDipole

end Papers.arxiv_2305_19940
