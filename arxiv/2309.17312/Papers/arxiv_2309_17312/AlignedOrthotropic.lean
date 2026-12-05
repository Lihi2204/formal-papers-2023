module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Vannucci, "Elastic bounds of the
   coupling tensor of anisotropic composite laminates: a polar approach", arXiv:2309.17312v3,
   https://arxiv.org/abs/2309.17312, DOI: https://doi.org/10.1098/rspa.2024.0050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2309_17312.GeneralSolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aligned Orthotropic Laminate Bounds and Stationary-Point Analysis

Formalizes Section 5.1 (`Aligned orthotropic tensors`) of P. Vannucci, *Elastic bounds of the
coupling tensor of anisotropic composite laminates: a polar approach* (`arXiv:2309.17312v3`):
aligned orthotropy (`IsAlignedOrthotropic`), closed-form fourth-minor corner values `M4₁`–`M4₄`,
reduction of `M2` and `M3`, the positive-definiteness criterion via `6 × 6` Cartesian block
diagonalization, dual `D` bounds, and stationary-point analysis of `normM4`.

## Main declarations

- `Papers.arxiv_2309_17312.IsAlignedOrthotropic`: aligned orthotropy predicate with bridges to
  `Elasticity.IsOrdinaryOrthotropic` and closed-form harmonic values.
- `Papers.arxiv_2309_17312.normM4_shifted_of_isAlignedOrthotropic`, `alignedM4_1`, `alignedM4_2`,
  `alignedM4_3`, `alignedM4_4`, `normM4_shifted_zero_zero`, `normM4_shifted_pi_div_four_zero`,
  `normM4_shifted_zero_pi_div_four`, `normM4_shifted_pi_div_four_self`: closed-form formula for
  `normM4` in the `Φ₁^B` frame and corner evaluations at `P₁, P₂, P₃, P₄`.
- `Papers.arxiv_2309_17312.condM2_iff_aligned`, `condM3_iff_aligned`,
  `condM2_and_condM3_iff_aligned`: aligned orthotropic reductions of `condM2` and `condM3`.
- `Papers.arxiv_2309_17312.condAlignedOrthotropic`, `forall_posDef_iff_condAlignedOrthotropic`,
  `condAlignedOrthotropic_imp_bounds_D`: characterization of uniform positive definiteness of `[M]`
  for aligned orthotropic laminates and dual bounds on `D`.
- `Papers.arxiv_2309_17312.hasDerivAt_normM4_shifted_grid_zero`,
  `exists_alignedOrthotropic_posDef_stationary_off_grid`,
  `exists_alignedOrthotropic_posDef_interior_lt_corner_min`: grid stationarity of `normM4` and
  positive-definite aligned orthotropic witnesses for off-grid stationarity and interior values
  below `min{M4₁, M4₂, M4₃, M4₄}`.

## Source correspondence

- `arXiv:2309.17312v3`, Section 5.1 (Eqs. (38)–(46)): aligned orthotropy conditions (Eq. (38)),
  stationary-point analysis and corner evaluations (Eqs. (39)–(42)), aligned `M2`/`M3` reductions
  (Eqs. (43)–(45)), and the aligned-orthotropic criterion (Eq. (46)). See `README.md`
  (`## Formalization Notes`) for details on the stationary-point step in Eqs. (39)–(40).
-/

public section

namespace Papers.arxiv_2309_17312

open Elasticity Matrix Real IdenticalLayerLaminate

/-! ### 1. Aligned Orthotropic Predicate and Harmonic Bridge Lemmas -/

/-- Aligned orthotropy condition on an identical-layer laminate: `δ_A = lamA (π / 2)`,
`δ_D = lamD (π / 2)`, `Φ_A = kA (π / 4)`, `Φ_B = kB (π / 4)`, and `Φ_D = kD (π / 4)` with binary
indices `lamA, lamD, kA, kB, kD ∈ {0, 1}`. -/
def IsAlignedOrthotropic (L : IdenticalLayerLaminate) (lamA lamD kA kB kD : ℕ) : Prop :=
  (lamA = 0 ∨ lamA = 1) ∧ (lamD = 0 ∨ lamD = 1) ∧ (kA = 0 ∨ kA = 1) ∧ (kB = 0 ∨ kB = 1) ∧
  (kD = 0 ∨ kD = 1) ∧ L.deltaA = (lamA : ℝ) * (Real.pi / 2) ∧
  L.deltaD = (lamD : ℝ) * (Real.pi / 2) ∧ L.phiA = (kA : ℝ) * (Real.pi / 4) ∧
  L.phiB = (kB : ℝ) * (Real.pi / 4) ∧ L.phiD = (kD : ℝ) * (Real.pi / 4)

theorem isAlignedOrthotropic_def (L : IdenticalLayerLaminate) (lamA lamD kA kB kD : ℕ) :
    IsAlignedOrthotropic L lamA lamD kA kB kD =
      ((lamA = 0 ∨ lamA = 1) ∧ (lamD = 0 ∨ lamD = 1) ∧ (kA = 0 ∨ kA = 1) ∧ (kB = 0 ∨ kB = 1) ∧
        (kD = 0 ∨ kD = 1) ∧ L.deltaA = (lamA : ℝ) * (Real.pi / 2) ∧
        L.deltaD = (lamD : ℝ) * (Real.pi / 2) ∧ L.phiA = (kA : ℝ) * (Real.pi / 4) ∧
        L.phiB = (kB : ℝ) * (Real.pi / 4) ∧ L.phiD = (kD : ℝ) * (Real.pi / 4)) := by rfl

@[simp, grind =]
theorem isAlignedOrthotropic_iff {L : IdenticalLayerLaminate} {lamA lamD kA kB kD : ℕ} :
    IsAlignedOrthotropic L lamA lamD kA kB kD ↔
      (lamA = 0 ∨ lamA = 1) ∧ (lamD = 0 ∨ lamD = 1) ∧ (kA = 0 ∨ kA = 1) ∧ (kB = 0 ∨ kB = 1) ∧
      (kD = 0 ∨ kD = 1) ∧ L.deltaA = (lamA : ℝ) * (Real.pi / 2) ∧
      L.deltaD = (lamD : ℝ) * (Real.pi / 2) ∧ L.phiA = (kA : ℝ) * (Real.pi / 4) ∧
      L.phiB = (kB : ℝ) * (Real.pi / 4) ∧ L.phiD = (kD : ℝ) * (Real.pi / 4) := Iff.rfl

private lemma cos_sin_four_of_bit {k : ℕ} (hk : k = 0 ∨ k = 1) {x : ℝ}
    (hx : x = (k : ℝ) * (Real.pi / 4)) :
    Real.cos (4 * x) = (-1 : ℝ) ^ k ∧ Real.sin (4 * x) = 0 := by
  rcases hk with rfl | rfl <;> rw [hx]
  · simp
  · rw [show 4 * (((1 : ℕ) : ℝ) * (Real.pi / 4)) = Real.pi by push_cast; ring,
      Real.cos_pi, Real.sin_pi]; norm_num

private lemma cos_sin_two_of_bit {m : ℕ} (hm : m = 0 ∨ m = 1) {x : ℝ}
    (hx : x = (m : ℝ) * (Real.pi / 2)) : Real.cos (2 * x) = (-1 : ℝ) ^ m ∧ Real.sin (2 * x) = 0 ∧
      Real.cos (4 * x) = 1 ∧ Real.sin (4 * x) = 0 := by
  rcases hm with rfl | rfl <;> rw [hx]
  · simp
  · rw [show 2 * (((1 : ℕ) : ℝ) * (Real.pi / 2)) = Real.pi by push_cast; ring,
      show 4 * (((1 : ℕ) : ℝ) * (Real.pi / 2)) = 2 * Real.pi by push_cast; ring,
      Real.cos_pi, Real.sin_pi, Real.cos_two_pi, Real.sin_two_pi]; norm_num

private lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

namespace IsAlignedOrthotropic

section Harmonics

variable {L : IdenticalLayerLaminate} {lamA lamD kA kB kD : ℕ}

/-- An aligned orthotropic laminate satisfies `cos(4 Φ_A) = (-1)^kA`. -/
theorem cos_four_mul_phiA (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    Real.cos (4 * L.phiA) = (-1 : ℝ) ^ kA := (cos_sin_four_of_bit h.2.2.1 h.2.2.2.2.2.2.2.1).1

/-- An aligned orthotropic laminate satisfies `sin(4 Φ_A) = 0`. -/
theorem sin_four_mul_phiA (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    Real.sin (4 * L.phiA) = 0 := (cos_sin_four_of_bit h.2.2.1 h.2.2.2.2.2.2.2.1).2

/-- An aligned orthotropic laminate satisfies `cos(4 Φ_B) = (-1)^kB`. -/
theorem cos_four_mul_phiB (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    Real.cos (4 * L.phiB) = (-1 : ℝ) ^ kB := (cos_sin_four_of_bit h.2.2.2.1 h.2.2.2.2.2.2.2.2.1).1

/-- An aligned orthotropic laminate satisfies `sin(4 Φ_B) = 0`. -/
theorem sin_four_mul_phiB (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    Real.sin (4 * L.phiB) = 0 := (cos_sin_four_of_bit h.2.2.2.1 h.2.2.2.2.2.2.2.2.1).2

/-- An aligned orthotropic laminate satisfies `cos(4 Φ_D) = (-1)^kD`. -/
theorem cos_four_mul_phiD (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    Real.cos (4 * L.phiD) = (-1 : ℝ) ^ kD := (cos_sin_four_of_bit h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2).1

/-- An aligned orthotropic laminate satisfies `sin(4 Φ_D) = 0`. -/
theorem sin_four_mul_phiD (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    Real.sin (4 * L.phiD) = 0 := (cos_sin_four_of_bit h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2).2

/-- An aligned orthotropic laminate satisfies `cos(2 δ_A) = (-1)^lamA`. -/
theorem cos_two_mul_deltaA (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    Real.cos (2 * L.deltaA) = (-1 : ℝ) ^ lamA := (cos_sin_two_of_bit h.1 h.2.2.2.2.2.1).1

/-- An aligned orthotropic laminate satisfies `sin(2 δ_A) = 0`. -/
theorem sin_two_mul_deltaA (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    Real.sin (2 * L.deltaA) = 0 := (cos_sin_two_of_bit h.1 h.2.2.2.2.2.1).2.1

/-- An aligned orthotropic laminate satisfies `cos(2 δ_D) = (-1)^lamD`. -/
theorem cos_two_mul_deltaD (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    Real.cos (2 * L.deltaD) = (-1 : ℝ) ^ lamD := (cos_sin_two_of_bit h.2.1 h.2.2.2.2.2.2.1).1

/-- An aligned orthotropic laminate satisfies `sin(2 δ_D) = 0`. -/
theorem sin_two_mul_deltaD (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    Real.sin (2 * L.deltaD) = 0 := (cos_sin_two_of_bit h.2.1 h.2.2.2.2.2.2.1).2.1

/-- Aligned orthotropy implies ordinary orthotropy of `A`. -/
theorem isOrdinaryOrthotropic_A (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    IsOrdinaryOrthotropic L.Φ₀A L.Φ₁A := by
  rw [isOrdinaryOrthotropic_iff, ← polarAngleShift_def, ← phiA_def]; exact h.sin_four_mul_phiA

/-- Aligned orthotropy implies ordinary orthotropy of `B`. -/
theorem isOrdinaryOrthotropic_B (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    IsOrdinaryOrthotropic L.Φ₀B L.Φ₁B := by
  rw [isOrdinaryOrthotropic_iff, ← polarAngleShift_def, ← phiB_def]; exact h.sin_four_mul_phiB

/-- Aligned orthotropy implies ordinary orthotropy of `D`. -/
theorem isOrdinaryOrthotropic_D (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    IsOrdinaryOrthotropic L.Φ₀D L.Φ₁D := by
  rw [isOrdinaryOrthotropic_iff, ← polarAngleShift_def, ← phiD_def]; exact h.sin_four_mul_phiD

/-- Swapping `A` and `D` exchanges `(lamA, kA)` and `(lamD, kD)` in `IsAlignedOrthotropic`. -/
theorem swapAD (h : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    IsAlignedOrthotropic L.swapAD lamD lamA kD kB kA := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  rw [isAlignedOrthotropic_iff]
  simp only [swapAD_deltaA, swapAD_deltaD, swapAD_phiA, swapAD_phiB, swapAD_phiD]
  exact ⟨h2, h1, h5, h4, h3, h7, h6, h10, h9, h8⟩

end Harmonics

end IsAlignedOrthotropic

/-! ### 2. Closed-Form Shifted `M4` and Corner Values `M4₁, M4₂, M4₃, M4₄` -/

private lemma cos_sin_four_shift {φ δ : ℝ} {k m : ℕ} (hk : k = 0 ∨ k = 1)
    (hφ : φ = (k : ℝ) * (Real.pi / 4)) (hm : m = 0 ∨ m = 1) (hδ : δ = (m : ℝ) * (Real.pi / 2))
    (x : ℝ) : Real.cos (4 * (φ - δ - x)) = (-1 : ℝ) ^ k * Real.cos (4 * x) ∧
      Real.sin (4 * (φ - δ)) = 0 := by
  rcases cos_sin_four_of_bit hk hφ with ⟨hcφ, hsφ⟩
  rcases (cos_sin_two_of_bit hm hδ).2.2 with ⟨hcδ, hsδ⟩
  exact ⟨by rw [show 4 * (φ - δ - x) = (4 * φ - 4 * δ) - 4 * x by ring,
      Real.cos_sub, Real.cos_sub, Real.sin_sub, hcφ, hsφ, hcδ, hsδ]; ring,
    by rw [show 4 * (φ - δ) = 4 * φ - 4 * δ by ring, Real.sin_sub, hsφ, hsδ]; ring⟩

private lemma cos_two_add_aligned {δ : ℝ} {m : ℕ} (hm : m = 0 ∨ m = 1)
    (hδ : δ = (m : ℝ) * (Real.pi / 2)) (x : ℝ) :
    Real.cos (2 * (δ + x)) = (-1 : ℝ) ^ m * Real.cos (2 * x) := by
  rcases cos_sin_two_of_bit hm hδ with ⟨hcδ, hsδ, _, _⟩
  rw [show 2 * (δ + x) = 2 * δ + 2 * x by ring, Real.cos_add, hcδ, hsδ]; ring

private lemma cos_two_phiB_sub_aligned {φ : ℝ} {k : ℕ} (hk : k = 0 ∨ k = 1)
    (hφ : φ = (k : ℝ) * (Real.pi / 4)) (fe fk : ℝ) :
    Real.cos (2 * (2 * φ - fe - fk)) = (-1 : ℝ) ^ k * Real.cos (2 * (fe + fk)) := by
  rcases cos_sin_four_of_bit hk hφ with ⟨hcφ, hsφ⟩
  rw [show 2 * (2 * φ - fe - fk) = 4 * φ - 2 * (fe + fk) by ring, Real.cos_sub, hcφ, hsφ]; ring

private lemma normM4_shifted_swapAD (L : IdenticalLayerLaminate) (fe fk : ℝ) :
    normM4 (L.swapAD.rotateFrame L.swapAD.Φ₁B) fk fe = normM4 (L.rotateFrame L.Φ₁B) fe fk := by
  rw [normM4_shifted, normM4_shifted]
  simp only [swapAD_T₀, swapAD_T₁, swapAD_R₀A, swapAD_R₁A, swapAD_R₀D, swapAD_R₁D, swapAD_R₀B,
    swapAD_R₁B, swapAD_phiA, swapAD_phiD, swapAD_phiB, swapAD_deltaA, swapAD_deltaD,
    show 2 * (2 * L.phiB - fk - fe) = 2 * (2 * L.phiB - fe - fk) by ring]
  ring

/-- Closed-form trigonometric expression for `normM4 (L.rotateFrame L.Φ₁B) fe fk` of an aligned
orthotropic laminate in terms of `(-1)^kA`, `(-1)^kB`, `(-1)^kD`, `(-1)^lamA`, and `(-1)^lamD`. -/
theorem normM4_shifted_of_isAlignedOrthotropic {L : IdenticalLayerLaminate}
    {lamA lamD kA kB kD : ℕ} (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) (fe fk : ℝ) :
    normM4 (L.rotateFrame L.Φ₁B) fe fk =
      (L.T₀ * L.T₁ + (-1 : ℝ) ^ kA * L.T₁ * L.R₀A * Real.cos (4 * fe) -
          2 * L.R₁A ^ 2 * Real.cos (2 * fe) ^ 2) *
        (L.T₀ * L.T₁ + (-1 : ℝ) ^ kD * L.T₁ * L.R₀D * Real.cos (4 * fk) -
          2 * L.R₁D ^ 2 * Real.cos (2 * fk) ^ 2) +
      36 * L.R₁B ^ 4 * Real.cos (2 * fe) ^ 2 * Real.cos (2 * fk) ^ 2 -
      6 * L.T₀ * L.T₁ * L.R₁B ^ 2 * (Real.cos (2 * fe) ^ 2 + Real.cos (2 * fk) ^ 2) -
      3 * L.T₁ ^ 2 * L.R₀B ^ 2 * Real.cos (2 * (fe + fk)) ^ 2 -
      24 * (-1 : ℝ) ^ lamA * (-1 : ℝ) ^ lamD * L.R₁A * L.R₁B ^ 2 * L.R₁D *
        Real.cos (2 * fe) ^ 2 * Real.cos (2 * fk) ^ 2 -
      6 * L.T₁ * L.R₁B ^ 2 * ((-1 : ℝ) ^ kA * L.R₀A * Real.cos (4 * fe) * Real.cos (2 * fk) ^ 2 +
        (-1 : ℝ) ^ kD * L.R₀D * Real.cos (4 * fk) * Real.cos (2 * fe) ^ 2) +
      12 * (-1 : ℝ) ^ kB * L.T₁ * L.R₀B * L.R₁B * Real.cos (2 * (fe + fk)) *
        ((-1 : ℝ) ^ lamA * L.R₁A * Real.cos (2 * fe) * Real.cos (2 * fk) +
          (-1 : ℝ) ^ lamD * L.R₁D * Real.cos (2 * fk) * Real.cos (2 * fe)) := by
  rcases hAO with ⟨hlA, hlD, hkA, hkB, hkD, hδA, hδD, hφA, hφB, hφD⟩
  rw [normM4_shifted, (cos_sin_four_shift hkA hφA hlA hδA fe).1,
    (cos_sin_four_shift hkD hφD hlD hδD fk).1, cos_two_add_aligned hlA hδA fe,
    cos_two_add_aligned hlD hδD fk, cos_two_phiB_sub_aligned hkB hφB fe fk,
    mul_pow ((-1 : ℝ) ^ lamA), mul_pow ((-1 : ℝ) ^ lamD), mul_pow ((-1 : ℝ) ^ kB),
    neg_one_pow_sq lamA, neg_one_pow_sq lamD, neg_one_pow_sq kB]
  ring

/-- First aligned-orthotropic corner value `M4₁` of `normM4 (L.rotateFrame L.Φ₁B)` at `(0, 0)`. -/
def alignedM4_1 (L : IdenticalLayerLaminate) (lamA lamD kA kB kD : ℕ) : ℝ :=
  (L.T₀ * L.T₁ + (-1 : ℝ) ^ kA * L.T₁ * L.R₀A - 2 * L.R₁A ^ 2) *
    (L.T₀ * L.T₁ + (-1 : ℝ) ^ kD * L.T₁ * L.R₀D - 2 * L.R₁D ^ 2) +
  36 * L.R₁B ^ 4 - 3 * L.T₁ ^ 2 * L.R₀B ^ 2 -
  6 * L.T₁ * L.R₁B ^ 2 * (2 * L.T₀ + (-1 : ℝ) ^ kA * L.R₀A + (-1 : ℝ) ^ kD * L.R₀D) +
  12 * (-1 : ℝ) ^ kB * L.T₁ * L.R₀B * L.R₁B * ((-1 : ℝ) ^ lamA * L.R₁A + (-1 : ℝ) ^ lamD * L.R₁D) -
  24 * (-1 : ℝ) ^ lamA * (-1 : ℝ) ^ lamD * L.R₁A * L.R₁B ^ 2 * L.R₁D

theorem alignedM4_1_def (L : IdenticalLayerLaminate) (lamA lamD kA kB kD : ℕ) :
    alignedM4_1 L lamA lamD kA kB kD =
      (L.T₀ * L.T₁ + (-1 : ℝ) ^ kA * L.T₁ * L.R₀A - 2 * L.R₁A ^ 2) *
        (L.T₀ * L.T₁ + (-1 : ℝ) ^ kD * L.T₁ * L.R₀D - 2 * L.R₁D ^ 2) +
      36 * L.R₁B ^ 4 - 3 * L.T₁ ^ 2 * L.R₀B ^ 2 -
      6 * L.T₁ * L.R₁B ^ 2 * (2 * L.T₀ + (-1 : ℝ) ^ kA * L.R₀A + (-1 : ℝ) ^ kD * L.R₀D) +
      12 * (-1 : ℝ) ^ kB * L.T₁ * L.R₀B * L.R₁B *
        ((-1 : ℝ) ^ lamA * L.R₁A + (-1 : ℝ) ^ lamD * L.R₁D) -
      24 * (-1 : ℝ) ^ lamA * (-1 : ℝ) ^ lamD * L.R₁A * L.R₁B ^ 2 * L.R₁D := by rfl

/-- Second aligned-orthotropic corner value `M4₂` of `normM4` at `(π / 4, 0)`. -/
def alignedM4_2 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  L.T₁ * (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) *
    (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D) - 2 * L.R₁D ^ 2 - 6 * L.R₁B ^ 2)

theorem alignedM4_2_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    alignedM4_2 L kA kD = L.T₁ * (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) *
      (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D) - 2 * L.R₁D ^ 2 - 6 * L.R₁B ^ 2) := by rfl

/-- Third aligned-orthotropic corner value `M4₃` of `normM4` at `(0, π / 4)`. -/
def alignedM4_3 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  L.T₁ * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) *
    (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2)

theorem alignedM4_3_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    alignedM4_3 L kA kD = L.T₁ * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) *
      (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2) := by rfl

/-- Fourth aligned-orthotropic corner value `M4₄` of `normM4` at `(π / 4, π / 4)`. -/
def alignedM4_4 (L : IdenticalLayerLaminate) (kA kD : ℕ) : ℝ :=
  L.T₁ ^ 2 * ((L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) - 3 * L.R₀B ^ 2)

theorem alignedM4_4_def (L : IdenticalLayerLaminate) (kA kD : ℕ) :
    alignedM4_4 L kA kD = L.T₁ ^ 2 *
      ((L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) - 3 * L.R₀B ^ 2) := by rfl

section CornerEvals

variable {L : IdenticalLayerLaminate} {lamA lamD kA kB kD : ℕ}

/-- Exact evaluation of `normM4 (L.rotateFrame L.Φ₁B)` at `P₁ = (0, 0)`. -/
theorem normM4_shifted_zero_zero (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    normM4 (L.rotateFrame L.Φ₁B) 0 0 = alignedM4_1 L lamA lamD kA kB kD := by
  rw [normM4_shifted_of_isAlignedOrthotropic hAO, alignedM4_1_def]
  simp only [mul_zero, add_zero, Real.cos_zero]; ring

/-- Exact evaluation of `normM4 (L.rotateFrame L.Φ₁B)` at `P₂ = (π / 4, 0)`. -/
theorem normM4_shifted_pi_div_four_zero (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    normM4 (L.rotateFrame L.Φ₁B) (Real.pi / 4) 0 = alignedM4_2 L kA kD := by
  rw [normM4_shifted_of_isAlignedOrthotropic hAO, alignedM4_2_def,
    show 4 * (Real.pi / 4) = Real.pi by ring, show 2 * (Real.pi / 4 + 0) = Real.pi / 2 by ring,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi, Real.cos_pi_div_two]
  simp only [mul_zero, Real.cos_zero]; ring

/-- Exact evaluation of `normM4 (L.rotateFrame L.Φ₁B)` at `P₃ = (0, π / 4)`. -/
theorem normM4_shifted_zero_pi_div_four (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    normM4 (L.rotateFrame L.Φ₁B) 0 (Real.pi / 4) = alignedM4_3 L kA kD := by
  rw [← normM4_shifted_swapAD, normM4_shifted_pi_div_four_zero hAO.swapAD]
  simp [alignedM4_2_def, alignedM4_3_def]

/-- Exact evaluation of `normM4 (L.rotateFrame L.Φ₁B)` at `P₄ = (π / 4, π / 4)`. -/
theorem normM4_shifted_pi_div_four_self (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    normM4 (L.rotateFrame L.Φ₁B) (Real.pi / 4) (Real.pi / 4) = alignedM4_4 L kA kD := by
  rw [normM4_shifted_of_isAlignedOrthotropic hAO, alignedM4_4_def,
    show 4 * (Real.pi / 4) = Real.pi by ring,
    show 2 * (Real.pi / 4 + Real.pi / 4) = Real.pi by ring,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi, Real.cos_pi_div_two]
  ring

/-! ### 3. Reduction of `M2` and `M3` Positivity Conditions -/

private lemma T₀_sub_sign_R₀_pos {T₀ R₀ : ℝ} {k : ℕ} (hk : k = 0 ∨ k = 1)
    (hR₀ : 0 ≤ R₀) (hsub : 0 < T₀ - R₀) : 0 < T₀ - (-1 : ℝ) ^ k * R₀ := by
  rcases hk with rfl | rfl <;> norm_num <;> linarith

/-- Aligned-orthotropic factorization of the `M2` polar positivity condition `condM2 L`. -/
theorem condM2_iff_aligned (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    condM2 L ↔ 0 < L.T₀ - L.R₀A ∧
      0 < (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) *
        (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2) := by
  rw [condM2_iff, hAO.cos_four_mul_phiA]
  have hid : L.T₁ * (L.T₀ ^ 2 - L.R₀A ^ 2) - 2 * L.R₁A ^ 2 * (L.T₀ - L.R₀A * (-1 : ℝ) ^ kA) =
      (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) *
        (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2) := by
    linear_combination L.T₁ * L.R₀A ^ 2 * neg_one_pow_sq kA
  rw [hid]

/-- For aligned orthotropic laminates, `condM3 L` and `paperCondM3 L` coincide. -/
theorem condM3_iff_paperCondM3_of_isAlignedOrthotropic
    (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) : condM3 L ↔ paperCondM3 L := by
  rw [condM3_iff, paperCondM3_iff,
    exactCondM3_4_eq_paperCondM3_4_of_sin_eq_zero L (Or.inl hAO.sin_four_mul_phiA)]

/-- Aligned-orthotropic factorization of the `M3` polar positivity condition `condM3 L`. -/
theorem condM3_iff_aligned (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    condM3 L ↔ 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
      0 < L.T₁ * (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) *
        (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2) := by
  have hc4 : Real.cos (4 * (L.phiA - L.deltaA)) = (-1 : ℝ) ^ kA := by
    simpa using (cos_sin_four_shift hAO.2.2.1 hAO.2.2.2.2.2.2.2.1 hAO.1 hAO.2.2.2.2.2.1 0).1
  have hc4δ : Real.cos (4 * L.deltaA) = 1 := (cos_sin_two_of_bit hAO.1 hAO.2.2.2.2.2.1).2.2.1
  rw [condM3_iff, exactCondM3_4_def, hc4, hAO.cos_four_mul_phiA, hc4δ]
  have hid : L.T₁ ^ 2 * (L.T₀ ^ 2 - L.R₀A ^ 2) +
      6 * L.T₁ * L.R₀A * L.R₁B ^ 2 * (-1 : ℝ) ^ kA -
      2 * L.R₁A ^ 2 * (L.T₁ * (L.T₀ - L.R₀A * (-1 : ℝ) ^ kA) - 3 * L.R₁B ^ 2) -
      6 * L.R₁B ^ 2 * (L.T₀ * L.T₁ + L.R₁A ^ 2 * 1) =
      L.T₁ * (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) *
        (L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2) := by
    linear_combination L.T₁ ^ 2 * L.R₀A ^ 2 * neg_one_pow_sq kA
  rw [hid]

/-- Combined aligned-orthotropic reduction of `condM2 L ∧ condM3 L` eliminating the redundant
second `M2` inequality when `0 < L.T₁` and `0 ≤ L.R₀A`. -/
theorem condM2_and_condM3_iff_aligned (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD)
    (hT₁ : 0 < L.T₁) (hR₀A : 0 ≤ L.R₀A) :
    condM2 L ∧ condM3 L ↔ 0 < L.T₀ - L.R₀A ∧ 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
      0 < L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2 := by
  rw [condM2_iff_aligned hAO, condM3_iff_aligned hAO]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩⟩
    have hfac : 0 < L.T₁ * (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) :=
      mul_pos hT₁ (T₀_sub_sign_R₀_pos hAO.2.2.1 hR₀A h1)
    exact ⟨h1, h2, pos_of_mul_pos_right h3 hfac.le⟩
  · rintro ⟨h1, h2, h3⟩
    have hsub : 0 < L.T₀ - (-1 : ℝ) ^ kA * L.R₀A := T₀_sub_sign_R₀_pos hAO.2.2.1 hR₀A h1
    exact ⟨⟨h1, mul_pos hsub (by nlinarith [sq_nonneg L.R₁B])⟩,
      ⟨h2, mul_pos (mul_pos hT₁ hsub) h3⟩⟩

end CornerEvals

/-! ### 4. Complete Aligned-Orthotropic Criterion via `6 × 6` Block Diagonalization -/

/-- Complete algebraic bound system characterizing uniform positive definiteness of `[M(φ_ε, φ_κ)]`
for an aligned orthotropic laminate. -/
def condAlignedOrthotropic (L : IdenticalLayerLaminate) (lamA lamD kA kB kD : ℕ) : Prop :=
  L.HasNonnegAnisoModuli ∧ 0 < L.T₀ - L.R₀A ∧ 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
  0 < L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2 ∧
  0 < min (min (alignedM4_1 L lamA lamD kA kB kD) (alignedM4_2 L kA kD))
    (min (alignedM4_3 L kA kD) (alignedM4_4 L kA kD))

theorem condAlignedOrthotropic_def (L : IdenticalLayerLaminate) (lamA lamD kA kB kD : ℕ) :
    condAlignedOrthotropic L lamA lamD kA kB kD =
      (L.HasNonnegAnisoModuli ∧ 0 < L.T₀ - L.R₀A ∧ 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
        0 < L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2 ∧
        0 < min (min (alignedM4_1 L lamA lamD kA kB kD) (alignedM4_2 L kA kD))
          (min (alignedM4_3 L kA kD) (alignedM4_4 L kA kD))) := by rfl

@[simp, grind =]
theorem condAlignedOrthotropic_iff {L : IdenticalLayerLaminate} {lamA lamD kA kB kD : ℕ} :
    condAlignedOrthotropic L lamA lamD kA kB kD ↔
      L.HasNonnegAnisoModuli ∧ 0 < L.T₀ - L.R₀A ∧ 0 < L.T₀ * L.T₁ - L.R₁A ^ 2 - 3 * L.R₁B ^ 2 ∧
      0 < L.T₁ * (L.T₀ + (-1 : ℝ) ^ kA * L.R₀A) - 2 * L.R₁A ^ 2 - 6 * L.R₁B ^ 2 ∧
      0 < min (min (alignedM4_1 L lamA lamD kA kB kD) (alignedM4_2 L kA kD))
        (min (alignedM4_3 L kA kD) (alignedM4_4 L kA kD)) := Iff.rfl

/-- Unfolding helper for strict lower bounds on the four-way corner minimum of `alignedM4`. -/
theorem lt_min_alignedM4_iff {c : ℝ} {L : IdenticalLayerLaminate} {lamA lamD kA kB kD : ℕ} :
    c < min (min (alignedM4_1 L lamA lamD kA kB kD) (alignedM4_2 L kA kD))
        (min (alignedM4_3 L kA kD) (alignedM4_4 L kA kD)) ↔
      c < alignedM4_1 L lamA lamD kA kB kD ∧ c < alignedM4_2 L kA kD ∧
      c < alignedM4_3 L kA kD ∧ c < alignedM4_4 L kA kD := by
  simp only [lt_min_iff, and_assoc]

private lemma rotateFrame_Φ₁B_harmonics {L : IdenticalLayerLaminate} {lamA lamD kA kB kD : ℕ}
    (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    let L' := L.rotateFrame L.Φ₁B
    Real.cos (4 * L'.Φ₀A) = (-1 : ℝ) ^ kA ∧ Real.sin (4 * L'.Φ₀A) = 0 ∧
    Real.cos (2 * L'.Φ₁A) ^ 2 = 1 ∧ Real.sin (2 * L'.Φ₁A) = 0 ∧
    Real.cos (4 * L'.Φ₀D) = (-1 : ℝ) ^ kD ∧ Real.sin (4 * L'.Φ₀D) = 0 ∧
    Real.sin (2 * L'.Φ₁D) = 0 ∧ Real.cos (4 * L'.Φ₀B) = (-1 : ℝ) ^ kB ∧
    Real.sin (4 * L'.Φ₀B) = 0 ∧ Real.cos (2 * L'.Φ₁B) ^ 2 = 1 ∧ Real.sin (2 * L'.Φ₁B) = 0 := by
  intro L'
  have hΦ₀A : L'.Φ₀A = L.phiA - L.deltaA := by
    rw [rotateFrame_Φ₀A, phiA_def, polarAngleShift_def, deltaA_def]; ring
  have hΦ₀D : L'.Φ₀D = L.phiD - L.deltaD := by
    rw [rotateFrame_Φ₀D, phiD_def, polarAngleShift_def, deltaD_def]; ring
  have hΦ₀B : L'.Φ₀B = L.phiB := by rw [rotateFrame_Φ₀B, phiB_def, polarAngleShift_def]
  have hA := cos_sin_four_shift hAO.2.2.1 hAO.2.2.2.2.2.2.2.1 hAO.1 hAO.2.2.2.2.2.1 0
  have hD := cos_sin_four_shift hAO.2.2.2.2.1 hAO.2.2.2.2.2.2.2.2.2 hAO.2.1 hAO.2.2.2.2.2.2.1 0
  refine ⟨by rw [hΦ₀A]; simpa using hA.1, by rw [hΦ₀A]; exact hA.2, ?_, ?_,
    by rw [hΦ₀D]; simpa using hD.1, by rw [hΦ₀D]; exact hD.2, ?_,
    by rw [hΦ₀B]; exact hAO.cos_four_mul_phiB, by rw [hΦ₀B]; exact hAO.sin_four_mul_phiB, ?_, ?_⟩
  · rw [rotateFrame_Φ₁A, show 2 * (L.Φ₁A - L.Φ₁B) = -(2 * L.deltaA) by rw [deltaA_def]; ring,
      Real.cos_neg, hAO.cos_two_mul_deltaA, neg_one_pow_sq]
  · rw [rotateFrame_Φ₁A, show 2 * (L.Φ₁A - L.Φ₁B) = -(2 * L.deltaA) by rw [deltaA_def]; ring,
      Real.sin_neg, hAO.sin_two_mul_deltaA, neg_zero]
  · rw [rotateFrame_Φ₁D, show 2 * (L.Φ₁D - L.Φ₁B) = -(2 * L.deltaD) by rw [deltaD_def]; ring,
      Real.sin_neg, hAO.sin_two_mul_deltaD, neg_zero]
  · rw [rotateFrame_Φ₁B, sub_self, mul_zero, Real.cos_zero]; norm_num
  · rw [rotateFrame_Φ₁B, sub_self, mul_zero, Real.sin_zero]

private lemma cartesianEnergyMatrix6_rotated_quad {L : IdenticalLayerLaminate}
    {lamA lamD kA kB kD : ℕ} (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) (w : Fin 6 → ℝ) :
    w ⬝ᵥ (cartesianEnergyMatrix6 (L.rotateFrame L.Φ₁B) *ᵥ w) =
      ![w 0, w 1, w 3, w 4] ⬝ᵥ
        (couplingMatrix (L.rotateFrame L.Φ₁B) 0 0 *ᵥ ![w 0, w 1, w 3, w 4]) +
      (48 * (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * w 2 ^ 2 -
        48 * L.h * (-1 : ℝ) ^ kB * L.R₀B * w 2 * w 5 +
        4 * L.h ^ 2 * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) * w 5 ^ 2) := by
  rcases rotateFrame_Φ₁B_harmonics hAO with
    ⟨hc4A, hs4A, _, hs2A, hc4D, hs4D, hs2D, hc4B, hs4B, _, hs2B⟩
  simp only [dotProduct, mulVec, Fin.sum_univ_six, Fin.sum_univ_four, cartesianEnergyMatrix6_def,
    couplingMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_zero, show 2 * (2 * (L.rotateFrame L.Φ₁B).Φ₀B) = 4 * (L.rotateFrame L.Φ₁B).Φ₀B by ring,
    hc4A, hs4A, hs2A, hc4D, hs4D, hs2D, hc4B, hs4B, hs2B, rotateFrame_T₀, rotateFrame_h,
    rotateFrame_R₀A, rotateFrame_R₀D, rotateFrame_R₀B]
  ring

private lemma shearQuad_nonneg_and_pos {A D R₀B h : ℝ} (kB : ℕ) (hh : 0 < h) (hA : 0 < A)
    (hdet : 0 < A * D - 3 * R₀B ^ 2) (x y : ℝ) :
    let q := 48 * A * x ^ 2 - 48 * h * (-1 : ℝ) ^ kB * R₀B * x * y + 4 * h ^ 2 * D * y ^ 2
    0 ≤ q ∧ (x ≠ 0 ∨ y ≠ 0 → 0 < q) := by
  intro q
  let lin := 4 * A * x - 2 * h * (-1 : ℝ) ^ kB * R₀B * y
  have hid : A * q = 3 * lin ^ 2 + 4 * h ^ 2 * (A * D - 3 * R₀B ^ 2) * y ^ 2 := by
    dsimp [q, lin]; linear_combination -12 * h ^ 2 * R₀B ^ 2 * y ^ 2 * neg_one_pow_sq kB
  have hterm : 0 ≤ 4 * h ^ 2 * (A * D - 3 * R₀B ^ 2) * y ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) hdet.le) (sq_nonneg y)
  refine ⟨nonneg_of_mul_nonneg_right (by linarith [hid, sq_nonneg lin, hterm]) hA, fun hxy ↦ ?_⟩
  refine pos_of_mul_pos_right ?_ hA.le; rw [hid]
  by_cases hy : y = 0
  · have hnz : lin ≠ 0 := by
      dsimp [lin]; rw [hy, mul_zero, sub_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hA.ne') (hxy.resolve_right (not_not.mpr hy))
    rw [hy]; nlinarith [sq_pos_of_ne_zero hnz]
  · linarith [sq_nonneg lin,
      mul_pos (mul_pos (show 0 < 4 * h ^ 2 by positivity) hdet) (sq_pos_of_ne_zero hy)]

/-- Under physical modulus nonnegativity `L.HasNonnegAnisoModuli` and aligned orthotropy
`IsAlignedOrthotropic L lamA lamD kA kB kD`, uniform positive definiteness of `[M(φ_ε, φ_κ)]` is
equivalent to `condAlignedOrthotropic L lamA lamD kA kB kD`. -/
theorem forall_posDef_iff_condAlignedOrthotropic (L : IdenticalLayerLaminate)
    {lamA lamD kA kB kD : ℕ} (hL : L.HasNonnegAnisoModuli)
    (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) :
    (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ↔
      condAlignedOrthotropic L lamA lamD kA kB kD := by
  rcases hasNonnegAnisoModuli_iff.mp hL with ⟨_, hT₁, hh, hR₀A, _, _, _, _, _⟩
  constructor
  · intro hPD
    rcases condGeneral_iff.mp ((forall_posDef_iff_condGeneral L hL).mp hPD) with
      ⟨_, hM2, hM3, hM4⟩
    rcases (condM2_and_condM3_iff_aligned hAO hT₁ hR₀A).mp ⟨hM2, hM3⟩ with ⟨h1, h2, h3⟩
    refine condAlignedOrthotropic_iff.mpr
      ⟨hL, h1, h2, h3, lt_min_alignedM4_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [← normM4_shifted_zero_zero hAO]; exact hM4 0 0
    · rw [← normM4_shifted_pi_div_four_zero hAO]; exact hM4 (Real.pi / 4) 0
    · rw [← normM4_shifted_zero_pi_div_four hAO]; exact hM4 0 (Real.pi / 4)
    · rw [← normM4_shifted_pi_div_four_self hAO]; exact hM4 (Real.pi / 4) (Real.pi / 4)
  · intro hC
    rcases condAlignedOrthotropic_iff.mp hC with ⟨_, h1, _, h3, hmin⟩
    rcases lt_min_alignedM4_iff.mp hmin with ⟨hm1, _, _, hm4⟩
    rcases rotateFrame_Φ₁B_harmonics hAO with ⟨hc4A, _, hc2A, _, _, _, _, _, _, hc2B, _⟩
    have hh' : 0 < (L.rotateFrame L.Φ₁B).h := by rw [rotateFrame_h]; exact hh
    suffices hPD' : ∀ fe fk : ℝ, (couplingMatrix (L.rotateFrame L.Φ₁B) fe fk).PosDef by
      intro fe fk; rw [← couplingMatrix_rotateFrame L L.Φ₁B fe fk]
      exact hPD' (fe - L.Φ₁B) (fk - L.Φ₁B)
    rw [forall_posDef_couplingMatrix_iff_cartesianEnergyMatrix6 _ hh']
    have hM00 : (couplingMatrix (L.rotateFrame L.Φ₁B) 0 0).PosDef := by
      rw [posDef_couplingMatrix_iff_minors_pos]
      refine ⟨by rw [minorM1_def, rotateFrame_T₁]; positivity, ?_, ?_, ?_⟩
      · rw [minorM2_def, sub_zero, sub_zero, hc4A, hc2A, rotateFrame_T₁, rotateFrame_T₀,
          rotateFrame_R₀A, rotateFrame_R₁A]; nlinarith [sq_nonneg L.R₁B, h3]
      · rw [minorM3_def, sub_zero, sub_zero, sub_zero, hc4A, hc2A, hc2B, rotateFrame_h,
          rotateFrame_T₁, rotateFrame_T₀, rotateFrame_R₀A, rotateFrame_R₁A, rotateFrame_R₁B]
        exact mul_pos (by positivity) (by linarith [h3])
      · rw [minorM4_def, rotateFrame_h, normM4_shifted_zero_zero hAO]
        exact mul_pos (by positivity) hm1
    have hA₂ : 0 < L.T₀ - (-1 : ℝ) ^ kA * L.R₀A := T₀_sub_sign_R₀_pos hAO.2.2.1 hR₀A h1
    have hdet2 : 0 < (L.T₀ - (-1 : ℝ) ^ kA * L.R₀A) * (L.T₀ - (-1 : ℝ) ^ kD * L.R₀D) -
        3 * L.R₀B ^ 2 := by
      rw [alignedM4_4_def] at hm4; exact pos_of_mul_pos_right hm4 (by positivity)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (cartesianEnergyMatrix6_isHermitian _)
      fun w hw ↦ ?_
    change 0 < star w ⬝ᵥ (cartesianEnergyMatrix6 (L.rotateFrame L.Φ₁B) *ᵥ w)
    rw [star_trivial, cartesianEnergyMatrix6_rotated_quad hAO w]
    let u : Fin 4 → ℝ := ![w 0, w 1, w 3, w 4]
    rcases shearQuad_nonneg_and_pos kB hh hA₂ hdet2 (w 2) (w 5) with ⟨hq_nn, hq_pos⟩
    by_cases hu : u = 0
    · have hw25 : w 2 ≠ 0 ∨ w 5 ≠ 0 := by
        by_contra h0; push Not at h0; apply hw; ext i
        have hw0 : w 0 = 0 := by simpa [u] using congrFun hu 0
        have hw1 : w 1 = 0 := by simpa [u] using congrFun hu 1
        have hw3 : w 3 = 0 := by simpa [u] using congrFun hu 2
        have hw4 : w 4 = 0 := by simpa [u] using congrFun hu 3
        fin_cases i <;> simp [hw0, hw1, h0.1, hw3, hw4, h0.2]
      have hu0 : u ⬝ᵥ (couplingMatrix (L.rotateFrame L.Φ₁B) 0 0 *ᵥ u) = 0 := by simp [hu]
      linarith [hu0, hq_pos hw25]
    · have hu_pos : 0 < u ⬝ᵥ (couplingMatrix (L.rotateFrame L.Φ₁B) 0 0 *ᵥ u) := by
        simpa only [star_trivial] using hM00.dotProduct_mulVec_pos hu
      linarith [hu_pos, hq_nn]

/-- Dual bending bounds on `D` implied by `condAlignedOrthotropic L lamA lamD kA kB kD` for an
aligned orthotropic laminate. -/
theorem condAlignedOrthotropic_imp_bounds_D {L : IdenticalLayerLaminate} {lamA lamD kA kB kD : ℕ}
    (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD)
    (hC : condAlignedOrthotropic L lamA lamD kA kB kD) :
    0 < L.T₀ - L.R₀D ∧ 0 < L.T₀ * L.T₁ - L.R₁D ^ 2 - 3 * L.R₁B ^ 2 ∧
    0 < L.T₁ * (L.T₀ + (-1 : ℝ) ^ kD * L.R₀D) - 2 * L.R₁D ^ 2 - 6 * L.R₁B ^ 2 ∧
    condM2D L ∧ condM3D L := by
  have hL : L.HasNonnegAnisoModuli := (condAlignedOrthotropic_iff.mp hC).1
  rcases hasNonnegAnisoModuli_iff.mp hL with ⟨_, hT₁, _, _, _, _, _, hR₀D, _⟩
  have hPD := (forall_posDef_iff_condAlignedOrthotropic L hL hAO).mpr hC
  rcases condGeneral_imp_condM2D_and_condM3D L ((forall_posDef_iff_condGeneral L hL).mp hPD) with
    ⟨hM2D, hM3D⟩
  have hT₁_sw : 0 < L.swapAD.T₁ := by rw [swapAD_T₁]; exact hT₁
  have hR₀A_sw : 0 ≤ L.swapAD.R₀A := by rw [swapAD_R₀A]; exact hR₀D
  rcases (condM2_and_condM3_iff_aligned hAO.swapAD hT₁_sw hR₀A_sw).mp
    ⟨condM2D_def L ▸ hM2D, condM3D_def L ▸ hM3D⟩ with ⟨hd1, hd2, hd3⟩
  simp only [swapAD_T₀, swapAD_T₁, swapAD_R₀A, swapAD_R₁A, swapAD_R₁B] at hd1 hd2 hd3
  exact ⟨hd1, hd2, hd3, hM2D, hM3D⟩

/-! ### 5. Stationary-Point Analysis and Corner-Minimum Witnesses -/

private lemma hasDerivAt_cos_linear (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * t + b)) (-a * Real.sin (a * x + b)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  convert hlin.cos using 1; ring

private lemma hasDerivAt_cos_linear_sq (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * t + b) ^ 2) (-a * Real.sin (2 * (a * x + b))) x := by
  convert (hasDerivAt_cos_linear a b x).pow 2 using 1
  rw [Real.sin_two_mul]; ring

private lemma hasDerivAt_normM4_shifted_left {L : IdenticalLayerLaminate} {lamA lamD kA kB kD : ℕ}
    (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) (fe fk : ℝ) :
    let sA := (-1 : ℝ) ^ kA; let sD := (-1 : ℝ) ^ kD
    let cA := (-1 : ℝ) ^ lamA; let cD := (-1 : ℝ) ^ lamD; let sB := (-1 : ℝ) ^ kB
    let Dfk := L.T₀ * L.T₁ + sD * L.T₁ * L.R₀D * Real.cos (4 * fk) -
      2 * L.R₁D ^ 2 * Real.cos (2 * fk) ^ 2
    let C₁ := sA * L.T₁ * L.R₀A * Dfk - 6 * L.T₁ * L.R₁B ^ 2 * sA * L.R₀A * Real.cos (2 * fk) ^ 2
    let C₂ := -2 * L.R₁A ^ 2 * Dfk +
      (36 * L.R₁B ^ 4 - 24 * cA * cD * L.R₁A * L.R₁B ^ 2 * L.R₁D) * Real.cos (2 * fk) ^ 2 -
      6 * L.T₀ * L.T₁ * L.R₁B ^ 2 - 6 * L.T₁ * L.R₁B ^ 2 * sD * L.R₀D * Real.cos (4 * fk)
    let C₃ := -3 * L.T₁ ^ 2 * L.R₀B ^ 2
    let C₄ := 12 * sB * L.T₁ * L.R₀B * L.R₁B * (cA * L.R₁A + cD * L.R₁D) * Real.cos (2 * fk)
    HasDerivAt (fun t ↦ normM4 (L.rotateFrame L.Φ₁B) t fk)
      (-4 * C₁ * Real.sin (4 * fe) - 2 * C₂ * Real.sin (4 * fe) -
        2 * C₃ * Real.sin (4 * (fe + fk)) - 2 * C₄ * Real.sin (4 * fe + 2 * fk)) fe := by
  intro sA sD cA cD sB Dfk C₁ C₂ C₃ C₄
  let C₀ := L.T₀ * L.T₁ * Dfk - 6 * L.T₀ * L.T₁ * L.R₁B ^ 2 * Real.cos (2 * fk) ^ 2
  have hfun : (fun t ↦ normM4 (L.rotateFrame L.Φ₁B) t fk) =
      fun t ↦ C₀ + C₁ * Real.cos (4 * t + 0) + C₂ * Real.cos (2 * t + 0) ^ 2 +
        C₃ * Real.cos (2 * t + 2 * fk) ^ 2 +
        C₄ * (Real.cos (2 * t + 2 * fk) * Real.cos (2 * t + 0)) := by
    ext t; rw [normM4_shifted_of_isAlignedOrthotropic hAO t fk]
    dsimp [sA, sD, cA, cD, sB, C₀, C₁, C₂, C₃, C₄, Dfk]
    rw [show 2 * (t + fk) = 2 * t + 2 * fk by ring, add_zero, add_zero]; ring
  rw [hfun]
  have h0 : HasDerivAt (fun _ : ℝ ↦ C₀) 0 fe := hasDerivAt_const fe C₀
  have h1 := (hasDerivAt_cos_linear 4 0 fe).const_mul C₁
  have h2 := (hasDerivAt_cos_linear_sq 2 0 fe).const_mul C₂
  have h3 := (hasDerivAt_cos_linear_sq 2 (2 * fk) fe).const_mul C₃
  have h4 := ((hasDerivAt_cos_linear 2 (2 * fk) fe).mul
    (hasDerivAt_cos_linear 2 0 fe)).const_mul C₄
  convert (((h0.add h1).add h2).add h3).add h4 using 1
  rw [add_zero, add_zero, show 2 * (2 * fe) = 4 * fe by ring,
    show 2 * (2 * fe + 2 * fk) = 4 * (fe + fk) by ring,
    show 4 * fe + 2 * fk = (2 * fe + 2 * fk) + 2 * fe by ring, Real.sin_add]; ring

private lemma hasDerivAt_normM4_shifted_grid_left {L : IdenticalLayerLaminate}
    {lamA lamD kA kB kD : ℕ} (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) (he hk : ℤ) :
    HasDerivAt (fun fe ↦ normM4 (L.rotateFrame L.Φ₁B) fe ((hk : ℝ) * (Real.pi / 4)))
      0 ((he : ℝ) * (Real.pi / 4)) := by
  let x : ℝ := (he : ℝ) * (Real.pi / 4)
  let y : ℝ := (hk : ℝ) * (Real.pi / 4)
  have hsx : Real.sin (4 * x) = 0 := by
    rw [show 4 * x = (he : ℝ) * Real.pi by dsimp [x]; ring, Real.sin_int_mul_pi]
  have hsy : Real.sin (4 * y) = 0 := by
    rw [show 4 * y = (hk : ℝ) * Real.pi by dsimp [y]; ring, Real.sin_int_mul_pi]
  have hsxy : Real.sin (4 * (x + y)) = 0 := by
    rw [show 4 * (x + y) = ((he + hk : ℤ) : ℝ) * Real.pi by dsimp [x, y]; push_cast; ring,
      Real.sin_int_mul_pi]
  have hprod : Real.cos (2 * y) * Real.sin (4 * x + 2 * y) = 0 := by
    rw [Real.sin_add, hsx, zero_mul, zero_add,
      show Real.cos (2 * y) * (Real.cos (4 * x) * Real.sin (2 * y)) =
        (1 / 2) * Real.cos (4 * x) * (2 * Real.sin (2 * y) * Real.cos (2 * y)) by ring,
      ← Real.sin_two_mul, show 2 * (2 * y) = 4 * y by ring, hsy, mul_zero]
  convert hasDerivAt_normM4_shifted_left hAO x y using 1
  rw [hsx, hsxy]
  linear_combination 24 * (-1 : ℝ) ^ kB * L.T₁ * L.R₀B * L.R₁B *
    ((-1 : ℝ) ^ lamA * L.R₁A + (-1 : ℝ) ^ lamD * L.R₁D) * hprod

/-- At every integer quarter-turn grid point `(h_ε π / 4, h_κ π / 4)` (`h_ε, h_κ ∈ ℤ`), both
partial derivatives of `normM4 (L.rotateFrame L.Φ₁B)` vanish for any aligned orthotropic
laminate. -/
theorem hasDerivAt_normM4_shifted_grid_zero {L : IdenticalLayerLaminate} {lamA lamD kA kB kD : ℕ}
    (hAO : IsAlignedOrthotropic L lamA lamD kA kB kD) (he hk : ℤ) :
    HasDerivAt (fun fe ↦ normM4 (L.rotateFrame L.Φ₁B) fe ((hk : ℝ) * (Real.pi / 4)))
      0 ((he : ℝ) * (Real.pi / 4)) ∧
    HasDerivAt (fun fk ↦ normM4 (L.rotateFrame L.Φ₁B) ((he : ℝ) * (Real.pi / 4)) fk)
      0 ((hk : ℝ) * (Real.pi / 4)) := by
  refine ⟨hasDerivAt_normM4_shifted_grid_left hAO he hk, ?_⟩
  rw [show (fun fk ↦ normM4 (L.rotateFrame L.Φ₁B) ((he : ℝ) * (Real.pi / 4)) fk) =
    fun fk ↦ normM4 (L.swapAD.rotateFrame L.swapAD.Φ₁B) fk ((he : ℝ) * (Real.pi / 4))
    from funext fun fk ↦ (normM4_shifted_swapAD L _ fk).symm]
  exact hasDerivAt_normM4_shifted_grid_left hAO.swapAD hk he

private lemma pi_div_eight_off_grid (s : ℤ) (hs : s = 1 ∨ s = -1) (n : ℤ) :
    (s : ℝ) * (Real.pi / 8) ≠ (n : ℝ) * (Real.pi / 4) := by
  intro hn
  have h2n : (2 * n : ℝ) = (s : ℝ) := mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
  have hz : 2 * n = s := by exact_mod_cast h2n
  rcases hs with rfl | rfl <;> omega

/-- Existence of a positive-definite aligned orthotropic laminate whose shifted fourth minor
`normM4 (L.rotateFrame L.Φ₁B)` has a stationary point at `(π / 8, -π / 8)` outside `ℤ · (π / 4)`. -/
theorem exists_alignedOrthotropic_posDef_stationary_off_grid :
    ∃ (L : IdenticalLayerLaminate) (fe₀ fk₀ : ℝ),
      L.HasNonnegAnisoModuli ∧ IsAlignedOrthotropic L 0 0 0 0 0 ∧
      (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ∧
      ((∀ n : ℤ, fe₀ ≠ (n : ℝ) * (Real.pi / 4)) ∧ (∀ n : ℤ, fk₀ ≠ (n : ℝ) * (Real.pi / 4))) ∧
      HasDerivAt (fun fe ↦ normM4 (L.rotateFrame L.Φ₁B) fe fk₀) 0 fe₀ ∧
      HasDerivAt (fun fk ↦ normM4 (L.rotateFrame L.Φ₁B) fe₀ fk) 0 fk₀ := by
  let L : IdenticalLayerLaminate :=
    { T₀ := 10, T₁ := 1, h := 1, R₀A := 1, R₁A := 1, Φ₀A := 0, Φ₁A := 0,
      R₀D := 1, R₁D := 1, Φ₀D := 0, Φ₁D := 0, R₀B := 5, R₁B := 1, Φ₀B := 0, Φ₁B := 0 }
  let fe₀ : ℝ := Real.pi / 8
  let fk₀ : ℝ := -Real.pi / 8
  have hL : L.HasNonnegAnisoModuli := by rw [hasNonnegAnisoModuli_iff]; dsimp [L]; norm_num
  have hAO : IsAlignedOrthotropic L 0 0 0 0 0 := by
    rw [isAlignedOrthotropic_iff, deltaA_def, deltaD_def, phiA_def, phiB_def, phiD_def]
    simp only [polarAngleShift_def, L]; norm_num
  have hC : condAlignedOrthotropic L 0 0 0 0 0 := by
    rw [condAlignedOrthotropic_iff, lt_min_alignedM4_iff, alignedM4_1_def, alignedM4_2_def,
      alignedM4_3_def, alignedM4_4_def]; refine ⟨hL, ?_⟩; dsimp [L]; norm_num
  have hc4_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    have h1 := Real.cos_two_mul' (Real.pi / 4)
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h1
    linarith [Real.cos_sq_add_sin_sq (Real.pi / 4), h1]
  have hsc4 : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
    have h := Real.sin_two_mul (Real.pi / 4)
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h; linarith
  have hsw : L.swapAD = L := by ext <;> simp [L]
  refine ⟨L, fe₀, fk₀, hL, hAO, (forall_posDef_iff_condAlignedOrthotropic L hL hAO).mpr hC,
    ⟨fun n ↦ by simpa [fe₀] using pi_div_eight_off_grid 1 (Or.inl rfl) n,
      fun n ↦ by simpa [fk₀, neg_div] using pi_div_eight_off_grid (-1) (Or.inr rfl) n⟩, ?_, ?_⟩
  · convert hasDerivAt_normM4_shifted_left hAO fe₀ fk₀ using 1
    dsimp [L, fe₀, fk₀]
    rw [show 4 * (-Real.pi / 8) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two,
      show 2 * (-Real.pi / 8) = -(Real.pi / 4) by ring, Real.cos_neg, hc4_sq,
      show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      show 4 * (Real.pi / 8 + -Real.pi / 8) = 0 by ring, Real.sin_zero,
      show Real.pi / 2 + -(Real.pi / 4) = Real.pi / 4 by ring]
    linear_combination 240 * hsc4
  · rw [show (fun fk ↦ normM4 (L.rotateFrame L.Φ₁B) fe₀ fk) =
      fun fk ↦ normM4 (L.rotateFrame L.Φ₁B) fk fe₀
      from funext fun fk ↦ by rw [← normM4_shifted_swapAD L fe₀ fk, hsw]]
    convert hasDerivAt_normM4_shifted_left hAO fk₀ fe₀ using 1
    dsimp [L, fe₀, fk₀]
    rw [show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two,
      show 2 * (Real.pi / 8) = Real.pi / 4 by ring, hc4_sq,
      show 4 * (-Real.pi / 8) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two,
      show 4 * (-Real.pi / 8 + Real.pi / 8) = 0 by ring, Real.sin_zero,
      show -(Real.pi / 2) + Real.pi / 4 = -(Real.pi / 4) by ring, Real.sin_neg]
    linear_combination -240 * hsc4

/-- Existence of a positive-definite aligned orthotropic laminate whose shifted fourth minor
attains an interior value `571 / 32` at `(π / 6, -π / 12)` strictly below the four-corner minimum
`min{M4₁, M4₂, M4₃, M4₄} = 321 / 16`. -/
theorem exists_alignedOrthotropic_posDef_interior_lt_corner_min :
    ∃ L : IdenticalLayerLaminate,
      L.HasNonnegAnisoModuli ∧ IsAlignedOrthotropic L 0 1 0 0 0 ∧
      (∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef) ∧
      min (min (alignedM4_1 L 0 1 0 0 0) (alignedM4_2 L 0 0))
        (min (alignedM4_3 L 0 0) (alignedM4_4 L 0 0)) = 321 / 16 ∧
      normM4 (L.rotateFrame L.Φ₁B) (Real.pi / 6) (-Real.pi / 12) = 571 / 32 ∧
      (571 / 32 : ℝ) < 321 / 16 := by
  let L : IdenticalLayerLaminate :=
    { T₀ := 10, T₁ := 1, h := 1, R₀A := 5, R₁A := 1, Φ₀A := 0, Φ₁A := 0,
      R₀D := 1 / 2, R₁D := 3 / 2, Φ₀D := -Real.pi / 2, Φ₁D := -Real.pi / 2,
      R₀B := 11 / 4, R₁B := 1 / 2, Φ₀B := 0, Φ₁B := 0 }
  have hL : L.HasNonnegAnisoModuli := by rw [hasNonnegAnisoModuli_iff]; dsimp [L]; norm_num
  have hAO : IsAlignedOrthotropic L 0 1 0 0 0 := by
    rw [isAlignedOrthotropic_iff, deltaA_def, deltaD_def, phiA_def, phiB_def, phiD_def]
    simp only [polarAngleShift_def, L]
    norm_num; ring
  have hmin : min (min (alignedM4_1 L 0 1 0 0 0) (alignedM4_2 L 0 0))
      (min (alignedM4_3 L 0 0) (alignedM4_4 L 0 0)) = 321 / 16 := by
    rw [alignedM4_1_def, alignedM4_2_def, alignedM4_3_def, alignedM4_4_def]; dsimp [L]; norm_num
  have hC : condAlignedOrthotropic L 0 1 0 0 0 := by
    rw [condAlignedOrthotropic_iff, hmin]; refine ⟨hL, ?_⟩; dsimp [L]; norm_num
  have hc3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hc2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, hc3]; norm_num
  have hc6_sq : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
    have h := Real.cos_two_mul (Real.pi / 6)
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, hc3] at h; linarith
  refine ⟨L, hL, hAO, (forall_posDef_iff_condAlignedOrthotropic L hL hAO).mpr hC, hmin, ?_,
    by norm_num⟩
  rw [normM4_shifted_of_isAlignedOrthotropic hAO]; dsimp [L]
  rw [show 4 * (Real.pi / 6) = 2 * Real.pi / 3 by ring, hc2pi3,
    show 2 * (Real.pi / 6) = Real.pi / 3 by ring, hc3,
    show 4 * (-Real.pi / 12) = -(Real.pi / 3) by ring, Real.cos_neg, hc3,
    show 2 * (-Real.pi / 12) = -(Real.pi / 6) by ring, Real.cos_neg,
    show 2 * (Real.pi / 6 + -Real.pi / 12) = Real.pi / 6 by ring]
  linear_combination -(267 / 4) * hc6_sq

end Papers.arxiv_2309_17312
